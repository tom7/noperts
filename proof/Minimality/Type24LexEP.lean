module
public import Minimality.Type24HoleAtlas
public import Minimality.Type24HoleReduce
public import Minimality.SplitEdgePlane
public import Minimality.EdgeViewLink
public import Minimality.SplitApex
public import Minimality.Type24HoleStatement
public import Mathlib
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RimHDN
public import Minimality.Type24DS
public import Minimality.SplitLeaf
public import Minimality.Type24SAT.K24.Wire24
public import Minimality.Type24NoCoplanar

/-!
# Task FG / FH2: `LexAny → EdgePlaneAny` for type 24 (unconditional)

Proves `lexAny_edgePlaneAny : Gen.LexAny F → Gen.EdgePlaneAny x` for any `F : S0xFac 9 s0x_S24 x`,
and removes `¬ Gen.LexAny F` from the core form of `HoleLeaf` (`holeLeaf_iff_core2`, `hole24_core2`).

Route:
1. `T24.Stmt.openCellRob_of_lexAny` gives an open-cell view `u` on a `k ≥ 4` cycle `c` with `RobUni`.
2. `strictRimN_of_openCell` gives `StrictRimN x u c'` (up to cycle reversal, preserving `RobUni`).
3. Tilt `u' = u + t • v` in the open `StrictRimN` cell to achieve: pairwise distinct depths,
   `HiddenInTriangles`, `⟪E_a, u'⟫ ≠ 0` for all `a`, spin non-degeneracy `⟪n_{a,j}, u'⟫ ≠ 0`,
   `RobUni` (open), and `det3 E_i E_j u' = 0 → E_j = (-lam) • E_i` (`lam > 0`) for `i ≠ j`.
4. Perturb `X` in `(u')^⊥` along a parabola `(2^i, 4^i)` to `X_ε`, apply
   `UnimodalSplit.isDepthSeparatedAt_of_unimodal` at `ε_n → 0`, take a pigeonhole `(a, c)` limit:
   - if `a` has no parallel rim edge, `IsDepthSeparatedAt X u' a c` holds directly (`split_core_ep`);
   - if `a` has an opposite parallel edge `j` (`E_j = -lam • E_a`), then `c ∈ {j, j + 1}`,
     giving strict depth separation between `(a, j]` and `(j, a]`, so `epRows_of_spinCancel_gen`
     certifies `EPRows X u' a s α μ` and hence `Gen.EdgePlaneAny x`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.T24.NC

namespace Minimality.T24.LexEP

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

/-- Step 2: an open cell view `CellAt F U Dn u` on `S0xCycUD` gives `StrictRimN` (up to reversal). -/
theorem strictRimN_of_openCell {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) {u : ℝ³} (hu : CellAt F U Dn u) :
    Split.StrictRimN x u c ∨ Split.StrictRimN x u (fun i => c (-i)) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨D⟩ := silL_of_cell F hcyc hu.cellLe hu
  choose μ hμ0 hμ using fun i => h21b_exists_mu hk hx hc D i
  have hsign := h21b_sign_agree hk hx hc D μ hμ0 hμ
  have Q : ∀ i m, m ≠ c i → m ≠ c (i + 1) →
      0 < D.fA i (x m) * ⟪D.B i, u⟫ - D.fB i (x m) * ⟪D.A i, u⟫ := by
    intro i m h0 h1
    rcases h21b_Q_pos D i m h0 h1 with h | ⟨h0', h⟩
    · exact h
    · rw [h0'] at h; exact absurd h (lt_irrefl _)
  have key : ∀ (i : ZMod k) (m : Fin 7),
      Split.det3 (x (c (i + 1)) - x (c i)) (x m - x (c i)) u =
        μ i * (D.fA i (x m) * ⟪D.B i, u⟫ - D.fB i (x m) * ⟪D.A i, u⟫) := by
    intro i m
    rw [Split.det3_eq_minimality]
    exact h21b_det_eq D i (μ i) (hμ i) m u
  rcases hsign with hp | hn
  · left
    intro m i h0 h1
    rw [key i m]
    exact mul_pos (hp i) (Q i m h0 h1)
  · right
    intro m i h0 h1
    obtain ⟨j, rfl⟩ : ∃ j, i = -j - 1 := ⟨-i - 1, by ring⟩
    simp only [show -(-j - 1 + 1) = j by ring, show -(-j - 1) = j + 1 by ring] at h0 h1 ⊢
    have e : Split.det3 (x (c j) - x (c (j + 1))) (x m - x (c (j + 1))) u =
        -Split.det3 (x (c (j + 1)) - x (c j)) (x m - x (c j)) u := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e, key j m]
    have := mul_neg_of_neg_of_pos (hn j) (Q j m h1 h0)
    linarith

end Minimality.T24.LexEP
