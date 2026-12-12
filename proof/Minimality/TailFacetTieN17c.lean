module

public import Minimality.TailFacetTieN17b
public import Minimality.TailFacetTieZ8

@[expose] public section

/-!
# TailFacetTieN17c: `TailFacetTieW63Open9` and `W63Open8_of9`

Translates `TailFacetTieZ8.TailFacetTieW63Open8` into `TailFacetTieN17b.n17_rim2`, reducing
`TailFacetTieW63Open8` to `TailFacetTieW63Open9` (which assumes `N17Exc` or `z4 ≤ z0` at
`wN x (omega3 x)`).

Note: `z0 < z4` (`⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫`) is NOT implied by `h04 + Tail + OB1 + r = 1 + c ≤ 1`
(counterexample: `o3 = 1, o4 = 3, o5 = 6.6, (a,b,c) = (0.3, 0.1, 1), (p,q,r) = (3, 3, 1), (s,t) = (0.5, 2),
(d,e,f) = (1.175, 1.475, 0.25), G = diag(100/7, 100, 1)` gives `⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ = 300/7`
yet `⟪x 4 - x 0, wN x o3⟫ = -9 < 0`), so `z4 ≤ z0` is included alongside `N17Exc` in `TailFacetTieW63Open9`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17c

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailFacetTieZ8 Minimality.TailFacetTieN17 Minimality.TailFacetTieN17b
  Minimality.TailSplit Minimality.TailK2Close Minimality.T24.Corner

/-- `TailFacetTieW63Open8` narrowed by `n17_rim2` (`N17Exc` or `z4 ≤ z0` at `wN x (omega3 x)`). -/
def TailFacetTieW63Open9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    F.f 0 (x 6) ≤ F.f 0 (x 4) →
    (N17Exc x F (omega3 x) ∨ ⟪x 4, wN x (omega3 x)⟫ ≤ ⟪x 0, wN x (omega3 x)⟫) →
      IsRupert (univ.image x)

theorem W63Open8_of9 (h : TailFacetTieW63Open9) : TailFacetTieW63Open8 := by
  intro x F s t hdom hT h0 h04 h10 h02 hns hX
  by_cases hex : N17Exc x F (omega3 x) ∨ ⟪x 4, wN x (omega3 x)⟫ ≤ ⟪x 0, wN x (omega3 x)⟫
  · exact h x F s t hdom hT h0 h04 h10 h02 hns hX hex
  · push Not at hex
    obtain ⟨hne, hz4⟩ := hex
    have C := tailCtx_of hdom hT
    have C24 := chamber24_of_hole hdom
    have hr : Yf x 3 2 = 1 := by
      have ev := TailR0Cells.fac_eval_Yf F 0 3
      rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev
      have h36 : F.f 0 (x 3) = F.f 0 (x 6) := by
        have := F.inner_sub 0 3 6
        linarith
      have hmul : (Yf x 3 2 - 1) * F.f 0 (x 6) = 0 := by linear_combination h36 - ev
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right (F.neg 0 6 (by decide)).ne)
    have hc : Yf x 4 2 ≤ 1 := by
      have ev := TailR0Cells.fac_eval_Yf F 0 4
      rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev
      have hn6 : 0 < -F.f 0 (x 6) := by linarith [F.neg 0 6 (by decide)]
      have hle : (1 - Yf x 4 2) * (-F.f 0 (x 6)) ≥ 0 := by nlinarith
      by_contra hcon
      push Not at hcon
      nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hcon) hn6]
    exact T24.EM.isRupert_of_lexAny F (n17_rim2 F C24.cham hr C.hq1 hc hz4 hne)

end Minimality.TailFacetTieN17c
