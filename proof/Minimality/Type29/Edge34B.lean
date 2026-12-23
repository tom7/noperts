module

public import Minimality.Type29.Edge34

/-!
# Type 29: the edge 34 at the common direction of the facets 015 and 346

Same method as Type29/Edge34.lean, with `v = (a (s - 1), t (a - h), -h (s - 1))`, the common direction of the facets 015 and 346.  For `1 < s`, `D3 > 0`, `D4 < 0`:

* case A is impossible: `(s - 1) (x0 - x5) + v = (0, -D4, 0)` (found by Hydrogen);
* case B is impossible when `G > 0`: `h (s - 1) (x2 - x0) + (k - h) v` is horizontal, and `G > 0` puts it behind the facet 356.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Edge34

/-- The signs of the facets on the cone of the rim 0143, oriented so that `⟪v, x3 - x4⟫ ≤ 0`. -/
def sg34 : Fin 9 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1, -1]

theorem exists_K {n : ℕ} (A B : Fin n → ℝ) (h : ∀ i, 0 < A i ∨ (0 ≤ A i ∧ 0 < B i)) : ∃ K : ℝ, 0 < K ∧ ∀ i, 0 < K * A i + B i := by
  have h1 : ∀ i, ∀ᶠ K : ℝ in Filter.atTop, 0 < K * A i + B i := by
    intro i
    rcases h i with hA | ⟨hA, hB⟩
    · filter_upwards [Filter.eventually_gt_atTop (-(B i) / A i)] with K hK
      rw [div_lt_iff₀ hA] at hK; linarith
    · filter_upwards [Filter.eventually_ge_atTop 0] with K hK
      linarith [mul_nonneg hK hA]
  obtain ⟨K, hK, h0⟩ := ((Filter.eventually_all.2 h1).and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨K, h0, hK⟩

section geom
variable {x : Fin 7 → ℝ³}

/-- **The row of the rim 0143 on the pair 3, 4** at any view `v` of the closed cone, with a direction `d` that enters the open cone from `v`. -/
theorem row34_gen (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < sg34 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ sg34 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < sg34 i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    0 ≤ ⟪x 3 - x 4, Y N (v 0) (v 1) (v 2)⟫ := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have sgn : ∀ i, rimSgn 0 i = -sg34 i := by intro i; fin_cases i <;> simp [rimSgn, sg34]
  have hW : ConeW (rimSgn 0) a b h c e k s t ![-v 0, -v 1, -v 2] := by
    intro i
    show 0 ≤ rimSgn 0 i * ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i
    have e : ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i = -ffp a b h c e k s t (v 0) (v 1) (v 2) i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, sgn i, neg_mul_neg]
    rcases hv i with h | h
    exacts [h.le, h.1]
  have hI : ConeS (rimSgn 0) a b h c e k s t ![-(K * v 0 + d 0), -(K * v 1 + d 1), -(K * v 2 + d 2)] := by
    intro i
    show 0 < rimSgn 0 i * ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i
    have e : ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i =
        -(K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, sgn i, neg_mul_neg]
    have := hKi i
    linarith
  have r := weak_rows N hN ha2 hb0 L 0 hI hW 3
  have e1 : Y N (-v 0) (-v 1) (-v 2) = -Y N (v 0) (v 1) (v 2) := by unfold Y; module
  simp [rimPair, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

/-- **The region of the facets 015 and 346**, in the shape letters. -/
structure Region34B (a b h c e k s t : ℝ) : Prop where
  hL : h < a
  hM : b * k + h * e < a * e + b * c
  hs : 1 < s
  hk : h ≤ k
  hD3 : 0 < D3 a b h c e k s t
  hD4 : (1 - b) * (s - 1) < (a - h) * t
  hF4 : e * h * (s - 1) < k * t * (a - h)
  hN : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t
  hG : 0 < (1 - t) * ((k * a - h * c) * (s - 1)) + s * ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b))

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34B (209/2) (1/2) (1/4) (455/4) (1/2) (1) (307/2) (3/4) := by
  constructor <;> norm_num [D3]

end geom
end Minimality.H29.Edge34
