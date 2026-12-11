module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Gram identities for the head tie face (`HeadTie.lean`)

Self-contained inner-product identities for the head tie face `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`:
* `piv253`: `⟪x2 - x5, x3 - x5⟫ = s * ⟪x2 - x5, x4 - x5⟫ + (s + t - 1) * ⟪x2 - x5, x5 - x0⟫`
* `phi0_nonpos` / `phi0_neg`: sign transfer `⟪x2 - x5, x4 - x5⟫ ≤ 0` (resp. `< 0`) from
  `0 < s`, `1 ≤ s + t`, `⟪x2 - x5, x3 - x5⟫ ≤ 0` (resp. `< 0`), and `0 ≤ ⟪x2 - x5, x5 - x0⟫`
* `tail_dichotomy` / `tail_dichotomy_pos`: `⟪x6 - x2, x6 - x3⟫ + ⟪x2 - x6, x2 - x3⟫ = ‖x6 - x2‖ ^ 2`,
  and `x6 ≠ x2 → 0 < ⟪x6 - x2, x6 - x3⟫ ∨ 0 < ⟪x2 - x6, x2 - x3⟫`.
-/

namespace Minimality.HeadTie

open scoped RealInnerProductSpace

/-- **(A1)** Bilinear expansion of `⟪x2 - x5, x3 - x5⟫` from `x3 - x0 = s • (x4 - x0) + t • (x5 - x0)`. -/
theorem piv253 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 x2 x3 x4 x5 : E) {s t : ℝ}
    (hx3 : x3 - x0 = s • (x4 - x0) + t • (x5 - x0)) :
    ⟪x2 - x5, x3 - x5⟫ =
      s * ⟪x2 - x5, x4 - x5⟫ + (s + t - 1) * ⟪x2 - x5, x5 - x0⟫ := by
  have hdiff : x3 - x5 = s • (x4 - x5) + (s + t - 1) • (x5 - x0) := by
    have h1 : x3 - x5 = (x3 - x0) - (x5 - x0) := by abel
    have h4 : x4 - x0 = (x4 - x5) + (x5 - x0) := by abel
    rw [h1, hx3, h4]
    module
  rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- **(A2, nonstrict)** Sign transfer on `⟪x2 - x5, x4 - x5⟫ ≤ 0`. -/
theorem phi0_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 x2 x3 x4 x5 : E) {s t : ℝ}
    (hs : 0 < s) (hst : 1 ≤ s + t)
    (hx3 : x3 - x0 = s • (x4 - x0) + t • (x5 - x0))
    (h253 : ⟪x2 - x5, x3 - x5⟫ ≤ 0)
    (h250 : 0 ≤ ⟪x2 - x5, x5 - x0⟫) :
    ⟪x2 - x5, x4 - x5⟫ ≤ 0 := by
  have hpiv := piv253 x0 x2 x3 x4 x5 hx3
  have hprod : 0 ≤ (s + t - 1) * ⟪x2 - x5, x5 - x0⟫ :=
    mul_nonneg (sub_nonneg.mpr hst) h250
  nlinarith

/-- **(A2, strict)** Sign transfer on `⟪x2 - x5, x4 - x5⟫ < 0`. -/
theorem phi0_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 x2 x3 x4 x5 : E) {s t : ℝ}
    (hs : 0 < s) (hst : 1 ≤ s + t)
    (hx3 : x3 - x0 = s • (x4 - x0) + t • (x5 - x0))
    (h253 : ⟪x2 - x5, x3 - x5⟫ < 0)
    (h250 : 0 ≤ ⟪x2 - x5, x5 - x0⟫) :
    ⟪x2 - x5, x4 - x5⟫ < 0 := by
  have hpiv := piv253 x0 x2 x3 x4 x5 hx3
  have hprod : 0 ≤ (s + t - 1) * ⟪x2 - x5, x5 - x0⟫ :=
    mul_nonneg (sub_nonneg.mpr hst) h250
  nlinarith

/-- **(A3)** Sum of the two opposing Gram terms equals `‖x6 - x2‖ ^ 2`. -/
theorem tail_dichotomy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x2 x3 x6 : E) :
    ⟪x6 - x2, x6 - x3⟫ + ⟪x2 - x6, x2 - x3⟫ = ‖x6 - x2‖ ^ 2 := by
  have hneg : x2 - x6 = -(x6 - x2) := by abel
  have hdiff : (x6 - x3) - (x2 - x3) = x6 - x2 := by abel
  rw [hneg, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, hdiff,
    real_inner_self_eq_norm_sq]

/-- **(A3, corollary)** If `x6 ≠ x2`, at least one of `⟪x6 - x2, x6 - x3⟫` or
`⟪x2 - x6, x2 - x3⟫` is strictly positive. -/
theorem tail_dichotomy_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x2 x3 x6 : E) (hne : x6 ≠ x2) :
    0 < ⟪x6 - x2, x6 - x3⟫ ∨ 0 < ⟪x2 - x6, x2 - x3⟫ := by
  have hsum := tail_dichotomy x2 x3 x6
  have hsq : 0 < ‖x6 - x2‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  by_contra h
  push Not at h
  linarith

end Minimality.HeadTie

#print axioms Minimality.HeadTie.piv253
#print axioms Minimality.HeadTie.phi0_nonpos
#print axioms Minimality.HeadTie.phi0_neg
#print axioms Minimality.HeadTie.tail_dichotomy
#print axioms Minimality.HeadTie.tail_dichotomy_pos
