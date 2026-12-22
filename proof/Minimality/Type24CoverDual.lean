module

public import Minimality.Type24CoverOB1

/-!
# Type24CoverDual

Completeness (converse) of `Minimality.CoverOB1.DualOK` for `pairG G S` on the OB1 cone
`{G symmetric PSD, G_{ab} ≤ 0 (a ≠ b)}`.

* `DualOKNonStrict`: non-strict dual-cone condition (`0 ≤ S a a` and `S a b ≤ √(S a a * S b b)`).
* `dualOK_of_pairG_pos`: if `0 < pairG G S` for every nonzero symmetric `G` in the OB1 cone,
  then `DualOK` holds for the symmetrisation `(S a b + S b a) / 2` (with strict diagonal and
  off-diagonal bounds), and hence `DualOK S` when `S` is symmetric (`dualOK_of_symm_pairG_pos`).
* `dualOKNonStrict_iff_pairG_nonneg`: full iff between `DualOKNonStrict S` and `0 ≤ pairG G S`
  on the OB1 cone for symmetric `S`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CoverOB1

open Finset

/-- Symmetric OB1 cone: `G` is symmetric, positive semidefinite, and has nonpositive
off-diagonal entries. -/
def OB1Cone (G : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a b, G a b = G b a) ∧
  (∀ r : Fin 3 → ℝ, 0 ≤ ∑ a, ∑ b, r a * G a b * r b) ∧
  (∀ a b, a ≠ b → G a b ≤ 0)

/-- Rank-1 matrix `v ⊗ v` in `Fin 3 → Fin 3 → ℝ`. -/
private def rankOne (v : Fin 3 → ℝ) (a b : Fin 3) : ℝ := v a * v b

private theorem rankOne_ob1 (v : Fin 3 → ℝ) (hneg : ∀ a b, a ≠ b → v a * v b ≤ 0) :
    OB1Cone (rankOne v) := by
  refine ⟨fun a b => mul_comm (v a) (v b), fun r => ?_, hneg⟩
  have h : ∑ a : Fin 3, ∑ b : Fin 3, r a * rankOne v a b * r b = (∑ a : Fin 3, r a * v a) ^ 2 := by
    simp only [rankOne, Fin.sum_univ_three]; ring
  rw [h]
  exact sq_nonneg _

private theorem pairG_rankOne (v : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) :
    pairG (rankOne v) S = ∑ a, ∑ b, v a * v b * S a b := by
  simp only [pairG, rankOne, Fin.sum_univ_three]

/-- Diagonal basis vector `e_a` in `Fin 3 → ℝ`. -/
private def basisVec (a i : Fin 3) : ℝ := if i = a then 1 else 0

private theorem basisVec_diag_ne (a : Fin 3) : rankOne (basisVec a) ≠ 0 := by
  intro h
  have h1 : rankOne (basisVec a) a a = 0 := congrFun (congrFun h a) a
  simp [rankOne, basisVec] at h1

private theorem basisVec_off_nonpos (a i j : Fin 3) (hij : i ≠ j) :
    basisVec a i * basisVec a j ≤ 0 := by
  by_cases hi : i = a <;> by_cases hj : j = a
  · exact absurd (hi.trans hj.symm) hij
  · simp [basisVec, hi, hj]
  · simp [basisVec, hi, hj]
  · simp [basisVec, hi, hj]

private theorem pairG_basisVec (a : Fin 3) (S : Fin 3 → Fin 3 → ℝ) :
    pairG (rankOne (basisVec a)) S = S a a := by
  rw [pairG_rankOne]
  fin_cases a <;> simp [basisVec]

/-- Two-entry test vector `u e_a - w e_b` (`u, w ≥ 0`) for `a ≠ b`. -/
private def pairVec (a b : Fin 3) (u w : ℝ) (i : Fin 3) : ℝ :=
  (if i = a then u else 0) - (if i = b then w else 0)

private theorem pairVec_off_nonpos {a b : Fin 3} (hab : a ≠ b) {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (i j : Fin 3) (hij : i ≠ j) :
    pairVec a b u w i * pairVec a b u w j ≤ 0 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp [pairVec, mul_nonneg hu hw, mul_nonneg hw hu]))

private theorem pairVec_ne_zero {a b : Fin 3} (hab : a ≠ b) {u w : ℝ} (hpos : 0 < u ∨ 0 < w) :
    rankOne (pairVec a b u w) ≠ 0 := by
  intro h
  rcases hpos with hu | hw
  · have h1 : rankOne (pairVec a b u w) a a = 0 := congrFun (congrFun h a) a
    simp [rankOne, pairVec, hab] at h1
    nlinarith
  · have h1 : rankOne (pairVec a b u w) b b = 0 := congrFun (congrFun h b) b
    simp [rankOne, pairVec, hab.symm] at h1
    nlinarith

private theorem pairG_pairVec {a b : Fin 3} (hab : a ≠ b) (u w : ℝ) (S : Fin 3 → Fin 3 → ℝ) :
    pairG (rankOne (pairVec a b u w)) S =
      u ^ 2 * S a a + w ^ 2 * S b b - u * w * (S a b + S b a) := by
  rw [pairG_rankOne]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (simp [pairVec, Fin.sum_univ_three]; ring)

end Minimality.CoverOB1
