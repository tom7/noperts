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

/-- Non-strict OB1 dual-cone condition (allows `S = 0` or boundary `S a b = √(S a a * S b b)`). -/
def DualOKNonStrict (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a, 0 ≤ S a a) ∧ ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b)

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

/-- Converse (completeness) for general `S`: if `0 < pairG G S` on all nonzero `G` in `OB1Cone`,
then the symmetrisation `(S a b + S b a) / 2` satisfies `DualOK` (in fact strictly). -/
theorem dualOK_of_pairG_pos (S : Fin 3 → Fin 3 → ℝ)
    (hpos : ∀ G, OB1Cone G → G ≠ 0 → 0 < pairG G S) :
    DualOK (fun a b => (S a b + S b a) / 2) := by
  have hdiag : ∀ a : Fin 3, 0 < S a a := fun a => by
    have h := hpos (rankOne (basisVec a)) (rankOne_ob1 _ (basisVec_off_nonpos a)) (basisVec_diag_ne a)
    rwa [pairG_basisVec] at h
  refine ⟨fun a => by linarith [hdiag a], ⟨0, by linarith [hdiag 0]⟩, fun a b hab => ?_⟩
  set u := Real.sqrt (S b b)
  set w := Real.sqrt (S a a)
  have hu : 0 < u := Real.sqrt_pos.mpr (hdiag b)
  have hw : 0 < w := Real.sqrt_pos.mpr (hdiag a)
  have h := hpos (rankOne (pairVec a b u w))
    (rankOne_ob1 _ (pairVec_off_nonpos hab hu.le hw.le))
    (pairVec_ne_zero hab (Or.inl hu))
  rw [pairG_pairVec hab u w S] at h
  have hu2 : u ^ 2 = S b b := Real.sq_sqrt (hdiag b).le
  have hw2 : w ^ 2 = S a a := Real.sq_sqrt (hdiag a).le
  have huw : u * w = Real.sqrt (S a a * S b b) := by
    rw [← Real.sqrt_mul (hdiag b).le, mul_comm]
  rw [hu2, hw2, huw] at h
  have hsqrt : 0 < Real.sqrt (S a a * S b b) :=
    Real.sqrt_pos.mpr (mul_pos (hdiag a) (hdiag b))
  have hmul : 2 * Real.sqrt (S a a * S b b) * ((S a b + S b a) / 2) <
      2 * Real.sqrt (S a a * S b b) * Real.sqrt (S a a * S b b) := by
    have hsq : Real.sqrt (S a a * S b b) * Real.sqrt (S a a * S b b) = S a a * S b b :=
      Real.mul_self_sqrt (mul_pos (hdiag a) (hdiag b)).le
    linarith
  have hlt : (S a b + S b a) / 2 < Real.sqrt (S a a * S b b) :=
    lt_of_mul_lt_mul_left hmul (by positivity)
  have hS_aa : (S a a + S a a) / 2 = S a a := by ring
  have hS_bb : (S b b + S b b) / 2 = S b b := by ring
  simpa only [hS_aa, hS_bb] using hlt.le

/-- Converse (completeness) for symmetric `S`: `0 < pairG G S` on `OB1Cone \ {0}` implies `DualOK S`. -/
theorem dualOK_of_symm_pairG_pos (S : Fin 3 → Fin 3 → ℝ) (hS : ∀ a b, S a b = S b a)
    (hpos : ∀ G, OB1Cone G → G ≠ 0 → 0 < pairG G S) : DualOK S := by
  have h := dualOK_of_pairG_pos S hpos
  have heq : (fun a b => (S a b + S b a) / 2) = S := by
    ext a b; rw [hS b a]; ring
  rwa [heq] at h

/-- Non-strict converse for symmetric `S`: `0 ≤ pairG G S` on `OB1Cone` implies `DualOKNonStrict S`. -/
theorem dualOKNonStrict_of_symm_pairG_nonneg (S : Fin 3 → Fin 3 → ℝ) (hS : ∀ a b, S a b = S b a)
    (hnn : ∀ G, OB1Cone G → 0 ≤ pairG G S) : DualOKNonStrict S := by
  have hdiag : ∀ a : Fin 3, 0 ≤ S a a := fun a => by
    have h := hnn (rankOne (basisVec a)) (rankOne_ob1 _ (basisVec_off_nonpos a))
    rwa [pairG_basisVec] at h
  refine ⟨hdiag, fun a b hab => ?_⟩
  by_cases ha : S a a = 0
  · by_contra hgt
    push Not at hgt
    rw [ha, zero_mul, Real.sqrt_zero] at hgt
    set u := (S b b + 1) / (2 * S a b)
    have hu : 0 ≤ u := div_nonneg (by linarith [hdiag b]) (by linarith)
    have h := hnn (rankOne (pairVec a b u 1)) (rankOne_ob1 _ (pairVec_off_nonpos hab hu zero_le_one))
    rw [pairG_pairVec hab u 1 S, ha, hS b a] at h
    have hmul : 2 * u * S a b = S b b + 1 := by
      simp only [u]; field_simp
    nlinarith
  · by_cases hb : S b b = 0
    · by_contra hgt
      push Not at hgt
      rw [hb, mul_zero, Real.sqrt_zero] at hgt
      set w := (S a a + 1) / (2 * S a b)
      have hw : 0 ≤ w := div_nonneg (by linarith [hdiag a]) (by linarith)
      have h := hnn (rankOne (pairVec a b 1 w)) (rankOne_ob1 _ (pairVec_off_nonpos hab zero_le_one hw))
      rw [pairG_pairVec hab 1 w S, hb, hS b a] at h
      have hmul : 2 * w * S a b = S a a + 1 := by
        simp only [w]; field_simp
      nlinarith
    · have ha_pos : 0 < S a a := lt_of_le_of_ne (hdiag a) (Ne.symm ha)
      have hb_pos : 0 < S b b := lt_of_le_of_ne (hdiag b) (Ne.symm hb)
      set u := Real.sqrt (S b b)
      set w := Real.sqrt (S a a)
      have h := hnn (rankOne (pairVec a b u w))
        (rankOne_ob1 _ (pairVec_off_nonpos hab (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      rw [pairG_pairVec hab u w S, hS b a] at h
      have hu2 : u ^ 2 = S b b := Real.sq_sqrt (hdiag b)
      have hw2 : w ^ 2 = S a a := Real.sq_sqrt (hdiag a)
      have huw : u * w = Real.sqrt (S a a * S b b) := by
        rw [← Real.sqrt_mul (hdiag b), mul_comm]
      rw [hu2, hw2, huw] at h
      have hsqrt : 0 < Real.sqrt (S a a * S b b) := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
      have hsq : Real.sqrt (S a a * S b b) * Real.sqrt (S a a * S b b) = S a a * S b b :=
        Real.mul_self_sqrt (mul_pos ha_pos hb_pos).le
      have hmul : 2 * Real.sqrt (S a a * S b b) * S a b ≤
          2 * Real.sqrt (S a a * S b b) * Real.sqrt (S a a * S b b) := by linarith
      exact le_of_mul_le_mul_left hmul (by linarith)

/-- Non-strict sufficiency: `DualOKNonStrict S` implies `0 ≤ pairG G S` for every `G` in `OB1Cone`. -/
theorem pairG_nonneg_of_dualOKNonStrict (S : Fin 3 → Fin 3 → ℝ) (hDual : DualOKNonStrict S)
    (G : Fin 3 → Fin 3 → ℝ) (hG : OB1Cone G) : 0 ≤ pairG G S := by
  set r : Fin 3 → ℝ := fun a => Real.sqrt (S a a)
  have key : ∀ a b, G a b * (r a * r b) ≤ G a b * S a b := fun a b => by
    by_cases hab : a = b
    · subst hab
      have : r a * r a = S a a := Real.mul_self_sqrt (hDual.1 a)
      rw [this]
    · have h1 : S a b ≤ r a * r b := by
        have := hDual.2 a b hab
        rwa [Real.sqrt_mul (hDual.1 a)] at this
      exact mul_le_mul_of_nonpos_left h1 (hG.2.2 a b hab)
  calc (0 : ℝ) ≤ ∑ a, ∑ b, r a * G a b * r b := hG.2.1 r
    _ = ∑ a, ∑ b, G a b * (r a * r b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ pairG G S := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b

/-- Full equivalence for symmetric `S` in the non-strict case. -/
theorem dualOKNonStrict_iff_pairG_nonneg (S : Fin 3 → Fin 3 → ℝ) (hS : ∀ a b, S a b = S b a) :
    DualOKNonStrict S ↔ ∀ G, OB1Cone G → 0 ≤ pairG G S :=
  ⟨fun h G hG => pairG_nonneg_of_dualOKNonStrict S h G hG,
   fun h => dualOKNonStrict_of_symm_pairG_nonneg S hS h⟩

/-- Concrete satisfiability check: `I₃` satisfies `DualOK` and `pairG G I₃ > 0` on `OB1Cone \ {0}`. -/
theorem dualOK_id_sat : DualOK (fun a b : Fin 3 => if a = b then (1 : ℝ) else 0) :=
  ⟨fun a => by simp, ⟨0, by simp⟩, fun a b hab => by simp [hab]⟩

end Minimality.CoverOB1
