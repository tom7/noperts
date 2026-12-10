module

public import Rupert.Basic

@[expose] public section

/-! Metric sweeps in one Gram diagonal entry.

Fix the Gram data of a corner `b, c` and the mixed entries of a third vector `a`. As the
diagonal entry `t = ⟪a, a⟫` varies, positive definiteness is the strict lower bound
`gramSchurFloor a b c < t`; any family of rows affine in `t` (depth comparisons at a
view that depends on `t` only through affine coefficients) cuts out one closed interval
(`affineCone_iff`); and a finite family of such intervals meets above the floor exactly
when one of finitely many explicit endpoint tests holds (`exists_joint_failure_iff`).
Nothing here refers to a polytope type. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.GenericGramSweep

/-- Schur lower endpoint for the variable diagonal in a corner Gram matrix. -/
noncomputable def gramSchurFloor (a b c : ℝ³) : ℝ :=
  let B := ⟪b, b⟫
  let C := ⟪c, c⟫
  let D := ⟪b, c⟫
  let P := ⟪a, b⟫
  let Q := ⟪a, c⟫
  (C * P ^ 2 - 2 * D * P * Q + B * Q ^ 2) / (B * C - D ^ 2)

theorem gramSchurFloor_lt (a b c : ℝ³)
    (hdet : ⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2 ≠ 0)
    (hind : ∀ p q : ℝ, a - p • b - q • c ≠ 0) :
    gramSchurFloor a b c < ⟪a, a⟫ := by
  let B := ⟪b, b⟫
  let C := ⟪c, c⟫
  let D := ⟪b, c⟫
  let P := ⟪a, b⟫
  let Q := ⟪a, c⟫
  let δ := B * C - D ^ 2
  let p := (C * P - D * Q) / δ
  let q := (B * Q - D * P) / δ
  have h : 0 < ⟪a - p • b - q • c, a - p • b - q • c⟫ :=
    real_inner_self_pos.mpr (hind p q)
  have hb : p * B + q * D = P := by
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    dsimp only [δ]
    ring
  have hc : p * D + q * C = Q := by
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    dsimp only [δ]
    ring
  have he : p * P + q * Q = gramSchurFloor a b c := by
    change p * P + q * Q = (C * P ^ 2 - 2 * D * P * Q + B * Q ^ 2) / δ
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    ring
  rw [← he]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm b a, ← real_inner_comm c a, ← real_inner_comm c b] at h
  change 0 < ⟪a, a⟫ - p * P - q * Q - (p * P - p * (p * B) - p * (q * D)) -
    (q * Q - q * (p * D) - q * (q * C)) at h
  nlinarith only [h, congrArg (p * ·) hb, congrArg (q * ·) hc]

/-- A choice of closed failure intervals has a common point above the Schur floor
and at or below the cutoff exactly when it reaches the floor from above or contains
one of its lower endpoints. Include the cutoff as an upper bound when a failure
interval is unbounded above. -/
theorem exists_joint_failure_iff {ι : Type*} [Fintype ι]
    (floor cutoff : ℝ) (lower upper : ι → ℝ) :
    (∃ t, floor < t ∧ t ≤ cutoff ∧ ∀ i, lower i ≤ t ∧ t ≤ upper i) ↔
      (floor < cutoff ∧ ∀ i, lower i ≤ floor ∧ floor < upper i) ∨
      (∃ j, floor < lower j ∧ lower j ≤ cutoff ∧ ∀ i, lower i ≤ lower j ∧ lower j ≤ upper i) := by
  classical
  let L := insert floor (univ.image lower)
  have hL : L.Nonempty := ⟨floor, mem_insert_self _ _⟩
  constructor
  · rintro ⟨t, hft, htc, hi⟩
    have hmax := L.max'_mem hL
    rcases mem_insert.mp hmax with he | hj
    · exact Or.inl ⟨hft.trans_le htc, fun i => ⟨he ▸ L.le_max' _ (mem_insert_of_mem
        (mem_image_of_mem lower (mem_univ i))), hft.trans_le (hi i).2⟩⟩
    · obtain ⟨j, _, hj⟩ := mem_image.mp hj
      have hfj : floor ≤ lower j := hj.symm ▸ L.le_max' floor (mem_insert_self _ _)
      rcases hfj.lt_or_eq with hlt | he
      · have hjt := (hi j).1
        exact Or.inr ⟨j, hlt, hjt.trans htc, fun i => ⟨hj.symm ▸ L.le_max' _
          (mem_insert_of_mem (mem_image_of_mem lower (mem_univ i))), hjt.trans (hi i).2⟩⟩
      · exact Or.inl ⟨hft.trans_le htc, fun i => ⟨(hj.symm.trans he.symm) ▸ L.le_max' _
        (mem_insert_of_mem (mem_image_of_mem lower (mem_univ i))), hft.trans_le (hi i).2⟩⟩
  · rintro (⟨hfc, hi⟩ | ⟨j, hfj, hjc, hi⟩)
    · let U := insert cutoff (univ.image upper)
      have hU : U.Nonempty := ⟨cutoff, mem_insert_self _ _⟩
      have hfu : floor < U.min' hU := by
        rcases mem_insert.mp (U.min'_mem hU) with he | hm
        · exact he.symm ▸ hfc
        · obtain ⟨i, _, he⟩ := mem_image.mp hm
          exact he ▸ (hi i).2
      obtain ⟨t, hft, htu⟩ := exists_between hfu
      exact ⟨t, hft, htu.le.trans (U.min'_le _ (mem_insert_self _ _)),
        fun i => ⟨(hi i).1.trans hft.le, htu.le.trans
          (U.min'_le _ (mem_insert_of_mem (mem_image_of_mem upper (mem_univ i))))⟩⟩
    · exact ⟨lower j, hfj, hjc, hi⟩

section AffineCone

variable {ι : Type*} [Fintype ι]

/-- Tightest lower bound from the positive-slope rows, clipped against the floor. -/
noncomputable def affineConeLower (floor : ℝ) (slope offset : ι → ℝ) : ℝ := by
  classical
  let roots := (univ.filter fun i => 0 < slope i).image fun i => -offset i / slope i
  exact (insert floor roots).max' ⟨floor, mem_insert_self _ _⟩

/-- Tightest upper bound from the negative-slope rows, clipped against the cutoff. -/
noncomputable def affineConeUpper (cutoff : ℝ) (slope offset : ι → ℝ) : ℝ := by
  classical
  let roots := (univ.filter fun i => slope i < 0).image fun i => -offset i / slope i
  exact (insert cutoff roots).min' ⟨cutoff, mem_insert_self _ _⟩

/-- The affine weak-failure cone clipped to a metric slice is one closed interval with a
constant-row guard. The outer floor remains strict, while cone endpoint ties are retained. -/
theorem affineCone_iff (floor cutoff t : ℝ) (slope offset : ι → ℝ) :
    (floor < t ∧ t ≤ cutoff ∧ ∀ i, 0 ≤ slope i * t + offset i) ↔
      (floor < t ∧ affineConeLower floor slope offset ≤ t ∧
        t ≤ affineConeUpper cutoff slope offset ∧ ∀ i, slope i = 0 → 0 ≤ offset i) := by
  classical
  constructor
  · rintro ⟨hft, htc, hr⟩
    refine ⟨hft, ?_, ?_, fun i hi => by simpa [hi] using hr i⟩
    · unfold affineConeLower
      apply max'_le
      intro r hm
      rcases mem_insert.mp hm with rfl | hm
      · exact hft.le
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        exact (div_le_iff₀ (mem_filter.mp hi).2).2 (by linarith [hr i])
    · unfold affineConeUpper
      apply le_min'
      intro r hm
      rcases mem_insert.mp hm with rfl | hm
      · exact htc
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        exact (le_div_iff_of_neg (mem_filter.mp hi).2).2 (by linarith [hr i])
  · rintro ⟨hft, hl, hu, h0⟩
    refine ⟨hft, hu.trans (min'_le _ _ (mem_insert_self _ _)), fun i => ?_⟩
    rcases lt_trichotomy (slope i) 0 with hn | he | hp
    · have hi : t ≤ -offset i / slope i := hu.trans (min'_le _ _ (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hn⟩))))
      linarith [(le_div_iff_of_neg hn).1 hi]
    · simpa [he] using h0 i he
    · have hi : -offset i / slope i ≤ t := (le_max' _ _ (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hp⟩)))).trans hl
      linarith [(div_le_iff₀ hp).1 hi]


end AffineCone

end Minimality.GenericGramSweep

end
