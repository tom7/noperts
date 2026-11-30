module

public import Minimality.Type29GramCutoff

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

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

variable {x : Fin 7 → ℝ³}

/-- Slopes of the four weak failure rows at the 015 × 023 view, in order
1−0, 2−0, 1−4, 2−4. -/
noncomputable def slope015023 (N : NF29 x) (i : Fin 4) : ℝ :=
  ![-N.h0, N.h2 - N.h0, 0, N.h2] i * (-(N.h0 * N.dG))

/-- Constant parts of the same four rows in the corner Gram frame. -/
noncomputable def offset015023 (N : NF29 x) (i : Fin 4) : ℝ :=
  gramDepthOffset (x 3 - x 6) (![x 1 - x 0, x 2 - x 0, x 1 - x 4, x 2 - x 4] i)
    (N.u015_023 x) (![-N.h0, N.h2 - N.h0, 0, N.h2] i) (-(N.h0 * N.dG))

/-- The interval and constant-row tests of the surviving 015 × 023 cone. -/
def FailureBand015023 (N : NF29 x) : Prop :=
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let t := ⟪x 3 - x 6, x 3 - x 6⟫
  affineConeLower floor (slope015023 N) (offset015023 N) ≤ t ∧
    t ≤ affineConeUpper (gramCutoff015023 N) (slope015023 N) (offset015023 N) ∧
    ∀ i, slope015023 N i = 0 → 0 ≤ offset015023 N i

/-- Leading-depth failure rows on the front-diagonal chamber, at the actual Gram entry. -/
theorem failureRows015023_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ∀ i, 0 ≤ slope015023 N i * ⟪x 3 - x 6, x 3 - x 6⟫ + offset015023 N i := by
  obtain ⟨h01, h02, h41, h42⟩ := cone015023_of_not_lexAny N hc hf hn
  intro i
  rw [add_comm, slope015023, offset015023, ← gramDepth_eq]
  fin_cases i
  · change 0 ≤ ⟪x 1 - x 0, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h01
  · change 0 ≤ ⟪x 2 - x 0, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h02
  · change 0 ≤ ⟪x 1 - x 4, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h41
  · change 0 ≤ ⟪x 2 - x 4, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h42

/-- On the front-diagonal chamber the surviving failure cone gives an explicit interval
inside the previous type-29 strip, together with its zero-slope tests. -/
theorem failureInterval015023_of_hole (N : NF29 x) (h : Hole29R8 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x)) :
    FailureBand015023 N := by
  have hr := failureRows015023_of_not_lexAny N hc hf (hole29_of_hole29R7 h.1).2.2.2.2.2.1
  exact ((affineCone_iff _ _ _ _ _).1 ⟨(h.2 hc).1, (h.2 hc).2, hr⟩).2

/-- Two constraints on the five fixed Gram entries. Row 2 is constant, and the
weighted sum of rows 0 and 3 cancels their opposite slopes. A negative value of
either expression excludes the entire slice on this chamber. -/
theorem failureBand015023_fixed (N : NF29 x) (h : FailureBand015023 N) :
    0 ≤ offset015023 N 2 ∧ 0 ≤ N.h2 * offset015023 N 0 + N.h0 * offset015023 N 3 := by
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let t := ⟪x 3 - x 6, x 3 - x 6⟫
  have hf : floor < t := gramSchurFloor_lt_nf29 N
  have hr := ((affineCone_iff floor (gramCutoff015023 N) t (slope015023 N) (offset015023 N)).2
    ⟨hf, h⟩).2.2
  have hz : slope015023 N 2 = 0 := by simp [slope015023]
  have hsum : N.h2 * slope015023 N 0 + N.h0 * slope015023 N 3 = 0 := by
    change N.h2 * ((-N.h0) * (-(N.h0 * N.dG))) + N.h0 * (N.h2 * (-(N.h0 * N.dG))) = 0
    ring
  refine ⟨h.2.2 2 hz, ?_⟩
  nlinarith only [mul_nonneg N.hh2.le (hr 0), mul_nonneg N.hh0.le (hr 3),
    congrArg (fun z => z * t) hsum]

/-- The first depth row alone closes the front-diagonal slice if its upper
root is at or below the Schur floor. -/
theorem lexAny_of_015023_front_floor (N : NF29 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hfloor : -offset015023 N 0 / slope015023 N 0 ≤
      gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have h01 := (cone015023_of_not_lexAny N hc hf hn).1
  have hs : slope015023 N 0 < 0 := by
    change (-N.h0) * (-(N.h0 * N.dG)) < 0
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.hh0) (neg_pos.mpr (mul_neg_of_pos_of_neg N.hh0 hc.1))
  have hr : 0 ≤ slope015023 N 0 * ⟪x 3 - x 6, x 3 - x 6⟫ + offset015023 N 0 := by
    rw [add_comm, slope015023, offset015023, ← gramDepth_eq]
    change 0 ≤ ⟪x 1 - x 0, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h01
  have ht : ⟪x 3 - x 6, x 3 - x 6⟫ ≤ -offset015023 N 0 / slope015023 N 0 :=
    (le_div_iff_of_neg hs).2 (by linarith only [hr])
  exact (not_lt_of_ge (ht.trans hfloor)) (gramSchurFloor_lt_nf29 N)

/-- The type-29 residue with the surviving cone interval on the front-diagonal chamber. -/
def Hole29R9 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R8 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    FailureBand015023 N)

theorem type29_rupert_or_holeR9 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R9 x N :=
  (type29_rupert_or_holeR8 N hK1 hZ hOB).imp id
    (fun h => ⟨h, failureInterval015023_of_hole N h⟩)

end Minimality.H29
