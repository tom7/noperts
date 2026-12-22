module
public import Minimality.Type29FrontProjection
public import Minimality.Type29FrontDisk


@[expose] public section

/-! Eliminate the axial Gram entry from the surviving 015 × 023 failure cone. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

/-- The four affine rows of the surviving cone only have three independent offsets.
After projecting to the fixed entries, the height comparison affects one floor test.
The crossed-bounds test uses the smaller height, including when the heights coincide. -/
theorem exists_015023_rows_iff (p q a c d floor : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∃ t, floor < t ∧ 0 ≤ a - p * t ∧ 0 ≤ a + d - c + (q - p) * t ∧
      0 ≤ c ∧ 0 ≤ d + q * t) ↔
      0 ≤ c ∧ p * floor < a ∧ min p q * c ≤ q * a + p * d ∧
        (q < p → (p - q) * floor < a + d - c) := by
  constructor
  · rintro ⟨t, hf, ha, hb, hc, hd⟩
    refine ⟨hc, ?_, ?_, ?_⟩
    · linarith only [mul_lt_mul_of_pos_left hf hp, ha]
    · by_cases h : p ≤ q
      · rw [min_eq_left h]
        nlinarith only [mul_nonneg hp.le hb, mul_nonneg (sub_nonneg.mpr h) ha]
      · have h' := le_of_not_ge h
        rw [min_eq_right h']
        nlinarith only [mul_nonneg hq.le hb, mul_nonneg (sub_nonneg.mpr h') hd]
    · intro h
      nlinarith only [mul_lt_mul_of_pos_left hf (sub_pos.mpr h), hb]
  · rintro ⟨hc, hf, hcross, hlast⟩
    by_cases h : p ≤ q
    · rw [min_eq_left h] at hcross
      have ht : p * (a / p) = a := by field_simp
      have hb : 0 ≤ p * (a + d - c + (q - p) * (a / p)) := by
        nlinarith only [hcross, congrArg (fun z => (q - p) * z) ht]
      have hd : 0 ≤ p * (d + q * (a / p)) := by
        nlinarith only [hcross, mul_nonneg hp.le hc, congrArg (fun z => q * z) ht]
      exact ⟨a / p, (lt_div_iff₀ hp).2 (by linarith only [hf]), by linarith only [ht],
        nonneg_of_mul_nonneg_right hb hp, hc, nonneg_of_mul_nonneg_right hd hp⟩
    · have hqp : q < p := lt_of_not_ge h
      have hdiff : 0 < p - q := sub_pos.mpr hqp
      rw [min_eq_right hqp.le] at hcross
      let u := a / p
      let v := (a + d - c) / (p - q)
      have hu : -d / q ≤ u := by
        apply (div_le_iff₀ hq).2
        have he : p * u = a := by dsimp [u]; field_simp
        apply (mul_le_mul_iff_right₀ hp).1
        nlinarith only [hcross, mul_nonneg hq.le hc, congrArg (fun z => q * z) he]
      have hv : -d / q ≤ v := by
        apply (div_le_iff₀ hq).2
        have he : (p - q) * v = a + d - c := by dsimp [v]; field_simp
        apply (mul_le_mul_iff_right₀ hdiff).1
        nlinarith only [hcross, congrArg (fun z => q * z) he]
      refine ⟨min u v, lt_min ((lt_div_iff₀ hp).2 ?_) ((lt_div_iff₀ hdiff).2 ?_), ?_, ?_, hc, ?_⟩
      · linarith only [hf]
      · linarith only [hlast hqp]
      · linarith only [(le_div_iff₀ hp).1 (min_le_left u v)]
      · linarith only [(le_div_iff₀ hdiff).1 (min_le_right u v)]
      · linarith only [(div_le_iff₀ hq).1 (le_min hu hv)]

variable {x : Fin 7 → ℝ³}

/-- The second offset is the sum of the first and fourth minus the constant row. -/
theorem offset015023_relation (N : NF29 x) :
    offset015023 N 1 = offset015023 N 0 + offset015023 N 3 - offset015023 N 2 := by
  let u := N.u015_023 x
  let e := x 3 - x 6
  let k := -(N.h0 * N.dG)
  have h0 : ⟪x 1 - x 0, u⟫ = offset015023 N 0 + (-N.h0) * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  have h1 : ⟪x 2 - x 0, u⟫ = offset015023 N 1 + (N.h2 - N.h0) * k * ⟪e, e⟫ :=
    gramDepth_eq e _ _ _ _
  have h2 : ⟪x 1 - x 4, u⟫ = offset015023 N 2 + 0 * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  have h3 : ⟪x 2 - x 4, u⟫ = offset015023 N 3 + N.h2 * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  rw [inner_sub_left] at h0 h1 h2 h3
  nlinarith only [h0, h1, h2, h3]

/-- Necessary and sufficient for a weak leading-depth cone failure somewhere above the
Schur floor at fixed shape and fixed other Gram entries. -/
def ProjectedFailure015023 (N : NF29 x) : Prop :=
  let a := offset015023 N 0
  let c := offset015023 N 2
  let d := offset015023 N 3
  let f := -(N.h0 * N.dG) * gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  0 ≤ c ∧ N.h0 * f < a ∧ min N.h0 N.h2 * c ≤ N.h2 * a + N.h0 * d ∧
    (N.h2 < N.h0 → (N.h0 - N.h2) * f < a + d - c)

theorem exists_failure015023_iff (N : NF29 x) (hc : GramCutoffCell N) :
    (∃ t, gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6) < t ∧
      ∀ i, 0 ≤ slope015023 N i * t + offset015023 N i) ↔ ProjectedFailure015023 N := by
  let f := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let k := -(N.h0 * N.dG)
  have hk : 0 < k := neg_pos.mpr (mul_neg_of_pos_of_neg N.hh0 hc.1)
  have hrows (t : ℝ) :
      (∀ i, 0 ≤ slope015023 N i * t + offset015023 N i) ↔
        (0 ≤ offset015023 N 0 - N.h0 * (k * t) ∧
         0 ≤ offset015023 N 0 + offset015023 N 3 - offset015023 N 2 + (N.h2 - N.h0) * (k * t) ∧
         0 ≤ offset015023 N 2 ∧ 0 ≤ offset015023 N 3 + N.h2 * (k * t)) := by
    have h0 : slope015023 N 0 = -N.h0 * k := rfl
    have h1 : slope015023 N 1 = (N.h2 - N.h0) * k := rfl
    have h2 : slope015023 N 2 = 0 * k := rfl
    have h3 : slope015023 N 3 = N.h2 * k := rfl
    constructor
    · intro h
      have ha := h 0
      have hb := h 1
      have hz := h 2
      have hd := h 3
      rw [h0] at ha
      rw [h1, offset015023_relation N] at hb
      rw [h2] at hz
      rw [h3] at hd
      exact ⟨by nlinarith only [ha], by nlinarith only [hb], by nlinarith only [hz], by nlinarith only [hd]⟩
    · rintro ⟨ha, hb, hz, hd⟩ i
      fin_cases i
      · change 0 ≤ slope015023 N 0 * t + offset015023 N 0
        rw [h0]
        nlinarith only [ha]
      · change 0 ≤ slope015023 N 1 * t + offset015023 N 1
        rw [h1, offset015023_relation N]
        nlinarith only [hb]
      · change 0 ≤ slope015023 N 2 * t + offset015023 N 2
        rw [h2]
        nlinarith only [hz]
      · change 0 ≤ slope015023 N 3 * t + offset015023 N 3
        rw [h3]
        nlinarith only [hd]
  rw [ProjectedFailure015023, ← exists_015023_rows_iff _ _ _ _ _ _ N.hh0 N.hh2]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨k * t, mul_lt_mul_of_pos_left ht hk, (hrows t).1 h⟩
  · rintro ⟨r, hr, h⟩
    have he : k * (r / k) = r := by field_simp
    refine ⟨r / k, (lt_div_iff₀ hk).2 (by linarith only [hr]), (hrows _).2 ?_⟩
    rw [he]
    exact h

/-- The projected comparison is available directly from the four-row interval. -/
theorem projectedFailure015023_of_band (N : NF29 x) (hc : GramCutoffCell N)
    (h : FailureBand015023 N) : ProjectedFailure015023 N := by
  have hf := gramSchurFloor_lt_nf29 N
  have hr := ((affineCone_iff _ _ _ (slope015023 N) (offset015023 N)).2 ⟨hf, h⟩).2.2
  exact (exists_failure015023_iff N hc).1 ⟨_, hf, hr⟩

/-- The crossed-bounds comparison for the higher vertex 2 pairs the
015 × 023 view with a direction in both planes 012 and 1456. -/
theorem crossed015023_eq_inner (N : NF29 x) :
    N.h2 * offset015023 N 0 + N.h0 * offset015023 N 3 - N.h0 * offset015023 N 2 =
      ⟪N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1), N.u015_023 x⟫ := by
  let u := N.u015_023 x
  let e := x 3 - x 6
  let k := -(N.h0 * N.dG)
  have h0 : ⟪x 1 - x 0, u⟫ = offset015023 N 0 + (-N.h0) * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  have h2 : ⟪x 1 - x 4, u⟫ = offset015023 N 2 + 0 * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  have h3 : ⟪x 2 - x 4, u⟫ = offset015023 N 3 + N.h2 * k * ⟪e, e⟫ := gramDepth_eq e _ _ _ _
  rw [inner_sub_left] at h0 h2 h3
  change _ = ⟪N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1), u⟫
  simp only [inner_sub_left, real_inner_smul_left]
  nlinarith only [congrArg (N.h2 * ·) h0, congrArg (N.h0 * ·) h2, congrArg (N.h0 * ·) h3]

theorem crossingDirection015023 (N : NF29 x) :
    N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1) =
      N.P4 • (x 4 - x 1) - N.P5 • (x 5 - x 1) := by
  dsimp [NF29.P4, NF29.P5]
  nf29_vec N

/-- On the low-vertex-0 side of this chamber only the positive height
difference case occurs. The other slope cases are confined to h₀ > 1. -/
theorem h0_lt_h2_of_gramCutoff_of_h0_le_one (N : NF29 x) (hc : GramCutoffCell N)
    (h0 : N.h0 ≤ 1) : N.h0 < N.h2 := by
  by_contra h
  have hid : N.h0 * N.dG = (1 - N.h0) * N.P4 + N.a0 * (N.h2 - N.h0) := by
    simp only [NF29.dG, NF29.P4]
    ring
  have hP : 0 ≤ N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5.le
  have hright := add_nonneg (mul_nonneg (sub_nonneg.mpr h0) hP)
    (mul_nonneg_of_nonpos_of_nonpos N.ha0.le (sub_nonpos.mpr (le_of_not_gt h)))
  exact (not_lt_of_ge (show 0 ≤ N.h0 * N.dG by rwa [hid])) (mul_neg_of_pos_of_neg N.hh0 hc.1)

/-- A geometric form of the crossed-bounds comparison, ready to use with a
second view on the chamber where vertex 2 is at least as high as vertex 0. -/
theorem crossed015023_nonneg (N : NF29 x) (h : ProjectedFailure015023 N) (hh : N.h0 ≤ N.h2) :
    0 ≤ ⟪N.P4 • (x 4 - x 1) - N.P5 • (x 5 - x 1), N.u015_023 x⟫ := by
  rw [← crossingDirection015023 N, ← crossed015023_eq_inner N]
  have hcross := h.2.2.1
  rw [min_eq_left hh] at hcross
  exact sub_nonneg.mpr hcross

/-- On the front-diagonal chamber the residue records the projected conditions,
without carrying the four-row interval or the separate disk bound in its definition. -/
def Hole29R12 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R8 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ProjectedFailure015023 N)

theorem hole29R11_of_hole29R12 (N : NF29 x) (h : Hole29R12 x N) : Hole29R11 x N :=
  ⟨⟨h.1, failureInterval015023_of_hole N h.1⟩, fun hc hf =>
    frontDiskRes_of_not_lexAny N hc hf (hole29_of_hole29R7 h.1.1).2.2.2.2.2.1⟩

theorem type29_rupert_or_holeR12 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R12 x N :=
  (type29_rupert_or_holeR8 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf =>
    projectedFailure015023_of_band N hc (failureInterval015023_of_hole N h hc hf)⟩)

end Minimality.H29
