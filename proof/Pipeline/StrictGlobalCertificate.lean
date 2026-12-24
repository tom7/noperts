module

public import Pipeline.AtlasProjectiveMixedGlobalCertificate
public import Pipeline.ShadowFit

@[expose] public section

/-!
# Strict global certificate leaves

`AtlasProjectiveGlobalCertificate.Box.Valid` and its mixed form exclude Rupert poses. The checked inequality is not
strict, since a Rupert pose satisfies the opposite one strictly. Here the same boxes are checked with `<` and with an
allowance `η ≥ 0`: `Box.ValidBy η`. A box with this property contains no pose at all in which the inner shadow lies in the
closed `η`-neighborhood of the outer shadow (`Box.not_fitsWithin`). For `η = 0` these are the fits with
contact. The factor `25` bounds the sum of the three weights times the lengths of the three directions.

The statements are for every solid model, with no symmetry. The model's own error is a part of the checked inequality.
-/

namespace Noperts.Pipeline

variable [SolidModel] {P : CyclicModel}

open scoped RealInnerProductSpace
open Noperts.Checker Noperts.BalancedSupport
open CayleyAtlas AtlasProjectiveView
open AtlasProjectiveLocalRigidity
open AtlasProjectiveLocalCertificate
open Noperts.Atlas.ProjectiveView

namespace AtlasProjectiveGlobalCertificate

theorem Box.exactWeight_le (box : Box) {p : AtlasPose ℝ} (hscale : 1 ≤ viewScale box.root p) (i : Fin 3) :
    box.certificate.exactWeight (P := P) box.localShell p i ≤ 4 + 20 * RationalApprox.κ := by
  have h1 := (abs_le.mp (box.certificate.exactWeight_sub_approx_abs_le (P := P) box.localShell hscale i)).2
  have h2 := (abs_le.mp (box.certificate.approxWeight_abs_le box.localShell hscale i)).2
  linarith

/-- The weights times the lengths of the directions add up to at most `25`. -/
theorem Box.sum_weight_norm_le (box : Box) {p : AtlasPose ℝ} (hscale : 1 ≤ viewScale box.root p) :
    ∑ i, box.certificate.exactWeight (P := P) box.localShell p i *
      ‖direction box.root p (box.certificate.exactEdge (P := P) i)‖ ≤ 25 := by
  have hi (i : Fin 3) : box.certificate.exactWeight (P := P) box.localShell p i *
      ‖direction box.root p (box.certificate.exactEdge (P := P) i)‖ ≤ (4 + 20 * RationalApprox.κ) * 2 :=
    mul_le_mul (box.exactWeight_le hscale i)
      (box.certificate.direction_norm_le_two box.localShell hscale i) (norm_nonneg _)
      (by norm_num [RationalApprox.κ])
  calc _ ≤ ∑ _i : Fin 3, (4 + 20 * RationalApprox.κ) * 2 := Finset.sum_le_sum fun i _ => hi i
    _ ≤ 25 := by norm_num [RationalApprox.κ]

/-- The core of both leaf types: If the displacement of the box at the pose `p` is larger than its defects and
the allowance together, then the shadows do not fit within `η`. -/
theorem Box.not_fitsWithin_of_displacement (box : Box) (h : box.Admissible) {η : ℝ} (hη : 0 ≤ η)
    {p : AtlasPose ℝ} (offset : ℝ²) (hscale : 1 ≤ viewScale box.root p)
    (hmem : InTriangle (toReal box.triangle) (AtlasProjectiveView.normalizedView box.root p))
    (hlt : (∑ i, box.certificate.exactWeight (P := P) box.localShell p i * box.actualDefect (P := P) p i) +
      25 * η < box.actualClearedDisplacement (P := P) p) :
    ¬ FitsWithin η (p.matrixPoseWithOffset box.chart offset) P.polyhedron.hull := by
  have hscaleNe : viewScale box.root p ≠ 0 := (lt_of_lt_of_le one_pos hscale).ne'
  rw [box.actualClearedDisplacement_eq_pose offset hscaleNe] at hlt
  have hsum := mul_le_mul_of_nonneg_left (box.sum_weight_norm_le (P := P) hscale) hη
  refine not_fitsWithin_of_balanced_support P.polyhedron (p.matrixPoseWithOffset box.chart offset) hη
    (fun i => box.innerPt (P := P) i) box.certificate.index
    (weight box.root p fun i => box.certificate.exactEdge (P := P) i)
    (fun i => direction box.root p (box.certificate.exactEdge (P := P) i)) (box.actualDefect (P := P) p)
    (fun i => box.innerPt_mem_hull (P := P) i) (fun i => ?_) (weight_balance box.root p _ hscaleNe) ?_ ?_
  · simpa [AxisCertificate.exactWeight, Box.localShell] using box.valid_weight_nonneg h hscale hmem i
  · intro i y hy
    obtain ⟨v, ⟨k, rfl⟩, rfl⟩ := hy
    simpa [outerProjectionLinear, outerProj, PoseLike.outer, LinearMap.coe_toAffineMap,
      ContinuousLinearMap.comp_apply] using box.valid_support_with_actualDefect (P := P) h offset hscale hmem i k
  · have := lt_of_le_of_lt (add_le_add_right (hsum.trans (by linarith : η * 25 ≤ 25 * η)) _) hlt
    simpa [AxisCertificate.exactWeight, Box.localShell, outerProjectionLinear,
      ContinuousLinearMap.comp_apply] using this

/-- The strict check of a box, with the allowance `η`. -/
@[mk_iff]
structure Box.ValidBy (η : ℚ) (box : Box) : Prop extends Box.Admissible box where
  strict : box.displacementError + box.dBound * (box.weightedDefectUpper + 25 * η) <
    box.certifiedDisplacementLower

@[reducible] instance (η : ℚ) (box : Box) : Decidable (box.ValidBy η) :=
  decidable_of_iff _ (Box.validBy_iff η box).symm

/-- A strictly valid box contains no pose in which the shadows fit within `η`. -/
theorem Box.not_fitsWithin (box : Box) {η : ℚ} (hη : 0 ≤ η) (h : box.ValidBy η) {p : AtlasPose ℝ}
    (hp : p ∈ box.interval.toReal) (hbounded : p.CayleyBounded) (hscale : 1 ≤ viewScale box.root p)
    (hmem : InTriangle (toReal box.triangle) (AtlasProjectiveView.normalizedView box.root p)) (offset : ℝ²) :
    ¬ FitsWithin η (p.matrixPoseWithOffset box.chart offset) P.polyhedron.hull := by
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  refine box.not_fitsWithin_of_displacement h.toAdmissible hη' offset hscale hmem ?_
  have hball := RatBall.lower_le_of_holds (box.adjustedDisplacementBall_holds hp hmem)
  have hbernstein := box.bernsteinDisplacementLower_le_adjusted hp hmem
  have hcertified : (box.certifiedDisplacementLower : ℝ) ≤ box.approxClearedDisplacement p +
      (box.ballMultiplier : ℝ) * (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 3) := by
    unfold Box.certifiedDisplacementLower
    push_cast at hball ⊢
    exact max_le hball hbernstein
  have hstrict : (box.displacementError : ℝ) + box.dBound * (box.weightedDefectUpper + 25 * η) <
      box.certifiedDisplacementLower := by exact_mod_cast h.strict
  have hadjust : (box.ballMultiplier : ℝ) * (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 3) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.ball_multiplier_nonneg) ?_
    unfold AtlasPose.CayleyBounded at hbounded
    linarith
  have herr := (abs_le.mp (box.clearedDisplacement_error (P := P) hp hscale)).1
  have hdef : (0 : ℝ) ≤ box.weightedDefectUpper := by exact_mod_cast box.weightedDefectUpper_nonneg
  have hcharge := mul_le_mul_of_nonneg_right (box.denom_le_dBound hp)
    (by positivity : (0 : ℝ) ≤ box.weightedDefectUpper + 25 * η)
  have hlt : cayleyDenom p.x p.y p.z * (box.weightedDefectUpper + 25 * η) <
      cayleyDenom p.x p.y p.z * box.actualClearedDisplacement (P := P) p := by
    rw [← box.exactClearedDisplacement_eq_denom_mul]
    linarith
  have := lt_of_mul_lt_mul_left hlt (cayleyDenom_pos p.x p.y p.z).le
  linarith [box.exactWeightedActualDefect_le (P := P) h.toAdmissible hscale hmem]

end AtlasProjectiveGlobalCertificate

namespace AtlasProjectiveMixedGlobalCertificate

/-- The strict check of a mixed box, with the allowance `η`. -/
@[mk_iff]
structure Box.ValidBy (η : ℚ) (box : Box) : Prop where
  weight_nonneg : ∀ k, 0 ≤ box.weight k
  weight_sum : ∑ k, box.weight k = 1
  component_admissible : ∀ k, (box.componentBox k).Admissible
  strict : box.displacementError + box.dBound * (box.weightedDefectUpper + 25 * η) <
    box.bernsteinDisplacementLower

@[reducible] instance (η : ℚ) (box : Box) : Decidable (box.ValidBy η) :=
  decidable_of_iff _ (Box.validBy_iff η box).symm

/-- A strictly valid mixed box contains no pose in which the shadows fit within `η`: One of the four components
excludes the pose, which one may depend on the pose. -/
theorem Box.not_fitsWithin (box : Box) {η : ℚ} (hη : 0 ≤ η) (h : box.ValidBy η) {p : AtlasPose ℝ}
    (hp : p ∈ box.interval.toReal) (hbounded : p.CayleyBounded) (hscale : 1 ≤ viewScale box.root p)
    (hmem : InTriangle (toReal box.triangle) (AtlasProjectiveView.normalizedView box.root p)) (offset : ℝ²) :
    ¬ FitsWithin η (p.matrixPoseWithOffset box.chart offset) P.polyhedron.hull := by
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hw (k : Fin 4) : (0 : ℝ) ≤ box.weight k := by exact_mod_cast h.weight_nonneg k
  have hw1 : ∑ k, (box.weight k : ℝ) = 1 := by exact_mod_cast h.weight_sum
  -- It is enough to find one component with enough displacement.
  suffices hk : ∃ k, (∑ i, (box.componentBox k).certificate.exactWeight (P := P)
      (box.componentBox k).localShell p i * (box.componentBox k).actualDefect (P := P) p i) + 25 * (η : ℝ) <
        (box.componentBox k).actualClearedDisplacement (P := P) p by
    obtain ⟨k, hk⟩ := hk
    exact (box.componentBox k).not_fitsWithin_of_displacement (h.component_admissible k) hη' offset hscale hmem hk
  by_contra hno
  push Not at hno
  have hd := cayleyDenom_pos p.x p.y p.z
  have hconstraint : p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 3 ≤ 0 := by
    unfold AtlasPose.CayleyBounded at hbounded
    linarith
  -- Each component stays below its own bound, so the weighted mean does, too.
  have hcomp (k : Fin 4) : (box.componentBox k).approxClearedDisplacement p +
      ((box.component k).ballMultiplier : ℝ) * (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 3) ≤
      box.displacementError + box.dBound * ((box.componentBox k).weightedDefectUpper + 25 * η) := by
    have hadjust : ((box.component k).ballMultiplier : ℝ) * (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (h.component_admissible k).ball_multiplier_nonneg)
        hconstraint
    have herr := (abs_le.mp ((box.componentBox k).clearedDisplacement_error (P := P) hp hscale)).1
    have heq : (box.componentBox k).displacementError = box.displacementError := rfl
    rw [heq, (box.componentBox k).exactClearedDisplacement_eq_denom_mul] at herr
    have hdef : (0 : ℝ) ≤ (box.componentBox k).weightedDefectUpper := by
      exact_mod_cast (box.componentBox k).weightedDefectUpper_nonneg
    have hle : (box.componentBox k).actualClearedDisplacement (P := P) p ≤
        (box.componentBox k).weightedDefectUpper + 25 * η := by
      have := (box.componentBox k).exactWeightedActualDefect_le (P := P) (h.component_admissible k) hscale hmem
      linarith [hno k]
    have h1 := mul_le_mul_of_nonneg_left hle hd.le
    have h2 : cayleyDenom p.x p.y p.z * ((box.componentBox k).weightedDefectUpper + 25 * (η : ℝ)) ≤
        box.dBound * ((box.componentBox k).weightedDefectUpper + 25 * η) :=
      mul_le_mul_of_nonneg_right ((box.componentBox 0).denom_le_dBound hp) (by positivity)
    linarith
  have hmean := (box.bernsteinDisplacementLower_le_adjusted hp hmem).trans
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (hw k))
  have hstrict : (box.displacementError : ℝ) + box.dBound * (box.weightedDefectUpper + 25 * η) <
      box.bernsteinDisplacementLower := by exact_mod_cast h.strict
  have hsplit : ∑ k, (box.weight k : ℝ) * (box.displacementError +
      box.dBound * ((box.componentBox k).weightedDefectUpper + 25 * η)) =
      box.displacementError + box.dBound * (box.weightedDefectUpper + 25 * η) := by
    have hu : (box.weightedDefectUpper : ℝ) =
        ∑ k, (box.weight k : ℝ) * (box.componentBox k).weightedDefectUpper := by
      unfold Box.weightedDefectUpper
      push_cast
      rfl
    rw [hu]
    simp only [Fin.sum_univ_four] at hw1 ⊢
    linear_combination ((box.displacementError : ℝ) + box.dBound * (25 * η)) * hw1
  linarith

end AtlasProjectiveMixedGlobalCertificate

end Noperts.Pipeline
