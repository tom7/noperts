module

public import SeptopertM18.Reduce
public import Pipeline.ShadowFit
public import Pipeline.SymmetryDistance

@[expose] public section

/-!
# The C3v reduction for fits, with the distance to the trivial poses

`exists_c3v_atlas_translated_pose` replaces a pose of a C3v solid by an equivalent one in the atlas. Here is the same
reduction for fits with contact (`FitsWithin η`), and with one more fact: If the reduced pose is close to a trivial pose,
then so is the original one, with the same bound (`NearTrivial`). Both hold for each step:

- the two copies are turned by the same symmetry (`bothRightC3`, `mirrorScene`),
- the view is reversed or turned in the screen plane (`viewAntipode`, `rotateBy`),
- the inner copy is turned by a symmetry (`rightC3`, `mirrorTie`).

The points `V` only have to be mapped into themselves by the six symmetries.
-/

namespace SeptopertM18
open Noperts

open scoped Matrix
open Noperts.Pipeline CayleyAtlas Real

/-- The point set `V` has the C3v symmetries (the coordinate permutations). -/
structure HasC3v (V : Set ℝ³) : Prop where
  c3 : ∀ k, IsLinearSymmetry V (c3Mat k)
  mirror : ∀ i, IsLinearSymmetry V (mirrorMat i)

/-- `q` is a reduction of `p`: A fit in the pose `p` is one in the pose `q`, and if `q` is close to a trivial pose, so
is `p`. -/
def Reduces (S V : Set ℝ³) (η κ : ℝ) (p q : MatrixPose) : Prop :=
  (FitsWithin η p S → FitsWithin η q S) ∧
    (NearTrivial V κ q.innerRot.val q.outerRot.val → NearTrivial V κ p.innerRot.val p.outerRot.val)

variable {S V : Set ℝ³} {η κ : ℝ}

theorem Reduces.trans {p q r : MatrixPose} (h : Reduces S V η κ p q) (h' : Reduces S V η κ q r) :
    Reduces S V η κ p r :=
  ⟨h'.1 ∘ h.1, h.2 ∘ h'.2⟩

theorem c3Mat_det (k : Fin 3) : (c3Mat k).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp (c3Mat_mem k)).2

theorem c3Mat_mul_neg (k : Fin 3) : c3Mat k * c3Mat (negIdx k) = 1 := by
  rw [c3_mul_c3]
  fin_cases k <;> rfl

theorem mirrorMat_det (i : Fin 3) : (mirrorMat i).det = -1 := by
  fin_cases i <;> simp [mirrorMat, Matrix.det_fin_three]

theorem mirrorMat_sq (i : Fin 3) : mirrorMat i * mirrorMat i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [mirrorMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem halfTurnZMat_eq : halfTurnZMat = -screenSign (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurnZMat, screenSign]

/-- `H_z R Q_i` is the mirror image `D R σ_i`. -/
theorem halfTurnZ_mul_mirrorQ (R : Mat3) (i : Fin 3) :
    halfTurnZMat * R * mirrorQMat i = screenSign (-1) * R * mirrorMat i := by
  simp [halfTurnZMat_eq, mirrorQMat]

theorem reduces_bothRightC3 (hS : ∀ k, (c3Mat k).toEuclideanLin '' S = S) (hV : HasC3v V) (p : MatrixPose)
    (k : Fin 3) : Reduces S V η κ p (p.bothRightC3 k) :=
  ⟨(fitsWithin_congr (innerShadow_bothRightC3 S p k (hS k)) (outerShadow_bothRightC3 S p k (hS k))).mpr,
    fun h => NearTrivial.of_both_right (B := c3Mat k) h (hV.c3 k) (hV.c3 (negIdx k)) (c3Mat_mul_neg k)⟩

theorem reduces_rightC3 (hS : ∀ k, (c3Mat k).toEuclideanLin '' S = S) (hV : HasC3v V) (p : MatrixPose)
    (k : Fin 3) : Reduces S V η κ p (p.rightC3 k) :=
  ⟨(fitsWithin_congr (innerShadow_rightC3 S p k (hS k)) rfl).mpr,
    fun h => NearTrivial.of_right (B := c3Mat k) h (hV.c3 (negIdx k)) (c3Mat_mul_neg k) (c3Mat_det _)⟩

theorem reduces_mirrorTie (hS : ∀ i, (fun v => -((mirrorQMat i).toEuclideanLin v)) '' S = S) (hV : HasC3v V)
    (p : MatrixPose) (i : Fin 3) : Reduces S V η κ p (p.mirrorTie (mirrorQ i)) := by
  refine ⟨(fitsWithin_congr (innerShadow_mirrorTie p (mirrorQ i) S (hS i)) rfl).mpr, fun h => ?_⟩
  have e : (p.mirrorTie (mirrorQ i)).innerRot.val = screenSign (-1) * p.innerRot.val * mirrorMat i :=
    halfTurnZ_mul_mirrorQ _ i
  rw [e] at h
  exact NearTrivial.of_mirror h (hV.mirror i) (mirrorMat_sq i) (mirrorMat_det i)

theorem reduces_mirrorScene (hS : ∀ i, (fun v => -((mirrorQMat i).toEuclideanLin v)) '' S = S) (hV : HasC3v V)
    (p : MatrixPose) (i : Fin 3) : Reduces S V η κ p (p.mirrorScene i) := by
  refine ⟨(fitsWithin_congr (innerShadow_mirrorScene S p i (hS i)) (outerShadow_mirrorScene S p i (hS i))).mpr,
    fun h => ?_⟩
  have e1 : (p.mirrorScene i).innerRot.val = screenSign (-1) * p.innerRot.val * mirrorMat i :=
    halfTurnZ_mul_mirrorQ _ i
  have e2 : (p.mirrorScene i).outerRot.val = screenSign (-1) * p.outerRot.val * mirrorMat i :=
    halfTurnZ_mul_mirrorQ _ i
  rw [e1, e2] at h
  refine NearTrivial.of_left (A := screenSign (-1)) (A' := screenSign (-1))
    (NearTrivial.of_both_right h (hV.mirror i) (hV.mirror i) (mirrorMat_sq i)) ?_ ?_ fun s => ?_
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]

theorem reduces_viewAntipode (p : MatrixPose) : Reduces S V η κ p p.viewAntipode := by
  refine ⟨(fitsWithin_viewAntipode_iff p S).mpr, fun h => ?_⟩
  refine NearTrivial.of_left (A := MatrixPose.viewAntipodeRotation.val)
    (A' := MatrixPose.viewAntipodeRotation.val) h MatrixPose.viewAntipodeRotation.property.1 ?_ fun s => ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [MatrixPose.viewAntipodeRotation, Rx_mat, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [MatrixPose.viewAntipodeRotation, Rx_mat, screenSign, Matrix.mul_apply, Fin.sum_univ_three]

theorem reduces_rotateBy (p : MatrixPose) (δ : ℝ) : Reduces S V η κ p (p.rotateBy δ) := by
  refine ⟨(fitsWithin_rotateBy_iff p δ S).mpr, fun h => ?_⟩
  refine NearTrivial.of_left (A := Rz_mat δ) (A' := Rz_mat (-δ)) h (MatrixPose.Rz_mat_mem_SO3 (-δ)).1 ?_
    fun s => ?_
  · rw [Bounding.Rz_mat_mul_Rz_mat, neg_add_cancel]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz_mat]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rz_mat, screenSign, Matrix.mul_apply, Fin.sum_univ_three]

theorem reduces_candPose (hc : ∀ k, (c3Mat k).toEuclideanLin '' S = S)
    (hm : ∀ i, (fun v => -((mirrorQMat i).toEuclideanLin v)) '' S = S) (hV : HasC3v V)
    (p : MatrixPose) (s b : Bool) (j : Fin 3) : Reduces S V η κ p (candPose p s b j) := by
  have h : Reduces S V η κ p (if b then p.mirrorScene j else p.bothRightC3 j) := by
    cases b
    · exact reduces_bothRightC3 hc hV p j
    · exact reduces_mirrorScene hm hV p j
  cases s
  · exact h
  · exact h.trans (reduces_viewAntipode _)

/-- Every pose of a C3v solid has a reduction in the atlas whose view lies in the C3v view domain and whose
relative rotation lies in the C3v cell at that view. -/
theorem exists_atlas_reduces (hc : ∀ k, (c3Mat k).toEuclideanLin '' S = S)
    (hm : ∀ i, (fun v => -((mirrorQMat i).toEuclideanLin v)) '' S = S) (hV : HasC3v V) (p : MatrixPose) :
    ∃ chart : ChartIndex, ∃ q : AtlasPose ℝ, ∃ offset : ℝ²,
      q ∈ AtlasPose.rootInterval ℝ ∧ q.CayleyBounded ∧
      InC3vViewDomain (fun k => rotRM_mat q.θ q.φ 0 2 k) ∧
      InC3vCell (fun k => rotRM_mat q.θ q.φ 0 2 k) (chartMatrix chart * cayleyMatrix q.x q.y q.z) ∧
      Reduces S V η κ p (q.matrixPoseWithOffset chart offset) := by
  obtain ⟨s, b, j, hdom⟩ := exists_candView_domain p.view
  rw [← view_candPose] at hdom
  have hr1 := reduces_candPose (η := η) (κ := κ) hc hm hV p s b j
  generalize candPose p s b j = p1 at hdom hr1
  obtain ⟨δ, θ, φ, hθ, hφ, hout⟩ := exists_euler_outer p1 hdom
  have hr2 := hr1.trans (reduces_rotateBy p1 δ)
  have hview : (fun k => rotRM_mat θ φ 0 2 k) = (p1.rotateBy δ).view := by
    funext k
    show rotRM_mat θ φ 0 2 k = (p1.rotateBy δ).outerRot.val 2 k
    rw [hout]
  have hview1 := view_rotateBy p1 δ
  generalize p1.rotateBy δ = p2 at hout hr2 hview hview1
  obtain ⟨reduced, houter, hcell, hr3⟩ : ∃ reduced : MatrixPose, reduced.outerRot = p2.outerRot ∧
      InC3vCell p2.view reduced.relativeRotation ∧ Reduces S V η κ p2 reduced := by
    have hu : ∑ k, p2.view k ^ 2 ≠ 0 := by rw [view_sq_sum]; norm_num
    obtain ⟨b, j, hcell⟩ := exists_c3v_reduction p2.view hu p2.relativeRotation
    cases b
    · refine ⟨p2.rightC3 j, rfl, ?_, reduces_rightC3 hc hV p2 j⟩
      rw [relativeRotation_rightC3]
      simpa only [c3vCandidate, Bool.false_eq_true, ite_false] using hcell
    · refine ⟨p2.mirrorTie (mirrorQ j), rfl, ?_, reduces_mirrorTie hm hV p2 j⟩
      rw [relativeRotation_mirrorTie]
      simp only [c3vCandidate, ite_true] at hcell
      exact hcell
  obtain ⟨chart, x, hx, y, hy, z, hz, hradius, hrelative⟩ :=
    exists_bounded_chart_cayley reduced.relativeRotation
      (Noperts.Atlas.MatrixPose.relativeRotation_mem_SO3 reduced)
  let q : AtlasPose ℝ := ⟨θ, φ, x, y, z⟩
  have houter' : reduced.outerRot.val = rotRM_mat q.θ q.φ 0 := by rw [houter]; exact hout
  have hmatrix : q.matrixPoseWithOffset chart reduced.innerOffset = reduced :=
    matrixPoseWithOffset_eq_of q reduced houter' chart hrelative
  refine ⟨chart, q, reduced.innerOffset, ?_, hradius, ?_, ?_, ?_⟩
  · rw [NonemptyInterval.mem_def, AtlasPose.le_iff, AtlasPose.le_iff]
    dsimp only [AtlasPose.rootInterval, q]
    exact ⟨⟨hθ.1, hφ.1, hx.1, hy.1, hz.1⟩,
      ⟨by linarith [hθ.2, pi_le_four], hφ.2.trans pi_le_four, hx.2, hy.2, hz.2⟩⟩
  · rw [hview, hview1]
    exact hdom
  · show InC3vCell (fun k => rotRM_mat θ φ 0 2 k) (chartMatrix chart * cayleyMatrix x y z)
    rw [← hrelative, hview]
    exact hcell
  · rw [hmatrix]
    exact hr2.trans hr3

end SeptopertM18
