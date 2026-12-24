module

public import SeptopertM18.Reduce
public import SeptopertClassic.ViewReduce
public import SeptopertClassic.Model

@[expose] public section

/-!
# Atlas representatives for Septopert Classic

The reduction of a pose to the atlas for any solid with the C3v symmetry is that of `SeptopertM18.Reduce`. Here it is applied to Septopert Classic:
`exists_c3v_atlas_translated_pose_solid`, and `exactModel_hull_eq_solid` identifies `solid` with the hull of the exact model.
-/

namespace SeptopertClassic
export SeptopertM18 (innerShadow_rightC3 RupertPose_rightC3_iff relativeRotation_rightC3 exists_c3v_reduced Rz_mul_rotRM_mat
  Rz_mul_row2 view_rotateBy rotRM_mat_row2_zero Rz_mul_rotRM_mat_pole theta_mem_of_viewDomain exists_euler_outer
  matrixPoseWithOffset_eq_of exists_c3v_atlas_translated_pose)
end SeptopertClassic

namespace SeptopertClassic
open Noperts
open scoped Matrix
open Noperts.Pipeline CayleyAtlas Real


theorem solid_c3 (k : Fin 3) : (c3Mat k).toEuclideanLin '' solid = solid := c3Mat_image_solid k

theorem solid_mirror (i : Fin 3) :
    (fun v => -((mirrorQMat i).toEuclideanLin v)) '' solid = solid := mirrorQ_neg_image_solid i

theorem exists_c3v_atlas_translated_pose_solid (p : MatrixPose) :
    ∃ chart : ChartIndex, ∃ q : AtlasPose ℝ, ∃ offset : ℝ²,
      q ∈ AtlasPose.rootInterval ℝ ∧ q.CayleyBounded ∧ q.InViewWedge ∧
      InC3vViewDomain (fun k => rotRM_mat q.θ q.φ 0 2 k) ∧
      InC3vCell (fun k => rotRM_mat q.θ q.φ 0 2 k) (chartMatrix chart * cayleyMatrix q.x q.y q.z) ∧
      (RupertPose (q.matrixPoseWithOffset chart offset) solid ↔ RupertPose p solid) :=
  exists_c3v_atlas_translated_pose solid solid_c3 solid_mirror p

/-- The exact 9-slot model of `Vertices` has hull `solid`. -/
theorem exactModel_hull_eq_solid : exactModel.polyhedron.hull = solid := by
  unfold solid Polyhedron.hull
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, CyclicModel.polyhedron_vertex, exactModel_vertex, exactVertex_eq,
    rationalVertex_eq_vertexQ, poly]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ := vertexQIndex_surjective a
    exact ⟨i, rfl⟩

end SeptopertClassic
