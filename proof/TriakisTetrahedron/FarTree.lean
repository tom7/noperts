module

public import TriakisTetrahedron.SolidModel
public import SeptopertM18.GroupFarTree

@[expose] public section

/-!
# The far trees of a triakis tetrahedron

The solid is the one of `SolidModel.lean`, with the pyramids of height `a = 11/20`. `FarTablesValid` says that there are valid trees (`GroupFarTree`) for
the two balls `balls`: `|w| ≤ 1/91` for the views close to `(1, 0, 1)`, the normal of a mirror, and `|w| ≤ 1/200` for all views. The program
`checkTriakisTetrahedronFar` checks it with compiled code; it is not proved in the kernel.

`exists_reduced_fit` is the consequence: every fit of the solid into itself, contact allowed, is equivalent to one in one of the balls.
-/

namespace TriakisTetrahedron.Model
open Noperts Noperts.Pipeline Noperts.Pipeline.GroupFar CayleyAtlas

/-- The triangles cover the chamber. -/
theorem covers : Covers chamber codes := by
  intro p h
  obtain ⟨hs, hm⟩ := mem_base p h
  obtain ⟨t, tri, ht, hin⟩ := SeptopertClassic.ViewCover.base_covered 0 base (by decide +kernel) codes coverTree coverTree_valid _ hm
  exact ⟨t, 0, tri, ht, hs, hin⟩

/-- `|w| ≤ 1/91` for the views with `16 |u 0 - u 2| ≤ u 0 + u 2` and `32 |u 1| ≤ u 0 + u 2`, and `|w| ≤ 1/200` for all views. -/
def balls : List SymmetricFar.Ball :=
  [⟨[![1, 32, 1], ![1, -32, 1], ![17, 0, -15], ![-15, 0, 17]], (1 / 91) ^ 2⟩, ⟨[], (1 / 200) ^ 2⟩]

/-- There are four valid far trees, one for each chart, for the two balls and the fits with contact. -/
def FarTablesValid : Prop := GroupFar.FarTablesValid tetrahedral 0 codes balls

/-- The views close to the normal of a mirror. -/
def InCap (u : Fin 3 → ℝ) : Prop := 16 * |u 0 - u 2| ≤ u 0 + u 2 ∧ 32 * |u 1| ≤ u 0 + u 2

/-- Every fit is equivalent to one with the view in the chamber and the relative rotation in the cell and in a ball. -/
theorem exists_reduced_fit (h : FarTablesValid) (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin 0 p (convexHull ℝ points)) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q (convexHull ℝ points) ∧ chamber.Mem q.view ∧ InCell tetrahedral q.view q.relativeRotation ∧
      q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (InCap q.view ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2 ∨ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 200) ^ 2) ∧
      (NearTrivial points κ q.innerRot.val q.outerRot.val → NearTrivial points κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨q, w, h1, h2, h3, h4, ⟨b, hb, hv, hw⟩, h5⟩ := GroupFar.exists_reduced_fit exactModel (hull_ofVertices 8 vertices vertices_sq_norm_bounds)
    permutes.fixes permutes le_rfl covers h κ p (by simpa using hfit)
  refine ⟨q, w, by simpa using h1, h2, h3, h4, ?_, h5⟩
  simp only [balls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · left
    simp [SymmetricFar.Ball.View, Fin.sum_univ_three] at hv
    obtain ⟨v1, v2, v3, v4⟩ := hv
    have a : |q.view 1| ≤ (q.view 0 + q.view 2) / 32 := abs_le.mpr ⟨by linarith, by linarith⟩
    have b : |q.view 0 - q.view 2| ≤ (q.view 0 + q.view 2) / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
    push_cast at hw
    exact ⟨⟨by linarith, by linarith⟩, hw⟩
  · right; push_cast at hw; exact hw

end TriakisTetrahedron.Model
