module

public import SeptopertM12.IsNotRupert
public import SeptopertM18.SymmetricFarTree

@[expose] public section

/-!
# Solution trees for the fits of the SeptopertM12 far from the trivial poses

The rows of `SolutionTree`, read as far trees of `SeptopertM18.SymmetricFarTree` (`farRow`), with two balls (`farBalls`): `|w| ≤ 1/250` for all views, and
`|w| ≤ 1/46` for the views in the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0). In this cone the middle vertex lies only a little behind an edge of the
shadow, and a tree with the small ball does not end.
-/

namespace SeptopertM12.SolutionTree
open Noperts
open SeptopertM18 (HasC3v)
open Noperts.Pipeline
open CayleyAtlas AtlasProjectiveView

/-! ### The rows -/

def farRegion : Region → SymmetricFar.Region
  | .sphere => .sphere
  | .triangle root value => .triangle root value

/-- A row of `SolutionTree` as a row of `SymmetricFar`. The leaves near the identity (tubes, local leaves) and the edge leaves become `bad` rows. -/
def farRow : Row → SymmetricFar.Row
  | .projectiveGlobal id box => .global id box
  | .projectiveMixedGlobal id box => .mixed id box
  | .capLeaf id interval root triangle cap => .near id interval root triangle cap
  | .cayleySplit id l u c i r => .split id l u c i (farRegion r)
  | .cayleySplitAt id l u c t i r => .splitAt id l u c t i (farRegion r)
  | .viewSplit id c i r t => .viewSplit id c i r t
  | .codeRoot id c i => .codeRoot id c i
  | .regionRelax id c i r t o => .relax id c i r t o
  | .radiusPrune id i r => .outside id i (farRegion r)
  | .c3Prune id box r => .c3Prune id box (farRegion r)
  | .mirrorPrune id box r => .mirrorPrune id box r
  | .projective id box => .bad id box.interval (.triangle box.root box.triangle)
  | .symmetryLocal id box r => .bad id box.interval (farRegion r)
  | .projectiveLocal id box => .bad id box.interval (.triangle box.root box.triangle)
  | .symmetryTube id tube _ _ r => .bad id tube.interval (farRegion r)

/-- The table of a chart, read as a far tree. (The tube tables of the `Table` are not used.) -/
def Table.far (table : Table) : SymmetricFar.Table := ⟨table.chart, fun i => farRow (table.get i), table.size⟩

theorem covers_codeTriangles : SymmetricFar.Covers ViewCover.codeTriangles := fun p h => ViewCover.codeTriangles_cover p h

/-! ### The points and their symmetries -/

theorem hasC3v_vertices : HasC3v (Set.range fun i : Fin 7 => toR3 (vertexQ i)) where
  c3 k := ⟨(c3Mat_mem k).1, by rintro _ ⟨i, rfl⟩; exact ⟨c3Perm k i, (c3Mat_vertex k i).symm⟩⟩
  mirror i := by
    refine ⟨?_, by rintro _ ⟨a, rfl⟩; exact ⟨mirrorPerm i a, (mirrorMat_vertex i a).symm⟩⟩
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mirrorQMat_mem i).1
    refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_
    simpa [mirrorQMat] using h

/-- The two balls: `|w| ≤ 1/250` for all views, `|w| ≤ 1/46` for the views in the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0). -/
def farBalls : List SymmetricFar.Ball := [⟨[], (1 / 250) ^ 2⟩, ⟨[![0, 0, 1], ![1, -1, 0], ![-1, 2, -1]], (1 / 46) ^ 2⟩]

/-- There are four valid far trees, one for each chart, for the two balls `farBalls` and the allowance 0 (fits with contact). The program
`checkSeptopertFar` checks this. -/
def FarTablesValid : Prop := SymmetricFar.FarTablesValid 0 ViewCover.codeTriangles farBalls

/-- `SymmetricFar.exists_reduced_fit` for the SeptopertM12, the fits with contact and the two balls. -/
theorem exists_reduced_fit (h : FarTablesValid) (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 250) ^ 2 ∨
        (0 ≤ q.view 2 ∧ q.view 1 ≤ q.view 0 ∧ q.view 0 + q.view 2 ≤ 2 * q.view 1) ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 46) ^ 2) ∧
      (NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ q.innerRot.val q.outerRot.val →
        NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨q, w, h1, h2, h3, h4, ⟨b, hb, hv, hw⟩, h5⟩ := SymmetricFar.exists_reduced_fit exactModel exactModel_hull_eq_solid solid_c3 solid_mirror
    hasC3v_vertices le_rfl covers_codeTriangles h κ p (by simpa using hfit)
  refine ⟨q, w, by simpa using h1, h2, h3, h4, ?_, h5⟩
  simp only [farBalls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · left; push_cast at hw; exact hw
  · right
    simp [SymmetricFar.Ball.View, Fin.sum_univ_three] at hv
    push_cast at hw
    exact ⟨⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2]⟩, hw⟩

end SeptopertM12.SolutionTree
