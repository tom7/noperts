module

public import ChippedM18.IsNotRupert
public import SeptopertM18.SymmetricFarTree

@[expose] public section

/-!
# Solution trees for the fits of the Chipped M18 far from the trivial poses

The rows of `SolutionTree`, read as far trees of `SeptopertM18.SymmetricFarTree` (`farRow`), with four balls (`farBalls`): `|w| ≤ 1/400` for all views,
`|w| ≤ 1/46` for the views of the arc cap (two convex cones, `InArc`), and `|w| ≤ 1/91` for the views of the cap at the mirror normal (`InCapView`).
The tables of `ArcFit.lean` and `CapFit.lean` cover the last three balls. With the small ball alone the trees near these views would be very large.
-/

namespace ChippedM18.SolutionTree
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

theorem hasC3v_vertices : HasC3v (Set.range fun i : Fin 19 => toR3 (vertexQ i)) where
  c3 k := ⟨(c3Mat_mem k).1, by rintro _ ⟨i, rfl⟩; exact ⟨c3Perm k i, (c3Mat_vertex k i).symm⟩⟩
  mirror i := by
    refine ⟨?_, by rintro _ ⟨a, rfl⟩; exact ⟨mirrorPerm i a, (mirrorMat_vertex i a).symm⟩⟩
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mirrorQMat_mem i).1
    refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_
    simpa [mirrorQMat] using h

/-- The four balls: `|w| ≤ 1/400` for all views, `|w| ≤ 1/46` for the two parts of the arc cap (with `X = (2, 2, -1)`, `E₁ = (-1, 2, 2)`,
`E₂ = (2, -1, 2)`: `|E₁ · u|, |E₂ · u| ≤ X · u / 8` and `u₁ ≤ u₀`; `|E₂ · u| ≤ -E₁ · u / 8` and `-E₁ · u ≤ 13/32 X · u`), and `|w| ≤ 1/91` for the cap at the
mirror normal `(1, 0, -1)`. -/
def farBalls : List SymmetricFar.Ball :=
  [⟨[], (1 / 400) ^ 2⟩,
    ⟨[![10, -14, -17], ![-6, 18, 15], ![-14, 10, -17], ![18, -6, 15], ![3, -3, 0]], (1 / 46) ^ 2⟩,
    ⟨[![-15, 6, -18], ![17, -10, 14], ![-6, 90, 51]], (1 / 46) ^ 2⟩,
    ⟨[![1, -32, -1], ![1, 32, -1], ![-15, 0, -17], ![17, 0, 15]], (1 / 91) ^ 2⟩]

/-- There are four valid far trees, one for each chart, for the two balls `farBalls` and the allowance 0 (fits with contact). The program
`checkChippedM18Far` checks this. -/
def FarTablesValid : Prop := SymmetricFar.FarTablesValid 0 ViewCover.codeTriangles farBalls

/-- `SymmetricFar.exists_reduced_fit` for the Chipped M18, the fits with contact and the four balls. -/
theorem exists_reduced_fit (h : FarTablesValid) (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (∃ b ∈ farBalls, b.View q.view ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ b.ρ2) ∧
      (NearTrivial (Set.range poly.v) κ q.innerRot.val q.outerRot.val → NearTrivial (Set.range poly.v) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨q, w, h1, h⟩ := SymmetricFar.exists_reduced_fit exactModel exactModel_hull_eq_solid solid_c3 solid_mirror
    hasC3v_vertices le_rfl covers_codeTriangles h κ p (by simpa using hfit)
  exact ⟨q, w, by simpa using h1, h⟩

end ChippedM18.SolutionTree
