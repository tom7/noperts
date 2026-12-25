module

public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

@[expose] public section

/-!
# The solid with eight faces, as a solid model

The points are the 12 vertices of the polytope `{x | ⟪n, x⟫ ≤ 1000 for the eight normals n in MinimalityExtra.eightFaceNopertNormals}`.
They are rational, and their norms are below 1. `MinimalityExtra.EightFaceNopert` proves that they are the points
`MinimalityExtra.EightFaceNopert.vert`. `FarTablesValid` says that the far tables of this solid pass their check. The program
`checkEightFaceNopertFar` verifies this with compiled code; it is not proved in the kernel.
-/

namespace EightFaceNopert
open Noperts Noperts.Pipeline

/-- The points. -/
def pointsQ : Array (Array ℚ) := #[
  #[-93187000 / 287879137, 86601500 / 123376773, 543698000 / 863637411],
  #[10562500 / 97021009, 196759700 / 291063027, 26911100 / 291063027],
  #[126521000 / 311582469, -17700500 / 727025761, 547966000 / 727025761],
  #[1521371000 / 2018365959, 105792000 / 672788653, 11062000 / 672788653],
  #[-100722000 / 156536431, 24634000 / 469609293, -47832500 / 469609293],
  #[102860500 / 1315547209, 750572500 / 3946641627, -2732796500 / 3946641627],
  #[-22000 / 44557, 16457000 / 30610659, 983500 / 1800627],
  #[-202733000 / 446987319, -345328000 / 446987319, 2460000 / 148995773],
  #[240181000 / 518824059, -1339990000 / 6744712767, -5802916000 / 6744712767],
  #[-150123000 / 493949839, -429894875 / 493949839, 187516625 / 493949839],
  #[19610850 / 102068609, -82220425 / 102068609, 56661925 / 102068609],
  #[743333800 / 914024053, -214112400 / 914024053, -476527600 / 914024053]]

def vertices (i : Fin 12) (c : Fin 3) : ℚ := (pointsQ.getD i.val #[]).getD c.val 0

/-- The coordinates, computed once. -/
def verticesTable : Array (Array ℚ) := Array.ofFn fun i : Fin 12 => Array.ofFn fun c : Fin 3 => vertices i c

def verticesImpl (i : Fin 12) (c : Fin 3) : ℚ :=
  (verticesTable[i.val]'(by simp [verticesTable]))[c.val]'(by simp [verticesTable])

/-- Compiled code reads the coordinates from the table. This changes the speed only. -/
@[csimp] theorem vertices_eq_impl : @vertices = @verticesImpl := by
  funext i c
  simp [verticesImpl, verticesTable]

theorem vertices_sq_norm_bounds : ∀ i, (1 / 100 : ℚ) ≤ vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ∧
    vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2 := by
  decide +kernel

scoped instance solidModel : SolidModel := SolidModel.ofVertices 12 vertices vertices_sq_norm_bounds

/-- There are four valid far tables for the ball of radius `1/768`, for the fits with contact. -/
def FarTablesValid : Prop := FarTree.FarTablesValid 0 (1 / 768 ^ 2)

end EightFaceNopert
