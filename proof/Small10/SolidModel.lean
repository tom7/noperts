module

public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

@[expose] public section

/-!
# A solid with 10 vertices and no symmetry, as a solid model

The points are the integer points of `MinimalityExtra.small10` divided by 104, so that their norms are below 1. `FarTablesValid`
says that the far tables of this solid pass their check. The program `checkSmall10Far` verifies this with compiled code; it is not
proved in the kernel.
-/

namespace Small10
open Noperts Noperts.Pipeline

/-- The integer points. -/
def pointsZ : Array (Array ℤ) := #[
  #[-70, 44, 62], #[45, -73, 43], #[9, 8, -56], #[53, 51, 41], #[-22, 69, 71], #[29, -24, 91], #[-34, -45, -18],
  #[-98, 3, 28], #[32, 76, -56], #[-60, -12, -27]]

def vertices (i : Fin 10) (c : Fin 3) : ℚ := ((pointsZ.getD i.val #[]).getD c.val 0 : ℚ) / 104

/-- The coordinates, computed once. -/
def verticesTable : Array (Array ℚ) := Array.ofFn fun i : Fin 10 => Array.ofFn fun c : Fin 3 => vertices i c

def verticesImpl (i : Fin 10) (c : Fin 3) : ℚ :=
  (verticesTable[i.val]'(by simp [verticesTable]))[c.val]'(by simp [verticesTable])

/-- Compiled code reads the coordinates from the table. This changes the speed only. -/
@[csimp] theorem vertices_eq_impl : @vertices = @verticesImpl := by
  funext i c
  simp [verticesImpl, verticesTable]

theorem vertices_sq_norm_bounds : ∀ i, (1 / 100 : ℚ) ≤ vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ∧
    vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2 := by
  decide +kernel

scoped instance solidModel : SolidModel := SolidModel.ofVertices 10 vertices vertices_sq_norm_bounds

/-- There are four valid far tables for the ball of radius `1/96`, for the fits with contact. -/
def FarTablesValid : Prop := FarTree.FarTablesValid 0 (1 / 96 ^ 2)

end Small10
