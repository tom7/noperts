module

public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

@[expose] public section

/-!
# A solid with 14 vertices and no symmetry, as a solid model

The points are the integer points of `MinimalityExtra.small14` divided by 101, so that their norms are below 1. `FarTablesValid`
says that the far tables of this solid pass their check. The program `checkSmall14Far` verifies this with compiled code; it is not
proved in the kernel.
-/

namespace Small14
open Noperts Noperts.Pipeline

/-- The integer points. -/
def pointsZ : Array (Array ℤ) := #[
  #[-14, 49, -83], #[36, -84, 0], #[39, 47, 68], #[-55, -5, 25], #[70, 15, -52], #[65, 70, 30], #[8, 1, -86],
  #[-7, -39, -65], #[2, 77, 38], #[-14, 10, 64], #[73, -2, 16], #[-81, 25, -53], #[4, -99, 16], #[67, -19, -72]]

def vertices (i : Fin 14) (c : Fin 3) : ℚ := ((pointsZ.getD i.val #[]).getD c.val 0 : ℚ) / 101

/-- The coordinates, computed once. -/
def verticesTable : Array (Array ℚ) := Array.ofFn fun i : Fin 14 => Array.ofFn fun c : Fin 3 => vertices i c

def verticesImpl (i : Fin 14) (c : Fin 3) : ℚ :=
  (verticesTable[i.val]'(by simp [verticesTable]))[c.val]'(by simp [verticesTable])

/-- Compiled code reads the coordinates from the table. This changes the speed only. -/
@[csimp] theorem vertices_eq_impl : @vertices = @verticesImpl := by
  funext i c
  simp [verticesImpl, verticesTable]

theorem vertices_sq_norm_bounds : ∀ i, (1 / 100 : ℚ) ≤ vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ∧
    vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2 := by
  decide +kernel

scoped instance solidModel : SolidModel := SolidModel.ofVertices 14 vertices vertices_sq_norm_bounds

/-- There are four valid far tables for the ball of radius `1/64`, for the fits with contact. -/
def FarTablesValid : Prop := FarTree.FarTablesValid 0 (1 / 64 ^ 2)

end Small14
