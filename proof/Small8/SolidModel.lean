module

public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

@[expose] public section

/-!
# A solid with 8 vertices and no symmetry, as a solid model

The points are the integer points of `MinimalityExtra.small8` divided by 112, so that their norms are below 1. `FarTablesValid`
says that the far tables of this solid pass their check. The program `checkSmall8Far` verifies this with compiled code; it is not
proved in the kernel.
-/

namespace Small8
open Noperts Noperts.Pipeline

/-- The integer points. -/
def pointsZ : Array (Array ℤ) := #[
  #[-96, 17, 26], #[55, -97, 10], #[88, 28, 44], #[56, 83, 19], #[48, -44, 73], #[-12, -24, -58], #[-71, 25, 65],
  #[62, 69, -56]]

def vertices (i : Fin 8) (c : Fin 3) : ℚ := ((pointsZ.getD i.val #[]).getD c.val 0 : ℚ) / 112

/-- The coordinates, computed once. -/
def verticesTable : Array (Array ℚ) := Array.ofFn fun i : Fin 8 => Array.ofFn fun c : Fin 3 => vertices i c

def verticesImpl (i : Fin 8) (c : Fin 3) : ℚ :=
  (verticesTable[i.val]'(by simp [verticesTable]))[c.val]'(by simp [verticesTable])

/-- Compiled code reads the coordinates from the table. This changes the speed only. -/
@[csimp] theorem vertices_eq_impl : @vertices = @verticesImpl := by
  funext i c
  simp [verticesImpl, verticesTable]

theorem vertices_sq_norm_bounds : ∀ i, (1 / 100 : ℚ) ≤ vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ∧
    vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2 := by
  decide +kernel

scoped instance solidModel : SolidModel := SolidModel.ofVertices 8 vertices vertices_sq_norm_bounds

/-- There are four valid far tables for the ball of radius `1/448`, for the fits with contact. -/
def FarTablesValid : Prop := FarTree.FarTablesValid 0 (1 / 448 ^ 2)

end Small8
