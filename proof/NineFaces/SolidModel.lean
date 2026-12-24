module

public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

@[expose] public section

/-!
# The solid with nine faces, as a solid model

The points are the 14 vertices of the polytope `{x | ⟪n, x⟫ ≤ 1000 for the nine normals n in MinimalityExtra.nineFaceNormals}`.
They are rational, and their norms are below 1. `MinimalityExtra.NineFacesFar` proves that they are the points
`MinimalityExtra.nineVertices`. `FarTablesValid` says that the far tables of this solid pass their check. The program
`checkNineFacesFar` verifies this with compiled code; it is not proved in the kernel.
-/

namespace NineFaces
open Noperts Noperts.Pipeline

/-- The points. -/
def pointsQ : Array (Array ℚ) := #[
  #[3147053000 / 6211771177, 1136157000 / 6211771177, 3897574000 / 6211771177],
  #[3847081000 / 7870313889, 3724909000 / 7870313889, -33064000 / 2623437963],
  #[-844267000 / 1340305963, 720511000 / 1340305963, -2766000 / 1340305963],
  #[-214592000 / 3107931669, 1944709000 / 3107931669, -283546000 / 1035977223],
  #[27503000 / 52811299, -3693000 / 52811299, 39262000 / 52811299],
  #[20013000 / 38340397, -5993000 / 38340397, -486000 / 1236787],
  #[-690124000 / 923537301, 137605000 / 307845767, -32380000 / 2770611903],
  #[897472000 / 1773064221, -458246000 / 5319192663, 3959579000 / 5319192663],
  #[-1993734000 / 2477141249, 73217000 / 675583977, 276598000 / 2477141249],
  #[-284291000 / 851122883, -18389500 / 65470991, 406794500 / 851122883],
  #[-61035200 / 391046241, 91984600 / 391046241, -75436800 / 130348747],
  #[911561500 / 4126733271, -2167601500 / 4126733271, -3391095500 / 4126733271],
  #[-159643000 / 6589416573, -5110592000 / 6589416573, -3443134000 / 6589416573],
  #[-746000 / 2029626573, -1452106000 / 2029626573, -179561000 / 2029626573]]

def vertices (i : Fin 14) (c : Fin 3) : ℚ := (pointsQ.getD i.val #[]).getD c.val 0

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

/-- There are four valid far tables for the ball of radius `1/256`, for the fits with contact. -/
def FarTablesValid : Prop := FarTree.FarTablesValid 0 (1 / 256 ^ 2)

end NineFaces
