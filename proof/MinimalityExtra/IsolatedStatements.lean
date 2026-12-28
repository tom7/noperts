module

public import MinimalityExtra.OddMoveStatements
public import MinimalityExtra

/-!
# What an isolated nopert must look like: the statements

An isolated (totally singular) nopert is one that cannot be changed a little and stay a nopert, except by a similarity (`IsIsolatedNopert`). It is not
known whether there are any. Here are three conditions. The first two are about isolated noperts, and the third one is about all noperts: it excludes a
kind of contact that could otherwise prevent the changes. The proofs are in `OppositeVertices.lean` and `SameQuadrilateral.lean`.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- `v j` is *opposite* to `v i`: In each direction in which `v i` is a highest vertex, `v j` is a lowest one. This is so for all vertices of a
centrally symmetric solid. It is also so for each solid with the same face normals as a centrally symmetric one, and with the same faces around each
vertex. -/
def IsOppositeVertex {ι : Type} (v : ι → ℝ³) (i j : ι) : Prop :=
  ∀ n : ℝ³, (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ∀ k, ⟪n, v j⟫ ≤ ⟪n, v k⟫

/-- **All points of an isolated nopert are vertices.**

Why: A point that is not a vertex can move to a vertex on a straight line. The solid does not change, but the distances of the points do. So points
that are not vertices cannot make a nopert isolated, and only the solid matters. -/
def IsolatedNopertHasOnlyVertices : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), IsIsolatedNopert v → ConvexIndependent ℝ v

/-- **An isolated nopert in which each vertex has an opposite one is centrally symmetric, and it has no odd move.**

Why: Let `V` be the solid and `t` a small positive number. Move each vertex toward the opposite one by adding `t` times the opposite vertex.
Highest vertices stay highest, so the new solid `K` satisfies `K - t K = (1 - t²) V`. A solid `K` is a nopert if `K - t K` is one (each passage
through `K` gives a passage through the sum), so `K` is a nopert. If `V` is isolated, then `K` is similar to `V`. The segments between opposite
vertices become shorter by the factor `1 - t`, but the distances of their midpoints become longer by the factor `1 + t`. So all these midpoints are the
same point, and it is the center of `V`. For an odd move the argument is as in `NopertWithOddMoveIsNotIsolated`. -/
def IsolatedNopertWithOppositeVerticesIsCentral : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), IsIsolatedNopert v → (∀ i, ∃ j, IsOppositeVertex v i j) →
    ∃ c : ℝ³, (∀ i, ∃ j, v i + v j = (2 : ℝ) • c) ∧ ¬ ∃ d, IsOddMove (fun i => v i - c) d

/-- **A solid with the same quadrilateral in two views is Rupert**, unless the quadrilateral is a trapezoid or the heights are special. The corners of
the shadow in the direction `u` are `x 0`, `x 1`, `x 2`, `x 3`. After the rotation or reflection `L` and a translation, the vertices `y i` are seen
at the same four points, and all other vertices are over the interior. The number `δ i` is the difference of the heights of `y i` and `x i`. No two
sides are parallel, and for no three corners are the points (height of `x i`, `δ i`) on a line.

So a nopert never has such a pair of views. This matters for isolated noperts: Two views of this kind would be a contact that opens if the solid is
changed in one direction, and also if it is changed in the opposite direction. The last condition excludes the comparison of a view with itself,
where all `δ i` are zero. For trapezoids that are not parallelograms the statement is open here (`ParallelogramShadowIsRupert` is about parallelograms).

Why: If no small motion works, then by Gordan's lemma there are forces at the corners, each one in the cone between the inner normals of the two sides,
that are in balance: The sum of the forces is zero, and also the sums with the heights of the `x i` and with the `δ i` as factors. These are three
equations for four forces, so all the forces are multiples of one vector `g`. If no factor is zero, then each corner is a highest or a lowest one in the
direction `g`. A quadrilateral has this property only if two sides are parallel. -/
def SameQuadrilateralInTwoViewsIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (x y : ZMod 4 → ℝ³) (u t : ℝ³) (δ : ZMod 4 → ℝ), ∀ L ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
    (∀ i, x i ∈ V) → (∀ i, L.toEuclideanLin (y i) + t = x i + δ i • u) →
    (∀ v ∈ V, (∃ i, v = y i) ∨ ∃ s : ℝ, L.toEuclideanLin v + t + s • u ∈ interior (convexHull ℝ (V : Set ℝ³))) →
    (∀ i, 0 < det3 (x (i + 1) - x i) (x (i + 2) - x (i + 1)) u) →
    (∀ i, det3 (x (i + 1) - x i) (x (i + 3) - x (i + 2)) u ≠ 0) →
    (∀ i, (⟪u, x (i + 1)⟫ - ⟪u, x i⟫) * (δ (i + 2) - δ i) ≠ (⟪u, x (i + 2)⟫ - ⟪u, x i⟫) * (δ (i + 1) - δ i)) →
    IsRupert V

end MinimalityExtra
