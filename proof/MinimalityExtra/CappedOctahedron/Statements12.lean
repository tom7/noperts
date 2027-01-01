module

public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 12

A capped octahedron whose piercing numbers have the sum one, like a prism over a triangle with a tip. The proof is in `PiercingSumOne`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-- **A wrong sign, if the sum of the piercing numbers is one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten
faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges at the tip. Suppose that `q i l < 1` for
`i ≠ l`, and that the sum of the three piercing numbers `q i i / (∑ l, q i l - 1)` is `1`. Let `m` be an outer normal of the face that has only the vertex
`x i` of the base. If `m` does not have a positive product with the edge from the tip to `x j`, for some `j ≠ i`, then the solid is locally Rupert. The lengths
and the angles are arbitrary.

The Septopert has the sum `1` and `q i l < 1`, but all six of these products are positive.

Why: Suppose that the solid is not locally Rupert. Then the base is perpendicular to the altitude from the tip, and the foot of the altitude has the piercing numbers as
coordinates. Several tests that are proved elsewhere must fail: the angles at the tip, the altitudes in the faces at the tip, views in which three vertices
have the same height, and the views from the points of a segment for each of the six orders of the base. Each failure is an inequality
between twelve numbers of the solid (`CappedNumbers.Numbers`). These inequalities contradict each other, by hand and without a case split into boxes: First, the
failure of the views on the segments gives six upper bounds, then it gives lower bounds for six products, and four of these products contradict one angle. -/
def LocallyForPiercingSumOneAndWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ∑ i, q i i / (∑ l, q i l - 1) = 1 →
    ∀ i j : Fin 3, i ≠ j → ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    IsLocallyRupert (univ.image x)

end MinimalityExtra
