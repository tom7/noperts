module

public import MinimalityExtra

/-!
# Statements about octahedra with one capped face (type 34), part 2 of 7

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* Solids close to the Septopert family
* The type of the Septopert, if the coordinates of the lower vertices from the tip are below one
* The view perpendicular to a plane through vertices
* A tip and two triangles with coefficients larger than one
* Right angles at the tip, and one coefficient larger than one
* Rows that add up to minus a square
* One entry of at least one: two tests by the signed volume
* A vertex that moves into the solid
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section NearTheSeptopertFamily

/-! ## Solids close to the Septopert family -/

open scoped RealInnerProductSpace

/-- **A right-angled solid is Rupert by an exchange of the axes.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these three vertices, three more
vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`, and a tip `∑ l, t l • p l`, where `t l ≥ 0` and `t 0 + t 1 + t 2 ≤ 1`. The tip can be the origin. Suppose that the seven points `p l`, `A l` and `0` have the type of the Septopert,
with `0` as the tip (the face `A 0 A 1 A 2` is not needed), and that the outer normals of the three faces with one vertex `p i` have positive products with the three edges at `0`.

Let `π` be a permutation of the axes and `i`, `j`, `k` the three axes in some order. Suppose that `a = L (π i) / L i` and `b = L (π k) / L k` are at most 1 and not both 1. Let `x = q j i`, `y = q j k`, and let `X = a * q (π j) (π i)`,
`Y = b * q (π j) (π k)`. If the point `(X, Y)` is inside the quadrilateral `(0, 0)`, `(1, 0)`, `(x, y)`, `(0, 1)`, then the solid is Rupert. In formulas: `X + Y < 1`, or `1 < x + y` and `(X, Y)` is below the two upper sides.

Why: Compare the solid with a copy of itself in which the axes are permuted by `π`, and look at both along the axis `j`. In the coordinates of the outer copy the shadow of the outer one contains the quadrilateral. The three lower vertices of the
inner copy are inside: one of them is `(X, Y)`, and the two others are the scaled coordinates of lower vertices, which by the faces are inside the quadrilateral with the corner `(q (π j) (π i), q (π j) (π k))`. The vertices on the axes are on
the sides. If `a` and `b` are smaller than 1, then a small translation moves them inside. If one of them is 1, turn the inner copy a little first. -/
def RightAngledSolidRupertByExchangeOfAxes : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    L (π i) ≤ L i → L (π k) ≤ L k → L (π i) ≠ L i ∨ L (π k) ≠ L k →
    (L (π i) / L i * q (π j) (π i) + L (π k) / L k * q (π j) (π k) < 1 ∨
      1 < q j i + q j k ∧
        0 < q j k * (q j i - L (π i) / L i * q (π j) (π i)) + (1 - q j i) * (q j k - L (π k) / L k * q (π j) (π k)) ∧
        0 < (1 - q j k) * (q j i - L (π i) / L i * q (π j) (π i)) + q j i * (q j k - L (π k) / L k * q (π j) (π k))) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid is Rupert by an exchange of the axes in which the outer copy shows its tip.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these
three vertices, the tip `0`, and three more vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`. So the tip is the right-angled point itself. Suppose that the seven points `p l`, `A l` and `0` have the type of the Septopert, with `0`
as the tip (the face `A 0 A 1 A 2` is not needed), and that the outer normals of the three faces with one vertex `p i` have positive products with the three edges at `0`.

Let `π` be a permutation of the axes and `i`, `j`, `k` the three axes in some order. Suppose that `a = L (π i) / L i` is at most 1 and `b = L (π k) / L k` is smaller than 1. Let `h = √(1 - b ^ 2)`, `x = q j i`,
`y = q j k + (L j / L (π k)) * h * q j j`, and let `X = a * q (π j) (π i)`, `Z = q (π j) (π k)`. If the point `(X, Z)` is inside the quadrilateral `(0, 0)`, `(1, 0)`, `(x, y)`, `(0, 1)`, then the solid is Rupert. In formulas: `X + Z < 1`,
or `1 < x + y` and `(X, Z)` is below the two upper sides.

Compared with `RightAngledSolidRupertByExchangeOfAxes`, the factor `b` of the second coordinate of the point is gone, and the corner of the quadrilateral is higher by a term of the size of `√(1 - b)`. Neither of the two conditions
follows from the other one. There the tip can be any point of the tetrahedron of the origin and the points `p l`. Here it has to be the origin.

Why: Compare the solid with a copy of itself in which the axes are permuted by `π`, and look at the inner one along the axis `j`. Turn the view of the outer one about the axis `i` until its axis `k` is almost as short in the picture as the
inner one. The outer copy shows its tip. This gains about the square root of the difference of the lengths at the corner of the vertex `A j`, and costs only the difference of the rows of `q`. -/
def RightAngledSolidIsRupertByShowingTheTip : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    L (π i) ≤ L i → L (π k) < L k →
    ∀ h y X Z : ℝ, h = √(1 - (L (π k) / L k) ^ 2) → y = q j k + L j / L (π k) * h * q j j → X = L (π i) / L i * q (π j) (π i) → Z = q (π j) (π k) →
    (X + Z < 1 ∨ 1 < q j i + y ∧ (1 - q j i) * Z < y * (1 - X) ∧ (1 - y) * X < q j i * (1 - Z)) →
      IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid with coordinates in a small box is Rupert if two lengths differ enough.** The solid is as in `RightAngledSolidIsRupertByShowingTheTip`: the tip `0` is the right-angled point. Suppose that the coordinates `q l m` of the three
lower vertices are between `0.76` and `0.82` off the diagonal and between `0.25` and `0.31` on it. No condition on faces is needed. Let `L j < L k` be two of the lengths, `i` the third axis, and `h = √(1 - (L j / L k) ^ 2)`. If
`q k i - q j i` and `q k j - q j k` are both smaller than `h / 32`, then the solid is Rupert. There is no condition on the third length.

These differences vanish if the matrix `q` has one number everywhere off the diagonal. `h` is about the square root of twice the relative difference of the two lengths.

Why: Exchange the axes `j` and `k`, and use the turn of `RightAngledSolidIsRupertByShowingTheTip`. The outer copy shows its tip: that gains about the square root of the length difference, and costs only the difference of the rows. -/
def RightAngledSolidWithEntriesInBoxRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    (∀ l m, l ≠ m → 19 / 25 ≤ q l m ∧ q l m ≤ 41 / 50) → (∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100) →
    L j < L k → 32 * (q k i - q j i) < √(1 - (L j / L k) ^ 2) → 32 * (q k j - q j k) < √(1 - (L j / L k) ^ 2) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid with three different lengths and coordinates in a small box is Rupert.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these
three vertices, the tip `0` (the right-angled point itself), and three more vertices with the coordinates `q l 0`, `q l 1`, `q l 2`, which are between `0.76` and `0.82` off the diagonal and between `0.25` and `0.31` on it. No condition on faces
is needed. Let `L j < L i < L k`, with `L j` at least `0.88 * L k`, and let `δ = min (1 - L j / L i) (1 - L i / L k)`. If `max (q k j) (q k i) - min (q j i) (q j k) < 0.22 * √δ`, then the solid is Rupert. The diagonal numbers can be
different.

Why: Exchange the axes cyclically: `π i = j`, `π j = k`, `π k = i`. Then both axes `i` and `k` of the inner copy are shorter. The outer copy shows its tip: that gains about the square root of the length difference at the corner of the vertex `j`
in both coordinates, and costs only the difference of the rows. To keep the two views congruent, the inner picture is changed by a term which is linear in `δ`, too small to push the two vertices on the axes out. -/
def RightAngledSolidWithThreeLengthsIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    (∀ l m, l ≠ m → 19 / 25 ≤ q l m ∧ q l m ≤ 41 / 50) → (∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100) →
    L j < L i → L i < L k → 22 / 25 * L k ≤ L j →
    max (q k j) (q k i) - min (q j i) (q j k) < 22 / 100 * √(min (1 - L j / L i) (1 - L i / L k)) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid with cyclic coordinates and unequal axes is Rupert.** The solid is as in `RightAngledSolidRupertByExchangeOfAxes`. Suppose that the coordinates off the diagonal are cyclic: `q 0 1 = q 1 2 = q 2 0` and
`q 1 0 = q 2 1 = q 0 2`. The two numbers can be different, and the diagonal is arbitrary. If the three lengths are not all equal, then the solid is Rupert.

Why: Let `L j` be the smallest length, `L k` the largest one, and `π` the cyclic permutation with `π i = j`, `π j = k`, `π k = i`. It does not change the coordinates off the diagonal, so `(X, Y)` is the corner `(q j i, q j k)` of the
quadrilateral with smaller coordinates. So it is inside. -/
def RightSolidWithCyclicCoordinatesRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ), (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    q 0 1 = q 1 2 → q 1 2 = q 2 0 → q 1 0 = q 2 1 → q 2 1 = q 0 2 → (∃ a b, L a ≠ L b) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end NearTheSeptopertFamily

section CoordinatesBelowOne

/-! ## The type of the Septopert, if the coordinates of the lower vertices from the tip are below one -/

open scoped RealInnerProductSpace

/-- **The view through two piercing points, if the coordinates are below one.** The solid is as in `ViewThroughTwoPiercingPointsOfNotLocally`, but the outer normals of the three faces with one vertex next to the tip need not have positive
products with the edges at the tip. Instead of that, suppose only that `q i l < 1` for `i ≠ l`: The vertex `x (3 + i)` is on the same side as the tip of the plane through `x l` that is parallel to the face at the tip without `x l`. If all the products are positive,
then this is true, so this statement contains the old one. The lengths and the angles are arbitrary, and the conclusion is the same: If the solid is not locally Rupert, then in the direction `u` the end of the edge `i` is not higher than the end of the edge `k`.

Why: The view and the proof are the same. The quadrilateral is the shadow if two of the three normals have positive products with `u`. One of them can have one negative product with an edge at the tip. But its product with the part of `u` that belongs to
the other two edges is positive: The face contains two vertices away from the tip, with a coordinate below one, and the part of `u` is between their directions. -/
def ViewThroughTwoPiercingPointsBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6) →
      ⟪![x 0, x 1, x 2] i - x 6, u⟫ ≤ ⟪![x 0, x 1, x 2] k - x 6, u⟫

/-- **Piercing numbers and lengths at a right-angled tip, if the coordinates are below one.** The solid is as in `ViewThroughTwoPiercingPointsBelowOne`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from
the tip to `x l`. If the solid is not locally Rupert, then the inequalities of `PiercingNumbersAndLengthsAtRightTip` hold. That statement is the special case where the products of the normals are positive.

Why: This is `ViewThroughTwoPiercingPointsBelowOne`, with the products for right angles. -/
def PiercingNumbersAndLengthsBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * c i ≤ W k * (1 - c i - c j) ∧ c i * (W i + W j) < W j

/-- **The altitudes at a right-angled tip, if the coordinates are below one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces and right angles at the tip. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the
three edges at the tip, and `q i l < 1` for `i ≠ l`. If the solid is not locally Rupert, then `1 ≤ q i i + q i l` for all `i ≠ l`. In other words, `x (3 + i)` is not on the same side as the tip of the plane through `x i` and `x l` that is parallel to the third edge.
If the products of the outer normals with the edges at the tip are positive, this is a part of `PiercingPointsOfNotLocally`. Here they may be negative.

Why: Suppose that `q i i + q i j < 1`, and let `k` be the third edge. The view along the altitude in the face with the edges `i` and `j` shows that the outer normal of the face at `x j` has a negative product with it. From this and from views close to the direction of an edge (`ViewCloseToAnEdgeForCoordinatesBelowOne`) it follows that the other five inequalities hold, and that `x j` is the highest edge over the plane of `x 3`, `x 4`, `x 5`, then `x i`, then `x k`. There are two more tests.
If `W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j`, then `TwoSignsForCoordinatesBelowOne` applies to the order `i`, `j`, `k`. If the edge from `x j` to `x (3 + k)` and the edge from `x i` to `x (3 + j)` form an acute angle, and `x (3 + j)` is higher than
`x (3 + k)` in the direction of the second edge, then `OppositeEdgesAtAcuteAngleLocally` applies. Both tests cannot fail: The equations of the faces and the order of the heights give a lower bound for the distance between `q k k` and `q i k`, and with this bound the two
failures contradict each other. -/
def AltitudesForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i l, i ≠ l → 1 ≤ q i i + q i l

/-- **Two signs and one inequality at a right-angled tip.** The solid is as in `AltitudesForCoordinatesBelowOne`: It has the type of the Septopert, with right angles at the tip, and `q i l < 1` for `i ≠ l`. The number `W l` is the squared length of the edge from the tip to
`x l`. Take one of the six orders `i`, `j`, `k` of the edges at the tip. Suppose:
- The direction from `x k` to `x j` has positive products with the outer normals `m` and `n` of two faces, the one that contains only `x i` of the triangle `x 0`, `x 1`, `x 2`, and the face `x 3`, `x 4`, `x 5`.
- `W j * q i j < W k * q i k`, or `W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j`.

Then the solid is locally Rupert. No view has to be found, there are only six orders to test. The products of the normals with the edges at the tip may be negative. If a solid has a mirror that exchanges the edges `j` and `k`, then both products in the first condition
are zero for this order. So for the SeptopertM7 the first condition fails for all orders, as it must be.

Why: Let `B l = x l` and `A l = x (3 + l)`. Look from `B k` to `B j`. By the first condition the outline, after a small tilt, is the pentagon tip, `B i`, `A j`, `A i`, `B j`. If `W j * q i j < W k * q i k`, then `EdgeViewOfRightAngledTipLocally` applies.
Its last inequality is always true, or the solid is locally Rupert for another reason (`PiercingNumbersAndLengthsBelowOne`). In the other case, turn the view from this direction to the one from `B k` to `A i`. The view stays parallel to the face `B j`, `B k`,
`A i`, and the outline stays the same. The tip is lower than its two neighbors, and `A i` is higher than `B i` on the way. `A j` is lower than `B i` at the beginning, and higher at the end by the last inequality. Shortly after they have the same height, the heights go up from the tip
over `B i` and `A j` to `A i`. So the outline is unimodal (`UnimodalOutlineNextToViewLocally`).

`A i` is higher than `B i` because of `1 ≤ q i i + q i k`. If this is false, then the last inequality is false, or the solid is locally Rupert by a view close to the altitude in the face with the edges `i` and `k`. -/
def TwoSignsForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ m n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → IsOuterNormal x {3, 4, 5} n →
      0 < ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → 0 < ⟪n, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ →
      (W j * q i j < W k * q i k ∨ W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two signs and one product at a right-angled tip.** This is `TwoSignsForCoordinatesBelowOne` with `≤` in place of `<` in the first of the two inequalities. The solid has the type of the Septopert, with all ten faces and right angles at the tip, and
`q i l < 1` for `i ≠ l`. The number `W l` is the squared length of the edge from the tip to `x l`. Take one of the six orders `i`, `j`, `k` of the edges at the tip. Suppose:
- The direction from `x k` to `x j` has positive products with the outer normals `m` and `n` of two faces, the one that contains only `x i` of the triangle `x 0`, `x 1`, `x 2`, and the face `x 3`, `x 4`, `x 5`.
- `W j * q i j ≤ W k * q i k`, or `W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j`.

Then the solid is locally Rupert. The first inequality says that in the direction from `x k` to `x j`, the vertex `x (3 + i)` is not higher than the tip. In the case of equality, the edge from the tip to `x (3 + i)` is perpendicular to the edge from `x j` to `x k`.
The two signs must be strict: If a mirror exchanges the edges `j` and `k`, then both products are zero, and equality holds.

Why: Only the case of equality is new. Let `B l = x l` and `A l = x (3 + l)`. In the direction `B j - B k`, the tip, `B i` and `A i` have the same height. Take the view `(B j - T) - e (B i - T) - (1 + r e) (B k - T)` from the tip `T`, with a small `e > 0`. The outline is the pentagon tip, `B i`, `A j`, `A i`, `B k`.
The vertex `B i` is lower than the tip, and it is the farthest corner from the line through the tip and `B k`, because `q j i < 1`. So `LevelLineOfRimLocally` applies, if `A i` is lower than `B i`. This is true if `W i * (1 - q i i) < r * W k * q i k`. The outline is this pentagon
if `r * q i i < q i j + q i k - 1`. There is such a number `r` if `W i * q i i * (1 - q i i) < W k * q i k * (q i j + q i k - 1)`. This inequality is not a hypothesis, because it follows from `PiercingNumbersAndLengthsBelowOne` and `AltitudesForCoordinatesBelowOne` if
the solid is not locally Rupert. -/
def TwoSignsAndOneProductBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ m n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → IsOuterNormal x {3, 4, 5} n →
      0 < ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → 0 < ⟪n, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ →
      (W j * q i j ≤ W k * q i k ∨ W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A vertex over the foot of an altitude, or beyond it.** The solid is as in `TwoSignsAndOneProductBelowOne`. The numbers `c l` are the piercing numbers of `ThreeStripsAtTheTip`, and their sum is `1`. If the solid is not locally Rupert, then the tip is straight over the orthocenter
of the triangle `x 0`, `x 1`, `x 2`, and the planes through the sides of this triangle and `x 3`, `x 4`, `x 5` are the walls of a right prism. For the order `i`, `j`, `k`, the inequality `q i j * c k ≤ q i k * c j` says that `x (3 + i)` is over the foot of the altitude from `x i`, or over a point of the line
through `x j` and `x k` on the side of `x k` of this foot. If also the direction from `x k` to `x j` has positive products with the two normals, then the solid is locally Rupert. The lengths of the edges at the tip do not occur.

Why: Since the sum is `1`, the inequalities `W i * c i ≤ W k * (1 - c i - c j)` of `PiercingNumbersAndLengthsBelowOne` for all orders say that the products `W l * c l` are equal. So `W j * q i j ≤ W k * q i k`, and `TwoSignsAndOneProductBelowOne` applies. -/
def VertexOverFootOfAltitudeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ∑ l, c l = 1 →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ m n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → IsOuterNormal x {3, 4, 5} n →
      0 < ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → 0 < ⟪n, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → q i j * c k ≤ q i k * c j →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two opposite right-angled corners.** The solid is as in `TwoSignsAndOneProductBelowOne`: It has the type of the Septopert, with right angles at the tip `T = x 6`, and `q i l < 1` for `i ≠ l`. Suppose that the products `q i l * W l` for `i ≠ l` have one value `D`. This is the inner product of the edges from `T`
to `x (3 + i)` and to `x l`. In other words, there is a point `Q` on the line through `T` that is perpendicular to the plane of `x 0`, `x 1`, `x 2`, and `x (3 + i) = Q - t i (x i - T)`. So the triangle `x 3`, `x 4`, `x 5` is seen from `Q` at right angles, and the three edges at `Q` are parallel to those
at `T`. The number `t i` is `q j i - q i i`, for any `j ≠ i`.
- If the numbers `t i` are not all equal, then the solid is locally Rupert.
- If the solid is not Rupert, then it is in the family of the Septopert: The three edges at the tip have the same length, and the numbers `q i i` are equal.

Why: Each vertex `x (3 + i)` is in the direction `x j - x k` at the same height as the tip, so equality holds in the first inequality of `TwoSignsAndOneProductBelowOne`. Since `x (3 + j)` and `x (3 + k)` are in the face at `x i`, the products of its normal with the edges to `x j` and `x k` have the ratio `t k : t j`.
The same is true for the normal of `x 3`, `x 4`, `x 5`. So for `t j < t k` both signs are right. If the `t i` are equal, then the two triangles are parallel, and `TwoParallelTrianglesAreRupertOrSymmetric` applies. -/
def OppositeRightCornersRupertOrSymmetric : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (D : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ i l, i ≠ l → q i l * W l = D) →
    ((∃ i j, i ≠ j ∧ q j i - q i i ≠ q i j - q j j) → IsLocallyRupert (Finset.univ.image x)) ∧
      (¬ IsRupert (Finset.univ.image x) → (W 0 = W 1 ∧ W 1 = W 2) ∧ q 0 0 = q 1 1 ∧ q 1 1 = q 2 2)

/-- **Three vertices over the feet of the altitudes.** The solid is as in `VertexOverFootOfAltitudeBelowOne`, with `c 0 + c 1 + c 2 = 1`, and each of `x 3`, `x 4`, `x 5` is over the foot of an altitude of the triangle `x 0`, `x 1`, `x 2`: `q i j * c k = q i k * c j`. Let `s i = R i * (1 - c i)`. This is also
`q i j + q i k - 1`. The six numbers `c i`, `s i` with one equation determine the solid up to the lengths at the tip. Suppose that the solid is not locally Rupert.
- For each order `i`, `j`, `k`: If `s k * c k < s j * c j`, then `c j * (s i + s j - s k) ≤ c k * (s i + s k - s j)`.
- If `c k ≤ c j` and `s k ≤ s j`, then both are equalities. So the vertex with the larger `c` has the smaller `s`. In particular, if the three `c i` are equal, then the three `R i` are equal, too. This is the family of the Septopert, because then the three edges at the tip have the same length.
- If `q i l = D * c l` for all `i ≠ l` with one number `D`, then the three `c i` are equal and the three `R i` are equal. This is the case of `OppositeRightCornersRupertOrSymmetric`.

The first inequality can be true for all six orders if the `c i` are not equal, for instance for `c = (17, 16, 15) / 48` and `s = (253, 264, 275) / 480`. The statement does not decide these solids. `VerticesOverFeetOfAltitudesRupertOrSymm` does.

Why: The normals of the faces can be computed. Up to positive factors, the products of the edge from `x k` to `x j` with the normals at `x i` and of `x 3`, `x 4`, `x 5` are `s j * c j - s k * c k` and `c j * (s i + s j - s k) - c k * (s i + s k - s j)`.
If both are positive, then `VertexOverFootOfAltitudeBelowOne` applies. -/
def VerticesOverFeetOfAltitudesOfNopert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c s : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ∑ l, c l = 1 → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i j * c k = q i k * c j) → (∀ i, s i = R i * (1 - c i)) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → s k * c k < s j * c j → c j * (s i + s j - s k) ≤ c k * (s i + s k - s j)) ∧
      (∀ j k, c k ≤ c j → s k ≤ s j → c k = c j ∧ s k = s j) ∧
      ((∃ D : ℝ, ∀ i l, i ≠ l → q i l = D * c l) → (c 0 = c 1 ∧ c 1 = c 2) ∧ R 0 = R 1 ∧ R 1 = R 2)

/-- **A right-angled tip and a kite.** The tip is `T = x 6`, with right angles between the edges to `x 0`, `x 1`, `x 2`. These edges have the squared lengths `W l`, and `q i l` are the coordinates of `x (3 + i)` in the basis of the three edges. No faces are assumed.
Take an order `i`, `j`, `k`. There is only one direction in which the shadows of `x k`, `x i`, `x (3 + k)`, `x j` can be a kite with the axis from `x k` to `x (3 + k)`, and the numbers `g`, `y`, `h` describe it. On the screen, with a different unit for each of the two coordinates, the four points are
`(0, 0)`, `(-1, 1)`, `(0, h)`, `(1, 1)`, and the tip is `(-g, y)`. The first two equations say that `x (3 + k)` is on the axis and that the two coordinates of the screen are perpendicular. The last three conditions say that the tip, `x (3 + i)` and `x (3 + j)` are strictly inside the kite: A point `(a, b)` is inside if
`|a| < b` and `b + (h - 1) * |a| < h`. Then the solid is Rupert.

If all numbers are rational, this is a finite test with rational numbers, also if the lengths are not rational. For a mirror that exchanges the edges `i` and `j`, the first equation gives `g = 0`, and the test does not apply. So it fails for the Septopert, as it must be.

Why: This is `KiteShadowIsRupert`. The side corners `x i` and `x j` have different depths because of `g ≠ 0`: If the depths were equal, then the edge from `x i` to `x j` would be parallel to the screen and to its first coordinate. But this edge is perpendicular to the edge from the tip to `x k`,
and the difference of the first coordinates of `x k` and the tip is `g`. -/
def RightAngledTipWithAKiteIsRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ), (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ l, W l ≠ 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ g y h : ℝ, g ≠ 0 → q k i - q k j = g * (∑ m, q k m - 1) → (1 - y) * ((1 + g) / W j - (1 - g) / W i) = y * (g / W k) → h = q k i + q k j - y * (∑ m, q k m - 1) → 1 < h →
      (|g| < y ∧ y + (h - 1) * |g| < h) →
      (|q i j - q i i + g * (∑ m, q i m - 1)| < q i i + q i j - y * (∑ m, q i m - 1) ∧ q i i + q i j - y * (∑ m, q i m - 1) + (h - 1) * |q i j - q i i + g * (∑ m, q i m - 1)| < h) →
      (|q j j - q j i + g * (∑ m, q j m - 1)| < q j i + q j j - y * (∑ m, q j m - 1) ∧ q j i + q j j - y * (∑ m, q j m - 1) + (h - 1) * |q j j - q j i + g * (∑ m, q j m - 1)| < h) →
      IsRupert (Finset.univ.image x)

/-- **Three vertices over the feet of the altitudes: the solid is Rupert or in the family of the Septopert.** The solid is as in `VerticesOverFeetOfAltitudesOfNopert`. It has the type of the Septopert with all ten faces, right angles at the tip `x 6`, `q i l < 1` for `i ≠ l`, and `c 0 + c 1 + c 2 = 1`. Each of `x 3`, `x 4`, `x 5`
is over the foot of an altitude of the triangle `x 0`, `x 1`, `x 2`: `q i j * c k = q i k * c j`. The heights `R 0`, `R 1`, `R 2` are arbitrary, so this is a family with five parameters, up to scaling. If the solid is not Rupert, then the three edges at the tip have the same length, and the three numbers `q i i` are equal.

Why: If the solid is not locally Rupert, then the tip is straight over the orthocenter of the triangle, and `W l * c l` is constant. If all `c l` are equal, then `VerticesOverFeetOfAltitudesOfNopert` says that the heights are equal, too. Otherwise let `c i` be the largest and `c j` the smallest of the three numbers.
There is a view in which `x k`, `x i`, `x (3 + k)`, `x j` is a kite, and the other three vertices are strictly inside (`RightAngledTipWithAKiteIsRupert`). The kite and its mirror image have the same outline, but the depths of `x i` and `x j` are different. So a small turn makes room at both side corners, and the solid is Rupert.
This passage is not close to the trivial one.

The three vertices are inside because of the altitudes (`AltitudesForCoordinatesBelowOne`). With `s l = R l * (1 - c l)`, they say `c k ≤ s l * (1 - c k)`, and `q l k < 1` says `s l * c j < c k`, for all orders `j`, `k`, `l`. For the largest `p`, the smallest `q` and the other one `r` of the numbers `c`, and `σ = s k`, we have
`p / (1 - p) ≤ σ < q / p`. The two inequalities `p - q < r * σ ^ 2` and `(p - q) * (1 + σ) < σ * (1 - r - r * σ)` follow from this, and they are the conditions for the two vertices and the tip. No other view is needed.

An example has edges of the lengths 40, 41, 42 at the tip, and `q l m = D l * c m` for `l ≠ m`, with `D = (7 / 3, 37 / 16, 16 / 7)`. For this solid, the inequalities of `VerticesOverFeetOfAltitudesOfNopert` and `AltitudesForCoordinatesBelowOne` are true. -/
def VerticesOverFeetOfAltitudesRupertOrSymm : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ∑ l, c l = 1 → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i j * c k = q i k * c j) →
    ¬ IsRupert (Finset.univ.image x) → ∀ l m, ‖![x 0, x 1, x 2] l - x 6‖ = ‖![x 0, x 1, x 2] m - x 6‖ ∧ q l l = q m m

/-- **A view close to the direction of an edge of the triangle.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three
edges at the tip. The lengths and the angles are arbitrary. Let `B l = x l` and `A l = x (3 + l)`, and take one of the six orders `i`, `j`, `k`. The view is along `v = (B j - x 6) - t (B k - x 6)` with `0 < t ≤ 1`. For `t = 1` this is the direction of the edge from `B k` to
`B j`, and for smaller `t` it turns toward the edge from the tip to `B j`. Suppose:
- `1 < q j i + t q j j + q j k`, and in the case `t = 1` also `1 < q i j + q i k`,
- the outer normal of the face with `B i` as the only vertex next to the tip has a positive product with `v`,
- in the direction `v`, `B i` is not higher than the tip, but higher than `A j` and `B k`,
- the outer normal of the face with `B k` as the only vertex next to the tip has a positive product with `v`, or these three conditions hold: `q j i < 1`, `B i` is higher than `A i`, and the outer normal of the face `x 3`, `x 4`, `x 5` has a positive product with `v`.

Then the solid is locally Rupert. For `t = 1` and `q j i < 1` this is `EdgeViewWithALevelLineLocally` for a solid with ten faces: The conditions on the normals are the third and the fourth inequality there, and the first condition is always true.

Why: Tilt the view a little away from `B i`. If the product in the last condition is positive, then the outline is the quadrilateral tip, `B i`, `A j`, `B k`. The tip is higher than `B i`, and `B i` is higher than the other two corners, so the outline is unimodal. Otherwise the outline is
the pentagon tip, `B i`, `A j`, `A i`, `B k`. The tip is the only corner that is higher than `B i`, and `B i` is farther from the line through the tip and `B k` than its two neighbors, because of `q j i < 1`. So `LevelLineOfRimLocally` applies. -/
def ViewCloseToAnEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (t : ℝ) (v : ℝ³), 0 < t → t ≤ 1 → v = (![x 0, x 1, x 2] j - x 6) - t • (![x 0, x 1, x 2] k - x 6) →
      1 < q j i + t * q j j + q j k → (t = 1 → 1 < q i j + q i k) →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 < ⟪m, v⟫) →
      ⟪v, ![x 0, x 1, x 2] i - x 6⟫ ≤ 0 → ⟪v, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ < 0 → ⟪v, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫ < 0 →
      ((∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → 0 < ⟪m, v⟫) ∨
        q j i < 1 ∧ ⟪v, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i⟫ < 0 ∧ ∀ n, IsOuterNormal x {3, 4, 5} n → 0 < ⟪n, v⟫) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A view close to the direction of an edge, for right angles at the tip.** This is `ViewCloseToAnEdgeLocally` for a solid as in `AltitudesForCoordinatesBelowOne`: The three angles at the tip are right angles, and `q i l < 1` for `i ≠ l`. The number `W l` is the
squared length of the edge from the tip to `x l`. For the order `i`, `j`, `k` and the view `v = (x j - x 6) - t (x k - x 6)` with `0 < t ≤ 1`, only these conditions are left:
- the outer normal of the face with `x i` as the only vertex next to the tip has a positive product with `v`, and `W j * q j j < t * W k * q j k`,
- the outer normal of the face with `x k` as the only vertex next to the tip has a positive product with `v`, or both `W j * q i j < t * W k * q i k` and the outer normal of `x 3`, `x 4`, `x 5` has a positive product with `v`.

All of them are linear inequalities for `t`, so for each of the six orders one has to test whether two intervals are empty. For `t = 1` this is `EdgeViewOfRightAngledTipLocally`. A smaller `t` can be used if one of the conditions on the normals is an equality for `t = 1`, or has
the wrong sign. If a solid has a mirror that exchanges the edges `j` and `k`, then `W j * q i j = W k * q i k`, so the second alternative fails for this order.

Why: `x i` has the same height as the tip, and the other conditions of `ViewCloseToAnEdgeLocally` are true, or the solid is locally Rupert because of a triangular shadow. -/
def ViewCloseToAnEdgeForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (t : ℝ) (v : ℝ³), 0 < t → t ≤ 1 → v = (![x 0, x 1, x 2] j - x 6) - t • (![x 0, x 1, x 2] k - x 6) →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 < ⟪m, v⟫) → W j * q j j < t * W k * q j k →
      ((∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → 0 < ⟪m, v⟫) ∨ W j * q i j < t * W k * q i k ∧ ∀ n, IsOuterNormal x {3, 4, 5} n → 0 < ⟪n, v⟫) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A view from a vertex to a point of a triangle.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges
at the tip. The lengths and the angles are arbitrary. Let `T = x 6`, `B l = x l` and `A l = x (3 + l)`, and take one of the six orders `i`, `j`, `k`. The view `v` is the direction from `B k` to a point of the triangle `B j`, `A i`, `A j`. The point has the
coordinates `a`, `b`, `c` in this triangle. Suppose:
- `b * q i k + c * q j k < 1`: the point is on the same side as the tip of the plane through `B k` that is parallel to the face at the tip without `B k`. This is true if `q i k` and `q j k` are below one.
- `v` has nonnegative products with the outer normals of the face with `B i` as the only vertex next to the tip and of the face `x 3`, `x 4`, `x 5`. If the point is not on the side from `B j` to `A i`, then `v` has a positive product with the outer normal of the face with `B j` as the
only vertex next to the tip.
- In the direction `v`, `A i` is higher than `A j`, `A j` is higher than `B i`, and the tip is lower than `B i` or lower than `B j`.

Then the solid is locally Rupert. All conditions are linear in `a`, `b`, `c`, so for each order one has to test whether a system of linear inequalities in the triangle has a solution.

Why: Move the point a little toward `A j`, and then much less toward `B j`. The products that may be zero are now positive, and the other conditions are still true. The outline is the pentagon `T`, `B i`, `A j`, `A i`, `B j`: On the sides of the triangle the products of `v` with the other normals have the
right sign or are zero, and inside they have the right sign. The heights go up from `B i` over `A j` to `A i`, and `T` is lower than one of its neighbors. So only `A i` or `B j` can be a peak. They are neighbors, and the outline is unimodal (`UnimodalOutlineNextToViewLocally`). -/
def ViewFromAVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (a b c : ℝ) (v : ℝ³), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      v = a • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + b • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + c • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) →
      b * q i k + c * q j k < 1 →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 ≤ ⟪m, v⟫) → (∀ n, IsOuterNormal x {3, 4, 5} n → 0 ≤ ⟪n, v⟫) →
      (c = 0 ∨ ∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 < ⟪m, v⟫) →
      0 < ⟪v, ![x 0, x 1, x 2] i - x 6⟫ ∨ 0 < ⟪v, ![x 0, x 1, x 2] j - x 6⟫ → 0 < ⟪v, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ → 0 < ⟪v, ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j⟫ →
      IsLocallyRupert (Finset.univ.image x)

/-- **A view on two segments, for right angles at the tip.** The solid is as in `AltitudesForCoordinatesBelowOne`: It has the type of the Septopert, with right angles at the tip, and `q i l < 1` for `i ≠ l`. Let `B l = x l` and `A l = x (3 + l)`, and take one of the six orders
`i`, `j`, `k`. The view `v` is the direction from `B k` to a point on one of two segments. The number `l` with `0 ≤ l ≤ 1` is the position on the segment. Suppose:
- The point is on the segment from `B j` to `A i`, and `v` has a nonnegative product with the outer normal of `x 3`, `x 4`, `x 5`; or it is on the segment from `A i` to `A j`, and `v` has a positive product with the outer normal of the face with `B j` as the only vertex next to the tip.
- `v` has a nonnegative product with the outer normal of the face with `B i` as the only vertex next to the tip.
- In the direction `v`, `A i` is higher than `A j`, and `A j` is higher than `B i`.

Then the solid is locally Rupert. The products of the normals with the edges at the tip may be negative.

How to find `l`: All conditions are linear in `l`, so each of them is true on an interval, and one tests whether the intervals have a common point. Suppose first that the direction from `B k` to `A i` has a nonnegative product with the normal at `B i`. Then try the first segment. There the two
conditions on the normals are true from some `l` on, up to `l = 1`. If this product is negative, try the second segment, too. At its end `A j` the product is positive, and the first `l` at which it is not negative is a good choice. The view there is parallel to the two faces with `B i` and with `B k` as
the only vertex next to the tip.

This statement contains two older ones for these solids:
- `TwoSignsForCoordinatesBelowOne` with the second inequality, if the first one is false. The view is on the first segment, and this is the proof. (With the first inequality, the view is close to an edge, as in `ViewCloseToAnEdgeForCoordinatesBelowOne`.)
- `OppositeEdgesAtAcuteAngleLocally`. Here `l = 1` on the first segment.

There are solids for which the conditions fail at both ends of the first segment, but not between them, and for which these two older statements and `ViewCloseToAnEdgeForCoordinatesBelowOne` fail for all six orders. One of them is an example in the proof (`Below.exampleView`). `SixTestsForCoordinatesBelowOne`, which is not about unimodal outlines, does apply to it.

Why: This is `ViewFromAVertexLocally`. For right angles `B j` is always higher than the tip in the direction `v`. -/
def ViewOnTwoSegmentsForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (l : ℝ) (v : ℝ³), 0 ≤ l → l ≤ 1 →
      (v = (1 - l) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + l • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) ∧ (∀ n, IsOuterNormal x {3, 4, 5} n → 0 ≤ ⟪n, v⟫) ∨
        v = (1 - l) • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + l • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) ∧ ∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 < ⟪m, v⟫) →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 ≤ ⟪m, v⟫) → 0 < ⟪v, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ → 0 < ⟪v, ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j⟫ →
      IsLocallyRupert (Finset.univ.image x)

/-- **One of the six tests, without positive products.** The solid has the nine faces and the right angles at the tip of `SixTestsForRightAnglesAtTheTip`, and `i`, `j`, `k` is one order of the edges at the tip. The numbers `r`, `t`, `C`, `E` and the last four
inequalities are the test for this order, as there. The view is along `v = (x i - x 6) + t (x j - x 6)`. The condition that all products of the three outer normals with the edges are positive is replaced by conditions for this order only:
- `q i k` and `q j k` are below one,
- the outer normals of the two faces with `x i` and with `x j` as the only vertex next to the tip have positive products with `v`. These are two linear inequalities for `t`.
- `1 ≤ q i i + q i j` and `1 ≤ q j j + q j i`.

Then the solid is locally Rupert. If all products are positive, then the first two conditions are true, and the last one is, too, or the solid is locally Rupert for another reason (`PiercingPointsOfNotLocally`).

Why: This is `TwoSidesSlideNextToARightAngledTip`. The conditions say that the shadow is the pentagon in that statement. The product of `v` with the third normal is positive, too, because `v` is between the directions of the two corners `x (3 + i)` and `x (3 + j)`. -/
def OneTestForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      q i k < 1 → q j k < 1 →
      (∀ l ∈ ({i, j} : Finset (Fin 3)), ∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) m → 0 < ⟪m, (![x 0, x 1, x 2] i - x 6) + t • (![x 0, x 1, x 2] j - x 6)⟫) →
      1 ≤ q i i + q i j → 1 ≤ q j j + q j i →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Six tests for right angles at the tip, if the coordinates are below one.** This is `OneTestForCoordinatesBelowOne` for a solid as in `AltitudesForCoordinatesBelowOne`. It has the type of the Septopert with all ten faces, and `q l m < 1` for `l ≠ m`. Then only one
of the two inequalities for the altitudes is needed, `1 ≤ q j j + q j i`.

Why: Suppose that the solid is not locally Rupert. The view `v` is between `x i` and the altitude, because `r < 1`. So if the outer normal of the face with `x j` has a positive product with `v`, then it has a positive product with the altitude, too, and
`AltitudesForCoordinatesBelowOne` says that `1 ≤ q i i + q i j`. -/
def SixTestsForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      (∀ l ∈ ({i, j} : Finset (Fin 3)), ∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) m → 0 < ⟪m, (![x 0, x 1, x 2] i - x 6) + t • (![x 0, x 1, x 2] j - x 6)⟫) →
      1 ≤ q j j + q j i →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      IsLocallyRupert (Finset.univ.image x)

/-- **No acute angle at the tip, without positive products of the normals.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i j` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges
at the tip. Suppose that the six numbers off the diagonal are less than `1`. If the solid is not locally Rupert, then the three angles at the tip are at least 90 degrees. The lengths and the angles are arbitrary.

In `AltitudesAtTipOfNotLocally` the outer normals of `x 0`, `x 4`, `x 5` and `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` have positive products with the three edges. Then the six numbers are less than `1`. The converse is not true, so the condition here is weaker, but
the tenth face `x 3`, `x 4`, `x 5` is used.

Why: Suppose that an angle is acute, and take the largest of the three products of the edges, say of the edges to `x 0` and `x 1`. At most one of the products of the normal of `x 2`, `x 3`, `x 4` with these two edges is not positive, so we can suppose that the one with the edge to `x 0` is positive.
Look along the edge to `x 0`, and tilt the view a little away from the other two edges. The outline is the tip, `x 1`, `x 3`, `x 2`, and there can be one or two more corners between `x 1` and `x 3`: `x 5`, or `x 5` and `x 4`. With four or five corners the view is unimodal. With six corners the view is unimodal, or `x 5`
is lower than `x 1` and `x 4`. In that case the view next to the edge to `x 1` is unimodal (`UnimodalOutlineNextToViewLocally`). -/
def NoAcuteAngleAtTipOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i j, i ≠ j → q i j < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0

end CoordinatesBelowOne

section AcuteBase

/-! ## The view perpendicular to a plane through vertices -/

open scoped RealInnerProductSpace

/-- **The view along an altitude, if the coordinates are below one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges
at the tip, and `q i l < 1` for `i ≠ l`. The vector `u` has the direction of the altitude from the tip in the face with the edges to `x i` and `x j`. So `x i` and `x j` have the same height in the direction `u`. Suppose that the outer normal of the face that contains only `x j` of
the three vertices `x 0`, `x 1`, `x 2` has a positive product with `u`. If the solid is not locally Rupert, then `x (3 + i)` is not lower than `x i` in the direction `u`. The lengths and the angles are arbitrary.

In `AltitudesAtTipOfNotLocally` nine products of normals have to be positive, here only one. For right angles at the tip `AltitudesForCoordinatesBelowOne` says that this condition is not needed. For other angles this is open.

Why: Turn the view `u` a little toward the edge to `x i`, and then a little such that the tip is hidden. The outline is `x i`, `x j`, `x (3 + i)`, `x k`, and then there can be `x (3 + j)`, or `x (3 + j)` and `x (3 + k)`. If the conclusion is false, then the heights go down from `x i` to
`x k`. If `x (3 + k)` is a corner, then it is not lower than both of its neighbors. So the outline is unimodal (`UnimodalOutlineNextToViewLocally`). -/
def AltitudeBelowOneAtAnyMetric : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → ∀ u m : ℝ³,
      u = ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ • (![x 0, x 1, x 2] i - x 6) + ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ • (![x 0, x 1, x 2] j - x 6) →
      IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 < ⟪m, u⟫ → 0 ≤ ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i, u⟫

/-- **A piercing number and a side of the base.** The solid is as in `AltitudeBelowOneAtAnyMetric`. Let `R i = ∑ l, q i l - 1` and `c i = q i i / R i`. The number `c i` is the piercing number of the vertex `x (3 + i)`. If the solid is not locally Rupert, then the foot of the altitude
from the tip in the face with the edges to `x i` and `x j` divides the side from `x j` to `x i` such that the part next to `x j` is at least `c i` times the whole side. No condition on the products of the normals is needed, and the lengths and the angles are arbitrary.

Another way to say this: In the direction of the altitude, the face with `x (3 + i)` and without `x i` that is next to the tip is not visible.

Why: Suppose that it is visible. Look along the direction in which this face is seen as a line, in the plane of the tip, `x i` and `x j`. Tilt the view a little such that the tip is hidden. The outline is `x j`, `x i`, `x (3 + j)`, `x k`, and `x (3 + k)` can be a corner between `x i` and
`x (3 + j)`. Now `x i` is higher than `x j`, and `x (3 + j)` is higher than `x k`. If `x (3 + k)` is a corner, then it is not lower than both of its neighbors. So the outline is unimodal. -/
def PiercingNumberAndSideBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → c i * ‖![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j‖ ^ 2 ≤ ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫

/-- **Locally Rupert, if two coordinates have a sum below one.** The solid is as in `AltitudeBelowOneAtAnyMetric`: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q i l < 1` for `i ≠ l`. Let `p l = x l - x 6`, and let `j`, `k` be different
from `i` and from each other. Suppose that `q i i + q i j < 1`. Let `m` be the outer normal of the face that contains only `x j` of the three vertices `x 0`, `x 1`, `x 2`. Suppose that `m` does not have a negative product with `p i`, or that it has a positive product with `(q j i + q j k - 1) • p i + q j j • p j`. Then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, let `x 6` be the origin, let `p 0`, `p 1`, `p 2` be the standard basis, and let the rows of `q` be `(1/8, 11/24, 7/8)`, `(1/2, 1/12, 7/8)`, `(3/4, 11/12, 1/4)`. Take `i = 0` and `j = 1`. The normal is
`(-1/10, 1, 19/30)`, so its product with `p 0` is negative, and its product with `(3/8) • p 0 + (1/12) • p 1` is positive.

Why: Suppose that the solid is not locally Rupert. The angles at the tip are not acute. Let `u` have the direction of the altitude from the tip in the face with the edges to `x i` and `x j`. By `PiercingNumberAndSideBelowOne` for `x (3 + j)`, the vector `u` is on the side of `p j` far enough,
so under either condition the normal has a positive product with `u`. So by `AltitudeBelowOneAtAnyMetric` the vertex `x (3 + i)` is not lower than `x i` in the direction `u`. But `x i` and `x j` have the same positive height `h`, and `x k` is not above the tip. So the height of `x (3 + i)` is at most `(q i i + q i j) * h < h`. -/
def LocallyForTwoCoordinatesWithSumBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i i + q i j < 1 → ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m →
      0 ≤ ⟪m, ![x 0, x 1, x 2] i - x 6⟫ ∨ 0 < ⟪m, (q j i + q j k - 1) • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6)⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **The base triangle is acute, if the coordinates are below one.** The solid is as in `AltitudeBelowOneAtAnyMetric`. If it is not locally Rupert, then the triangle `x 0`, `x 1`, `x 2` has three acute angles. The first part is a stronger inequality. It needs one positive product:
of the outer normal of the face that contains only `x i` of the three vertices with the edge to `x j`.

In `BaseOfSolidThatIsNotLocallyRupertIsAcute` all products of the normals are positive. Then the numbers `q i l` with `i ≠ l` are less than `1`, so for a solid with the tenth face `x 3`, `x 4`, `x 5` that statement is a special case of this one.

Why: The face that contains only `x i` contains `x (3 + j)`, and `q j i < 1`. So its normal has a positive product with the edge to `x j` or to `x k`. By symmetry let it be `x j`. Then `AltitudeBelowOneAtAnyMetric` applies to `x (3 + j)` and the face with the edges to `x i`
and `x j`. This inequality and `ViewThroughTwoPiercingPointsBelowOne` together give the first part. The angle at `x i` is acute, because the angles at the tip are not (`NoAcuteAngleAtTipOfNotLocally`). -/
def BaseIsAcuteForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 < ⟪m, ![x 0, x 1, x 2] j - x 6⟫ →
        -⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫) ∧
      0 < ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫

/-- **The right-angled tip exists, if the coordinates are below one.** The solid is as in `BaseIsAcuteForCoordinatesBelowOne`, and the conclusion is that of `RightAngledTipForNotLocallyExists`: If the solid is not locally Rupert, then there is a point `O` on the side of the tip
such that the edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular. The numbers `t l` are the coordinates of the tip `x 6` in the basis of these edges, and `r i l` are those of `x 3`, `x 4`, `x 5`.

This does not say that the solid with the tip `O` has the same faces.

Why: The triangle is acute by `BaseIsAcuteForCoordinatesBelowOne`. Then the construction is the same: `O` is over the orthocenter. -/
def RightAngledTipExistsBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∃ (O : ℝ³) (t : Fin 3 → ℝ) (r : Fin 3 → Fin 3 → ℝ), (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) ∧ x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) ∧ ∑ l, t l < 1 ∧
      ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, r i l • (![x 0, x 1, x 2] l - O)

end AcuteBase

section ObliqueTip

open scoped RealInnerProductSpace

/-- **Two sides slide next to a tip, for arbitrary angles.** Seven points: the tip `x 6`, three points `x 0`, `x 1`, `x 2` such that the edges to them from the tip are in general position, and three more points `x 3`, `x 4`, `x 5`. The
numbers `q i j` are their coordinates in the basis of the three edges. The angles and the lengths at the tip are arbitrary. Look along `u = (x 0 - x 6) + t (x 1 - x 6)`, in the plane of a face at the tip, and tilt the view a little toward
`x 2`. The shadow is then the pentagon `x 0`, `x 1`, `x 3`, `x 2`, `x 4`. The other numbers are determined by the edges and `t`:
- `n` is the altitude from the plane of `x 0`, `x 1`, `x 6` to `x 2`, and `-w`, `-v` are the coordinates of its foot.
- `r` is the height of `x 1` above the tip divided by the height of `x 0`. Heights are in the direction `u`.
- `m` is the square of the length of `n` in a suitable unit. For right angles it is the squared length of the third edge divided by the one of the second edge.
- `a₀`, `a₁` are the coordinates of the vector from `x 2` to `x 3`, after the projection along `n` to the plane of `x 0`, `x 1`, `x 6`. For `x 4` they are `b₀`, `b₁`. On the screen `x 4` is by `S` to the left of `x 2`.

The solid is locally Rupert if these inequalities hold:
- The first group says that the pentagon is convex and that `x 5` is strictly inside. This does not depend on the angles and the lengths. No condition about the faces of the solid is needed.
- The second group is about heights: `x 2` is lower than `x 1`, and `x 1` is lower than `x 0` and `x 3`. The last inequality of the group says that `x 4` is not lower than `x 0` and `x 1` in the direction of the altitude from the
  tip in the face `x 0`, `x 1`, `x 6`.
- The last three inequalities are the test. They say that `x 1` moves to the inner side of the line through `x 1` and `x 3`, that `x 0` moves to the inner side of the line through `x 4` and `x 0`, and that `x 3` moves to the inner side of the line through `x 3` and `x 2`. The first two
  imply that `x 4` is higher than `x 2`.

For right angles at the tip `w` and `v` are zero, and the theorem contains `TwoSidesSlideNextToARightAngledTip`. The SeptopertM7 (right angles, equal lengths, `q i i = 2 / 7`, `q i j = 11 / 14`) violates the last inequality for all `t`, as it must.

Why: Move the solid such that the sides from `x 0` to `x 1` and from `x 2` to `x 4` slide along their lines on the screen. The inequalities are the conditions of `FiveSidedShadowWithSlidingSidesIsFree`. If the third edge is replaced by its
altitude `n`, then the screen has the perpendicular coordinates `v 1 - t v 0` and `v 2`, as for right angles. -/
def TwoSidesSlideNextToATip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (u n : ℝ³) (t r w v m C E a₀ a₁ b₀ b₁ S : ℝ), (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    LinearIndependent ℝ ![x 0 - x 6, x 1 - x 6, x 2 - x 6] →
    u = (x 0 - x 6) + t • (x 1 - x 6) → 0 < ⟪x 0 - x 6, u⟫ → ⟪x 1 - x 6, u⟫ = r * ⟪x 0 - x 6, u⟫ →
    n = (x 2 - x 6) + w • (x 0 - x 6) + v • (x 1 - x 6) → ⟪x 0 - x 6, n⟫ = 0 → ⟪x 1 - x 6, n⟫ = 0 →
    m * (‖x 0 - x 6‖ ^ 2 * ‖x 1 - x 6‖ ^ 2 - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) = ‖n‖ ^ 2 * ⟪x 0 - x 6, u⟫ →
    C = q 0 1 - t * q 0 0 → E = t * q 1 0 - q 1 1 →
    a₀ = q 0 0 + w * (1 - q 0 2) → a₁ = q 0 1 + v * (1 - q 0 2) → b₀ = q 1 0 + w * (1 - q 1 2) → b₁ = q 1 1 + v * (1 - q 1 2) → S = t * b₀ - b₁ →
    (0 < t ∧ 0 < q 0 2 ∧ q 0 2 < 1 ∧ 0 < q 1 2 ∧ q 1 2 < 1 ∧ 1 - q 0 2 < C ∧ t * (1 - q 1 2) < E ∧ 0 < q 2 2 ∧ q 0 2 * (q 2 1 - t * q 2 0 - 1) < (C - 1) * q 2 2 ∧
      (1 - q 0 2) * (q 2 1 - t * q 2 0) < C * (1 - q 2 2) ∧ -(1 - q 1 2) * (q 2 1 - t * q 2 0) < E * (1 - q 2 2) ∧ 0 < (E - t) * q 2 2 + q 1 2 * (q 2 1 - t * q 2 0 + t)) →
    (r < 1 ∧ 0 < w + r * (1 + v) ∧ w + r * (1 + v) < a₀ + r * a₁ ∧ 1 + (w + v) * q 1 2 ≤ q 1 0 + q 1 1) →
    m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (w + r * (1 + v))) < S * (b₀ * (1 + v) - b₁ * w) →
    0 < S * (b₁ * (1 + w) - b₀ * v) + m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (1 + w + r * v)) →
    (a₀ + a₁ - (1 + w + v)) * (b₀ + r * b₁) * ((a₁ - t * a₀) * (1 - q 1 2) + S * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (S * (a₁ * b₀ - a₀ * b₁) + m * (1 - q 1 2) * ((1 - q 1 2) * (a₀ + r * a₁) - (1 - q 0 2) * (b₀ + r * b₁))) →
    IsLocallyRupert (Finset.univ.image x)

end ObliqueTip

section CyclicTriangle

open scoped RealInnerProductSpace

/-- **The faces of a tip and two triangles, in terms of the coefficients.** The solid is `tipAndTwoTriangles p q` with independent `p 0`, `p 1`, `p 2`. Write `A i = ∑ j, q i j • p j`, and take the `p j` as the basis. The conditions say
that the solid has the following nine faces, the faces around the tip `0` and around `p 0`, `p 1`, `p 2` in the type of the Septopert:
- `0`, `p j`, `p k`: The coefficients are positive.
- `p j`, `p k`, `A i`: The plane is `∑ l, v l - v i / c i = 1`. The number `c i` is the piercing number `q i i / R i` with `R i = ∑ j, q i j - 1`, as in `ThreeStripsAtTheTipLocally`.
- `p i`, `A j`, `A k`: The plane is `∑ l, b i l * v l = 1`. The equations determine the row `b i`. The numbers outside the diagonal can be negative.

These are conditions for `q` alone: The lengths of the `p j` and the angles between them do not matter. -/
def HasFacesAroundTheTip (q b : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 < q i j) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i * (∑ j, q i j - 1) = q i i) ∧ (∀ i l, i ≠ l → c i * (∑ j, q l j - 1) < q l i) ∧
    (∀ i, b i i = 1) ∧ (∀ i l, i ≠ l → b i l < 1 ∧ ∑ m, b i m * q l m = 1) ∧ ∀ i, ∑ m, b i m * q i m < 1

/-- **A cyclic second triangle, for all lengths and angles.** The solid has the tip `0`, any independent `p 0`, `p 1`, `p 2`, and the three points `d • p i + a • p (i + 1) + b • p (i + 2)` (the indices are modulo `3`). Suppose that `a + b
= 1 + 2 * d`. This says that the three piercing numbers are `1 / 3`. If `a ≠ b` and both of them are at least `d + 1 / 3`, then the solid is locally Rupert.

An example is `d = 1 / 3`, `a = 2 / 3`, `b = 1`. The Septopert has `d = 2 / 7` and `a = b = 11 / 14`, so only `a ≠ b` fails. The solid need not have any symmetry. If it has a third of a turn, then the second triangle is turned by at most
30 degrees from the position opposite to the first one, and by more than 0 degrees.

Why: Suppose that the solid is not locally Rupert. By `PiercingSumOneGivesEqualHeights` the three `p i` have the same height in the direction `p 0 + p 1 + p 2`. Now let `a < b` and look along `p i - p j`, for `i`, `j`, `k` in cyclic
order, with a small tilt toward `p k`. The outline is a pentagon with the corners `0`, `p i`, `A k`, `A i`, `p k`. If `p k` is lower than the tip, the view is unimodal. So `⟪p j, p k⟫ ≤ ⟪p i, p k⟫`. The three inequalities of this kind form a
cycle, so the three products are equal, and then the three lengths are equal. So the solid has a third of a turn, and it is locally Rupert by `TwistedSeptopertLocally`. -/
def TipAndCyclicTriangleLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → 0 < d → a + b = 1 + 2 * d → a ≠ b → d + 1 / 3 ≤ a → d + 1 / 3 ≤ b →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

/-- **Two views with the same quadrilateral outline, for all lengths and angles.** The numbers `b` and `c` are as in `HasFacesAroundTheTip`, and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. Take the two
directions `p j + r • p k` and `p j + s • p k` with `0 < r < s`. The conditions for `z = r` and `z = s` say that the outline next to these directions is `p j`, `p k`, `A j`, `A k`. For this `b i k` must be negative. (All conditions are
linear in `z`, so they hold between `r` and `s`, too.) The numbers `h`, `A` and `B` are computed from the coefficients `q`. If `A` and `B` are positive and `s / r` is larger than `A / B` and `B / A`, then the solid is locally Rupert.

No length and no angle is needed. The conditions are strict inequalities except `h ≤ 1`, so the test covers an open set of solids. One coefficient of `A j` can be larger than `1`. The Septopert does not satisfy the conditions, because all
its numbers `b` are positive.

Why: Suppose that the solid is not locally Rupert. The view next to `p j` has the outline `0`, `p i`, `A j`, `p k`, and so `⟪p j, p k⟫ ≤ 0`. Let `J` and `K` be the heights of `p j` and `p k` in the direction `p j + z • p k`. The depths of
the quadrilateral alternate. So `p k` is higher than `p j` exactly if `A k` is higher than the point `h • A j + (1 - h) • p j` of the other diagonal. The difference of these two heights is `B * J - A * K`. So `J` and `K` are positive, and
`K / J` is between `1` and `B / A`. But `⟪p j, p k⟫ ≤ 0` implies that `K / J` grows at least by the factor `s / r` from `r` to `s`. -/
def TwoViewsWithSameQuadrilateralLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (r s h A B : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    i ≠ j → j ≠ k → i ≠ k → 0 < b i j → 0 < b k j → 0 < r →
    (∀ z, z = r ∨ z = s → c j * (1 + z) < 1 ∧ c k * (1 + z) < z ∧ b i j + z * b i k < 0 ∧ 0 < 1 + z * b j k ∧ 0 < H j + z * H k) →
    h * q j i = q k i → h ≤ 1 → A = h * q j k - q k k → B = q k j - 1 + h * (1 - q j j) → 0 < A → 0 < B → r * B < s * A → r * A < s * B → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **The sum of the piercing numbers is one.** The solid is as in `ThreeStripsAtTheTipLocally`, with the nine faces that contain `x 0`, `x 1`, `x 2` or the tip `x 6`. If the sum of the three numbers `q i i / R i` is larger than
`1`, then the solid is locally Rupert. Suppose that the sum is `1`, and that the solid is not locally Rupert. Then the three edges at the tip have the same height in the direction `u = ∑ l, (q l l / R l) • (x l - x 6)`. So `u` is
perpendicular to the face `x 0`, `x 1`, `x 2` of the octahedron without the cap. The solid can be the Septopert: There the three numbers are `1 / 3`.

The outer normals of the faces `x 0`, `x 4`, `x 5` and so on can have negative products with the edges at the tip.

Why: In the direction `u` the three planes of the faces `x 1`, `x 2`, `x 3` and so on are seen as lines, and the shadows of `x 3`, `x 4`, `x 5` are on the sides of the triangle `x 0`, `x 1`, `x 2`. For a small tilt toward `x 0` the
outline is the quadrilateral `x 0`, `x 1`, `x 3`, `x 2`. The point `x 3` is higher than the points of the side from `x 1` to `x 2`. The depths alternate, so `x 0` is not lower than `x 1` and `x 2`. The same is true for the other two
tilts. -/
def PiercingSumOneGivesEqualHeights : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (u : ℝ³),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → ∑ i, q i i / R i = 1 → u = ∑ i, (q i i / R i) • (![x 0, x 1, x 2] i - x 6) →
    ¬ IsLocallyRupert (Finset.univ.image x) → ⟪x 0 - x 6, u⟫ = ⟪x 1 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ = ⟪x 2 - x 6, u⟫

end CyclicTriangle

section LargeCoordinates

/-! ## A tip and two triangles with coefficients larger than one

The solid is `tipAndTwoTriangles p q`, the type of the Septopert: the tip `0`, the vertices `p 0`, `p 1`, `p 2` next to it, and `A i = ∑ m, q i m • p m`. The coefficients are positive. In the Septopert they are smaller than `1`. Here some of the coefficients outside the diagonal are `1` or
larger. Often no length and no angle is needed.

The numbers `a l m = q l m / (∑ n, q l n - 1)` are used in some statements. For `m ≠ i` they are the coordinates of the direction from `p i` to `A l`, divided by a positive number such that the sum of the three coordinates is `1`. The numbers `a l l` are the piercing numbers of
`ThreeStripsAtTheTipLocally`. -/

open scoped RealInnerProductSpace

/-- **One view with the outline `p j`, `p k`, `A j`, `A k`.** The matrix `b` and the numbers `c` describe the nine faces as in `HasFacesAroundTheTip`, and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. Take any direction `u = ∑ l, r l • p l` that satisfies the eight
conditions on `r`. They say that in this direction each face is visible, hidden or edge-on in the way that belongs to the outline. If `p j` is lower than `A k` in the direction `u`, and `A j` is higher than `p k` or higher than `A k`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`. Then `c l = 1 / 4`, `b l m = -1 / 7` for `l ≠ m`, and `H l = 1 / 3`. The numbers `r i = 2`, `r j = r k = 7` satisfy the conditions.

Why: Next to `u` there is a view with the outline `p j`, `p k`, `A j`, `A k`. If `r i = 0`, then the outline also has the corner `0` between `p j` and `p k`. Some faces can be edge-on at `u`, but one small tilt makes all of them visible or hidden in the right way. (The two faces that must become visible,
`p j`, `A i`, `A k` and `p k`, `A i`, `A j`, are opposite faces at the corner `A i`. So they are not both edge-on.) By the conditions on the heights, two corners that are not neighbors are never both peaks. If the tip is a corner, then it is lower than `p j` or `p k`, because `u` is a positive
combination of the two. So the outline is unimodal (`UnimodalOutlineNextToViewLocally`). -/
def UnimodalQuadrilateralViewLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (r : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    i ≠ j → j ≠ k → i ≠ k →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, r l • p l
    0 ≤ r i → r i ≤ c i * ∑ l, r l → c j * ∑ l, r l ≤ r j → c k * ∑ l, r l ≤ r k →
    ∑ l, b i l * r l ≤ 0 → 0 ≤ ∑ l, b j l * r l → 0 ≤ ∑ l, b k l * r l → 0 < ∑ l, H l * r l →
    ⟪p j, u⟫ < ⟪A k, u⟫ → (⟪p k, u⟫ < ⟪A j, u⟫ ∨ ⟪A k, u⟫ < ⟪A j, u⟫) → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Right angles at the tip, and a reciprocal pair of large coefficients.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other. Their lengths are arbitrary. If `q j k` and `q k j` are at least `1`, and if some `z` between `0` and `1` satisfies the last three inequalities, then the solid is
locally Rupert.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, and `z = 1 / 2`. The last three inequalities are `7 / 16 ≤ 5 / 8`, `7 / 16 ≤ 5 / 8` and `7 / 8 ≤ 1`.

Why: Take the mean of the directions from `p i` to `A j` and to `A k`, with the weights `1 - z` and `z`, or a direction next to it with larger coordinates `j` and `k`. By the three inequalities there is such a direction `u` that satisfies the conditions of
`UnimodalQuadrilateralViewLocally`. For right angles, the height of `∑ m, v m • p m` in the direction `u` is the sum of `v m * r m * ‖p m‖ ^ 2`. All three terms are at least as large for `A k` as for `p j`, because `q k j` is at least `1`, and one
is larger. The same is true for `A j` and `p k`. -/
def RightTipWithReciprocalLargePairLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j k → 1 ≤ q k j → 0 ≤ z → z ≤ 1 →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (1 - z) * a j j + z * a k j ≤ a i j → (1 - z) * a j k + z * a k k ≤ a i k → (1 - z) * (a j j + a j k) + z * (a k j + a k k) ≤ 1 →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Right angles at the tip, and a row with two large coefficients.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other. Their lengths are arbitrary. Suppose that `q j i` and `q j k` are at least `1`. Then the solid is locally Rupert, except possibly in two regions. Write `a l m` for `q l m / (∑ n, q l n - 1)`. The last
two conditions exclude the two regions:
- `a j k < a i k`, `a j i < a k i`, `q i j` and `q k j` are smaller than `1`, and one of `q i k`, `q k i` is larger than `1`.
- `a i k < a j k`, `a k i < a j i`, `q i k` and `q k i` are smaller than `1`, and both sums `a i i + a j j + a i k` and `a k k + a j j + a k i` are smaller than `1`. Then `q i j` and `q k j` are larger than `1`.

In particular, the solid is locally Rupert if the other four coefficients outside the diagonal are at most `1`, and also if one of the two other rows has only coefficients of at least `1` outside the diagonal.

Two examples with `i`, `j`, `k = 0, 1, 2` are `q = ![![1/4, 3/4, 7/8], ![1, 1/4, 1], ![7/8, 3/4, 1/4]]` and `q = ![![1/2, 7/8, 7/8], ![1, 1/4, 1], ![7/8, 7/8, 1/2]]`.

Why: There is always a unimodal view, and the tip is hidden or a valley. For right angles, the height of `∑ m, v m • p m` in the direction `∑ m, r m • p m` is the sum of `v m * r m * ‖p m‖ ^ 2`. The comparison of `a j` with the other two rows gives three cases.

First suppose that `a k i ≤ a j i`, and that `a j k ≤ a i k` or that the direction from `p i` to `A j` is on the right side of the faces. (If both inequalities point to row `j`, then this is true for `i` or for `k`, or the solid is in the second region or has three large coefficients as in
`ThreeLargeCoeffsBelowRightAnglesLocally`.) Then there is a view with the outline `p j`, `p k`, `A j`, `A k`, and `A j` is higher than `p k`. If there are two peaks, then `p j` and `A j` are the peaks, and the segment between them is above the segment from `p k` to `A k` where the two cross in the shadow. The
inequality `a k i ≤ a j i` says the opposite. If `q j i = 1`, the tip can be on the outline. Then there are two views next to the direction from `p i` to `A j`, and one of them is unimodal.

Now suppose that `a j k < a i k` and `a j i < a k i`. If `q i j` or `q k j` is at least `1`, there are three large coefficients. Otherwise use that the segment from `p j` to `A j` is not an edge. So `q j k * (1 - q i j) < q i k * (1 - q j j)`, or the same is true with `i` and `k` exchanged. Suppose the first. If
`q j k * ‖p k‖ ^ 2 ≤ q j j * ‖p j‖ ^ 2`, look along the edge from `p k` to `p j`. The outline is `0`, `p j`, `A i`, `A j`, `p i`, and only `p j` and `A i` can be peaks. If not, there is a view with the outline `p j`, `p k`, `A j`, `A k`, and the first three have increasing heights. It is the direction from `p i` to `A j`, or
a direction in the plane of the face `p j`, `p k`, `A i`. -/
def RightAngledTipWithFullLargeRowLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (q i k ≤ 1 ∧ q k i ≤ 1 ∨ 1 ≤ q i j ∨ 1 ≤ q k j ∨ a i k ≤ a j k ∨ a k i ≤ a j i) →
    (1 ≤ q i k ∨ 1 ≤ q k i ∨ a j k ≤ a i k ∨ a j i ≤ a k i ∨ 1 ≤ a i i + a j j + a i k ∨ 1 ≤ a k k + a j j + a k i) →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **A cyclic second triangle that is turned a lot, for all lengths and angles.** The solid has the tip `0`, any independent `p 0`, `p 1`, `p 2`, and the three points `d • p i + a • p (i + 1) + b • p (i + 2)` (the indices are modulo `3`), as in `TipAndCyclicTriangleLocally`. If `2 * a < b + d`, then the
solid is locally Rupert. The first inequalities say that it has the type of the Septopert.

An example is `d = 1 / 4`, `a = 1 / 2`, `b = 7 / 8`. So no coefficient has to be large. If the solid has a third of a turn, then the second triangle is turned by more than 30 degrees from the position opposite to the first one.

Why: Look along `p 2 - p 1`, with a small tilt. The outline is the pentagon `0`, `p 0`, `A 1`, `A 0`, `p 2`. By `ConsecutiveCornersOfAnOutline`, a solid that is not locally Rupert satisfies `0 ≤ ⟪p 2 - p 1, y⟫` for all `y` in a cone. Take the same `y` for the three cyclic orders of the indices. The sum of the
three products is `(y 2 - y 1) / 2` times the sum of the squared sides of the triangle `p 0`, `p 1`, `p 2`. All other products cancel. For `y = A 1 - A 0` or for `y = (s, -d, -a)` with a large `s`, the vector is in the cone, and `y 2 - y 1` is negative (here `y 0`, `y 1`, `y 2` are the coordinates of `y`). -/
def TipAndTurnedCyclicTriangleLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → 0 < d → d < a → 1 < d + a + b → 2 * a < b + d →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

/-- **A cyclic second triangle with a large coefficient, for all lengths and angles.** The solid is as in `TipAndTurnedCyclicTriangleLocally`. If `a` or `b` is larger than `1`, then the solid is locally Rupert. The conditions `d < a` and `d < b` only say that it has the type of the Septopert.

An example is `d = 1 / 2`, `a = b = 5 / 4`. For `a = b` the planes and the sides of the two triangles are parallel. The Septopert has `d = 2 / 7` and `a = b = 11 / 14`.

Why: Let `a ≤ b`. If `2 * a < b + d`, use `TipAndTurnedCyclicTriangleLocally`. If `a + b < 1 + 2 * d`, use `ThreeStripsAtTheTipLocally`. If both are equalities, use `TipAndCyclicTriangleLocally`. Otherwise take a view as in `UnimodalQuadrilateralViewLocally`. The outline is the
quadrilateral `p 1`, `p 2`, `A 1`, `A 2`. By `ConsecutiveCornersOfAnOutline`, a solid that is not locally Rupert has `A 2` not lower than `A 1`. The sum of the three inequalities of this kind is again a multiple of the sum of the squared sides of the triangle, and the factor is negative. -/
def TipAndCyclicTriangleLargeCoeffLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → 0 < d → d < a → d < b → (1 < a ∨ 1 < b) →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

/-- **A cyclic second triangle with a coefficient of at least one, and right angles at the tip.** This is `TipAndCyclicTriangleLargeCoeffLocally` with the case that the larger one of `a` and `b` is exactly `1`, but only for right angles. The lengths of the three edges are arbitrary.

An example is `d = 1 / 2`, `a = b = 1`.

Why: The proof is the same. For `b = 1` the tip can be a corner of the outline. But `A 2` is higher than `p 1`, because the angles are right and `b` is at least `1`. So if `A 2` were lower than `A 1`, the view would be unimodal. -/
def RightAngledTipAndCyclicTriangleLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → 0 < d → d < a → d < b → (1 ≤ a ∨ 1 ≤ b) →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

end LargeCoordinates

section LargeEntry

/-! ## Right angles at the tip, and one coefficient larger than one

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. The matrix `b` and the numbers `c` describe the nine faces around the tip as in `HasFacesAroundTheTip`, and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. -/

open scoped RealInnerProductSpace

/-- **The view through two piercing points.** The lengths and the angles are arbitrary, and the coefficients `q` can be larger than `1`. For two indices `i` and `j`, look from the tip along the point `u` of the plane of `p 0`, `p 1`, `p 2` with the coordinates `c i`, `c j`, and `1 - c i - c j` for the third index `k`. The two
inequalities say that the faces `p i`, `A j`, `A k` and `p j`, `A i`, `A k` are visible in this direction. If the solid is not locally Rupert, then neither `p i` nor `p j` is higher than `p k` or `A k`. The same is true if the tip is replaced by any points of the solid: `V` contains the other six vertices, and it is a set of points
of the solid. For example, `V` is the solid itself.

`ViewThroughTwoPiercingPointsOfNotLocally` has a stronger hypothesis: There, the `b l m` are positive, and this implies the two inequalities.

For example, the Septopert (`q l l = 2 / 7` and `q l m = 11 / 14`) has `c l = 1 / 3`, and both inequalities are `2 / 7 < 11 / 14`. The three `p l` have the same height.

Why: After a small tilt, the outline is `p i`, `p k`, `p j`, `A k`. The segment from `p i` to `p j` is an edge of the lower side of the solid, so the other diagonal, from `p k` to `A k`, is above it. If there are two peaks, then `p k` and `A k` are the peaks. No other face matters: Four edges between a visible and a hidden face that
form a closed path are the whole outline. -/
def HeightsInTheViewThroughTwoPiercingPoints : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) (V : Finset ℝ³), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → i ≠ j → j ≠ k → i ≠ k →
    (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) → ¬ IsLocallyRupert V →
    (1 - c i - c j) * (∑ m, q j m - 1) < q j k → (1 - c i - c j) * (∑ m, q i m - 1) < q i k →
    let A := fun l => ∑ m, q l m • p m
    let u := c i • p i + c j • p j + (1 - c i - c j) • p k
    ⟪p i, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p i, u⟫ ≤ ⟪A k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪A k, u⟫

/-- **All views with the outline `p j`, `p k`, `A j`, `A k`.** The conditions on `r` are those of `UnimodalQuadrilateralViewLocally`, but with `0 < r i`: The tip is hidden in the direction `u`. The lengths and the angles are arbitrary. Suppose that the solid is not locally Rupert. (As in
`HeightsInTheViewThroughTwoPiercingPoints`, the tip can also be replaced by any points `V` of the solid.) Then one inequality for the coefficients, which does not contain `r`, decides which two corners are the higher ones: If `q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1)`, then neither `p j` nor `A j` is
higher than `p k` or `A k`. For `≥`, it is the other way round.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, with `r i = 2`, `r j = r k = 7`. Then both sides of the inequality are equal, so all four corners must have the same height, or the solid is locally Rupert.

Why: Two peaks on four corners mean that both ends of one diagonal of the outline are higher than both ends of the other one. Then this diagonal is higher at the point where the two cross in the shadow. The two sides of the inequality compare the heights at this point, and the result is the same for all these views. -/
def HeightsInAQuadrilateralView : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (r : Fin 3 → ℝ) (V : Finset ℝ³), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    i ≠ j → j ≠ k → i ≠ k → (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) → ¬ IsLocallyRupert V →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, r l • p l
    0 < r i → r i ≤ c i * ∑ l, r l → c j * ∑ l, r l ≤ r j → c k * ∑ l, r l ≤ r k →
    ∑ l, b i l * r l ≤ 0 → 0 ≤ ∑ l, b j l * r l → 0 ≤ ∑ l, b k l * r l → 0 < ∑ l, H l * r l →
    (q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1) → ⟪p j, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪A j, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪A k, u⟫ ∧ ⟪A j, u⟫ ≤ ⟪A k, u⟫) ∧
    (q j i * (q k k + q k j - 1) ≤ q k i * (q j k + q j j - 1) → ⟪p k, u⟫ ≤ ⟪p j, u⟫ ∧ ⟪A k, u⟫ ≤ ⟪p j, u⟫ ∧ ⟪p k, u⟫ ≤ ⟪A j, u⟫ ∧ ⟪A k, u⟫ ≤ ⟪A j, u⟫)

/-- **Right angles at the tip, and a coefficient larger than one.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other and that `q i j` is larger than `1`. The other coefficients are arbitrary. All conditions are inequalities for the coefficients, so the solid is locally Rupert for all lengths of the three edges at the
tip. The tip can also be replaced by any points of the solid: `V` contains the other six vertices, and it is a set of points of the solid. In particular, the tip can be any point `∑ l, t l • p l` with `0 ≤ t l` and a sum of at most `1`.

The conditions are, with `q i j + q i k - 1` as the coordinate `k` of a direction `v` whose coordinate `i` is `q i i` and whose coordinate `j` is `0`:
- In the direction `v`, the face `p i`, `A j`, `A k` is not hidden, and the face `A 0`, `A 1`, `A 2` is visible.
- In the view `u` of `HeightsInTheViewThroughTwoPiercingPoints`, the face `p i`, `A j`, `A k` is visible.
- In this view the face `p j`, `A i`, `A k` is visible, too, or the inequality `D` holds, where `D` is `q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1)`.
- `D` is false, or `q k k ≤ q i k` and `(1 - c i - c j) * (q k i - q i i) < (1 - c i) * (q i k - q k k)`. For the last inequality it is enough that `q k k < q i k` and `q k k + q k i ≤ q i i + q i k`.

An example with `i`, `j`, `k = 0, 1, 2` is `q = ![![1/3, 4/3, 4/3], ![2/3, 1/3, 4/3], ![2/3, 1, 1/3]]`, where `D` is false. For `q = ![![1/3, 4/3, 2/3], ![2/3, 1/3, 4/3], ![2/3, 4/3, 1/3]]` it is true.

Why: Suppose that the solid is not locally Rupert. The view `u` shows that `p i` is not higher than `p k`. For right angles this is an upper bound for the ratio of the squared lengths of `p i` and `p k`. Now look along `v`, with a small tilt. Because `q i j` is larger than `1`, the face `p j`, `A i`, `A k` is hidden, and the outline is
`p i`, `p k`, `A i`, `A k`. (In the Septopert this face is visible in all directions between `p i` and `p k`.) By `HeightsInAQuadrilateralView` there are two cases. If `D` is false, then `p i` is not lower than `p k` in the direction `v`. If `D` is true, then `A i` is not higher than `A k`. Both contradict the upper bound. -/
def RightAngledTipLargeCoefficientLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (V : Finset ℝ³), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k → (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) →
    1 < q i j → 0 ≤ q i i + b i k * (q i j + q i k - 1) → 0 < H i * q i i + H k * (q i j + q i k - 1) →
    (1 - c i - c j) * (∑ m, q j m - 1) < q j k →
    ((1 - c i - c j) * (∑ m, q i m - 1) < q i k ∨ q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1)) →
    (q i j * (q k k + q k i - 1) < q k j * (q i k + q i i - 1) ∨ q k k ≤ q i k ∧ (1 - c i - c j) * (q k i - q i i) < (1 - c i) * (q i k - q k k)) →
    IsLocallyRupert V

/-- **Unimodal at the view along an edge of the triangle.** The lengths and the angles are arbitrary, and the coefficients can be larger than `1`. Look from `p k` to `p j`. The first two conditions say that the faces `p i`, `A j`, `A k` and `A 0`, `A 1`, `A 2` are hidden in the direction `u`. Then, after a small tilt, the outline is
the pentagon tip, `p i`, `A j`, `A i`, `p k`. The tip has the height `0`. Suppose that `p k` is higher than the tip, that `A j` is higher than `p i`, and that `A i` is higher than one of its neighbors `A j` and `p k`. Then the solid is locally Rupert.

An example is `q = ![![1/3, 7/6, 3/2], ![7/6, 1/2, 2/3], ![1/2, 3/2, 1/2]]`, with `i`, `j`, `k = 0, 1, 2` and perpendicular `p l` of length `1`. The heights of `p k`, `A j`, `A i` are `1`, `1/6`, `1/3`.

Why: The tip is lower than `p k`, and `p i` is lower than `A j`. So only `A j`, `A i`, `p k` can be peaks, and `A i` is not lower than both neighbors. So the view is unimodal. -/
def UnimodalViewAlongAnEdgeLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    i ≠ j → j ≠ k → i ≠ k → b i k < b i j → H k < H j →
    let A := fun l => ∑ m, q l m • p m
    let u := p k - p j
    0 < ⟪p k, u⟫ → ⟪p i, u⟫ < ⟪A j, u⟫ → (⟪A j, u⟫ < ⟪A i, u⟫ ∨ ⟪p k, u⟫ < ⟪A i, u⟫) → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Right angles at the tip: a view through two piercing points and a view along an edge.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other. All conditions are inequalities for the coefficients, so the solid is locally Rupert for all lengths of the three edges at the tip. No coefficient has to be larger than `1`. Let
`w = 1 - c i - c j`. The conditions are:
- The first two are those of `HeightsInTheViewThroughTwoPiercingPoints`.
- `b i k < b i j` and `H k < H j`: In the direction from `p k` to `p j`, the faces `p i`, `A j`, `A k` and `A 0`, `A 1`, `A 2` are hidden.
- `q i j * w < q i k * c j` and `q j j * w < q j k * c j`.
- `q j i` is smaller than `1`, or one of two other conditions holds. The first one says that `A i` is higher than `A j` in the view along the edge. The second one has two inequalities, each for `y = 0` and for `y = w`.

An example with `i`, `j`, `k = 0, 1, 2` and all coefficients smaller than `1` is `q = ![![1/6, 2/3, 5/6], ![2/3, 1/3, 5/6], ![1/2, 5/6, 1/6]]`. Examples for the two other conditions are `![![1/3, 7/6, 3/2], ![7/6, 1/2, 2/3], ![1/2, 3/2, 1/2]]` and `![![1/3, 1/3, 4/3], ![4/3, 1/3, 4/3], ![1/3, 1, 1/3]]`.

The theorem does not apply to the Septopert, as it must be: There `H j = H k`. This is so for each solid with a mirror that exchanges the edges `j` and `k`.

Why: Let `W l` be the squared length of `p l`, and suppose that the solid is not locally Rupert. The view through two piercing points gives `W j * c j ≤ W k * w`. So the two inequalities with `w` say that `A i` and `A j` are higher than the tip in the direction from `p j` to `p k`. If `q j i < 1`, then `EdgeViewOfRightAngledTipLocally`
applies. Otherwise use `UnimodalViewAlongAnEdgeLocally` or `EdgeViewWithAFarCornerLocally`. The last inequality there is linear in the ratio `W j / W k`, up to a positive factor, so it is enough to know it at both ends of the interval for this ratio. -/
def RightAngledTipWithRowAndEdgeViewLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    let w := 1 - c i - c j
    w * (∑ m, q j m - 1) < q j k → w * (∑ m, q i m - 1) < q i k → b i k < b i j → H k < H j →
    q i j * w < q i k * c j → q j j * w < q j k * c j →
    (q j i < 1 ∨ q j k ≤ q i k ∧ (q i j - q j j) * w < (q i k - q j k) * c j ∨
      q i i < q j i ∧ ∀ y, y = 0 ∨ y = w → (q j k * c j - q j j * y) * q i i < (q i k * c j - q i j * y) * q j i ∧
        (q j k * c j - q j j * y) * (q j i - 1) * (q i j * (q i j + q i k - 1)) < (q i k * c j - q i j * y) * q i i * (q j j * (q j j + q j k))) →
    IsLocallyRupert (tipAndTwoTriangles p q)

end LargeEntry

section LargeEntryRowsToMinusASquare

/-! ## Rows that add up to minus a square

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`, and `b`, `c` as in `HasFacesAroundTheTip`. The three planes `p 1, p 2, A 0` and `p 2, p 0, A 1` and `p 0, p 1, A 2` meet in one point `P`. The numbers
`e l m = q l m - c m * (∑ n, q l n - 1)` are the coordinates of the second triangle from this point: `A l - P = ∑ m, e l m • (p m - P)`, and `e l l = 0`. The other six numbers are positive, and two in
one row have a sum larger than `1`. -/

open scoped RealInnerProductSpace

/-- **Three views whose rows add up to minus a square.** The solid has the nine faces around the tip and the tenth face `A 0`, `A 1`, `A 2` (in the plane `∑ l, H l * v l = 1`), and `c 0 + c 1 + c 2 < 1`. Let `i`, `j`, `k` be different. Suppose that `q i j` and `q i k` are larger than `1`, that `e i k` and `e j i` are smaller than `1`, and the
last three conditions. Then the solid is locally Rupert. The lengths and the angles are arbitrary. No sign of the products of the normals with the edges is assumed, and the entries `e i j`, `e j k`, `e k j` may be larger than `1`.

For example, with `i = 0`, `j = 1`, `k = 2`, let the rows of `q` be `(1, 3, 2)`, `(6/5, 6/5, 8/5)`, `(11/10, 3/5, 3/10)`. Then `c = (1/5, 2/5, 3/10)`, `H = (7/8, 1/8, -1/8)`, `e 0 1 = 1`, `e 0 2 = 1/2` and `e 1 0 = 3/5`.

Why: Put `a = e i j`, `b = e i k`, `l = e k i`, `m = e k j`, and `A = (1 - l) / m`, `B = (1 - e j i) / e j k`, `F = (1 - b) / a`, `s = max 0 ((1 - a) / b)`. The three inequalities say `s ≤ B` and `B * F ≤ A`, and `s < B` or the last alternative. Suppose that the solid is not locally Rupert, so that the heights alternate at every outline with four corners, and similar rules
hold for the other two outlines used here. The three views are the one along `A i - p k`, one next to `p j - P`, and one next to `(p k - P) - s • (p j - P)`. They give inequalities between inner products of the three vectors `p l - P`. If `A < F`, two of them belong to the first view (at two neighbouring outlines) and one to the third view. If `A ≥ F`, one belongs to
the first view, one to the second and two to the third. Added with suitable nonnegative factors, these inequalities add up to minus a positive number times the square of the length of one vector. This is impossible, whatever the lengths and angles are. -/
def LocallyByRowsThatAddUpToMinusSquare : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    e i k < 1 → e j i < 1 → 1 < q i j → 1 < q i k →
    e j k * (1 - e i j) ≤ e i k * (1 - e j i) →
    (1 - e j i) * (1 - e i k) * e k j ≤ (1 - e k i) * e i j * e j k →
    (e j k * (1 - e i j) < e i k * (1 - e j i) ∨ (e k i + e k j) * (1 - e i k) < e i j) →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **One coordinate of at least `1` from the common point.** This is `LocallyByRowsThatAddUpToMinusSquare` if `e i j ≥ 1` and `e i k`, `e j i` are smaller than `1`. Then the condition `1 < q i j` holds, and so do the first and the last of the three conditions there. Only `1 < q i k` and one polynomial inequality are left besides these bounds. (The inequality
implies `e k i < 1`.)

For example, the rows `(1, 3, 2)`, `(6/5, 6/5, 8/5)`, `(11/10, 3/5, 3/10)` of `q` give `e 0 1 = 1`, `e 0 2 = 1/2`, `e 1 0 = 3/5`, `e 2 0 = 9/10`, `e 2 1 = 1/5`.

Why: Since `e i j ≥ 1`, the left side of the first condition of the general statement is not positive, and its right side is positive. Also `q i j` is larger than `e i j`. So the general statement applies. -/
def LocallyOneBigCoordByMinusSquareRows : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    1 ≤ e i j → e i k < 1 → e j i < 1 → 1 < q i k →
    (1 - e j i) * (1 - e i k) * e k j ≤ (1 - e k i) * e i j * e j k →
    IsLocallyRupert (tipAndTwoTriangles p q)

end LargeEntryRowsToMinusASquare

section LargeEntryShapeTests

/-! ## One entry of at least one: two tests by the signed volume

The solid and the numbers `e` are as in the section on rows that add up to minus a square. -/

open scoped RealInnerProductSpace

/-- **One entry of at least `1`: the test for `w ≤ l`.** The solid has the nine faces around the tip and the tenth face `A 0`, `A 1`, `A 2`, and `c 0 + c 1 + c 2 < 1`. The numbers `e l m` are the coordinates of the
second triangle from the common point of the planes `p 1, p 2, A 0` and so on. Let `i`, `j`, `k` be different, `e i j ≥ 1` and the five other entries smaller than `1`. With `w`, `l`, `κ`, `lam` as below, the solid is
locally Rupert if `w ≤ l` and the inequality holds, for all lengths and angles.

For an example see `example` below (`e 0 1 = 6/5`).

Why: Suppose that the solid is not locally Rupert. In the basis from the common point put `U = J - w K`. Views with four or five corners give `(K - lam J) · U ≥ 0`, `K · (I - Z) ≥ 0`, `K · (X - Z) ≥ 0`, `J · (J - I) ≥ 0`,
`J · (J - K) ≥ 0` and `U · (κ I - K) ≥ 0`, where the vectors `I`, `J`, `K` are the edges at the tip as seen from that point and `X`, `Z` are `A i - P`, `A k - P`. With `J · K = 1` these six numbers cannot all be
nonnegative. -/
def LocallyOneLargeEntryPositiveVolume : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    1 ≤ e i j → e i k < 1 → e j i < 1 → e j k < 1 → e k i < 1 → e k j < 1 →
    let w := (1 - e i k) / e i j
    let l := (1 - e k i) / e k j
    let κ := (1 - e j i) / e j k
    let lam := min (c j / (1 - c i - c k)) (min (κ / l) ((e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i)))
    w ≤ l → max 0 (1 - lam / κ) * ((l - w) / (e i k * l)) < lam * w * (1 / l - 1) →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **One entry of at least `1`, and the volume `0`.** As `LocallyOneLargeEntryPositiveVolume`, but with `w = l`: then the solid is locally Rupert. No other condition is needed.

For an example see `example` below (`e 0 1 = 6/5`, `w = l = 2/3`).

Why: The right side of the test for `w ≤ l` is `0`, and the left side is positive. -/
def LocallyForOneLargeEntryWithVolumeZero : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    1 ≤ e i j → e i k < 1 → e j i < 1 → e j k < 1 → e k i < 1 → e k j < 1 →
    let w := (1 - e i k) / e i j
    let l := (1 - e k i) / e k j
    w = l → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **One entry of at least `1`: the test for `l ≤ w`.** The solid and the numbers `e`, `w`, `l`, `κ`, `lam` are as in `LocallyOneLargeEntryPositiveVolume`. If `l ≤ w` and one of the three
inequalities holds, then the solid is locally Rupert, for all lengths and angles. No metric quantity occurs in them.

For examples of each of the three see the `example`s below.

Why: Suppose that the solid is not locally Rupert. With `J · K = 1` and `U = J - w K` the views give `I · U ≥ P` and `K · I ≥ M + N L`, where `L = w K · K - 1 ≥ ρ I · U`. Each of the three inequalities then contradicts one of
the rows `J · (J - I) ≥ 0`, `J · (J - K) ≥ 0`, `(I - σ J) · U ≥ 0`, `(J - θ K) · (K - κ I) ≥ 0` and `(K - lam J) · (A k - p i) ≥ 0`. -/
def LocallyOneLargeEntryNegativeVolume : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    1 ≤ e i j → e i k < 1 → e j i < 1 → e j k < 1 → e k i < 1 → e k j < 1 →
    let w := (1 - e i k) / e i j
    let l := (1 - e k i) / e k j
    let κ := (1 - e j i) / e j k
    let lam := min (c j / (1 - c i - c k)) (min (κ / l) ((e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i)))
    let α := (1 - e k j) / e k i
    let v := (1 - e j k) / e j i
    let ρ := (e i j - 1) / e i k / α
    let σ := min (c j / (1 - c i - c k)) (min α (v / w))
    let θ := min (c k / (1 - c i - c j)) (min w (l / κ))
    let M := (1 / w - e k j) / e k i
    let N := e i k / (e k i * w)
    let A := θ / w + κ * (w - θ) * N
    let B := (w - θ) * (1 / w - κ * M)
    let C := 1 - σ * (1 + w * N * ρ)
    let P := if 0 < C then max (σ * (1 - w)) (σ * w * (M - 1) / C) else σ * (1 - w)
    l ≤ w → (C * P < σ * w * (M - 1) ∨ B < (κ + ρ * A) * P ∨ 1 < l * (M + N * ρ * P) + lam * (1 - l) * max 1 (P + w * (M + N * ρ * P))) →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **One entry of at least `1`, and `q i k ≥ 1`.** The solid and the numbers `e`, `w`, `l` are as in `LocallyOneLargeEntryPositiveVolume`. Suppose that `q i k` is at least `1`, that
`A i - p k` is not behind the face `p i`, `A j`, `A k` (that is, `b i k ≤ ∑ m, b i m * q i m`) and that `l ≤ w`. Then the solid is locally Rupert. No condition on the two other faces is needed.

For an example see `example` below.

Why: Suppose that the solid is not locally Rupert, and put `J · K = 1`. The view `J - w K` has the outline `p i`, `p j`, `p k`, `A j` and gives `1 - w K · K ≥ κ I · (J - w K)`. The view `K` gives `w K · K ≥ 1`. But
`I · (J - w K)` is positive. -/
def LocallyForOneLargeEntryWithFarVertex : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → ∑ l, c l < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let e := fun l m => q l m - c m * (∑ n, q l n - 1)
    1 ≤ e i j → e i k < 1 → e j i < 1 → e j k < 1 → e k i < 1 → e k j < 1 →
    let w := (1 - e i k) / e i j
    let l := (1 - e k i) / e k j
    1 ≤ q i k → b i k ≤ ∑ m, b i m * q i m → l ≤ w → IsLocallyRupert (tipAndTwoTriangles p q)

end LargeEntryShapeTests

section TipGoesDown

/-! ## A vertex that moves into the solid

A vertex `O` moves to a point `O + s • (y - O)` with `0 ≤ s < 1`, where `y` is any point of the solid. The other vertices `w` do not move, and their number is arbitrary. When does a unimodal view stay unimodal? -/

open scoped RealInnerProductSpace

/-- **A hidden vertex moves into the solid.** The vertices are `O` and `w`. Take a view with the outline `c` and being unimodal (only the neighbors `p` and `p + 1` can be peaks), such that `O` projects strictly inside. Then the solid is still locally Rupert if `O` moves to `O + s • (y - O)`.

For example, let `O` be a tip in front of a unimodal quadrilateral. Then the tip can move down to any point that is closer to the quadrilateral.

Why: The outline does not change. -/
def HiddenVertexMovesInwardLocally : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (O y u : ℝ³) (s : ℝ) (c : Fin (k + 3) → Fin n) (p : Fin (k + 3)), Function.Injective c →
    HasOutline (Fin.cons O w : Fin (n + 1) → ℝ³) u (fun i => (c i).succ) →
    (∀ i, i ≠ p → i ≠ p + 1 → ⟪w (c i), u⟫ < ⟪w (c (i - 1)), u⟫ ∨ ⟪w (c i), u⟫ < ⟪w (c (i + 1)), u⟫) →
    y ∈ convexHull ℝ (insert O (Set.range w)) → 0 ≤ s → s < 1 → IsLocallyRupert (Finset.univ.image (Fin.cons (O + s • (y - O)) w : Fin (n + 1) → ℝ³))

/-- **A valley moves into the solid.** The vertices are `O` and `w`. Take a view in which the outline of the points `w` is `c`, and the outline of the solid is `O`, `c 0`, `c 1`, …: So `O` is a corner between the last corner and the first corner of `c`, and without `O` no other vertex
becomes a corner. Suppose that the outline is unimodal, and `O` is lower than its two neighbors. If the new point `T = O + s • (y - O)` is lower than one of the two neighbors, then the solid with `T` in place of `O` is locally Rupert. (This is true if `y` is not higher than the higher neighbor.)

For example, let `O`, `w 0`, `w 1`, `w 2` be the outline, and let `w 1` be the only peak. Then `O` can move to any point `T` as above that is lower than `w 0` or lower than `w 2`.

Why: While `T` projects outside the side between the two neighbors, it is a corner between them. It is not a peak. A neighbor that is a peak now was a peak before. When `T` becomes hidden, the outline is `c`. If a corner is removed that is not a peak, a unimodal outline remains unimodal. If `T` projects to the line
of the two neighbors, tilt the view a little.

It is not enough that `O` is not a peak. If the neighbors `a` and `b` satisfy `b < O < a`, then `T` can be lower than `b`, and `b` becomes a second peak. A vertex that was hidden can also become a corner, at any height. -/
def ValleyMovesInwardLocally : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (O y u : ℝ³) (s : ℝ) (c : Fin (k + 3) → Fin n) (p : Fin (k + 4)), Function.Injective c → HasOutline w u c →
    let x : Fin (n + 1) → ℝ³ := Fin.cons O w
    let r : Fin (k + 4) → Fin (n + 1) := Fin.cons 0 fun i => (c i).succ
    let T := O + s • (y - O)
    HasOutline x u r → (∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) →
    ⟪O, u⟫ < ⟪w (c 0), u⟫ → ⟪O, u⟫ < ⟪w (c (Fin.last _)), u⟫ → y ∈ convexHull ℝ (insert O (Set.range w)) → 0 ≤ s → s < 1 →
    (⟪T, u⟫ < ⟪w (c (Fin.last _)), u⟫ ∨ ⟪T, u⟫ < ⟪w (c 0), u⟫) → IsLocallyRupert (Finset.univ.image (Fin.cons T w : Fin (n + 1) → ℝ³))

/-- **A peak moves into the solid, and one hidden vertex becomes a corner.** The vertices are `O` and `w`. In the view `u`, the outline of the points `w` is `c`. In the outline of the solid, `O` replaces the corner `c 0`. So the neighbors of `O` are `c 1` and the last corner of `c`. Suppose that every corner except `O` is lower than
one of its neighbors. If the new point `T = O + s • (y - O)` and the hidden vertex `c 0` are higher than both neighbors of `O`, then the solid with `T` in place of `O` is locally Rupert. (`T` must not be on the lines through `c 0` and one of the two neighbors.)

For example, see `RightPeakMovesInwardLocally`.

Why: There are four possible outlines next to `u`: Between the two old neighbors there is `T`, or `c 0`, or both of them in one of the two orders. So only `T` and `c 0` can be peaks, and they are neighbors. -/
def PeakMovesInwardLocally : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (O y u : ℝ³) (s : ℝ) (c : Fin (k + 3) → Fin n), Function.Injective c → HasOutline w u c →
    let x : Fin (n + 1) → ℝ³ := Fin.cons O w
    let r : Fin (k + 3) → Fin (n + 1) := fun i => if i = 0 then 0 else (c i).succ
    let T := O + s • (y - O)
    HasOutline x u r → (∀ i, i ≠ 0 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) →
    y ∈ convexHull ℝ (insert O (Set.range w)) → 0 ≤ s → s < 1 →
    (∀ i ∈ ({1, Fin.last _} : Finset (Fin (k + 3))), ⟪w (c i), u⟫ < ⟪T, u⟫ ∧ ⟪w (c i), u⟫ < ⟪w (c 0), u⟫ ∧ ¬ Collinear ℝ {w (c 0), w (c i), T}) →
    IsLocallyRupert (Finset.univ.image (Fin.cons T w : Fin (n + 1) → ℝ³))

/-- **A right-angled peak moves down.** The solid has the vertex `0`, three perpendicular vectors `p i`, `p j`, `p l` of any lengths, and any other vertices. Look along `u = p i - a • p j - b • p l` with positive `a`, `b`. Suppose that the outline is `0`, `p j`, …, `p l`, that without `0` the outline is `p i`, `p j`, …, `p l`, and that every
corner except `0` is lower than one of its neighbors. Move `0` to `T = ∑ m, t m • p m`, with `0 ≤ t m` and with a sum smaller than `1`. If `a * (t j * ‖p j‖ ^ 2) ≤ t i * ‖p i‖ ^ 2` and `b * (t l * ‖p l‖ ^ 2) ≤ t i * ‖p i‖ ^ 2`, then the new solid is locally Rupert.

If `a` and `b` are at most `1`, it is enough that `t i * ‖p i‖ ^ 2` is the largest of the three numbers `t m * ‖p m‖ ^ 2`. An example is `a = b = 1 / 4` and `t = (1 / 4, 1 / 4, 1 / 4)`, with one more vertex `p j + p l`.

Why: The height of `T` is `t i * ‖p i‖ ^ 2 - a * (t j * ‖p j‖ ^ 2) - b * (t l * ‖p l‖ ^ 2)`, and the heights of `p j` and `p l` are `-a * ‖p j‖ ^ 2` and `-b * ‖p l‖ ^ 2`. So `T` is higher than both, and `PeakMovesInwardLocally` applies. -/
def RightPeakMovesInwardLocally : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (p : Fin 3 → ℝ³) (t : Fin 3 → ℝ) (a b : ℝ) (i j l : Fin 3) (c : Fin (k + 3) → Fin n), (∀ m, p m ≠ 0) → (∀ m m', m ≠ m' → ⟪p m, p m'⟫ = 0) → i ≠ j → j ≠ l → i ≠ l →
    Function.Injective c → w (c 0) = p i → w (c 1) = p j → w (c (Fin.last _)) = p l → 0 < a → 0 < b →
    let u := p i - a • p j - b • p l
    let x : Fin (n + 1) → ℝ³ := Fin.cons 0 w
    let r : Fin (k + 3) → Fin (n + 1) := fun i => if i = 0 then 0 else (c i).succ
    HasOutline w u c → HasOutline x u r → (∀ m, m ≠ 0 → ⟪x (r m), u⟫ < ⟪x (r (m - 1)), u⟫ ∨ ⟪x (r m), u⟫ < ⟪x (r (m + 1)), u⟫) →
    (∀ m, 0 ≤ t m) → ∑ m, t m < 1 → a * (t j * ‖p j‖ ^ 2) ≤ t i * ‖p i‖ ^ 2 → b * (t l * ‖p l‖ ^ 2) ≤ t i * ‖p i‖ ^ 2 →
    IsLocallyRupert (Finset.univ.image (Fin.cons (∑ m, t m • p m) w : Fin (n + 1) → ℝ³))

/-- **A view between two edge views, for all lower tips.** The conditions are for the solid `tipAndTwoTriangles p q` with the tip `0`. They say that the view is the mean of the directions from `p i` to `A j` and to `A k`, with the weights `1 - z` and `z`, or has larger coordinates `j` and `k`. Then every solid with the tip `∑ l, t l • p l` in place of `0` is locally Rupert, if `0 ≤ t l` and the sum of the `t l` is smaller than `1`.
The other six vertices are the same. The lengths and the angles are arbitrary.

For example, let `p` be orthonormal, `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, `z = 1 / 2`, `r = (1 / 8, 7 / 16, 7 / 16)`, and `t l = 1 / 4`.

Why: Use the new tip as the origin. If the coordinates of a direction have the sum `1`, then each new coordinate is `(1 - ∑ m, t m) * v l + t l`, where `v l` is the old one. This affine map preserves all conditions for `r`, and `0 ≤ r i` remains true. The view is the same, and the differences of heights
do not depend on the tip. So `UnimodalQuadrilateralViewLocally` applies to the new solid. -/
def BetweenEdgeViewsLowerTipsLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ) (r : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ z → z ≤ 1 →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, r l • p l
    r i + r j + r k = 1 → 0 ≤ r i → r i ≤ a i i →
    (1 - z) * a j j + z * a k j ≤ r j → r j ≤ a i j → (1 - z) * a j k + z * a k k ≤ r k → r k ≤ a i k →
    (r i = a i i ∨ r j = (1 - z) * a j j + z * a k j ∧ r k = (1 - z) * a j k + z * a k k) →
    ⟪p j, u⟫ < ⟪A k, u⟫ → (⟪p k, u⟫ < ⟪A j, u⟫ ∨ ⟪A k, u⟫ < ⟪A j, u⟫) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A reciprocal pair of large coefficients, for all tips below right angles.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other. The other conditions are those of `RightTipWithReciprocalLargePairLocally`. The tip is not `0`, but any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`.
The coefficients `q` belong to the comparison solid with the tip `0`. At the new tip the angles need not be right.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, `z = 1 / 2`, and `t l = 1 / 4`.

Why: As in the proof for the tip `0` there is a view for `BetweenEdgeViewsLowerTipsLocally`. -/
def ReciprocalPairBelowRightLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j k → 1 ≤ q k j → 0 ≤ z → z ≤ 1 →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (1 - z) * a j j + z * a k j ≤ a i j → (1 - z) * a j k + z * a k k ≤ a i k → (1 - z) * (a j j + a j k) + z * (a k j + a k k) ≤ 1 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **Three large coefficients, for all tips below right angles.** The conditions are some of those of `RightAngledTipWithFullLargeRowLocally`. The tip is any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. In particular it is enough that two rows of `q` have only coefficients of at least `1` outside
the diagonal.

An example is `q = ![![1/4, 3/4, 7/8], ![1, 1/4, 1], ![3/4, 1, 1/4]]` with `i`, `j`, `k = 0, 1, 2`, and `t l = 1 / 4`.

Why: There is a number `z` for `ReciprocalPairBelowRightLocally`. -/
def ThreeLargeCoeffsBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k → 1 ≤ q k j →
    (1 ≤ q k i ∨ q j k / (∑ n, q j n - 1) ≤ q i k / (∑ n, q i n - 1)) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **At least five large coefficients, for all tips below right angles.** If at most one of the six coefficients outside the diagonal is smaller than `1`, then the solid is locally Rupert for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The three vectors `p l` are perpendicular, and their lengths are arbitrary.

An example is `q l l = 1 / 2`, `q l m = 5 / 4` for `l ≠ m`, and `t l = 1 / 4`.

Why: Two rows have only large coefficients outside the diagonal, and `ThreeLargeCoeffsBelowRightAnglesLocally` applies. -/
def FiveLargeCoeffsBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → (∀ l m, l ≠ m → (l, m) ≠ (i, j) → 1 ≤ q l m) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A row with two large coefficients, for all tips below right angles.** The conditions are those of `RightAngledTipWithFullLargeRowLocally`. The tip is not `0`, but any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The coefficients `q` belong to the comparison solid with the tip `0`. At the new
tip the angles need not be right.

An example is `q = ![![1/4, 3/4, 7/8], ![1, 1/4, 1], ![7/8, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`, and `t l = 1 / 4`.

Why: The views are the same as for the tip `0`. In each of them the faces away from the tip are visible or hidden as before, and the new tip is hidden, or it is a corner between the same two neighbors and lower than one of them. The heights of the other vertices do not change. -/
def FullLargeRowBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (q i k ≤ 1 ∧ q k i ≤ 1 ∨ 1 ≤ q i j ∨ 1 ≤ q k j ∨ a i k ≤ a j k ∨ a k i ≤ a j i) →
    (1 ≤ q i k ∨ 1 ≤ q k i ∨ a j k ≤ a i k ∨ a j i ≤ a k i ∨ 1 ≤ a i i + a j j + a i k ∨ 1 ≤ a k k + a j j + a k i) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end TipGoesDown

section PerpendicularSide

open scoped RealInnerProductSpace

/-- **The pentagon as an outline, if a side is perpendicular to a plane.** The solid satisfies the hypotheses of `SideOfABipyramidIsPerpendicularToAPlane`. Let `u` be a view in the plane of `0`, `5`, `6`. Suppose that the faces with the apex `5` are visible and the faces with the apex `6` are hidden, but `235` and `236` can be seen from the side.
Then for every linear bijection `A`, the image is locally Rupert, or in the view `A u` one of these is true:
* `0` and `2` are both at least as high as `1` and `4`.
* `1` and `4` are both at least as high as `0` and `2`.

The height of a vertex is its product with the view. Here `2` and `3` have the same height, so `2` stands for both.

Why: Suppose that the image is not locally Rupert. By `SideOfABipyramidIsPerpendicularToAPlane`, the side `23` is perpendicular to `A u`. Tilt the view a little, such that the outline is the pentagon and all heights are different. Take `2` higher than `3` if `1` is at least as high as `4`, and `3` higher than `2` otherwise.
There are two tops, because it is not unimodal. If they are `0` and `2` or `0` and `3`, we have the first case. If they are `1` and `4`, we have the second case. If they are `2` and `4`, then `3` is lower than `2`, so `4` is not higher than `1` before the tilt. Then `1`, `2`, `3`, `4` had the same height, and `0` was not higher. This is the second case, too. The tops `1` and `3` are similar.

An example is given by the points `(0, -1, -2)`, `(-2, 0, 0)`, `(-1, 0, 1)`, `(0, -2, 1)`, `(1, -2, 0)`, `(2, 0, 1)`, `(-2, -2, 0)` and `u = 2 • (x 5 - x 0) - 3 • (x 6 - x 0) = (10, 5, 0)`. There the side `23` is perpendicular to the plane. The heights of `0`, `1`, `2`, `3`, `4` are `-5`, `-20`, `-10`, `-10`, `0`, so this solid is locally Rupert. -/
def PentagonNextToPerpSideHasTwoPeaks : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0 →
    let u := α • (x 5 - x 0) + β • (x 6 - x 0)
    (∀ i, i ≠ 2 → 0 < ⟪U i, u⟫ ∧ ⟪V i, u⟫ < 0) → 0 ≤ ⟪U 2, u⟫ → ⟪V 2, u⟫ ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³,
      let h := fun i => ⟪A (x i), A u⟫
      IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨ (h 1 ≤ h 0 ∧ h 4 ≤ h 0 ∧ h 1 ≤ h 2 ∧ h 4 ≤ h 2) ∨ (h 0 ≤ h 1 ∧ h 0 ≤ h 4 ∧ h 2 ≤ h 1 ∧ h 2 ≤ h 4)

end PerpendicularSide

section RightAngledTip

open scoped RealInnerProductSpace

/-- **Right angles at the tip, and a normal that does not form an acute angle with an edge at the tip.** The solid is `tipAndTwoTriangles p q`, with the ten faces of the type of the Septopert: the tip `0`, the vertices `p 0`, `p 1`, `p 2` next to it, and `A i = ∑ m, q i m • p m`. Suppose that `p 0`, `p 1`, `p 2` are
perpendicular to each other. Their lengths are arbitrary. Suppose that all coefficients outside the diagonal are smaller than `1`. The number `b i j` is the product of `p j` with the outer normal of the face `p i`, `A l`, `A m` (`l`, `m` are the other two indices), and the product of this normal with `p i` is `1`. If one of
these numbers is zero or negative, then the solid is locally Rupert.

For example, let `q = ![![1/4, 3/4, 1/2], ![1/2, 1/2, 3/4], ![1/2, 3/4, 1/2]]`. Then `b 1 0 = 0` and `b 2 0 = -1/4`. In the Septopert the coefficients are `2/7` and `11/14`, and all six numbers `b i j` are `1/5`. So the Septopert does not satisfy the conditions.

Why: Suppose that the solid is not locally Rupert. Every unimodal view gives an inequality between the coefficients and the squares of the three lengths. The view from `p j` to `A i` works, if two products are positive. If the first one is not positive, then the views from `p i` to `A j` and `A k` and from `p j` to `A k` show that
it is positive for another order of the indices, and one of the numbers `b` for this order is not positive, either. So the first product is positive, and the second one is not. This bounds the length of `p i` from below. With this bound, and with the views through two piercing points and close to an edge, both products for the view
from `p k` to `A j` are positive. So this view works. The last step is about nine coefficients and two quotients of lengths. No geometry is left there. -/
def RightTipWithNonpositiveProductLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l m, l ≠ m → q l m < 1) → b i j ≤ 0 → IsLocallyRupert (tipAndTwoTriangles p q)

end RightAngledTip

end MinimalityExtra
