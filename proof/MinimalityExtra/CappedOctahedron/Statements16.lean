module

public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 16: lengths that force a passage

If one edge at the tip is much longer than another one, or one side of the base is much longer than another one or than the height of the tip, then the solid is
Rupert. There is no condition on the sum of the piercing numbers. The passages are not local, and all of them use two perpendicular chords
(`PerpendicularChordsAreRupert`). The proofs are in `MinimalityExtra/LongEdges`.

In all statements about the capped octahedron the tip is `x 6`, the base is `x 0`, `x 1`, `x 2`, the edges at the tip are `p l = x l - x 6`, and the numbers `q i l` are the
coordinates of `x 3`, `x 4`, `x 5` from the tip: `x (3 + i) - x 6 = ∑ l, q i l • p l`. If nothing else is said, the solid has all ten faces, and `q i l < 1` for `i ≠ l`.

**Together:** Suppose that such a solid is not Rupert. Then the lengths of any two edges at the tip have a ratio less than `5`, the lengths of any two sides of the base have a
ratio less than `17 / 4`, and each side of the base is shorter than `50` times the height of the tip over the base.

Example for all statements about the capped octahedron, except `FootCoordinateAndCoordinates` and
`CappedOctahedronWithATipEdgeThirtyTimesTheOthers`: The tip is the origin, the edges are `(100, 0, 1)`, `(-20, 0, 1 / 5)`, `(0, 1, 0)`, and
`q i i = 1 / 3`, `q i l = 5 / 6` for `i ≠ l`. It is the solid `flatExample` in `LongEdges/ShortTipEdge`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-- **The coordinates on the diagonal are below one, too.** The solid has the nine faces that do not consist of `x 3`, `x 4`, `x 5`. Suppose that `q i l < 1` for `i ≠ l`, and that the
sum of the three piercing numbers `q i i / (∑ l, q i l - 1)` is at most one. Then `q i i < 1`. So the whole solid is in the parallelepiped of the three edges at the tip. This is a
statement about the shape, without lengths or angles. The sum is at most one if the solid is not locally Rupert.

Why: Suppose that `q i i ≥ 1`. Let `n` be the outer normal of the face that contains only `x i` of the three vertices of the base, with the product `1` with the edge to `x i`. The point
`x (3 + i)` is below this face, so the product of `n` with another edge is negative, say with the one to `x j`. Let `k` be the third index. The equation of the face at `x (3 + k)` bounds
this product by that with the edge to `x k`. But the piercing numbers have a sum of at most one, and then the bound is too small: `x (3 + i)` is not below the face. -/
def DiagonalCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ∑ i, q i i / (∑ l, q i l - 1) ≤ 1 →
    ∀ i, q i i < 1

/-- **A solid in the parallelepiped of three edges is Rupert, if one edge is five times as long as another one.** Let `T` be a vertex of the solid, and let `T + p 0`, `T + p 1`, `T + p 2` be
three other vertices. Suppose that every vertex is `T + ∑ l, m l • p l` with numbers `m l` between `0` and `1`, that no two of the edges `p l` make an acute angle, and
that the triangle of the three ends is acute. If one of the edges is at least five times as long as another one, then the solid is Rupert.

No face is assumed, and the number of vertices is arbitrary. Example: a rectangular box with the sides `5`, `1`, `1`.

Why: Let `p i` be the longest edge, `p k` the shortest one, and `p j` the third one. Look along `p i`. The shadow is in a box with two sides: One is the distance of `T + p k` from the
plane of `p i` and `p j`. The other one is the sum of the distances of `T + p j` and `T + p k` from the line of `p i`, measured in this plane. Two perpendicular chords are the side from
`T + p i` to `T + p j`, and the altitude over this side from `T + p k`. In one of the two ways the box is small enough for these chords (`PerpendicularChordsAreRupert`). -/
def SolidInParallelepipedWithAnEdgeFiveTimesAnother : Prop :=
  ∀ (V : Finset ℝ³) (T : ℝ³) (p : Fin 3 → ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → (∀ l, T + p l ∈ V) →
    (∀ v ∈ V, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ v - T = ∑ l, m l • p l) →
    (∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫) →
    ∀ a b, 5 * ‖p b‖ ≤ ‖p a‖ → IsRupert V

/-- **A capped octahedron is Rupert, if one edge at the tip is at least five times as long as another one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with
all ten faces, and `q i l < 1` for `i ≠ l`. The lengths and the angles are arbitrary, and so is the sum of the piercing numbers. The passage is not a local one.

Why: Suppose that the solid is not Rupert. Then it is not locally Rupert. So no angle at the tip is acute (`NoAcuteAngleAtTipOfNotLocally`), the base is acute
(`BaseIsAcuteForCoordinatesBelowOne`), and the sum of the piercing numbers is at most one. So the solid is in the parallelepiped of the edges (`DiagonalCoordinatesBelowOne`), and
`SolidInParallelepipedWithAnEdgeFiveTimesAnother` applies. -/
def CappedOctahedronWithATipEdgeFiveTimesAnother : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ a b : Fin 3, 5 * ‖![x 0, x 1, x 2] b - x 6‖ ≤ ‖![x 0, x 1, x 2] a - x 6‖ → IsRupert (univ.image x)

/-- **A capped octahedron is Rupert, if one side of the base is at least `17 / 4` times as long as another one.** The solid is that of `CappedOctahedronWithATipEdgeFiveTimesAnother`.

Why: The angles at the tip are not acute. So a side is at most as long as the two edges at its ends together, and its square is at least the sum of the squares of these edges. If the ratio of
two sides is `17 / 4`, then the ratio of two edges is at least `5`. -/
def CappedOctahedronWithABaseSideFourTimesAnother : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ a b c d : Fin 3, a ≠ b → 17 / 4 * ‖![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b‖ ≤ ‖![x 0, x 1, x 2] c - ![x 0, x 1, x 2] d‖ → IsRupert (univ.image x)

/-- **The foot of the tip and the coordinates of a vertex of the cap.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, `q i l < 1` for
`i ≠ l`, and it is not locally Rupert. Let `x 6 + u` be the foot of the tip on the plane of the base, and let `d l` be its coordinates in the base triangle. Then the numbers `d l` are positive.
Let `i`, `j`, `k` be the three indices, and suppose that the outer normal of the face that contains only `x j` of the three vertices of the base has a positive product with the edge to
`x i`. Let `h` be the altitude of the base from `x k`, and `R = ∑ l, q i l - 1`. Then `d k * (q i k / R - d k) * h ^ 2 ≤ ‖u‖ ^ 2`.

For every `j` there is such an index `i`. Since `q i j < 1`, the number `q i k / R` is larger than `1 - c i`, where `c i = q i i / R` is the piercing number. So
`1 - d k - ‖u‖ ^ 2 / (d k * h ^ 2) < c i`. If the tip is close to the base, then `c i` is not much less than `1 - d k`.

Example: If the solids around the SeptopertM18 are not locally Rupert (`RightSolidsAroundSeptM18AreNotLocally`), then the SeptopertM18 satisfies all conditions.

Why: This is `AltitudeBelowOneAtAnyMetric` for the face with the edges to `x i` and `x j`, written with the altitudes of the base and the foot of the tip. -/
def FootCoordinateAndCoordinates : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (univ.image x) →
    ∀ (d : Fin 3 → ℝ) (u : ℝ³), ∑ l, d l = 1 → u = ∑ l, d l • (![x 0, x 1, x 2] l - x 6) → (∀ l, ⟪u, ![x 0, x 1, x 2] l - x 6⟫ = ‖u‖ ^ 2) →
    (∀ l, 0 < d l) ∧ ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 < ⟪m, ![x 0, x 1, x 2] i - x 6⟫ →
      ∀ f ∈ segment ℝ (![x 0, x 1, x 2] i) (![x 0, x 1, x 2] j), ⟪![x 0, x 1, x 2] k - f, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = 0 →
      d k * (q i k / (∑ l, q i l - 1) - d k) * ‖![x 0, x 1, x 2] k - f‖ ^ 2 ≤ ‖u‖ ^ 2

/-- **A capped octahedron is Rupert, if a side of the base is at least fifty times as long as the height of the tip.** The solid is that of `CappedOctahedronWithATipEdgeFiveTimesAnother`.
Suppose that one side of the base is at least fifty times as long as the distance of the tip from some point `f` of the plane of the base. (The best choice of `f` is the foot of the
tip.) Then the solid is Rupert. In `CappedOctahedronWithASideOfSixHeights` the sum of the piercing numbers has to be one, and there `6` is enough.

Why: Suppose that the solid is not Rupert. Its height over the base is less than three times the height of the tip. So it is flat, and it does not go through the base in its plane, with
the longest side and its altitude as perpendicular chords. For each vertex of the base, look at the shadow parallel to the base and to the line from this vertex to the foot of the tip. The
three widths have to be almost as long as the longest side. So the base is almost equilateral, and the foot of the tip is not close to a side. Then two of the inequalities of
`FootCoordinateAndCoordinates` say that the sum of the piercing numbers is larger than one. This is not possible. -/
def CappedOctahedronWithASideOfFiftyHeights : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ f ∈ affineSpan ℝ {x 0, x 1, x 2}, ∀ a b : Fin 3, 50 * ‖x 6 - f‖ ≤ ‖![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b‖ → IsRupert (univ.image x)

/-- **A capped octahedron is Rupert, if an angle at the tip is almost flat.** The solid is that of `CappedOctahedronWithATipEdgeFiveTimesAnother`. Suppose that the cosine of the angle between
two edges at the tip is at most `-997 / 1000`, so the angle is at least about `175.6` degrees. Then the solid is Rupert.

Why: The tip is close to the side between the ends of these edges, in comparison with its length. So `CappedOctahedronWithASideOfFiftyHeights` applies. -/
def CappedOctahedronWithAFlatAngleAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ a b : Fin 3, ⟪![x 0, x 1, x 2] a - x 6, ![x 0, x 1, x 2] b - x 6⟫ ≤ -(997 / 1000) * (‖![x 0, x 1, x 2] a - x 6‖ * ‖![x 0, x 1, x 2] b - x 6‖) →
    IsRupert (univ.image x)

/-- **Two groups of vertices that are far apart.** This is about any solid. Its vertices are in two groups `N` and `F`. Let `T` be in `N` and `B` in `F`, and suppose that the distance of two
vertices of the same group is at most `1 / 13` of the distance from `T` to `B`. Look at the solid along the line `T B`, and let `D` be the largest distance between two points of the shadow of
`N`. If the shadow of the whole solid has at most the width `3 / 4 * D` in some direction `g`, then the solid is Rupert.

The shadow of a point `v` is `v - t v • (B - T)`, where `t v = ⟪v, B - T⟫ / ‖B - T‖ ^ 2`.

Example: The points `(0, 0, 0)`, `(4, 0, 0)`, `(0, 1, 0)` and `(0, 0, 100)`, with the last one as the second group, and `g = (0, 1, 0)`.

Why: One chord is the segment `T B`. The other one is almost perpendicular to it: It joins the two points of `N` whose shadows are at the distance `D`. Move the one that is farther from `B` toward
`B`, until the two points have the same height. This changes the length by at most `1 / 12` of `D`. The shadow is in a box with the sides `3 / 4 * D` and `2 / 13` of the length of `T B`, and
`2 / 13 + 3 / 4 * (12 / 11) < 1` (`PerpendicularChordsAreRupert`). -/
def TwoGroupsOfVerticesFarApart : Prop :=
  ∀ (V N F : Finset ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → V = N ∪ F → ∀ T ∈ N, ∀ B ∈ F,
    (∀ v ∈ N, ∀ w ∈ N, 13 * ‖v - w‖ ≤ ‖B - T‖) → (∀ v ∈ F, ∀ w ∈ F, 13 * ‖v - w‖ ≤ ‖B - T‖) →
    let shadow : ℝ³ → ℝ³ := fun v => v - (⟪v, B - T⟫ / ‖B - T‖ ^ 2) • (B - T)
    ∀ D : ℝ, (∀ v ∈ N, ∀ w ∈ N, ‖shadow v - shadow w‖ ≤ D) → (∃ y ∈ N, ∃ z ∈ N, ‖shadow y - shadow z‖ = D) →
    ∀ g : ℝ³, ‖g‖ = 1 → ⟪g, B - T⟫ = 0 → (∀ v ∈ V, ∀ w ∈ V, ⟪g, v - w⟫ ≤ 3 / 4 * D) → IsRupert V

/-- **A solid is Rupert, if one edge is thirty times as long as two other edges, and the solid is in a prism along it.** Let `T` be a vertex of the solid, and let `T + p 0`, `T + p 1`,
`T + p 2` be three other vertices. Suppose that every vertex is `T + ∑ l, m l • p l`, where the two numbers `m j`, `m k` are between `0` and `1`. If `p i` is at least thirty times as long as `p j`
and as `p k`, then the solid is Rupert. The number `m i` and the angles between the edges are arbitrary, and no face is assumed.

Example: a tetrahedron with three perpendicular edges of the lengths `30`, `1`, `1` at one vertex.

Why: Look along `p i`. The shadow is in the parallelogram of the shadows `a`, `b` of the two short edges. Let `D` be the largest one of the three distances `|a|`, `|b|`, `|a - b|`. The
parallelogram has at most the width `√3 / 2 * D` in some direction. One chord is the edge `p i`. The other one is almost perpendicular to it: It joins two of the three points `T`,
`T + p j`, `T + p k`, and its length is almost at least `D` (`PerpendicularChordsAreRupert`). -/
def SolidInPrismAlongAnEdgeThirtyTimesTwoOthers : Prop :=
  ∀ (V : Finset ℝ³) (T : ℝ³) (p : Fin 3 → ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → T ∈ V → (∀ l, T + p l ∈ V) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    (∀ v ∈ V, ∃ m : Fin 3 → ℝ, (0 ≤ m j ∧ m j ≤ 1) ∧ (0 ≤ m k ∧ m k ≤ 1) ∧ v - T = ∑ l, m l • p l) →
    30 * ‖p j‖ ≤ ‖p i‖ → 30 * ‖p k‖ ≤ ‖p i‖ → IsRupert V

/-- **A capped octahedron is Rupert, if one edge at the tip is at least thirty times as long as the two others, and the coordinates for the two others are at most one.** The solid has the
nine faces that do not consist of `x 3`, `x 4`, `x 5`. The coordinates `q l i` for the long edge are arbitrary, and so are the angles. So this is also for solids with `q l i ≥ 1`, where
`CappedOctahedronWithATipEdgeFiveTimesAnother` does not apply.

Example: The edges `(100, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, with `q i i = 1 / 3` and `q i l = 5 / 6` for `i ≠ l`.

Why: This is `SolidInPrismAlongAnEdgeThirtyTimesTwoOthers`. The coordinates are positive, since the nine faces are faces. -/
def CappedOctahedronWithATipEdgeThirtyTimesTheOthers : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i : Fin 3, (∀ l j, j ≠ i → q l j ≤ 1) → (∀ j, j ≠ i → 30 * ‖![x 0, x 1, x 2] j - x 6‖ ≤ ‖![x 0, x 1, x 2] i - x 6‖) → IsRupert (univ.image x)

end MinimalityExtra
