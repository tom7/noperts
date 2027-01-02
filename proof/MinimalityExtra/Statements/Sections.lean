module

public import MinimalityExtra.Statements.Basics

/-!
# Global passages by sections, widths and contacts

Explicit passages that are not close to the trivial position. Start with `SectionHoldsShadowIsRupert`,
`AffineSelfMapIsRupert` and `ParallelogramShadowIsRupert`. Then follow boxes without a corner, prisms and roofs,
passages with a few contacts, and tests that reduce a passage to finitely many points.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

section SectionShadow

/-! ## A plane section that holds an enlarged shadow -/

/-- The shadow of `K` on a screen with the axes `e 0` and `e 1`, in the coordinates of the screen. -/
noncomputable def shadowIn (e : Fin 2 → ℝ³) (K : Set ℝ³) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x => !₂[⟪e 0, x⟫, ⟪e 1, x⟫]) '' K

/-- The section of `K` by the plane through `q` with the axes `f 0` and `f 1`, in the coordinates of the plane. -/
def sectionIn (f : Fin 2 → ℝ³) (q : ℝ³) (K : Set ℝ³) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | q + p 0 • f 0 + p 1 • f 1 ∈ K }

/-- **A solid is Rupert if one of its plane sections contains an enlarged copy of one of its shadows.** The factor `s`
is more than 1, and the copy may be turned (by the choice of the axes) and shifted (by the choice of `q`). The example is the
cube with the edge 1: Its shadow along an edge is a square with the side 1, and it has a square with the side 1.06 as a section.

Why: Shrink the section by the factor `s` toward an inner point of the solid. Then it is a copy of the shadow in the
original size, in the interior of the solid. Look at it perpendicular to its plane: It is a copy of the first shadow in the interior of
the shadow in this direction. The factor 1 is not enough: each shadow of a ball is also a section. -/
def SectionHoldsShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e f : Fin 2 → ℝ³) (q : ℝ³) (s : ℝ), Orthonormal ℝ e → Orthonormal ℝ f →
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → 1 < s →
    (∀ p ∈ shadowIn e (convexHull ℝ (V : Set ℝ³)), s • p ∈ sectionIn f q (convexHull ℝ (V : Set ℝ³))) →
    IsRupert V

/-- **A solid is Rupert if an affine map takes it into itself and makes all segments parallel to some plane longer.** The map may
shorten the segments of other directions, and by volume it must. `SectionHoldsShadowIsRupert` is a special case, with a flat image.

Why: Let `L` be the linear part. The map `L Lᵀ` is symmetric. Let `μ` be the middle one of its three eigenvalues.
The ellipsoid of the lengths `‖Lᵀ w‖` has a circular section: There is a plane with `‖Lᵀ w‖² = μ ‖w‖²` for all `w` in it.
So the shadow of the image on this plane is a shadow of the solid, enlarged by the factor `√μ`. Because of the segments that
become longer, `μ` is more than 1. Now shrink the image by this factor toward an inner point, as for `SectionHoldsShadowIsRupert`. -/
def AffineSelfMapIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (T : ℝ³ →ᵃ[ℝ] ℝ³) (P : Submodule ℝ ℝ³),
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → (∀ x ∈ V, T x ∈ convexHull ℝ (V : Set ℝ³)) →
    2 ≤ Module.finrank ℝ P → (∀ v ∈ P, v ≠ 0 → ‖v‖ < ‖T.linear v‖) →
    IsRupert V

/-- **Each solid near a box is Rupert, with an explicit distance.** The box has the center `m`, the directions `u 0`, `u 1`, `u 2` of
the edges, and the edges `a`, `b`, `c`. The number `√(a² + b²)` is the diagonal of the face `a`, `b`. Let `4 r` be less than `c - b` and less
than `√(a² + b²) - a`. Suppose that
* the solid is at most `r` thicker than the box on each side, in the directions of `a` and `b` (in the direction of `c` it may be longer), and
* the solid has a point at distance at most `r` from each end of two opposite edges `c` of the box.

Then the solid is Rupert. The number of vertices does not matter, and the other four corners of the box may be cut off. For small `r` the
inequalities hold for each box with `a ≤ b < c`, and with other names for the edges for each box except the cube. For the cube see
`SolidNearCubeIsRupert`.

Why: Along `c` the shadow is in a rectangle with the sides `a + 2 r` and `b + 2 r`. Look at the solid perpendicular to the plane through
the two opposite edges. This shadow contains a rectangle with the sides `√(a² + b²) - 2 r` and `c - 2 r`, and both are longer. -/
def SolidNearBoxIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (m : ℝ³) (a b c r : ℝ),
    4 * r < c - b → 4 * r < √(a ^ 2 + b ^ 2) - a →
    (∀ x ∈ V, |⟪u 0, x - m⟫| ≤ a / 2 + r ∧ |⟪u 1, x - m⟫| ≤ b / 2 + r) →
    (∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∃ x ∈ convexHull ℝ (V : Set ℝ³),
      dist x (m + ((σ * a / 2) • u 0 + (σ * b / 2) • u 1 + (τ * c / 2) • u 2)) ≤ r) →
    IsRupert V

/-- **Each solid near a cube is Rupert, with an explicit distance.** The cube has the center `m`, the directions `u 0`, `u 1`, `u 2` of the
edges, and the edge 1. If a solid is at most `3/200` thicker than the cube in two of the directions, and has a point at distance at most
`3/200` from each corner of the cube, then it is Rupert. The number of vertices does not matter.

Why: The cube has a square with the side `3 / √8 = 1.0607` as a section, with the corners on four edges. The solid has points near these
four corners, so one of its shadows contains a square with the side `1.0607 - 2 r`. Its shadow along an edge is in a square with the side `1 + 2 r`. -/
def SolidNearCubeIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (m : ℝ³) (r : ℝ), r ≤ 3 / 200 →
    (∀ x ∈ V, |⟪u 0, x - m⟫| ≤ 1 / 2 + r ∧ |⟪u 1, x - m⟫| ≤ 1 / 2 + r) →
    (∀ σ : Fin 3 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → ∃ x ∈ convexHull ℝ (V : Set ℝ³),
      dist x (m + ((σ 0 / 2) • u 0 + (σ 1 / 2) • u 1 + (σ 2 / 2) • u 2)) ≤ r) →
    IsRupert V

/-- **A solid is locally Rupert if an affine field points into it everywhere and does not shorten the segments parallel to some plane.** The field has
the value `M x + v` at the point `x`. It is enough that it points into the interior at each vertex. The form `⟪w, M w⟫` tells
how fast a segment `w` becomes longer. This is the infinitesimal version of `AffineSelfMapIsRupert`.

Why: Let `μ` be the middle one of the eigenvalues of the symmetric part of `M`. It is not negative. Subtract `μ (x - z)`, with an inner point `z`: The
field still points inward. The symmetric part now has the middle eigenvalue 0, so its form is zero on some plane. Look at the field
perpendicular to this plane: It looks like the velocity of a rigid motion, and it moves each corner of the shadow into the shadow. -/
def InwardAffineFieldLocally : Prop :=
  ∀ (V : Finset ℝ³) (M : ℝ³ →ₗ[ℝ] ℝ³) (v : ℝ³) (P : Submodule ℝ ℝ³),
    (∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ x + t • (M x + v) ∈ interior (convexHull ℝ (V : Set ℝ³))) →
    2 ≤ Module.finrank ℝ P → (∀ w ∈ P, 0 ≤ ⟪w, M w⟫) →
    IsLocallyRupert V

end SectionShadow

section SkewAxes

open scoped RealInnerProductSpace

/-- **A passage certificate without square roots.** Two screens are given by pairs of vectors: The first one shows the point `y` at the place `(⟪p 0, y⟫, ⟪p 1, y⟫)`, and the second one at `(⟪q 0, y⟫, ⟪q 1, y⟫)`. The two vectors of a
pair do not have to be perpendicular, and they can have any lengths. But the two pairs have the same lengths and the same angle. If the second picture of the solid, moved by `b`, is strictly inside the first one, then the solid is
Rupert.

The common use has perpendicular vectors of length 1, and then one needs square roots or rational rotations. Here all numbers can be rational. The pairs may also differ by a reflection. For points given by coordinates see
`PassageInCoordinatesIsRupert`.

Why: The pictures are not true to scale: They are distorted shadows. But both are distorted by the same linear map of the screen, because this map depends only on the lengths and the angle. Undo it. Then both pictures are shadows, and
the one is still strictly inside the other. A reflection is no loss: The shadow of a mirror image is also a shadow of the solid itself, after a rotation. (Reflect once more in the plane of the screen. This does not change the shadow.)
If `p 0` and `p 1` are parallel, then the first picture is flat and has no interior, so this case needs no hypothesis. -/
def PassageWithSkewAxesIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (p q : Fin 2 → ℝ³) (b : Fin 2 → ℝ), (∀ i j, ⟪p i, p j⟫ = ⟪q i, q j⟫) →
    (∀ x ∈ V, (fun k => ⟪q k, x⟫ + b k) ∈ interior (convexHull ℝ ((fun y k => ⟪p k, y⟫) '' (V : Set ℝ³)))) → IsRupert V

open Matrix in
/-- **A passage certificate in coordinates.** The points of the solid have the coordinates `c i` in a basis `a` of the space. Let `G` be the matrix of the products `⟪a k, a l⟫`. Take any matrix `P` with two rows, any vector `b`, and a
matrix `A` such that `G A` is skew-symmetric (that is, `A = G⁻¹ S` for a skew-symmetric `S`). If the points `P (1 + A) c i + b` are strictly inside the convex hull of the points `P (1 - A) c j`, then the solid is Rupert.

If `G` and the coordinates are rational, then `P`, `A` and `b` can be rational, and the test has only rational numbers. No equation is left to check: Each choice of `P`, `S` and `b` is allowed. The basis must be independent: If `a = 0`,
the solid is one point, but the other hypotheses can be true.

Why: The rows of `P (1 - A)` and `P (1 + A)` are the coordinates of two pairs of vectors, as in `PassageWithSkewAxesIsRupert`. The products of the first pair are the entries of `P (1 - A) G⁻¹ (1 - A)ᵀ Pᵀ`, and the products of the second
pair are the same with `1 + A`. The difference is twice `P (A G⁻¹ + G⁻¹ Aᵀ) Pᵀ`, and this is zero since `A G⁻¹ = G⁻¹ S G⁻¹` is skew-symmetric. (The two pairs differ by the rotation `(1 - A)⁻¹ (1 + A)`, the Cayley transform of `A`.) -/
def PassageInCoordinatesIsRupert : Prop :=
  ∀ (n : ℕ) (a : Fin 3 → ℝ³) (c : Fin n → Fin 3 → ℝ) (P : Matrix (Fin 2) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 2 → ℝ),
    LinearIndependent ℝ a →
    (let G := Matrix.of fun k l => ⟪a k, a l⟫; (G * A)ᵀ = -(G * A)) →
    (∀ i, (P * (1 + A)) *ᵥ c i + b ∈ interior (convexHull ℝ (Set.range fun j => (P * (1 - A)) *ᵥ c j))) →
    IsRupert (Finset.univ.image fun i => ∑ k, c i k • a k)

end SkewAxes

section BoxWithoutCorner

/-! ## Boxes without a corner -/

/-- **A box without a corner has a large rectangle as a section.** Take the box with the edges `a ≤ b ≤ c` and cut off one corner, by the plane
through its three neighbors. What is left has a plane section that contains a rectangle with the sides `(3 / √8) a` and `(3 / √8) b`. The
number is `3 / √8 = 1.0607`, for all proportions of the box. It is the same number as for the square in a cube.

Why: Replace `c` by `b`, and let `r = a / b`. If `r² ≤ 1/2`, and `r` is not small, take the plane through two opposite edges `c`, such that the missing corner is
not on them: The section is a rectangle with the sides `√(a² + b²)` and `b`. For larger `r` turn this plane a little,
so that it cuts one diagonal of the bottom and one of the top at different distances from the missing corner. For `r² ≤ 1/8` the plane goes through the middle of the box, and the section
is a parallelogram with perpendicular diagonals of lengths `√(a² + 2 b²)` and `√2 b`. The rectangle is parallel to the diagonals. -/
def BoxWithoutCornerHasLargeSection : Prop :=
  ∀ a b c : ℝ, 0 < a → a ≤ b → b ≤ c → ∃ (q : ℝ³) (f : Fin 2 → ℝ³), Orthonormal ℝ f ∧
    ∀ s t : ℝ, |s| ≤ 3 / √8 * a / 2 → |t| ≤ 3 / √8 * b / 2 → ∀ x : ℝ³, x = q + s • f 0 + t • f 1 →
      0 ≤ x 0 ∧ x 0 ≤ a ∧ 0 ≤ x 1 ∧ x 1 ≤ b ∧ 0 ≤ x 2 ∧ x 2 ≤ c ∧ x 0 / a + x 1 / b + x 2 / c ≤ 2

/-- **A solid that contains a box without a corner is Rupert if it is less than 6 percent thicker than the box in two directions.** The box has the edges
`a ≤ b ≤ c` in the directions `u 0`, `u 1`, `u 2`. The solid contains seven of its corners. In the direction `u 0` its width is less than
`(3 / √8) a`, and in the direction `u 1` less than `(3 / √8) b`, with `3 / √8 = 1.0607`. In the direction `u 2` the solid may be as long as it likes, and
the number of vertices does not matter.

In particular, each box is still Rupert when one corner is cut off up to the plane through its three neighbors, or less. A cube is an example. See
`SolidNearObliqueBoxWithoutCornerIsRupert` for solids that only come close to the seven corners.

Why: The shadow along `u 2` is in a rectangle that is smaller than the one in the section of `BoxWithoutCornerHasLargeSection`. -/
def SolidWithBoxWithoutCornerIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (p : ℝ³) (a b c A B : ℝ), 0 < a → a ≤ b → b ≤ c →
    A < 3 / √8 * a → B < 3 / √8 * b →
    (∀ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) → (∃ i, σ i = 0) →
      p + ((σ 0 * a) • u 0 + (σ 1 * b) • u 1 + (σ 2 * c) • u 2) ∈ convexHull ℝ (V : Set ℝ³)) →
    (∀ x ∈ V, ∀ y ∈ V, ⟪u 0, x - y⟫ ≤ A ∧ ⟪u 1, x - y⟫ ≤ B) →
    IsRupert V

/-- **A solid near an oblique box without a corner is Rupert if the angles of the box are close to right angles.** The box has the corner `p`, and the edges `l 0`, `l 1`, `l 2`
in the directions of the unit vectors `e 0`, `e 1`, `e 2`. The first edge is the shortest. Let `m` be a bound for the cosines
of the angles between the edges (up to sign). The solid contains seven points near the seven corners other than `p + l 0 e 0 + l 1 e 1 + l 2 e 2`. The errors are measured
in the coordinates of the three directions, and are at most `ε l 0`. In the first two coordinates the solid is thicker than the box by at most this much on each side. If
`(1 + m) (1 + 2 ε)² < (9/8) (1 - 3 ε)² (1 - 2 m)`, then the solid is Rupert.

For a right box (`m = 0`), `ε = 1/90` is enough. For an exact oblique box (`ε = 0`), `m < 1/26` is enough, so the angles can be between 87.8 and 92.2 degrees. There is no bound for
the number of vertices, or for the size in the third direction.

Why: Let `T` be the linear map that takes a right box to the oblique one. The solid contains the seven corners of the right box in the coordinates of `T`, up to the errors, so it
contains the box without a corner, shrunk by the factor `1 - 3 ε`. There is a large rectangle in it. Send the solid into this rectangle, by forgetting the third coordinate and stretching the first
two. This is an affine map of the solid into itself. The map `T` changes lengths by factors between `√(1 - 2 m)` and `√(1 + m)` (for vectors with two
coordinates), so by the inequality all segments perpendicular to `e 2` become longer. Now use `AffineSelfMapIsRupert`. -/
def SolidNearObliqueBoxWithoutCornerIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (p : ℝ³) (e : Fin 3 → ℝ³) (l : Fin 3 → ℝ) (ε m : ℝ), (∀ i, ‖e i‖ = 1) →
    (∀ i j, i ≠ j → |⟪e i, e j⟫| ≤ m) → 0 < l 0 → l 0 ≤ l 1 → l 1 ≤ l 2 → 3 * ε < 1 →
    (1 + m) * (1 + 2 * ε) ^ 2 < 9 / 8 * (1 - 3 * ε) ^ 2 * (1 - 2 * m) →
    (∀ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) → (∃ i, σ i = 0) → ∃ x : Fin 3 → ℝ, (∀ i, |x i| ≤ ε * l 0) ∧
      p + ∑ i, (σ i * l i + x i) • e i ∈ convexHull ℝ (V : Set ℝ³)) →
    (∀ y : Fin 3 → ℝ, p + ∑ i, y i • e i ∈ V →
      (-(ε * l 0) ≤ y 0 ∧ y 0 ≤ l 0 + ε * l 0) ∧ -(ε * l 0) ≤ y 1 ∧ y 1 ≤ l 1 + ε * l 0) →
    IsRupert V

/-- **Seven points near an oblique box without a corner have a unimodal view if the errors are small compared with the angles.** The hub is `p`, and the other
corners next to it are `p + l i e i`, with unit vectors `e i` and `l i ≥ a`. The other three points are near the sums of two of the three edges, with the errors `x`, `y`, `z` in the
coordinates of the three directions, at most `ε a`, where `ε ≤ 1/150`. If the cosine of one of the angles between the edges is more than `(5/2) ε` (up to sign), then the solid is locally Rupert.
The edges may have any lengths and any angles, and nothing is supposed about the faces of the solid. (The three faces of the
box at the hub are parallelograms. The solid may have either diagonal of each of them as an edge.)

Why: Let the axes 1 and 3 have the largest cosine, and look nearly along the third one, in a direction `± τ e 1 + s e 2 + e 3` with small positive `τ` and `s`. The faces of the solid are visible or hidden as for
the exact box, because `τ` and `s` are larger than the errors. If the caps 1 and 2 are both higher than the hub, take the sign `-`. The outline then goes from the hub to cap 3, over two or three
points near the base, to cap 2, and back to the hub. It rises, and then falls. If one of the two caps is lower than the hub, take the sign `+`. The outline is the
hexagon of the points without the hub, and it is unimodal. -/
def ObliqueBoxWithoutCornerIsUnimodal : Prop :=
  ∀ (p : ℝ³) (e : Fin 3 → ℝ³) (l x y z : Fin 3 → ℝ) (a ε : ℝ), LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) → 0 < a →
    (∀ i, a ≤ l i) → ε ≤ 1 / 150 → (∀ i, |x i| ≤ ε * a ∧ |y i| ≤ ε * a ∧ |z i| ≤ ε * a) →
    (∃ i j, i ≠ j ∧ 5 / 2 * ε < |⟪e i, e j⟫|) →
    IsLocallyRupert {p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
      p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i, p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i}

/-- **Seven points near any oblique box without a corner are Rupert, with an explicit distance.** Take three edges at a point `p`, with the directions `e i` (unit vectors) and the lengths `l i ≥ a`. They may have
any angles and any proportions, as long as they are not in one plane. The seven points are `p`, the other ends of the three edges, and three points near the sums of two of the edges. The errors `x`, `y`, `z` are measured in the coordinates
of the three directions. If they are at most `a / 150`, then the solid is Rupert.

So no solid with seven vertices that is close to an oblique box without a corner is a Nopert. With the diagonals from `p` in the three faces of the box at `p`,
the solid is a tetrahedron with three caps (see `IsTricappedTetrahedron`), and `p` is the hub.

Why: If one of the angles is not nearly a right angle, there is a unimodal view, by `ObliqueBoxWithoutCornerIsUnimodal`. Otherwise a section
contains an enlarged shadow, up to a small distortion, by `SolidNearObliqueBoxWithoutCornerIsRupert`. -/
def SevenPointsNearObliqueBoxAreRupert : Prop :=
  ∀ (p : ℝ³) (e : Fin 3 → ℝ³) (l x y z : Fin 3 → ℝ) (a : ℝ), LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) → 0 < a →
    (∀ i, a ≤ l i) → (∀ i, |x i| ≤ a / 150 ∧ |y i| ≤ a / 150 ∧ |z i| ≤ a / 150) →
    IsRupert {p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
      p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i, p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i}

/-- **Rectangular boxes are locally Rupert along one view.** The box has the half-sides `a ≤ b ≤ c`. In its
coordinates, the view is `(a, 6 b, 12 c)` for all proportions. There is one infinitesimal rigid motion (rotation
velocity `ω`, translation `τ`) which, at this view, moves every corner of the shadow strictly inwards: a vertex which
is farthest in a screen direction `m` moves against `m`. This holds for the eight corners, and also for the seven
corners without the far one. So both solids are locally Rupert.

For example, this applies to the cube (`a = b = c`) along the view `(1, 6, 12)`.

What is new here is one view for all proportions, although the heights of the six corners of the outline go up and down
three times (`BoxesHaveNoUnimodalView`), so that this is not a unimodal view.

Why: Write the box as spanned by `A`, `B`, `C` from a corner. Use the screen coordinates `(6 y0 - y1, 2 y1 - y2)` of
`y0 A + y1 B + y2 C`. The outline is the hexagon `C`, `A + C`, `A`, `A + B`, `B`, `B + C`, with the screen positions
`(0, -1)`, `(6, -1)`, `(6, 0)`, `(5, 2)`, `(-1, 2)`, `(-1, 1)`. The velocity about the center of the box has the rows
`(r, 6, 3)` and `(-2 r + (8/3) r s, 13 s, 26)`, where `r = a² / b²` and `s = b² / c²`. It is a rigid motion, and
it is strictly inward at both ends of all six sides. -/
def BoxesLocallyAlongOneView : Prop :=
  ∀ a b c : ℝ, 0 < a → a ≤ b → b ≤ c →
    ∀ V : Finset ℝ³, V = Finset.univ.image (boxPts a b c) ∨ V = (Finset.univ.erase 7).image (boxPts a b c) →
      (∃ ω τ : ℝ³, ∀ m : ℝ³, ⟪m, !₂[a, 6 * b, 12 * c]⟫ = 0 → m ≠ 0 →
        ∀ v ∈ V, (∀ q ∈ V, ⟪m, q⟫ ≤ ⟪m, v⟫) → ⟪m, cross ω v + τ⟫ < 0) ∧
      IsLocallyRupert V

/-- **Seven points near any oblique box without a corner are locally Rupert, with an explicit distance.** The points are
as in `SevenPointsNearObliqueBoxAreRupert`: a corner `p`, the other ends `p + l i e i` of the three edges at `p`
(unit vectors `e i`, lengths `l i ≥ a`, any angles and proportions), and three points near the sums of two of the edges,
with errors at most `a / 150` in the coordinates of the three directions.

For example, this applies to a cube without one corner, and to all solids with seven vertices close to it.

Why: If the cosine of one of the angles is more than `1 / 60` (up to sign), there is a unimodal view
(`ObliqueBoxWithoutCornerIsUnimodal`). Otherwise make the three edges orthogonal, starting with the longest one. The
points are then close to the seven corners of a rectangular box, and the view and the motion of
`BoxesLocallyAlongOneView` still work. -/
def SevenPointsNearObliqueBoxLocally : Prop :=
  ∀ (p : ℝ³) (e : Fin 3 → ℝ³) (l x y z : Fin 3 → ℝ) (a : ℝ), LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) → 0 < a →
    (∀ i, a ≤ l i) → (∀ i, |x i| ≤ a / 150 ∧ |y i| ≤ a / 150 ∧ |z i| ≤ a / 150) →
    IsLocallyRupert {p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
      p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i, p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i}

end BoxWithoutCorner

section UprightRectangle

open scoped RealInnerProductSpace

/-! ## A wide upright rectangle in a slab -/

/-- **A solid between two parallel planes is Rupert if it contains an upright rectangle that is wider than the solid.** The planes are perpendicular to `u 2`, and their distance is `h`. The rectangle has the
corner `p`, the side `D` in the direction `u 0`, and the side `h` in the direction `u 2`, so it reaches from one plane to the other. In some direction `n` parallel to the planes, the width of the solid is less than `D`.
The solid also has a point in the lower plane and a point in the upper plane whose (signed) distances `y₁` and `y₀` from the plane of the rectangle are different. One of the two points can be a corner of the rectangle.
The number of vertices does not matter.

The last condition is needed only because the height must become larger, too. Examples are right prisms, also without some of the corners (`RightPrismWithoutCornersIsRupert`).

Why: Look at the solid along the direction parallel to the planes and perpendicular to `n`. The shadow is in a rectangle with the height `h` and a width less than `D`. Then look at it perpendicular to the plane of the
rectangle, and tilt this direction a little, by the slope `b`. The rectangle now looks lower, but the loss is only of the order `b²`. The two other points move up or down by `b y₀` and `b y₁`, so between the ends of the rectangle
the shadow becomes higher by an amount of the order `b`. So it contains a rectangle that is higher than `h`, and only a little narrower than `D`. -/
def WideRectangleInSlabIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : Fin 3 → ℝ³) (n p : ℝ³) (D h x₀ x₁ y₀ y₁ : ℝ), Orthonormal ℝ u → ‖n‖ = 1 → ⟪n, u 2⟫ = 0 →
    (∀ x ∈ V, 0 ≤ ⟪u 2, x - p⟫ ∧ ⟪u 2, x - p⟫ ≤ h) → (∀ x ∈ V, ∀ y ∈ V, ⟪n, x - y⟫ < D) →
    p ∈ convexHull ℝ (V : Set ℝ³) → p + D • u 0 ∈ convexHull ℝ (V : Set ℝ³) →
    p + h • u 2 ∈ convexHull ℝ (V : Set ℝ³) → p + (D • u 0 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³) →
    p + (x₁ • u 0 + y₁ • u 1) ∈ convexHull ℝ (V : Set ℝ³) → p + (x₀ • u 0 + y₀ • u 1 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³) →
    y₀ ≠ y₁ → IsRupert V

/-- **Solids near a solid with a wide upright rectangle are Rupert, with an explicit distance.** The solid `V` is as in `WideRectangleInSlabIsRupert`, with the width `w` in the direction `n`. The two other points have the
positions `x₀` and `x₁` along the rectangle, and `L` is at least their distance from both ends of it. (`L = D` is always possible if they are between the ends, and `L = D / 2` if both are in the middle.) Let `b` be any
slope, and `k = b (y₀ - y₁) / L`. The solid `W` is near `V`: Each vertex of `V` has a vertex of `W` at distance at most `r`, and each vertex of `W` has a vertex of `V` at distance at most `r`. If
`2 r (2 √(1 + b²) + k) < k (D - w) / 2 - (√(1 + b²) - 1) h`, then `W` is Rupert. `W` can have more vertices than `V`.

For `w < D` and `y₁ < y₀` there is always a positive `r`: Let `g = (D - w) (y₀ - y₁) / (2 L)`, and take `b = g / h` if `g ≤ h`, and `b = 1` otherwise.

Why: This is the same passage. The four corners of the larger rectangle are on the segments from the corners of the upright rectangle to the two other points, and the number `r` is subtracted for both solids on each side. -/
def SolidNearWideRectangleInSlabIsRupert : Prop :=
  ∀ (V W : Finset ℝ³) (u : Fin 3 → ℝ³) (n p : ℝ³) (D h w L x₀ x₁ y₀ y₁ b r : ℝ), Orthonormal ℝ u → ‖n‖ = 1 → ⟪n, u 2⟫ = 0 →
    (∀ x ∈ V, 0 ≤ ⟪u 2, x - p⟫ ∧ ⟪u 2, x - p⟫ ≤ h) → (∀ x ∈ V, ∀ y ∈ V, ⟪n, x - y⟫ ≤ w) →
    p ∈ convexHull ℝ (V : Set ℝ³) → p + D • u 0 ∈ convexHull ℝ (V : Set ℝ³) →
    p + h • u 2 ∈ convexHull ℝ (V : Set ℝ³) → p + (D • u 0 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³) →
    p + (x₁ • u 0 + y₁ • u 1) ∈ convexHull ℝ (V : Set ℝ³) → p + (x₀ • u 0 + y₀ • u 1 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³) →
    x₀ ≤ L → D - x₀ ≤ L → x₁ ≤ L → D - x₁ ≤ L → 0 ≤ D → 0 ≤ b → y₁ ≤ y₀ →
    2 * r * (2 * √(1 + b ^ 2) + b * (y₀ - y₁) / L) < (D - w) / 2 * (b * (y₀ - y₁) / L) - (√(1 + b ^ 2) - 1) * h →
    (∀ x ∈ V, ∃ y ∈ W, dist y x ≤ r) → (∀ y ∈ W, ∃ x ∈ V, dist y x ≤ r) →
    IsRupert W

open Classical in
/-- **Right prisms with a wide section are Rupert, also without some of the corners.** The bottom has the corners `B`, and the top has the corners `x + r` for `x` in `T`. All these `x` are in one plane perpendicular to `r`.
Both sets contain `p` and `q`, and all other points are strictly between `p` and `q` in the direction of `q - p`. (So `pq` is a side or a diagonal of the base.) At least one point is not on the line `pq`. Then the solid is Rupert, for each height.
Any of the other corners can be missing in the bottom or in the top. For example, five corners are enough: `p`, `q`, `p + r`, `q + r`, and one more.

For a prism with all corners it is known that there is a unimodal view, so it is even locally Rupert. The passage here is a different one. It has room (`SolidNearWideRectangleInSlabIsRupert`).

Why: The section through `p`, `q` and the corners above them is a rectangle. In the direction of `q - p` the solid is exactly as wide as this rectangle, and only the corners at `p` and `q` are at the ends. Turn the direction
a little. Then the width is less, and `WideRectangleInSlabIsRupert` applies. -/
def RightPrismWithoutCornersIsRupert : Prop :=
  ∀ (B T : Finset ℝ³) (p q r : ℝ³), r ≠ 0 → p ∈ B → q ∈ B → p ∈ T → q ∈ T → (∀ x ∈ B ∪ T, ⟪r, x - p⟫ = 0) →
    (∀ x ∈ B ∪ T, x = p ∨ x = q ∨ 0 < ⟪x - p, q - p⟫ ∧ ⟪x - p, q - p⟫ < ‖q - p‖ ^ 2) →
    (∃ x ∈ B ∪ T, ∀ t : ℝ, x ≠ p + t • (q - p)) →
    IsRupert (B ∪ T.image (· + r))

/-- **A right prism over a tetragon is Rupert without one of its corners, if the angles of the base at the two corners next to the missing one are not obtuse, and also in some other cases.** The base has the corners `0`, `p`, `k`, `q`, and `r` is perpendicular to it. The corner
`k + r` is missing. The condition is that the perpendiculars from `0` and from `k` to the line `pq` meet it strictly between `p` and `q`. This is so if the angles of the base at `p` and `q` are at most 90 degrees. The height
of the prism does not matter.

Why: This is `RightPrismWithoutCornersIsRupert` with the diagonal `pq`. -/
def RightPrismWithoutCornerIsRupert : Prop :=
  ∀ p k q r : ℝ³, LinearIndependent ℝ ![p, q] → r ≠ 0 → ⟪r, p⟫ = 0 → ⟪r, k⟫ = 0 → ⟪r, q⟫ = 0 →
    ⟪p, q - p⟫ < 0 → 0 < ⟪q, q - p⟫ → ⟪p, q - p⟫ < ⟪k, q - p⟫ → ⟪k, q - p⟫ < ⟪q, q - p⟫ →
    IsRupert {0, p, k, q, r, p + r, q + r}

/-- **Solids near a right prism over a kite with two right angles, without a corner, are Rupert, with an explicit distance.** The base has the corners `0`, `p`, `k`, `q` with `‖p‖ = ‖q‖ = 1`, the angle `2 f` at `0`, and right angles at `p` and `q`,
so `k = (p + q) / (1 + cos (2 f))`. The corner `k + r` is missing. The solid `W` has the distance at most `ρ` from the seven corners, as in `SolidNearWideRectangleInSlabIsRupert`. The slope `b` can be chosen.

For each `f` between 0 and 90 degrees and each height there is a positive `ρ`: Let `g = (1 - max (sin f) (cos f)) / cos f`, and take for `b` the smaller one of 1 and `g / ‖r‖`. For the cube with the edge 1
without a corner (`f` = 45 degrees), `ρ = 0.0148` is possible.

Why: The section over `pq` has the width `2 sin f`. Look along the longer sides of the base: along `p` if `f` is at most 45 degrees, and along `k - p` otherwise. The width of this shadow is `2 sin f max (sin f) (cos f)`. The perpendiculars
from `0` and `k` both meet `pq` in the middle, and the sum of their lengths is `1 / cos f`. -/
def SolidNearKitePrismWithoutCornerIsRupert : Prop :=
  ∀ (p q r : ℝ³) (f b ρ : ℝ) (V W : Finset ℝ³), 0 < f → f < Real.pi / 2 → ‖p‖ = 1 → ‖q‖ = 1 → ⟪p, q⟫ = Real.cos (2 * f) →
    r ≠ 0 → ⟪r, p⟫ = 0 → ⟪r, q⟫ = 0 → 0 ≤ b →
    2 * ρ * (2 * √(1 + b ^ 2) + b / (Real.sin f * Real.cos f)) <
      (1 - max (Real.sin f) (Real.cos f)) * (b / Real.cos f) - (√(1 + b ^ 2) - 1) * ‖r‖ →
    V = {0, p, (1 + Real.cos (2 * f))⁻¹ • (p + q), q, r, p + r, q + r} →
    (∀ x ∈ V, ∃ y ∈ W, dist y x ≤ ρ) → (∀ y ∈ W, ∃ x ∈ V, dist y x ≤ ρ) →
    IsRupert W

end UprightRectangle

section EdgeOnSection

open scoped RealInnerProductSpace

/-! ## A shadow laid along an edge -/

/-- **A solid is Rupert if one of its shadows, laid along an edge, fits into a quadrilateral in a plane section through this edge.** Take four points
of the solid in one plane: `p`, `q = p + c f 0`, `y = p + y₀ f 0 + y₁ f 1` and `x = p + x₀ f 0 + x₁ f 1`. The main case is an edge `pq` of the solid with the length
`c`, and a plane through this edge. Lay a shadow of the solid into this plane, such that the point `o` comes to `p`, and the axes `e 0`, `e 1` of the
shadow to `f 0`, `f 1`. The inequalities say, in this order, that each point of the shadow
* is not below the line `pq` (it may be on the line),
* is strictly to the right of the line from `p` to `x`,
* is strictly to the left of the line from `q` to `y`, and
* is strictly below the line from `x` to `y`.

Then the solid is Rupert. The point `o` contains the shift `t` along the edge: For `o - t e 0` in place of `o`, the shadow moves by `t`. The main case is the
shadow along `pq`, with a side that contains the image of `pq`; this side then lies on the edge. But the theorem does not use this: The shadow may be
in any direction, and `pq` need not be an edge. It also does not matter if the quadrilateral is convex.

The example is a box with the edges `a`, `b`, `c`. Look along an edge `c` and take the plane through this edge and the opposite one. The section is a rectangle with
the sides `c` and `√(a² + b²)`, and the shadow is a rectangle with the sides `a` and `b`. The second side always fits, so the condition is `a < c`: The edge must be longer than the
width of the shadow.

Why: A point that is to the left of all four sides, on a walk around the quadrilateral, is in the convex hull of the corners. So the solid contains a copy of the shadow. The
copy enlarged from `p` by a factor a little more than 1 satisfies the same inequalities: The strict ones have some room, and the points on the line `pq` stay on this line.
So `SectionHoldsShadowIsRupert` applies. -/
def ShadowInQuadrilateralSectionIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e f : Fin 2 → ℝ³) (o p : ℝ³) (c x₀ x₁ y₀ y₁ : ℝ), Orthonormal ℝ e → Orthonormal ℝ f →
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → 0 ≤ c →
    p ∈ convexHull ℝ (V : Set ℝ³) → p + c • f 0 ∈ convexHull ℝ (V : Set ℝ³) →
    p + x₀ • f 0 + x₁ • f 1 ∈ convexHull ℝ (V : Set ℝ³) → p + y₀ • f 0 + y₁ • f 1 ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ v ∈ V, 0 ≤ ⟪e 1, v - o⟫ ∧
      x₀ * ⟪e 1, v - o⟫ < x₁ * ⟪e 0, v - o⟫ ∧
      y₁ * (⟪e 0, v - o⟫ - c) < (y₀ - c) * ⟪e 1, v - o⟫ ∧
      (y₀ - x₀) * (⟪e 1, v - o⟫ - x₁) < (y₁ - x₁) * (⟪e 0, v - o⟫ - x₀)) →
    IsRupert V

/-- **A solid is Rupert if it has an edge longer than the width of the shadow along this edge, and a plane section through the edge that is deep enough.** This is the case of
`ShadowInQuadrilateralSectionIsRupert` with the side `xy` parallel to the edge. The edge goes from `p` to `p + c f 0`, and the two other corners `x`, `y` of a trapezoid
in the solid have the distance `h` from the line of the edge, and the positions `x₀`, `y₀` along it. The conditions are:
* Depth: All points of the shadow are on one side of the line through `o` in the direction `e 0`, and their distance from it is less than `h`. For the shadow
  along the edge, `o` is a point of the edge, and `e 0` is the direction of a side of the shadow.
* Width: For any two points `v`, `w` of the solid, the difference of their positions along `e 0`, plus a correction, is less than `c`. The correction is zero if the
  trapezoid is a rectangle (`x₀ = 0` and `y₀ = c`). In general it says that the width is measured between lines with the directions of the two legs `px` and `qy`.

For a box with the edges `a`, `b`, `c` and the shadow along `c`, the conditions are `b < √(a² + b²)`, which is always true, and `a < c`. So a box that is
not a cube is Rupert, with its longest edge as `c`.

Why: The width condition says that each lower bound for the shift along the edge is less than each upper bound. So there is a shift that satisfies all of them. At each
height less than `h` the trapezoid contains the whole segment between its legs. -/
def EdgeLongerThanShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e f : Fin 2 → ℝ³) (o p : ℝ³) (c h x₀ y₀ : ℝ), Orthonormal ℝ e → Orthonormal ℝ f →
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    p ∈ convexHull ℝ (V : Set ℝ³) → p + c • f 0 ∈ convexHull ℝ (V : Set ℝ³) →
    p + x₀ • f 0 + h • f 1 ∈ convexHull ℝ (V : Set ℝ³) → p + y₀ • f 0 + h • f 1 ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ v ∈ V, 0 ≤ ⟪e 1, v - o⟫ ∧ ⟪e 1, v - o⟫ < h) →
    (∀ v ∈ V, ∀ w ∈ V,
      ⟪e 0, w - v⟫ + x₀ / h * ⟪e 1, v - o⟫ + (c - y₀) / h * ⟪e 1, w - o⟫ < c) →
    IsRupert V

end EdgeOnSection

section ParallelogramShadow

open scoped RealInnerProductSpace

/-! ## Passages from a half-turn -/

/-- **A solid with a parallelogram as a shadow is Rupert, unless it has a double normal at a special place.** Take four vertices
`x`, `y`, `z`, `w` that do not lie in one plane. Look along the line through the midpoints of `xy` and `zw`. The two segments then look like
the diagonals of a parallelogram. Suppose that all other vertices project into its interior. Then the solid is Rupert, except if there are
two points `a`, `b` of the tetrahedron `xyzw` such that
* the segment `ab` is perpendicular to the view and its midpoint is on the line, and
* the planes perpendicular to `ab` at `a` and at `b` support the solid.

The exception is one condition on the lengths and angles. Let `p = x - y` and `q = z - w`, and let `d`, `e` be the components of `p`,
`q` along the view. If `d` and `e` have the same sign, then `a` and `b` can only be on the sides `yz` and `xw`, at the points that
divide them in the ratio `d : e` (from `y` and from `x`), and the condition is `⟪d q - e p, p + q⟫ = 0`. If the signs are different,
exchange `z` and `w`. If only `d` is zero, then `a`, `b` are `x`, `y`, and the condition is `|⟪p, q⟫| ≤ ‖p‖²` (and in the same way if
only `e` is zero). If both are zero, there is always such a segment. The other hypotheses do not use lengths or angles.

Why: Turn a copy by a half-turn about the line. It has the same shadow, but over the corner `x` it has the vertex `y`, at another depth. Now
turn the copy a little more about the line, and tilt the view a little. The turn moves the four corners around the parallelogram, and the tilt
moves each corner by an amount proportional to the difference of the two depths there. The two directions of the tilt can be chosen
freely. So each pair of opposite sides gives at most one condition on the turn, and the conditions contradict each other, or exclude the
turn, only if there is a segment `ab` as above. The passage is not a small motion. So this does not say that the solid is locally Rupert. -/
def ParallelogramShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (x y z w : ℝ³), x ∈ V → y ∈ V → z ∈ V → w ∈ V → AffineIndependent ℝ ![x, y, z, w] →
    (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w →
      ∃ t : ℝ, v + t • (x + y - (z + w)) ∈ interior (convexHull ℝ {x, y, z, w})) →
    (¬ ∃ a ∈ convexHull ℝ {x, y, z, w}, ∃ b ∈ convexHull ℝ {x, y, z, w}, a ≠ b ∧ ⟪a - b, x + y - (z + w)⟫ = 0 ∧
      (∃ t : ℝ, midpoint ℝ a b = midpoint ℝ x y + t • (x + y - (z + w))) ∧
      ∀ v ∈ V, ⟪a - b, b⟫ ≤ ⟪a - b, v⟫ ∧ ⟪a - b, v⟫ ≤ ⟪a - b, a⟫) →
    IsRupert V

end ParallelogramShadow

section ParallelogramSection

open scoped RealInnerProductSpace

/-- **A solid is Rupert if a shadow fits in a parallelogram section, tested by two widths.** The solid contains a parallelogram with the corner `p`. One pair of sides has
the length `W` and the direction `f 0`, and the distance of these two sides is `H`. The other two sides are inclined: On the way up by 1 they move by `k` in the direction `f 0`.
Look at the solid on a screen with the axes `e 0` and `e 1`, and lay the shadow in the plane of the parallelogram, `e 0` on `f 0` and `e 1` on `f 1`. The conditions are:
* The width of the shadow in the direction `e 1` is less than `H`.
* Its width in the direction `e 0 - k e 1`, perpendicular to the inclined sides, is less than `W` (both are multiplied by the length of this vector).

There is no condition on the position of the shadow. The frame `e` can be turned on the screen, and this is important: A shadow with the shape of a square on its corner should
first be turned by 45 degrees.

For a box with the edges `a`, `b`, `c` take the shadow along `c`, and the section through two opposite edges `c`. It is a rectangle (`k = 0`) with the sides `W = c` and
`H = √(a² + b²)`. The conditions are `b < √(a² + b²)`, which is always true, and `a < c`. So a box that is not a cube is Rupert.

Why: The height `y` in the section and the number `x - k y` are independent coordinates of the plane, and the parallelogram is a product of two intervals in them. So one shift
centers both ranges. This is the case of `EdgeLongerThanShadowIsRupert` in which the trapezoid is a parallelogram. -/
def ParallelogramSectionIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e f : Fin 2 → ℝ³) (p : ℝ³) (W H k : ℝ), Orthonormal ℝ e → Orthonormal ℝ f →
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    p ∈ convexHull ℝ (V : Set ℝ³) → p + W • f 0 ∈ convexHull ℝ (V : Set ℝ³) →
    p + H • (k • f 0 + f 1) ∈ convexHull ℝ (V : Set ℝ³) → p + W • f 0 + H • (k • f 0 + f 1) ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ v ∈ V, ∀ w ∈ V, ⟪e 1, w - v⟫ < H) → (∀ v ∈ V, ∀ w ∈ V, ⟪e 0 - k • e 1, w - v⟫ < W) →
    IsRupert V

/-- The base has the diagonals from `-e` to `e` and from `-f` to `f`. The ridge from `-r e + g` to `r e + g` is parallel to the first one. The last vertex is near `-f`,
on the other side of the base. -/
noncomputable def roof (e f g : ℝ³) (r a b d : ℝ) : Fin 7 → ℝ³ :=
  ![e, -f + d • (a • e + b • f - g), -e, -(r • e) + g, r • e + g, f, -f]

/-- **Roofs over a tetragon are Rupert.** Let `e`, `f`, `g` be any three independent vectors, with any lengths and angles. The solid has the base `e`, `f`, `-e`, `-f`, the
ridge from `-r e + g` to `r e + g` above it, and one more vertex `-f + d (a e + b f - g)` a little below it. If the ridge is at most as long as the diagonal and has more than
√3/2 of its length, and the last vertex is close to `-f` and displaced mostly toward `f`, then the solid is Rupert. For a ridge as long as the diagonal (`r = 1`), the
condition for the displacement is only `|a| < b`. For shorter ridges `b - |a|` must be larger than `1 / r - 1`.

Why: Suppose that it is not locally Rupert. Then in each quadrilateral outline two opposite corners are above the two others (`QuadrilateralOutlineAlternates`). Look at the
outlines with the corners `±f`, one end of the base diagonal, and the opposite end of the ridge, and at those with `±f`, the last vertex and one end of the ridge. In the limits of these
views, the inequalities say that `e` and `f` are perpendicular, that `g` is almost perpendicular to both, that `f` is not much longer than `e`, and that the roof is high: `⟪g, g⟫` is
at least `r (b + 1) ⟪e, e⟫ + ⟪f, f⟫`, so it is larger than `⟪e, e⟫ + ⟪f, f⟫`. So the section through the ridge and the base diagonal `e` is large. It contains a parallelogram with
the ridge as one side. The shadow along `g` is a tetragon with the diagonals of the base. It fits in the parallelogram (`ParallelogramSectionIsRupert`), if it is turned by the
right angle `t`: For `⟪e, e⟫ = 1` take `sin² t = (1 + ⟪f, f⟫) / 4`. Then both half diagonals have at most the height `sin t`, less than half the height of the roof. This is
`(1 - ⟪f, f⟫)² ≥ 0`. The bound √3/2 is `cos t` for a very short diagonal `f`. -/
def RoofIsRupert : Prop :=
  ∀ (e f g : ℝ³) (r a b d : ℝ), LinearIndependent ℝ ![e, f, g] → √3 / 2 < r → r ≤ 1 → 1 < r * (b - |a| + 1) → 0 < d → d * (b + 1) ≤ 1 →
    IsRupert (Finset.univ.image (roof e f g r a b d))

end ParallelogramSection

section CopiesWithContacts

open scoped RealInnerProductSpace

/-- **A passage with contacts in a triangle.** Let `g V` be a congruent copy of the solid `V`. The isometry `g` can be a rotation or a reflection, with any translation. Let `p₀`, `p₁`, `p₂` be three points of the solid that
are not on a line. If each vertex of the copy is in the triangle `p₀ p₁ p₂` or strictly inside the shadow of `V` along `w`, then `V` is Rupert. For example, `p₀`, `p₁`, `p₂` are three
vertices of both `V` and `g V`. It does not matter which vertices of `V` the isometry maps to them.

Why: Change the view a little, to general position. The plane through a corner of the triangle that contains the line of sight and is parallel to the direction in which the triangle descends
fastest meets the opposite side, for one of the corners, say `m`. Rotate the solid a little about the opposite side `a b`. On the screen, `a` and `b` do not move, and `m` moves into the
triangle or out of it, depending on the sense of the rotation. Take the good sense, and make the shadow of `a b` shorter by a much smaller rotation, as for a segment. A still smaller translation moves
`a` and `b` into the triangle. -/
def CopyWithContactsInATriangleIsRupert : Prop :=
  ∀ (V : Finset ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ∀ g : ℝ³ → ℝ³, Isometry g → ∀ w p₀ p₁ p₂ : ℝ³,
    p₀ ∈ convexHull ℝ (V : Set ℝ³) → p₁ ∈ convexHull ℝ (V : Set ℝ³) → p₂ ∈ convexHull ℝ (V : Set ℝ³) → ¬ Collinear ℝ {p₀, p₁, p₂} →
    (∀ x ∈ V, g x ∈ convexHull ℝ {p₀, p₁, p₂} ∨ ∃ t : ℝ, g x + t • w ∈ interior (convexHull ℝ (V : Set ℝ³))) → IsRupert V

/-- **A passage with three contacts on the screen.** `T V` is a congruent copy of the solid `V`, for example a mirror image or `V` itself. Look at the solid along `u` and at the copy along `w`, where `u` and `w` have the same length. Let `c₀ c₁ c₂` be a
triangle of the solid, and `s₀ s₁ s₂` a triangle in space, such that the shadows of the two triangles are congruent (the three equations). Move the shadow of the copy so that each `sᵢ` is seen at the place of `cᵢ`. If each vertex of the copy is in the
triangle `s₀ s₁ s₂` or then strictly inside the shadow of `V`, and if the depths of the two triangles are independent (`≠`), then `V` is Rupert.

In `CopyWithContactsInATriangleIsRupert` the points `cᵢ` and `sᵢ` have the same place in space. Here they only have the same place on the screen. The two triangles do not have to be congruent.

Why: Turn the copy a little about an axis parallel to the screen, tilt the view of the solid a little, and move the copy a little. To first order, a contact moves on the screen by a vector times its depth in the copy, minus a vector times its depth in the solid,
plus a translation. Since the depths are independent, one can choose these three vectors so that each of the three contacts moves in any given direction, for example into the interior. All other vertices stay strictly inside. -/
def CopyWithContactsOnTheScreenIsRupert : Prop :=
  ∀ (V : Finset ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ∀ T : ℝ³ → ℝ³, Isometry T → ∀ u w c₀ c₁ c₂ s₀ s₁ s₂ : ℝ³, ⟪w, w⟫ = ⟪u, u⟫ →
    c₀ ∈ convexHull ℝ (V : Set ℝ³) → c₁ ∈ convexHull ℝ (V : Set ℝ³) → c₂ ∈ convexHull ℝ (V : Set ℝ³) →
    ⟪u, u⟫ * ⟪c₁ - c₀, c₁ - c₀⟫ - ⟪u, c₁ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₁ - s₀, s₁ - s₀⟫ - ⟪w, s₁ - s₀⟫ ^ 2 →
    ⟪u, u⟫ * ⟪c₁ - c₀, c₂ - c₀⟫ - ⟪u, c₁ - c₀⟫ * ⟪u, c₂ - c₀⟫ = ⟪u, u⟫ * ⟪s₁ - s₀, s₂ - s₀⟫ - ⟪w, s₁ - s₀⟫ * ⟪w, s₂ - s₀⟫ →
    ⟪u, u⟫ * ⟪c₂ - c₀, c₂ - c₀⟫ - ⟪u, c₂ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₂ - s₀, s₂ - s₀⟫ - ⟪w, s₂ - s₀⟫ ^ 2 →
    ⟪u, c₁ - c₀⟫ * ⟪w, s₂ - s₀⟫ ≠ ⟪u, c₂ - c₀⟫ * ⟪w, s₁ - s₀⟫ →
    (∀ x ∈ V, T x ∈ convexHull ℝ {s₀, s₁, s₂} ∨ ∃ l m k : ℝ, T x = s₀ + l • (s₁ - s₀) + m • (s₂ - s₀) + k • w ∧
      ∃ t : ℝ, c₀ + l • (c₁ - c₀) + m • (c₂ - c₀) + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) → IsRupert V

/-- **A chord and two further vertices.** Let `M` be the middle of a chord with the ends `M + C` and `M - C`, and let `M + t` and `M + a` be two more vertices, such that `C`, `t`, `a` are linearly
independent. Project `C` to the plane spanned by `t` and `a`. Suppose that the foot is `d • (r • t + a)` with `0 < r` and `d ≠ 0`. Write each remaining vertex as
`M + l • t + m • (r • t + a) + j • C`. If `-r (1 - |j|) < l < 1 - |j|` for all of them, then the solid is Rupert. There is no condition on `m`.

Why: Look along `r • t + a`. Then the four vertices are the corners of a quadrilateral, and `M` is on both diagonals. The inequalities say that all remaining vertices are strictly inside. Reflect the solid in
the plane through `M + t`, `M + a` and `M`. This exchanges `j` and `-j`, so the remaining vertices of the copy are strictly inside, too. The ends of the chord go
exactly to each other's place on the screen. Tilt the view a little towards `C` or `-C`, depending on the sign of `d`. Then the chord of the copy looks shorter than the chord of the solid, and only the contacts
`M + t` and `M + a` are left (`CopyWithContactsOnAnySegmentIsRupert`). If `d = 0`, the reflection only exchanges the ends of the chord, and these contacts stay. -/
def ChordAndTwoVerticesIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (M t a C : ℝ³) (r d : ℝ), LinearIndependent ℝ ![C, t, a] → 0 < r → d ≠ 0 →
    ⟪C - d • (r • t + a), t⟫ = 0 → ⟪C - d • (r • t + a), a⟫ = 0 → M + t ∈ V → M + a ∈ V → M + C ∈ V → M - C ∈ V →
    (∀ x ∈ V, x = M + t ∨ x = M + a ∨ x = M + C ∨ x = M - C ∨
      ∃ l m j : ℝ, x = M + l • t + m • (r • t + a) + j • C ∧ -r * (1 - |j|) < l ∧ l < 1 - |j|) → IsRupert V

/-- **One moved vertex in the family of the Septopert.** The solid has the vertices `0`, `p 0`, `p 1`, `p 2`, and three more vertices with the coordinates `(Z, X, X)`, `(x, z, x)`, `(x, x, z)` in the basis
`p 0`, `p 1`, `p 2`. The reflection that exchanges `p 0` and `p 1` fixes `0` and `p 2`. (For this, `p 0` and `p 1` have the same length and the same angle with `p 2`.) If `1 / 2 < x < 1`,
`0 < z < x`, `0 < Z < X < 1` and `(X, Z) ≠ (x, z)`, then the solid is Rupert.

If the three vectors `p i` have equal lengths and equal angles and `(X, Z) = (x, z)`, then this is `symmetricSeptopert (x, z, m)`. Some of these solids are Noperts, for example the Septopert. So the condition
`(X, Z) ≠ (x, z)` is necessary. For these Noperts, the theorem is about the vertex opposite `p 0`: Move it in the plane through `0`, `p 0` and `p 1 + p 2`, and keep the other six. Then
the solid is Rupert, no matter how small the move is, and also for large moves in the given bounds.

Why: Reflect the solid such that `p 0` and `p 1` are exchanged. The solid and the copy have the vertices `0`, `p 0`, `p 1`, `p 2` and `(x, x, z)` in common. Look nearly along `p 0`, such that `p 0` is seen
on the diagonal from `0` to `p 1 + p 2`, close to `0`. On the diagonal there is also the vertex `(Z, X, X)` of the solid, and `(z, x, x)` of the copy. They have different places. If the vertex of the solid is
farther out, then the shadow of the solid contains the quadrilateral of `0`, `p 1`, this vertex and `p 2`, and all vertices of the copy except `0`, `p 1`, `p 2` are strictly inside. So
`CopyWithContactsInATriangleIsRupert` applies. If the vertex of the copy is farther out, exchange the solid and the copy. -/
def MovedVertexInSeptopertFamilyIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (x z X Z : ℝ), LinearIndependent ℝ p → ‖p 0‖ = ‖p 1‖ → ⟪p 0, p 2⟫ = ⟪p 1, p 2⟫ →
    1 / 2 < x → x < 1 → 0 < z → z < x → 0 < Z → Z < X → X < 1 → (X, Z) ≠ (x, z) →
    IsRupert {0, p 0, p 1, p 2, Z • p 0 + X • p 1 + X • p 2, x • p 0 + z • p 1 + x • p 2, x • p 0 + x • p 1 + z • p 2}

end CopiesWithContacts

section MidpointPolygon

/-! ## The polygon of the midpoints -/

open scoped RealInnerProductSpace

/-- **A passage can be tested with the points on the way.** The points `P i` move to the points `Q i` on straight lines. Stop each one somewhere before the end, at the point `M i`. For example, take all the midpoints. If each end point `Q i`
is strictly inside the convex hull of the points `M j`, then each `Q i` is also strictly inside the convex hull of the starting points `P j`. This is true in each dimension.

Use: `P i` and `Q i` are the pictures of the vertex `i` in the two poses of a passage. For a small motion, `P i` and `Q i` are close together, and both depend on the motion to first order. If the motion is made symmetrically, then the
midpoints change only to second order. So their polygon is easier to control than the polygon of the points `P i`.

Why: Suppose that some `M i` is outside the convex hull of the points `P j`. Then there is a direction in which it is farther than all the `P j`. Take the farthest `M i` in this direction. It is farther than `P i`, so the point `i` moves
forward, and `Q i` is even farther than `M i`. But then `Q i` is not in the convex hull of the points `M j`. So the convex hull of the `M j` is contained in the one of the `P j`. -/
def EndsInsideTheMidpointsAreInside : Prop :=
  ∀ (n d : ℕ) (P Q : Fin n → Fin d → ℝ) (t : Fin n → ℝ), (∀ i, 0 ≤ t i ∧ t i < 1) →
    (∀ i, Q i ∈ interior (convexHull ℝ (Set.range fun j => P j + t j • (Q j - P j)))) →
    ∀ i, Q i ∈ interior (convexHull ℝ (Set.range P))

/-- **A passage certificate with the polygon of the midpoints.** Take the points `Y i` of a solid, an isometry `J` of the space (for example the reflection in a plane), and a permutation `σ` of the labels. Let `E i` be the midpoint of `Y i`
and `J (Y (σ i))`, and let `O i = Y i - E i`. If `J` is a symmetry of the solid, and `σ` is the inverse of the permutation it makes, then `O = 0`. So `O` says how far the solid is from this symmetry. Take also any two vectors `p 0`, `p 1` for
the axes of the screen, any skew-symmetric linear map `S` (that is, `⟪x, S x⟫ = 0`), and any shift `b` of the screen. If the points with the coordinates `⟪p k, E i - S (O i)⟫ + (⟪p k, S (E i) - O i⟫ + b k)` are strictly inside the convex
hull of the points `⟪p k, E j - S (O j)⟫`, then the solid is Rupert.

No square roots are needed, and no equation is left to check: `p 0` and `p 1` do not have to be perpendicular or of length 1. If `O` and `S` and `b` are multiplied by a small number `s`, then the polygon changes only by a multiple of `s ^ 2`,
and the second summand is exactly proportional to `s`.

Why: Let the first screen show the point `y` at `⟪p k, y - S y⟫ - b k`, and let the second one show the solid after `J`, with `y` at `⟪p k, y + S y⟫ + b k`. The two screens are distorted in the same way, since `1 - S` and `1 + S` differ by a
rotation. So this is a passage as in `PassageWithSkewAxesIsRupert`, if the second picture is strictly inside the first one. The points of the hypothesis are the midpoints of corresponding points, and the points of the second picture. Now use
`EndsInsideTheMidpointsAreInside`. -/
def PassageWithMidpointsIsRupert : Prop :=
  ∀ (n : ℕ) (Y : Fin n → ℝ³) (J : ℝ³ ≃ᵃⁱ[ℝ] ℝ³) (σ : Equiv.Perm (Fin n)) (p : Fin 2 → ℝ³) (S : ℝ³ →ₗ[ℝ] ℝ³) (b : Fin 2 → ℝ), (∀ x, ⟪x, S x⟫ = 0) →
    let E := fun i => (1 / 2 : ℝ) • (Y i + J (Y (σ i)))
    let O := fun i => (1 / 2 : ℝ) • (Y i - J (Y (σ i)))
    (∀ i, (fun k => ⟪p k, E i - S (O i)⟫ + (⟪p k, S (E i) - O i⟫ + b k)) ∈ interior (convexHull ℝ (Set.range fun j k => ⟪p k, E j - S (O j)⟫))) →
    IsRupert (Finset.univ.image Y)

end MidpointPolygon

section EdgeTest

/-- **Moving one vertex: It is enough to test the edges.** `E` is the space of the solid and `F` is the screen, of any finite dimension. `S` is a finite set of fixed vertices, and `P`, `Q` are linear maps to the screen (the inner and the outer projection). The points
`T a` are positions of one more vertex, and `o a` is the translation of the inner copy that goes with `T a`. The assumption is about the segments: For all `a`, `b` and `r` in `[0, 1]`, put `T' = (1 - r) T a + r T b` and `o' = (1 - r) o a + r o b`. Then `P s + o'` is strictly inside
the outer shadow `convexHull (Q (S + T'))` for every vertex `s` of `S + T'`. The conclusion is the same statement for every convex combination `T' = ∑ a, w a T a` with `o' = ∑ a, w a o a`.

Why: Fix a vertex and a direction on the screen. The distance of the inner vertex from the supporting line of the outer shadow is the maximum of two affine functions of the weights (the fixed vertices and the moving one), and this is positive on the whole simplex if it is positive on
its edges. -/
def EdgeTestForOneMovingVertex : Prop :=
  ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ι : Type) [Fintype ι] (S : Finset E) (P Q : E →ₗ[ℝ] F) (T : ι → E) (o : ι → F),
    (∀ a b : ι, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ s ∈ insert ((1 - r) • T a + r • T b) S,
      P s + ((1 - r) • o a + r • o b) ∈ interior (convexHull ℝ (Q '' (insert ((1 - r) • T a + r • T b) S : Finset E)))) →
    ∀ w : ι → ℝ, (∀ a, 0 ≤ w a) → ∑ a, w a = 1 → ∀ s ∈ insert (∑ a, w a • T a) S,
      P s + ∑ a, w a • o a ∈ interior (convexHull ℝ (Q '' (insert (∑ a, w a • T a) S : Finset E)))

/-- **Moving one vertex: the passages.** As `EdgeTestForOneMovingVertex`, in space: `A` and `B` are the rotations of the inner and the outer copy, the screen is the `xy`-plane, and `proj_xy` drops the third coordinate. If the assumption of the edge test holds, then the solid with
the vertices `S` and `T'` is Rupert for every `T'` in the convex hull of the points `T a`. -/
def EdgeTestForOneMovingVertexRupert : Prop :=
  ∀ (ι : Type) [Fintype ι] (S : Finset ℝ³) (A B : Matrix (Fin 3) (Fin 3) ℝ), A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (T : ι → ℝ³) (o : ι → EuclideanSpace ℝ (Fin 2)),
    (∀ a b : ι, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ s ∈ insert ((1 - r) • T a + r • T b) S,
      ((1 - r) • o a + r • o b) + proj_xy (A.toEuclideanLin s) ∈ interior (convexHull ℝ ((fun p => proj_xy (B.toEuclideanLin p)) '' (insert ((1 - r) • T a + r • T b) S : Finset ℝ³)))) →
    ∀ T' ∈ convexHull ℝ (Set.range T), IsRupert (insert T' S)

end EdgeTest

section OppositeTilts

open scoped RealInnerProductSpace

open Matrix

/-! ## Two copies with one common corner and opposite tilts -/

/-- **A passage with one contact point.** Look at the solid with the screen `P`, and at a copy `g V` of it (`g` an isometry, a rotation or a reflection) with the screen `Q`, shifted by `b`. The
screens have the same row products. If each point
of the inner copy is in the interior of the outer shadow or at one common point `s` of the closed outer shadow, then the solid is Rupert.

Why: Move the inner copy a little towards an interior point. No outline is needed, and the number of points is arbitrary. -/
def TwoScreensWithOneContactPointGivePassage : Prop :=
  ∀ (V : Finset ℝ³) (P Q : Matrix (Fin 2) (Fin 3) ℝ), P * Pᵀ = Q * Qᵀ → ∀ g : ℝ³ → ℝ³, Isometry g → ∀ b s : Fin 2 → ℝ,
    s ∈ convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)) → (interior (convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)))).Nonempty →
    (∀ x ∈ V, Q *ᵥ (g x).ofLp + b ∈ interior (convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³))) ∨ Q *ᵥ (g x).ofLp + b = s) →
    IsRupert V

/-- **Opposite tilts.** The same for the screens `H - d nᵀ` and `H + d nᵀ`, where `H n = 0`.

Why: Both have the row products `H Hᵀ + |n|² d dᵀ`. -/
def OppositeTiltsOneContactPassage : Prop :=
  ∀ (V : Finset ℝ³) (H : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ) (d : Fin 2 → ℝ), H *ᵥ n = 0 → ∀ g : ℝ³ → ℝ³, Isometry g → ∀ b s : Fin 2 → ℝ,
    let K := convexHull ℝ ((fun y : ℝ³ => (H - vecMulVec d n) *ᵥ y.ofLp) '' (V : Set ℝ³))
    s ∈ K → (interior K).Nonempty → (∀ x ∈ V, (H + vecMulVec d n) *ᵥ (g x).ofLp + b ∈ interior K ∨ (H + vecMulVec d n) *ᵥ (g x).ofLp + b = s) →
    IsRupert V

end OppositeTilts

section TriangleViews

open scoped RealInnerProductSpace

/-! ## A larger triangle against a view along a line -/

/-- **A passage onto a larger triangle.** Look at a finite solid with inner points along the line through two points `a` and `e`, and suppose
that all vertices are seen inside of one triangle: the one seen at `a`, `c`, `d`. So every vertex is `a + ξ (e - a) + α (c - a) + β (d - a)`
with `0 ≤ α`, `0 ≤ β` and `α + β ≤ 1`, where `ξ` is its position along the line. Suppose that the solid contains three points `o`, `y`, `z`,
and that the map of the triangle `acd` onto the triangle `oyz` (`a` to `o`, `c` to `y`, `d` to `z`) makes every segment longer. (These are
the last two hypotheses: with `U = y - o`, `V = z - o`, `h = c - a`, `k = d - a`, the form `|α U + β V|² - |α h + β k|²` is positive
definite.) Then the solid is Rupert.

For example, a triangular prism of height `20` over a triangle with two sides of length `1`: along a side of the prism it is seen as that
small triangle, and the prism contains a longer triangle.

Why: The affine map which forgets the position along the line and takes `acd` onto `oyz` maps the solid into itself. Its image is a flat
piece of the solid, and it is larger than the shadow of the solid on the plane `acd`. That gives a passage. -/
def SolidsWithTriangleLargerThanViewRupert : Prop :=
  ∀ (V : Finset ℝ³) (a e c d o y z : ℝ³),
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → LinearIndependent ℝ ![e - a, c - a, d - a] →
    o ∈ convexHull ℝ (V : Set ℝ³) → y ∈ convexHull ℝ (V : Set ℝ³) → z ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ v ∈ V, ∃ ξ α β : ℝ, v = a + ξ • (e - a) + α • (c - a) + β • (d - a) ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1) →
    ‖c - a‖ ^ 2 < ‖y - o‖ ^ 2 →
    (⟪y - o, z - o⟫ - ⟪c - a, d - a⟫) ^ 2 < (‖y - o‖ ^ 2 - ‖c - a‖ ^ 2) * (‖z - o‖ ^ 2 - ‖d - a‖ ^ 2) → IsRupert V

end TriangleViews

end MinimalityExtra
