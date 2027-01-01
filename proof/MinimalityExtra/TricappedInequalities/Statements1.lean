module

public import MinimalityExtra

/-!
# Statements about tetrahedra with three capped faces (type 30), part 1 of 2

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* The view perpendicular to a plane through vertices
* Caps near a hub
* Views of a tetrahedron with three caps in which the hub is in front
* Views next to an edge at the hub
* A face at the hub that is parallel to an edge of the base
* The level of a corner of the base
* Two paths in the plane of the base
* Views in the plane of the face `025`
* Four views of a tetrahedron with three caps, with two free coefficients
* One outer face close to the hub
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-! ## The view perpendicular to a plane through vertices -/

/-- **A symmetric tetrahedron with three capped faces is locally Rupert.** The solid has a symmetry `g` that
moves some vertex. The combinatorial structure has six symmetries. Three of them can only be mirrors with
three vertices in them (`MirrorWithThreeVerticesLocally`), and two of them are third turns
(`ThirdTurnLocally`). So a nopert of this type has no symmetry at all. -/
def SymmetricTricappedTetrahedronLocally : Prop :=
  ∀ (V : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), IsTricappedTetrahedron V → (∀ v ∈ V, g v ∈ V) →
    (∃ v ∈ V, g v ≠ v) → IsLocallyRupert V

section TricappedNoperts

/-! ## Caps near a hub

Let `0123` be a tetrahedron with caps `4`, `5`, `6` on its three faces at the vertex `0`, the *hub*. The face `123` is the *base*. A cap
is a vertex of degree 3. -/

open scoped RealInnerProductSpace EuclideanGeometry

/-- **A cap that is farther away than its neighbor.** Let `cpq` be a face of a solid, in the plane `k = 0`. Let `r` be a point below this
face that is on the planes of the faces beyond the edges `cp` and `cq`. For example, `c` is a vertex with exactly three neighbors `p`, `q`, `r`.
Let `f = 0` be a supporting plane at the edge `pq` that does not contain `c`. If `c` is farther from this plane than `r`, then the solid
has a triangular shadow with the corners `c`, `p`, `q`, and it is locally Rupert.

Why: The line from `c` through `r` comes nearer to the plane `f = 0` and meets it in a point `w`. So the solid lies in the tetrahedron `cpqw`
(`FaceSidePlanesMeetHasTriangularShadow`). -/
def FartherCapHasTriangularShadow : Prop :=
  ∀ (V : Finset ℝ³) (c p q r : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ), AreSidePlanes V c p q f g h →
    k c = 0 → k p = 0 → k q = 0 → (∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → k v < 0) →
    g r = 0 → h r = 0 → k r < 0 → f c < f r → HasTriangularShadow V

open scoped EuclideanGeometry

/-- **Outlines that a tetrahedron with three caps must have.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`.
Suppose that it is not locally Rupert.
* For each of the corners `1`, `2`, `3` of the base there is a view in which the five neighbors of this corner are the outline. (The corner itself
  is hidden, and the last cap is in front.)
* There is a view in which the six neighbors of the hub `0` are the outline, with one possible exception: The three faces `124`, `235`, `136` at the base are perpendicular
  to the base `123`, and no angle of the base is obtuse.

Why: Suppose that a view of the first kind does not exist, for the corner `3`. Look along a direction that moves from `x 1 - x 3` to `x 2 - x 3`. Every face changes only once
between visible and hidden, and somewhere on the way the shadow is the triangle `012` or `124` (`TriangularShadowLocally`). For the second kind, look
from the base toward the hub. Each of the three faces `124`, `235`, `136` is visible from two corners of the base. If they are never visible together, then there is a view in which
all three are hidden, and the shadow is the triangle `123`, or there is a view in which all three are seen from the side. In this case tilt the view, so that only one of
the three caps comes out behind its side of the triangle. This view is unimodal, unless the opposite corner of the base is not higher than the others. So
all three corners have the same height. -/
def OutlinesOfTricappedNoperts : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    (∃ u, HasOutline x u ![2, 3, 6, 0, 4]) ∧ (∃ u, HasOutline x u ![1, 3, 5, 0, 4]) ∧ (∃ u, HasOutline x u ![1, 2, 5, 0, 6]) ∧
    ((∃ u, HasOutline x u ![1, 4, 2, 5, 3, 6]) ∨
      (∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal x {1, 2, 3} m → IsOuterNormal x t m' → ⟪m, m'⟫ = 0) ∧
        ∠ (x 2) (x 1) (x 3) ≤ Real.pi / 2 ∧ ∠ (x 1) (x 2) (x 3) ≤ Real.pi / 2 ∧ ∠ (x 1) (x 3) (x 2) ≤ Real.pi / 2)

/-- **The view perpendicular to the plane `012`, for a tetrahedron with three caps.** The labels are those of `OutlinesOfTricappedNoperts`: The hub is `0`, and the
caps `5` and `6` are on `023` and `013`. Look perpendicular to the plane through the hub and the corners `1` and `2` of the base. Suppose that the outline is the pentagon
`1 2 5 0 6` around the corner `3`, that `5` and `6` are not on different sides of the plane, and that the foot of `0` on the line `12` is between the feet of `6` and `5`.
If the solid is not locally Rupert, one of the angles `216` and `125` is not acute.

Why: If both are acute, the feet on `12` are in the order `1 6 0 5 2`. Tilt the view a little about `12`, so that `0` moves to the side of `5` and `6`. Then turn the
solid about the line `12`. All three move into the shadow. The proof uses only the outline, not the faces. Other names of the corners of the base give the other two pentagons. -/
def TricappedNopertsHaveAWideAngleAtASide : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³), ¬ IsLocallyRupert (Finset.univ.image x) → ⟪u, x 1 - x 0⟫ = 0 → ⟪u, x 2 - x 0⟫ = 0 →
    HasOutline x u ![1, 2, 5, 0, 6] → 0 ≤ ⟪u, x 5 - x 0⟫ * ⟪u, x 6 - x 0⟫ →
    0 < ⟪x 2 - x 1, x 0 - x 6⟫ → 0 < ⟪x 2 - x 1, x 5 - x 0⟫ →
    Real.pi / 2 ≤ EuclideanGeometry.angle (x 2) (x 1) (x 6) ∨ Real.pi / 2 ≤ EuclideanGeometry.angle (x 1) (x 2) (x 5)

/-- **A turn about a side of the base.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Let `ab` be a side of the base `123`, and `c` the
third corner. Let `k` be the cap on `0ab`, `p` the cap on `0bc` and `q` the cap on `0ac`. Let `f` be the foot of the hub on the line `ab`. Suppose that
* the angle `0fc` is acute (so the foot of the hub on the plane of the base is on the inner side of `ab`);
* the angles `bac`, `abc`, `baq`, `abp` are acute;
* the angle `0fk` is at most 90 degrees, or the angles `bak` and `abk` are acute.

Then the solid is locally Rupert. Nothing is assumed about the outline of a view.

Why: Look perpendicular to the plane `0ab`, from the side of `k`, and tilt the view a little about `ab` so that the hub gets lower than `ab`. The line `ab` is level, `k` is above it, and all others
are below. If the hub or `k` follows after `a` or `b` on the outline, then this view, or one next to it, is unimodal or is a triangle. For this one needs that
`c` is not a peak between its two caps (`OneOfTwoCapsIsHigher`). Otherwise the next corners after `a` and `b` are among `c`, `p`, `q`, and the outline is convex. So the
feet of all its corners are between `a` and `b`, and the solid can turn about `ab` (`OppositeQuadrantsAtDiagonalLocally`). -/
def TricappedWithAcuteAnglesAtSideLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ∀ s ∈ ({(1, 2, 3, 4, 5, 6), (2, 3, 1, 5, 6, 4), (1, 3, 2, 6, 5, 4)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (a, b, c, k, p, q) := s
      ∀ f ∈ line[ℝ, x a, x b], ⟪x b - x a, x 0 - f⟫ = 0 → ∠ (x 0) f (x c) < Real.pi / 2 →
        ∠ (x b) (x a) (x c) < Real.pi / 2 → ∠ (x a) (x b) (x c) < Real.pi / 2 →
        ∠ (x b) (x a) (x q) < Real.pi / 2 → ∠ (x a) (x b) (x p) < Real.pi / 2 →
        ∠ (x 0) f (x k) ≤ Real.pi / 2 ∨ ∠ (x b) (x a) (x k) < Real.pi / 2 ∧ ∠ (x a) (x b) (x k) < Real.pi / 2 →
        IsLocallyRupert (Finset.univ.image x)

/-- **Three faces perpendicular to the base.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. If the faces `124`, `235` and `136` are perpendicular to
the base `123`, then the solid is locally Rupert. (This is the exceptional case in `OutlinesOfTricappedNoperts`.)

Why: Every triangle has a side with acute angles at both ends. The foot of the hub on the plane of the base is inside the base, and the feet of the caps are inside its
sides. So `TricappedWithAcuteAnglesAtSideLocally` can be used. -/
def TricappedWithPerpendicularFacesLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal x {1, 2, 3} m → IsOuterNormal x t m' → ⟪m, m'⟫ = 0) →
    IsLocallyRupert (Finset.univ.image x)

end TricappedNoperts

section OuterFaces

open scoped RealInnerProductSpace EuclideanGeometry in
/-- **The caps of a tetrahedron with three caps are ranked.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Suppose that it is not locally Rupert.
Each cap covers a face with two edges from the hub `0` to corners of the base `123`. The *value* of the cap is the scalar product of these two edges.

Let `a` be a corner of the base, let `b` and `c` be the other two corners, let `p` be the cap on `0ab` and `q` the cap on `0ac`. Across the base there is the *outer face* `bco`, where `o` is
the third cap. There are two views at `a`: Look along the line in which the plane of one of the faces `0ap` and `0aq` meets the plane of the base, from the side from which the other one of these
faces is visible. Then:

* The three values are different.
* The outer face is hidden in the view along the plane of `0ap` if and only if `p` has a larger value than `q`. So it is hidden in exactly one of the two views, and these comparisons at the
  three corners rank the caps, without a tie and without a cycle.
* Suppose that `p` has a larger value than `q`. This says that `a` is on the side of `b` of the plane through the hub that is perpendicular to `bc`. Then the cap `o` is on the side of `c`, or in
  this plane. If it is in the plane, then the angles `0ob` and `0oc` are not acute.

For example, if the hub is the origin, the base has the corners `(5,0,0)`, `(0,5,0)`, `(0,0,5)`, and the caps are `(2,2,-1)`, `(-1,2,2)`, `(2,-1,2)`, then the outer faces are hidden in all six
views, and the three values are equal. So this solid is locally Rupert. An octahedron with a capped face does not have these ten faces, since no vertex belongs to six of them.

Why: Look along a direction in the plane of the base, and tilt the view a little, so that one corner of the base is hidden. Then the outline consists of the other two corners, the hub, and the
caps that are beyond the sides at the hub. Suppose that there is only one such cap. If the outline is not unimodal, then its four corners alternate in height, and only one of the two
orders is possible. If there are two such caps, then both must be higher than the hub, where the hidden corner is in front. Otherwise the view is unimodal. In the limit this gives inequalities that
are linear in the scalar products of the edges at the hub. Suppose that the outer face at `a` is hidden in the view along `0ap`. Take the direction in which the hub, `c` and the cap `p` are in a
line, with `b` hidden, and the direction in which the hub, `b` and the cap `o` are in a line, with `a` hidden (or the direction of `ab`, if this comes first). The first one gives three
inequalities, and the second one gives one. A combination of these four with positive weights says that `p` has a larger value than `q`. For the last part, look along the side `bc`, and tilt the
view so that `c` is hidden. -/
def OuterFacesOfTricappedNoperts : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ s ∈ ({(1, 2, 3, 4, 5, 6), (1, 3, 2, 6, 5, 4), (2, 3, 1, 5, 6, 4), (2, 1, 3, 4, 6, 5), (3, 1, 2, 6, 4, 5), (3, 2, 1, 5, 4, 6)} :
        Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (a, b, c, p, o, q) := s
      let m := fun u v => ⟪x u - x 0, x v - x 0⟫
      m a b ≠ m a c ∧
      (IsHiddenAlong x {0, a, p} {1, 2, 3} {0, a, q} {b, c, o} ↔ m a c < m a b) ∧
      (m a c < m a b → 0 ≤ ⟪x o - x 0, x c - x b⟫ ∧
        (⟪x o - x 0, x c - x b⟫ = 0 → Real.pi / 2 ≤ ∠ (x 0) (x o) (x b) ∧ Real.pi / 2 ≤ ∠ (x 0) (x o) (x c)))

end OuterFaces

section HubInFront

/-! ## Views of a tetrahedron with three caps in which the hub is in front

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. We look
from the side where the base is hidden. The height of a vertex is its scalar product with the direction `u` to the observer. The solid has many symmetries: every permutation of `1`, `2`, `3`, with the
corresponding permutation of the caps, gives a solid of the same kind. So each statement is true for six numberings. -/

open scoped RealInnerProductSpace

/-- The faces in `A` are visible for an observer in the direction `u`, and those in `B` are hidden. -/
def ShowsFaces (x : Fin 7 → ℝ³) (u : ℝ³) (A B : Finset (Finset (Fin 7))) : Prop :=
  (∀ t ∈ A, ∃ m, IsOuterNormal x t m ∧ 0 < ⟪m, u⟫) ∧ ∀ t ∈ B, ∃ m, IsOuterNormal x t m ∧ ⟪m, u⟫ < 0

/-- **Heights next to a low cap.** The base is hidden.
* If a cap is not higher than its two neighbors in the base, then the third corner of the base is higher than the cap. (The two faces with the hub and the cap are visible, the outer face is hidden.)
* It is impossible that two caps are both not higher than any corner of the base.
* If the cap `4` is not higher than the cap `6`, and `6` is not higher than the corner `3`, then the corner `1` between the two caps is lower than `6`.

Every such solid has these properties, also if it is locally Rupert.

Why: Write a cap as a combination of the hub and the corners of the base. The height of the hub can be eliminated, since the direction `u` goes from a point of the base plane to the hub. The result is a linear
equation for the heights of the cap and of the three corners, with a positive constant `⟪u, u⟫`. Only the coefficient of the opposite corner is negative. This is the first part. If two caps are low, we have two such
equations. Their product contradicts the convexity at the edge between the two caps. The third part follows from the other two. -/
def HeightsNextToALowCap : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (ShowsFaces x u {{0, 1, 6}, {0, 3, 6}} {{1, 2, 3}, {1, 3, 6}} → ⟪u, x 6⟫ ≤ ⟪u, x 1⟫ → ⟪u, x 6⟫ ≤ ⟪u, x 3⟫ → ⟪u, x 6⟫ < ⟪u, x 2⟫) ∧
    (ShowsFaces x u {{0, 1, 4}, {0, 2, 4}, {0, 1, 6}, {0, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {1, 3, 6}} →
      ¬ (∀ c ∈ ({4, 6} : Finset (Fin 7)), ∀ a ∈ ({1, 2, 3} : Finset (Fin 7)), ⟪u, x c⟫ ≤ ⟪u, x a⟫) ∧
      (⟪u, x 4⟫ ≤ ⟪u, x 6⟫ → ⟪u, x 6⟫ ≤ ⟪u, x 3⟫ → ⟪u, x 1⟫ < ⟪u, x 6⟫))

/-- **Three comparisons of heights decide a hexagon.** All six faces at the hub are visible, and the other four are hidden. So the outline is the hexagon `2, 4, 1, 6, 3, 5`. Suppose that the cap `6` is higher than the
cap `4`, and lower than its neighbor `3` and the cap `5`. If the solid is not locally Rupert, then

* the corners `1` and `2` are lower than `4`. So `2`, `4`, `1` are lower than `6`, and `3`, `5` are higher.
* On the screen, `6` is not a farthest corner from the line through `2` and `5`: One of its neighbors `1` and `3` is farther. (`g` is a linear function on the screen that is constant on this line.)

In other words, the solid is locally Rupert if we have the three comparisons, and `1` and `3` are not farther than `6` from the line through `2` and `5`.

Why: By `HeightsNextToALowCap`, `1` is lower than `6`. The outline is not unimodal, so there are two separate peaks. If `4` is not a peak, then `2` is one, and `5` is lower than its neighbors `2` and `3`. But then `1` is higher
than `5`. So `4` is a peak. For the second part, the level of `6` meets the outline only in `6` and in the opposite side (`LevelLineOfRimLocally`). -/
def ThreeHeightsOfAHexagon : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    ShowsFaces x u {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} →
    ⟪u, x 4⟫ < ⟪u, x 6⟫ → ⟪u, x 6⟫ < ⟪u, x 3⟫ → ⟪u, x 6⟫ < ⟪u, x 5⟫ →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    (⟪u, x 1⟫ < ⟪u, x 4⟫ ∧ ⟪u, x 2⟫ < ⟪u, x 4⟫) ∧
    ∀ g : ℝ³, ⟪g, u⟫ = 0 → ⟪g, x 5⟫ = ⟪g, x 2⟫ → ⟪g, x 2⟫ < ⟪g, x 6⟫ → ⟪g, x 6⟫ < ⟪g, x 1⟫ ∨ ⟪g, x 6⟫ < ⟪g, x 3⟫

/-- The view along `u` in which the hub and the cap `6` are inside the outline `2, 4, 1, 3, 5`, and the corner `3` is lower than the cap `5` and higher than the cap `4`. -/
def IsPentagonWithRisingSide (x : Fin 7 → ℝ³) (u : ℝ³) : Prop :=
  ShowsFaces x u {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} ∧
    ⟪u, x 4⟫ < ⟪u, x 3⟫ ∧ ⟪u, x 3⟫ < ⟪u, x 5⟫

/-- **The order of the corners `1` and `3` is the same in all views of one kind.** Take all views in which the outline is the pentagon `2, 4, 1, 3, 5`, with the hub and the cap `6` in front, and in which `3` is lower than `5` and higher than `4`.
* If the solid is not locally Rupert, then `1` and `3` never have the same height in such a view. If `1` is lower than `3` in one of the views, then it is lower in all of them, and then `1` and `2` are lower than `4`.
* Write the caps `5` and `4` as combinations `x 0 + b₂ • x 2 + b₃ • x 3 = d • x 1 + D • x 5` and `x 0 + c₁ • x 1 + c₂ • x 2 = e • x 3 + E • x 4`. If `c₂ ≤ b₂`, then `1` is lower than `3` in all these views. This is true also for solids that
  are locally Rupert.

Why: If `1` is lower than `3`, the heights rise from `1` to `3` to `5`. The outline has five corners and is not unimodal, so `4` is a peak. So `1` is not between `4` and `3`: It is lower than `4`, or not lower than `3`. On a segment
between two views the heights change continuously, so `1` cannot jump. For the second part, suppose that `1` is not lower than `3`. The equation for the cap `4` in `HeightsNextToALowCap` says that `2` is lower than `3`.
The difference of the two combinations gives `(b₂ - c₂) (h₂ - h₃) > 0` for the heights `h₂`, `h₃` of `2` and `3`. -/
def TwoCornersKeepTheirOrder : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (¬ IsLocallyRupert (Finset.univ.image x) → ∀ u, IsPentagonWithRisingSide x u → ⟪u, x 1⟫ ≠ ⟪u, x 3⟫ ∧
      (⟪u, x 1⟫ < ⟪u, x 3⟫ → ∀ v, IsPentagonWithRisingSide x v → ⟪v, x 1⟫ < ⟪v, x 4⟫ ∧ ⟪v, x 2⟫ < ⟪v, x 4⟫)) ∧
    ∀ b₂ b₃ d D c₁ c₂ e E : ℝ, x 0 + b₂ • x 2 + b₃ • x 3 = d • x 1 + D • x 5 → 1 + b₂ + b₃ = d + D →
      x 0 + c₁ • x 1 + c₂ • x 2 = e • x 3 + E • x 4 → 1 + c₁ + c₂ = e + E → c₂ ≤ b₂ →
      ∀ u, IsPentagonWithRisingSide x u → ⟪u, x 1⟫ < ⟪u, x 3⟫

/-- **A view along the face `025`.** Look along the plane of the face `025`, so that the hub is seen on the side from `2` to the cap `5`. The other five faces at the hub and the face `136` are visible, and `123`, `124`, `235` are hidden.
So the shadow is the pentagon `2, 4, 1, 3, 5`. Suppose that `3` is lower than the cap `5` and higher than the cap `4`. As in `TwoCornersKeepTheirOrder`, write
`x 0 + b₂ • x 2 + b₃ • x 3 = d • x 1 + D • x 5` and `x 0 + c₁ • x 1 + c₂ • x 2 = e • x 3 + E • x 4`. If `b₃ < d` and `c₂ ≤ b₂`, then the solid is locally Rupert.

All these views are in one plane. So for a given solid this is a test with one unknown number, and all conditions on it are linear inequalities.

Why: Tilt the view a little so that the face `025` is visible. By `TwoCornersKeepTheirOrder` the corners `1`, `4`, `2` are lower than `3`, and `5` is higher (or the view is unimodal). Before the tilt, the distances of `1` and `3` from the
side with `2`, `0` and `5` have the ratio `b₃ / d`. So `3` is the farthest corner from this side, also after a small tilt, and `LevelLineOfRimLocally` applies. -/
def ViewAlongAHubFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (b₂ b₃ d D c₁ c₂ e E : ℝ),
    ShowsFaces x u {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 3, 5}, {0, 3, 6}, {1, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} →
    (∃ m, IsOuterNormal x {0, 2, 5} m ∧ ⟪m, u⟫ = 0) →
    ⟪u, x 4⟫ < ⟪u, x 3⟫ → ⟪u, x 3⟫ < ⟪u, x 5⟫ →
    x 0 + b₂ • x 2 + b₃ • x 3 = d • x 1 + D • x 5 → 1 + b₂ + b₃ = d + D →
    x 0 + c₁ • x 1 + c₂ • x 2 = e • x 3 + E • x 4 → 1 + c₁ + c₂ = e + E →
    b₃ < d → c₂ ≤ b₂ → IsLocallyRupert (Finset.univ.image x)

open scoped EuclideanGeometry in
/-- **Two of the caps must be large.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Suppose that it is not locally Rupert. As in `OuterFacesOfTricappedNoperts`, the *value* of a cap is
the scalar product of the two edges from the hub `0` that it is next to. Let `j` be the corner of the base across from the cap with the largest value, and let `i` and `k` be the other two corners. The cap `p` is across from `i`, and
the cap `r` is across from `k`. (So these are the two caps next to `j`.) Then:

* The angles `0ij` and `0kj` are acute.
* Write the caps as combinations `x 0 + b • x j + b' • x k = d • x i + D • x p` and `x 0 + c • x j + c' • x i = e • x k + E • x r`. Then `1 + b ≤ d + e` and `1 + c ≤ d + e`, and these are not both equalities.

In other words, if `d + e < 1 + max b c`, then the solid is locally Rupert. This is true for all lengths and angles, and it does not matter how large the third cap is.

The numbers `d`, `b` have a simple meaning. The *outer face* `jkp` is across from `i`. Its plane has the distances `d : 1` from the hub and from `i`. The plane of the face `0kp` has the distances `b : d` from `i` and from `j`. The same is
true for `e`, `c` with `i` and `k` exchanged, and with `r` for `p`. All these numbers are positive. The number `d` is small if the cap `p` is flat.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `(45,24,-30)/79`, `(-15,12,12)/29`, `(3,-2,3)/6`. Then all values are 0, and we can take `j = 2`. The numbers are
`d = e = 3/4` and `b = c = 3/5`. So this solid is locally Rupert, and it remains so after every linear map after which the cap `6` still has the largest value.

Why: Look along the base from a point of the side `ik` to `j`, and tilt the view a little, so that `j` is hidden. The outline is the pentagon `i, k, p, 0, r`. The views next to the base in which one cap or no cap is beyond the sides at the hub
give linear inequalities for the scalar products of the edges at the hub, as in `OuterFacesOfTricappedNoperts`. A combination with positive weights says that the angles `0ij` and `0kj` are acute. So `i` and `k` are on one side of the level of
the hub in all of these views, from one end of the side `ik` to the other. The caps `p` and `r` are on the other side, or on this level. If `i` is the one of the two corners that is closer to the hub in height, then only `k` is on the other
side of the level of `i`, and this level leaves the shadow through `i` and the side `kp`. By `LevelLineOfRimLocally`, the solid is locally Rupert if `r` is not farther than `i` from this side. In the limit this is
`s (d + e - 1 - b) + t (d + e - 1 - c) ≤ 0`, where `s`, `t` are the weights of `i`, `k` at the point of the side `ik`. For `k` we get the same condition. So we can choose the point close to one of the ends. -/
def TricappedNopertsHaveTwoLargeCaps : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ s ∈ ({(2, 1, 3, 6, 4), (1, 2, 3, 5, 4), (1, 3, 2, 5, 6)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (i, j, k, p, r) := s
      let m := fun u v => ⟪x u - x 0, x v - x 0⟫
      m i j ≤ m i k → m j k ≤ m i k →
      (∠ (x 0) (x i) (x j) < Real.pi / 2 ∧ ∠ (x 0) (x k) (x j) < Real.pi / 2) ∧
      ∀ b b' d D c c' e E : ℝ, x 0 + b • x j + b' • x k = d • x i + D • x p → 1 + b + b' = d + D →
        x 0 + c • x j + c' • x i = e • x k + E • x r → 1 + c + c' = e + E →
        1 + b ≤ d + e ∧ 1 + c ≤ d + e ∧ (1 + b < d + e ∨ 1 + c < d + e)

/-- **A hub that is close to the outer faces.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Across from each corner of the base `123` there is an *outer face*: `235`, `136` and `124` for the
corners `1`, `2`, `3`. Suppose that the hub `0` has at most half the distance of the corner from the plane of this outer face, at each of the three corners. (In other words, if we reflect a corner in the hub, then its image is not on the
inner side of the outer face.) Then the solid is locally Rupert, for all lengths and angles.

For example, the hub is the origin, the base has the corners `(5,0,0)`, `(0,5,0)`, `(0,0,5)`, and the caps are `(2,2,-1)`, `(-1,2,2)`, `(2,-1,2)`. Here the distances have the ratio 1/2.

Why: The two ratios `d` and `e` in `TricappedNopertsHaveTwoLargeCaps` are at most `1/2`. So `d + e ≤ 1 < 1 + b`. Hence one of the three conditions is not needed: that for the corner across from the cap with the largest value. -/
def TricappedWithHubNearOuterFacesLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (∀ m, IsOuterNormal x {2, 3, 5} m → 2 * ⟪m, x 2 - x 0⟫ ≤ ⟪m, x 2 - x 1⟫) →
    (∀ m, IsOuterNormal x {1, 3, 6} m → 2 * ⟪m, x 3 - x 0⟫ ≤ ⟪m, x 3 - x 2⟫) →
    (∀ m, IsOuterNormal x {1, 2, 4} m → 2 * ⟪m, x 1 - x 0⟫ ≤ ⟪m, x 1 - x 3⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A view along an outer face.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. The cap `5`, across from the corner `1`, has the largest value (see `TricappedNopertsHaveTwoLargeCaps`). Look along
the plane of the outer face `136`, so that all six faces at the hub are visible, and the base and the other two outer faces are hidden. So the shadow is the pentagon `2, 4, 1, 3, 5`, and the cap `6` is on its side `13`. Suppose that `2`, `3`, `5`
are lower than `1` and `4`, and that `1` and `4` do not have the same height. If `4` is lower than `1`, suppose also that `4` is lower than `6`. Then the solid is locally Rupert. Only the heights are needed, and no distances on the screen.
(The labels `2` and `3` can be exchanged, with the corresponding exchange of `4` and `6`. So for one solid there are two families of views, along two of the outer faces.)

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,1,0)`, `(-1,0,1)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(-7,8,5)/23`, `(-5,-2,6)/6`, `(9,4,-1)/8`. The direction of the view is `(1,-1,-1)`. This solid
satisfies the inequalities of `TricappedNopertsHaveTwoLargeCaps`, so the size of the caps does not decide it.

Why: If `4` is lower than `1`, tilt the view a little, so that the face `136` is hidden. The outline is the hexagon `2, 4, 1, 6, 3, 5`. The level of `4` separates `1`, `6` from `3`, `5`, `2`. So it leaves the shadow through `4` and the side `63`,
and by `LevelLineOfRimLocally` it is enough that `4` is not closer to this side than `1` and `2`. If `1` is lower than `4`, tilt to the other side. The outline is the pentagon, and the level of `1` leaves the shadow through `1` and the side
`42`. Here it is enough that `3` is not farther from this side than `1`. If the solid is not locally Rupert, then these comparisons of distances follow from the inequalities of `TricappedNopertsHaveTwoLargeCaps`. -/
def ViewAlongAnOuterFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    ShowsFaces x u {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} →
    (∃ m, IsOuterNormal x {1, 3, 6} m ∧ ⟪m, u⟫ = 0) →
    ⟪x 1 - x 0, x 2 - x 0⟫ ≤ ⟪x 2 - x 0, x 3 - x 0⟫ → ⟪x 1 - x 0, x 3 - x 0⟫ ≤ ⟪x 2 - x 0, x 3 - x 0⟫ →
    (∀ a ∈ ({2, 3, 5} : Finset (Fin 7)), ⟪u, x a⟫ < ⟪u, x 1⟫ ∧ ⟪u, x a⟫ < ⟪u, x 4⟫) →
    ⟪u, x 1⟫ ≠ ⟪u, x 4⟫ → (⟪u, x 4⟫ < ⟪u, x 1⟫ → ⟪u, x 4⟫ < ⟪u, x 6⟫) →
    IsLocallyRupert (Finset.univ.image x)

end HubInFront

section NextToAHubEdge

/-! ## Views next to an edge at the hub

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. We look along the edge from `3` to the hub, or a little to the
side. The size of the caps is given by nine numbers (`IsCapWithNumbers`), three for each cap. They do not depend on the lengths and angles, so each of the last two statements is about all linear images of a solid. The solid has many symmetries: every permutation
of `1`, `2`, `3`, with the corresponding permutation of the caps, gives a solid of the same kind. So each statement is true for six numberings. -/

open scoped RealInnerProductSpace

/-- **The numbers of a cap.** The cap `p` is on the face `0jk` of the tetrahedron `0ijk`. The plane of the outer face `jkp` has the distances `d : 1` from the hub and from `i`. The plane of the face `0kp` has the distances `b : d` from `i` and from `j`, and the plane of
the face `0jp` has the distances `c : d` from `i` and from `k`. -/
def IsCapWithNumbers (x : Fin 7 → ℝ³) (i j k p : Fin 7) (d b c : ℝ) : Prop :=
  x 0 + b • x j + c • x k = d • x i + (1 + b + c - d) • x p

/-- **The heights in the view along an edge at the hub.** Look along the edge `03`, so that `3` is in front of the hub. The height of a vertex is its product with this direction. Suppose that the outer face `124` is hidden (`d₃ < 1`), and that the plane of the face `036` is closer to
`1` than to `2` (`d₂ < b₂₁`). If the solid is not locally Rupert, then
* `2` is lower than `1` and `3`, and not higher than `5`,
* `5` is lower than `3`,
* `6` is not higher than `1`, and not higher than `3`.

The numbers of the cap `5` are not needed.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,4,-1)/7`, `(-3,2,2)/2`, `(4,-2,1)/5`. Then `d₃ = 1/2`, `d₂ = 1`, `b₂₁ = 2`. The condition is true for all linear images of this solid.

Why: Next to this view there are two outlines. If we tilt the view such that `3` is hidden behind the edge from the hub, then the outline is the pentagon `1, 2, 5, 0, 6`. The caps `5` and `6` are not lower than the hub, as in `OuterFacesOfTricappedNoperts`. If `5` were lower than `2`,
then the view would be unimodal. If we tilt to the other side, then the hub is hidden, and the outline is the pentagon `3, 6, 1, 2, 5`. Here `2` is lower than `1`, and `5` is lower than `3`. If `6` were higher than `1` or `3`, then the view would be unimodal. That `5` is lower than `3`
follows from the first part and from the inequalities for the views in the plane of the base. -/
def HeightsInTheViewAlongAHubEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    d₃ < 1 → d₂ < b₂₁ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let h := fun i => ⟪x 3 - x 0, x i⟫
    (h 2 < h 1 ∧ h 2 < h 3 ∧ h 2 ≤ h 5) ∧ h 5 < h 3 ∧ h 6 ≤ h 1 ∧ h 6 ≤ h 3

/-- **Two comparisons of heights next to an edge at the hub.** Start with the view along the edge `03`, with `3` in front of the hub, and turn it in the plane of the face `036`, away from the hub. The direction is `u = (x 3 - x 0) + t • ((x 1 - x 0) - s • (x 2 - x 0) - (1 - s) • (x 3 - x 0))` with
`s = d₂ / b₂₁`, and `t = 0` is the first view. The three upper bounds for `t` say:
* On the screen, `5` is not closer than `3` to the line through `1` and `2`. (Then also `2` is not closer than `1` to the line through `3` and `5`.)
* The outer face `124` is hidden.
* The face `016` is hidden.

If the cap `6` is higher than the cap `5` and higher than the corner `2`, then the solid is locally Rupert.

Why: Tilt the view a little, so that the face `036` is hidden. The outline is the pentagon `3, 6, 1, 2, 5`. If the solid is not locally Rupert, then `2` is lower than `1` and `3`, and `5` is lower than `3`, and the view is not unimodal. So `1` and `3` are not lower than `6`, and all three are higher than `5` and `2`. If `2` is lower
than `5`, then the level of `5` leaves the shadow through `5` and the side `12`. If `5` is lower than `2`, then the level of `2` leaves the shadow through `2` and the side `35`. By the first bound for `t`, this corner is the farthest one from this side, and `LevelLineOfRimLocally` applies. -/
def TwoComparisonsNextToAHubEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ t : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    let s := d₂ / b₂₁
    let u := (x 3 - x 0) + t • ((x 1 - x 0) - s • (x 2 - x 0) - (1 - s) • (x 3 - x 0))
    b₁₂ < d₁ → 0 ≤ t → t * (1 - s) < d₁ - b₁₂ → t * (1 - s) < 1 - d₃ → t * (b₂₁ + b₂₃ - d₂) < b₂₁ →
    ⟪u, x 5⟫ < ⟪u, x 6⟫ → ⟪u, x 2⟫ < ⟪u, x 6⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Two caps of similar size.** Suppose that the plane of the face `035` is not farther from `1` than from `2` (`b₁₂ ≤ d₁`), that the plane of the outer face `124` is closer to the hub than to `3` (`d₃ < 1`), and that `b₁₃ - b₂₃ ≤ (1 - d₂ / b₂₁) (d₁ + b₂₁)`. Then the solid is locally Rupert, for all lengths and angles.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,4,-1)/7`, `(-3,2,2)/2`, `(4,-2,1)/5`. The numbers are `d₁, b₁₂, b₁₃ = 3, 2, 2`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/2, 1, 2`. The last condition is
`3/2 ≤ 5/2`. So this solid and all its linear images are locally Rupert.

Why: If `b₁₂ = d₁`, use `TricappedFaceParallelToBaseEdgeLocally`. Otherwise take any view of `TwoComparisonsNextToAHubEdge` with `t > 0`. By the condition, the two comparisons follow from three inequalities: `2` is not higher than `5` in the view along `03` (see `HeightsInTheViewAlongAHubEdge`), and the direction in which we turn has nonnegative products with `x 3 - x 0` and `x 3 - x 2`. -/
def TricappedWithTwoSimilarCapsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → d₃ < 1 → b₁₃ - b₂₃ ≤ (1 - d₂ / b₂₁) * (d₁ + b₂₁) → IsLocallyRupert (Finset.univ.image x)

/-- **A region of sizes of the three caps.** The numbers of the caps are as in `TricappedWithTwoSimilarCapsLocally`, but the last condition there may be wrong. Suppose that `b₁₂ < d₁` and `b₂₃ ≤ d₂`, and that some `t > 0` satisfies seven inequalities between `t` and the nine numbers: the three upper bounds of
`TwoComparisonsNextToAHubEdge`, and four inequalities that say that the two comparisons there are true. Then the solid is locally Rupert, for all lengths and angles.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,12,-1)/19`, `(-6,5,5)/5`, `(4,-2,1)/5`. The numbers are `d₁, b₁₂, b₁₃ = 6, 5, 5`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 1, 3`, and `t = 1` is possible.
Here `b₁₃ - b₂₃ = 9/2` is larger than `(1 - d₂ / b₂₁) (d₁ + b₂₁) = 4`.

Why: Suppose that the solid is not locally Rupert. Let `u` be the direction in which we turn, and `y = x 3 - x 2`. The inequalities for the views in the plane of the base (see `OuterFacesOfTricappedNoperts`) at two other places say that two more products are not negative, one with the cap `5` and one with the cap `4`. In a combination of these two, the
product of `y` with itself cancels. This gives the lower bound `a₁ p + a₀ v` for `⟪u, u⟫ + κ ⟪u, y⟫`, where `p` and `v` are the products of `x 3 - x 0` with `u` and `y`. So the differences of heights in the two comparisons are at least `P₁ p + V₁ v` and `P₂ p + V₂ v`, up to positive factors, and `p ≥ 0`, `v > 0`. Here `P₁`, `V₁`, `P₂`, `V₂` are the
right sides of the last four inequalities. -/
def TricappedWithViewNextToHubEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ t : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    let D₁ := 1 + b₁₂ + b₁₃ - d₁
    let D₂ := 1 + b₂₁ + b₂₃ - d₂
    let D₃ := 1 + b₃₁ + b₃₂ - d₃
    let s := d₂ / b₂₁
    let τ := b₂₃ / d₂
    let κ := b₁₂ / d₁ - s
    let σ := 1 - (1 - τ) * s
    let ω := b₃₁ * s + b₃₂
    let θ := 1 - τ + σ * b₃₁ / ω
    let a₁ := ((D₁ - 1) * (1 - τ) - σ * d₁ * (D₃ - 1) / ω) / (d₁ * θ)
    let a₀ := σ * (D₁ - 1 - d₁ * κ * (D₃ - 1) / ω) / (d₁ * θ)
    let E := D₁ - D₂
    b₁₂ < d₁ → b₂₃ ≤ d₂ → 0 < t → t * (1 - s) < d₁ - b₁₂ → t * (1 - s) < 1 - d₃ → t * (b₂₁ + b₂₃ - d₂) < b₂₁ →
    0 ≤ D₁ * b₂₁ + D₂ * d₁ + E * d₁ - t * E + t * (D₂ * d₁) * a₁ → 0 < t * (D₂ * d₁) * a₀ - (E - d₁ * κ) * D₁ →
    0 ≤ b₂₁ + d₁ - t + t * min b₂₁ (D₂ / κ) * a₁ → 0 < t * min b₂₁ (D₂ / κ) * a₀ - (E - d₁ * κ) →
    IsLocallyRupert (Finset.univ.image x)

end NextToAHubEdge

section AnglesAtAVertexOfABipyramid

open scoped RealInnerProductSpace

/-- **Two angles from three products.** `a`, `p`, `q` are three vectors in a real inner product space. Suppose that the products of `a` with `p - a` and with `q - a` are not negative, and that the product of `q` with `a - p` is not negative.
Suppose also that `a` is not equal to `p` and not a multiple of `q`. Then the angle between the half-planes from the line of `p` to `a` and to `q` is less than 90 degrees, and so is the angle between the half-planes from the line of `q` to `a` and to `p`.
(The two products in the conclusion are the products of the parts of `a` and `q` that are perpendicular to `p`, times the square of the length of `p`, and the same for `a`, `p` and `q`.)

An example is given by `a = (1, 1, 0)`, `p = (3, 1, 1)`, `q = (2, 2, -4)`. The condition that `a` is not a multiple of `q` is necessary: For `a = (1, 0)`, `p = (1, 1)`, `q = (1, 0)` the second product is zero.

Why: The foot of `a` on the line of `p` is `s • p` with `0 < s < 1`, because the square of `⟪a, p⟫` is at most `⟪a, a⟫ * ⟪p, p⟫`, so at most `⟪a, p⟫ * ⟪p, p⟫`. The product of `a - s • p` with `q` is `⟪a, q⟫ - s * ⟪p, q⟫`. It is positive, because `⟪a, q⟫` is positive and at least `⟪p, q⟫`.
The foot of `a` on the line of `q` is `r • q` with `0 < r`. The product of `a - r • q` with `p` is `⟪a, p⟫ - r * ⟪p, q⟫`. This is at least `⟪a, a⟫ - r * ⟪a, q⟫`, which is the square of the length of `a - r • q`. -/
def TwoAnglesFromThreeProducts : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a p q : F), a ≠ p → (∀ r : ℝ, a ≠ r • q) →
    0 ≤ ⟪a, p - a⟫ → 0 ≤ ⟪a, q - a⟫ → 0 ≤ ⟪q, a - p⟫ →
    0 < ⟪a, q⟫ * ⟪p, p⟫ - ⟪a, p⟫ * ⟪q, p⟫ ∧ 0 < ⟪a, p⟫ * ⟪q, q⟫ - ⟪a, q⟫ * ⟪p, q⟫

end AnglesAtAVertexOfABipyramid

section FaceParallelToABaseEdge

/-! ## A face at the hub that is parallel to an edge of the base

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. -/

open scoped RealInnerProductSpace

/-- **A face at the hub is parallel to an edge of the base.** The plane of the face `035` has the distances `b₁₂ : d₁` from `1` and `2`. Suppose that these are equal: The face is parallel to the edge `12`. Then the solid is locally Rupert, for all lengths and angles, with one possible exception:
The outer face `124` is parallel to the edge `03` (`d₃ = 1`), and `b₃₂ < d₁`. For this case see `TricappedWithTwoParallelFacesLocally`. By symmetry the same is true for all six numberings. The numbers of the cap `6` are not needed.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,4,-1)/7`, `(-1,1,2)/3`, `(4,-2,1)/5`. Then `d₁ = b₁₂ = 1`, and `d₃ = 1/2`, `b₃₂ = 2`. So this solid and all its linear images are locally Rupert. If the cap `4` is at
`(2,5,-2)/6`, then `d₃ = 2`, and the solid is also locally Rupert.

Why: Suppose that it is not. Look along the edge `12`, with `2` in front. The last part of `OuterFacesOfTricappedNoperts` says on which side of the hub the cap `4` is. At the tie it is true for both directions of the view, so the cap `4` has the height of the hub, and then `1` and `3` are lower. Tilt the view a little.
* Let `d₃ < 1`. Hide the corner `2`. The outline is the pentagon `1, 3, 5, 0, 4`. The caps `4` and `5` are not lower than the hub. If `1` is higher than `3`, then take the level of `1`, which leaves the shadow through the side `35`. The cap `4` is farther than `1` from this side, so `LevelLineOfRimLocally` applies.
  If `3` is higher than `1`, then take the level of `3` and the side `14`. Both comparisons of the distances are the same inequality, and in the limit it is `d₃ < 1`. If `d₃ = 1`, then it is `d₁ ≤ b₃₂`.
* Let `1 < d₃`. Tilt the view such that the outer face `124` is visible, and the caps `5` and `6` are hidden. The outline is the quadrilateral `3, 1, 4, 0`. Here `3` is lower than the hub, and `1` is lower than the cap `4`. So the view is unimodal. -/
def TricappedFaceParallelToBaseEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ = d₁ → d₃ ≠ 1 ∨ d₁ ≤ b₃₂ → IsLocallyRupert (Finset.univ.image x)

/-- **A face is visible along a line.** Look along the line in which the planes of the faces `t` and `s` meet, from the side from which the face `t'` is visible. Then the face `o` is visible. This is `IsHiddenAlong` with the other sign. If the face `o` is parallel to the line, then it is neither hidden nor visible. -/
def IsVisibleAlong (x : Fin 7 → ℝ³) (t s t' o : Finset (Fin 7)) : Prop :=
  ∀ m n m' k : ℝ³, IsOuterNormal x t m → IsOuterNormal x s n → IsOuterNormal x t' m' → IsOuterNormal x o k →
    ∀ u : ℝ³, ⟪m, u⟫ = 0 → ⟪n, u⟫ = 0 → 0 < ⟪m', u⟫ → 0 < ⟪k, u⟫

end FaceParallelToABaseEdge

section LevelOfACorner

/-! ## The level of a corner of the base

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. By symmetry each statement is true for six numberings. -/

open scoped RealInnerProductSpace

/-- **The heights in the view along the edge from the hub to a cap.** Look along the edge `05`, so that the cap `5` is in front of the hub. The two conditions say that the outer faces `136` and `124` are hidden. If the solid is not locally Rupert, then the corners `2` and `3` next to the cap are not lower than
the cap `5`, and not lower than the corner `1`. (The cap and the hub are at the same place on the screen, so this is a comparison of `2` and `3` with the cap: The angles at `5` between the hub and `2`, and between the hub and `3`, are not acute.)

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(3,2,-1)/24`, `(-100,91,80)/171`, `(10,-9,5)/16`. The numbers are `d₁, b₁₂, b₁₃ = 1, 91/100, 4/5`, and `d₂ = 9/10`, `d₃ = 1/20`. So `b₁₂ + b₁₃ - d₁ = 71/100`, and both conditions are true for all linear images of this solid.

Why: In this view the base and the outer face `235` are visible. The faces `035` and `025` are parallel to the view, and all other faces are hidden. Tilt the view a little toward `2` and `3`. Then the hub is hidden behind the cap `5`, and the outline is the quadrilateral `3, 1, 2, 5`. The segment `23` is in front of the segment `15`. By
`QuadrilateralShadowAlternates`, the segment in front is the higher one, or else the solid is locally Rupert. -/
def HeightsInTheViewAlongTheEdgeToACap : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    d₂ * (b₁₂ + b₁₃ - d₁) < b₁₂ → d₃ * (b₁₂ + b₁₃ - d₁) < b₁₃ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let h := fun i => ⟪x 5 - x 0, x i⟫
    (h 1 ≤ h 2 ∧ h 1 ≤ h 3) ∧ h 5 ≤ h 2 ∧ h 5 ≤ h 3

/-- **Unimodal, next to the view in which `3` is at the level of the hub.** Four inequalities between the numbers of the caps imply that the solid is locally Rupert, for all lengths and angles. The first three say: The plane of the face `035` is not farther from `1` than from `2`
(`b₁₂ ≤ d₁`), the plane of the face `016` is not farther from `2` than from `3` (`b₂₃ ≤ d₂`), and the outer face `124` is closer to the hub than to `3` (`d₃ < 1`). This face can also have the same distance from both (`d₃ = 1`), if `b₁₂ < d₁`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,8,-1)/15`, `(-6,5,4)/5`, `(5,-4,2)/7`. The numbers are `d₁, b₁₂, b₁₃ = 3, 5/2, 2`, and `d₂, b₂₁, b₂₃ = 1, 5/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 1, 2`.
Then `1 + b₁₃ = 3`, `d₁ + d₂ = 4`, and the last condition is `0 < 6`. Here the last condition of `TricappedWithTwoSimilarCapsLocally` is wrong: `b₁₃ - b₂₃ = 3/2` is larger than `(1 - d₂ / b₂₁) (d₁ + b₂₁) = 17/20`.

Why: Suppose that it is not. Let `r` be the direction of the line in which the plane of `035` meets the plane of the base. In the view `-r`, the corner `3` is below the hub, the cap `4` is not above the hub, and the corner `2` is above the hub. Now turn the view toward the edge `03`,
in the plane of the face `035`, until `3` has the height of the hub. There `2` is still above the hub, and by the last condition the cap `4` is also above the hub. So a little after the cap `4` has passed the level of the hub, the order is `2`, `4`, hub, `3`, from high to low. Tilt the view such
that the outline is the pentagon `4, 0, 3, 1, 2`. For any height of the corner `1` the view is unimodal.

For the heights at the last view one needs that the angle at the cap `5` between the hub and the corner `2` is not acute. This follows from the view along the line through `5` and `2`, where the outline is the quadrilateral `0, 6, 3, 5`. If `d₁ + d₂ = 1 + b₁₃`, then the outer face `136` is parallel to this line, and this outline does not exist. Then the angle follows from
`HeightsInTheViewAlongTheEdgeToACap`. If also `b₁₃ = d₁` and `d₂ = 1`, then the faces `025` and `136` are parallel to each other, and one needs four outlines next to these two views. -/
def TricappedUnimodalAtCornerLevelLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → (d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁) → (1 + b₁₃ - d₁) * b₃₁ < d₁ * b₃₂ → IsLocallyRupert (Finset.univ.image x)

/-- **An acute angle at a corner of the base.** Suppose that the plane of the face `035` is not farther from `1` than from `2` (`b₁₂ ≤ d₁`), and that the two outer faces `235` and `124` are close enough to the hub: `d₁ + d₃ < 1 + b₁₂`, or `d₁ + d₃ = 1 + b₁₂` and `b₁₂ ≤ b₃₂`. If the angle at `1` between
the hub and `2` is acute, then the solid is locally Rupert. If `b₁₂ = d₁`, then the angle is not needed. The numbers of the cap `6` are not needed.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,8,-1)/15`, `(-6,5,4)/5`, `(5,-4,2)/7`. Then `d₁ = 3`, `b₁₂ = 5/2`, `d₃ = 1/4`, and the angle is 45 degrees.

Why: Look along the edge `12`, with `2` in front. Then `1` is below the hub because of the angle, and `3` is below the hub if the solid is not locally Rupert. Tilt the view such that the outline is the pentagon `1, 3, 5, 0, 4`. If `1` is higher than `3`, then take the level of `1`, which leaves the shadow
through the side `35`. If `3` is higher than `1`, then take the level of `3` and the side `14`. In both cases the comparison of the distances in `LevelLineOfRimLocally` follows from the condition for `d₁ + d₃`. -/
def TricappedWithAnAcuteAngleLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → d₁ + d₃ < 1 + b₁₂ ∨ d₁ + d₃ = 1 + b₁₂ ∧ b₁₂ ≤ b₃₂ →
    b₁₂ = d₁ ∨ ⟪x 1 - x 0, x 2 - x 0⟫ < ⟪x 1 - x 0, x 1 - x 0⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub.** Suppose that two of the three numbers `d₁`, `d₂`, `d₃` are smaller than `1`: Two of the three outer faces at the base are closer to the hub than to the opposite corner. With the first two conditions of `TricappedUnimodalAtCornerLevelLocally`, the solid is locally Rupert, for all lengths
and angles. (If a solid is not locally Rupert, then some numbering satisfies these two conditions. See `TricappedTwoCloseFacesAnyOrderLocally`.)

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(3,2,-1)/24`, `(-100,91,80)/171`, `(10,-9,5)/16`. The numbers are `d₁, b₁₂, b₁₃ = 1, 91/100, 4/5`, and `d₂, b₂₁, b₂₃ = 9/10, 1, 1/2`, and `d₃, b₃₁, b₃₂ = 1/20, 3/20, 1/10`.
Here the last conditions of `TricappedUnimodalAtCornerLevelLocally` and `TricappedWithTwoSimilarCapsLocally` are wrong.

Why: Suppose that it is not locally Rupert. Then the last conditions of these two theorems are wrong, also for other numberings. This gives inequalities between the nine numbers, and `d₃ < 1`. Every view with a known outline gives an inequality that is linear in the inner products of the edges at the hub. Some of them are known: For example, the angle at `1`
between the hub and `2` is not acute (`TricappedWithAnAcuteAngleLocally`), and there are inequalities from views in the plane of the base. One more view is new. There the outline has four corners, and `3` is an end of the diagonal in front:
- If `d₁ < 1`, look along the line in which the planes of the faces `016` and `124` meet. After a small tilt the outline is `1, 2, 3, 6`, and the segment `13` is in front. So `3` is not lower than `2`.
- If `d₁ ≥ 1`, look along the line in which the planes of the faces `136` and `124` meet. After a small tilt the outline is `3, 1, 2, 5`, and the segment `23` is in front. So `3` is not lower than `1`.

In both cases a combination of these inequalities is a contradiction. The weights depend only on the nine numbers. In the first case one has to show that a function of five numbers is positive. It is linear in one of them, monotone in another one, and concave in a third one, so it is enough to look at the ends. There it is a polynomial without negative
coefficients. -/
def TricappedWithTwoCloseOuterFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₁ < 1 ∧ d₂ < 1 ∨ d₁ < 1 ∧ d₃ < 1 ∨ d₂ < 1 ∧ d₃ < 1 → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub, for any numbering.** This is `TricappedWithTwoCloseOuterFacesLocally` without a condition for the order of the caps: If two of the three outer faces at the base are closer to the hub than to the opposite corner, then the solid is locally Rupert, for all lengths and angles. No other condition is needed. The example
is the same. See `TricappedTwoOuterFacesCloserToHubLocally` for a statement without the nine numbers.

Why: For each edge of the base, one of the two caps next to it is not too large, for example `b₁₂ ≤ d₁` or `b₂₁ ≤ d₂`. Otherwise the solid is locally Rupert. So the three corners of the base can be put in an order `i`, `j`, `k` with `b i j ≤ d i` and `b j k ≤ d j`. Then the other theorem applies. -/
def TricappedTwoCloseFacesAnyOrderLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    d₁ < 1 ∧ d₂ < 1 ∨ d₁ < 1 ∧ d₃ < 1 ∨ d₂ < 1 ∧ d₃ < 1 → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub than to the opposite corner.** Take a tetrahedron and put a cap on three of its faces. The common vertex of these three faces is the hub `0`, and the fourth face is the base `123`. At each side of the base there is one *outer face*, between the base and a cap: `235`, `136`, `124`.
Its plane separates the solid from the outside, so it has a distance from the hub and a distance from the corner of the base that is across from it: `1`, `2`, `3`. If for two of the three outer faces the hub is closer than this corner, then the solid is locally Rupert.

There is no other condition: The lengths and angles, the third cap, and the sizes of the caps are arbitrary. So in a solid of this type that is not locally Rupert, at most one outer face is closer to the hub than to the opposite corner.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(3,2,-1)/24`, `(-100,91,80)/171`, `(10,-9,5)/16`. The distances from the hub and from the opposite corner are equal for the face `235`. Their quotient is `9/10` for the face `136`, and `1/20` for the face `124`.

Why: The quotient of the two distances is the number `d₁`, `d₂`, or `d₃` of the cap. So this is `TricappedTwoCloseFacesAnyOrderLocally`. -/
def TricappedTwoOuterFacesCloserToHubLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    let D := fun i j k p => Metric.infDist (x i) (affineSpan ℝ {x j, x k, x p})
    D 0 2 3 5 < D 1 2 3 5 ∧ D 0 1 3 6 < D 2 1 3 6 ∨ D 0 2 3 5 < D 1 2 3 5 ∧ D 0 1 2 4 < D 3 1 2 4 ∨ D 0 1 3 6 < D 2 1 3 6 ∧ D 0 1 2 4 < D 3 1 2 4 → IsLocallyRupert (Finset.univ.image x)

end LevelOfACorner

section PathInTheBasePlane

/-! ## Two paths in the plane of the base

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`.
The three conditions `b₁₂ ≤ d₁`, `b₁₃ ≤ d₁`, `b₂₃ ≤ d₂` say that the cap `4` across from `3` is the first one in the ranking, and the cap `6` across from `2` is the second one. (If a solid is not locally Rupert, then some numbering satisfies them.)
We look in a direction in the plane of the base and turn the view in this plane, until two of the vertices `0`, `1`, `2`, `3` are at the same level. -/

open scoped RealInnerProductSpace

/-- **A corner at the level of the hub.** Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`. Suppose that `(b₃₂ - b₁₂) (l·m - l·w) < (1 + b₃₂ - d₃ - d₁) (l·l - l·w)`. Suppose also that `l·m < l·l`, or that `b₁₂ ≤ d₁ + d₃ - 1 < b₃₂`. (The first part of this is true if `1 ≤ d₃`.)
Then the solid is locally Rupert. This is one inequality, linear in the scalar products, and only the numbers `d₁`, `b₁₂`, `d₃`, `b₃₂` occur in it.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,2,-1)/4`, `(-4,3,3)/6`, `(8,-4,3)/11`. Then `d₁ = d₂ = d₃ = 1`, and `b₁₂ = b₁₃ = b₂₃ = 3/4`, and `b₂₁ = b₃₁ = b₃₂ = 2`. The inequality is `0 < 1`.
For a linear image of this solid it is `5 (l·m - l·w) < 4 (l·l - l·w)`.

Why: Look along `m - a l - (1 - a) w`, where `a = (l·m - l·w) / (l·l - l·w)`. In this view `1` has the height of the hub, and `3` is lower. Tilt the view a little, so that `2` is hidden and `1` is a little lower than the hub. The outline is the pentagon `1, 3, 5, 0, 4`. If the solid is not locally Rupert, then `4` and `5` are not lower than the hub. So the level of `1` leaves the shadow
through the side `35`. The inequality says that `1` is farther than `4` from this side, so `LevelLineOfRimLocally` applies. That this view is in the range with this outline follows from the inequalities for the views in the plane of the base, see `OuterFacesOfTricappedNoperts`. -/
def TricappedWithCornerAtLevelOfHubLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ d₂ →
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    g 1 2 < g 1 1 ∨ b₁₂ ≤ d₁ + d₃ - 1 ∧ d₁ + d₃ - 1 < b₃₂ →
    (b₃₂ - b₁₂) * (g 1 2 - g 1 3) < (1 + b₃₂ - d₃ - d₁) * (g 1 1 - g 1 3) → IsLocallyRupert (Finset.univ.image x)

/-- **Two corners at the same level.** Let `w = x 3 - x 0`, `y = x 3 - x 2`, `z = x 3 - x 1`. Suppose that `(y·w) (y·z) < (y·y) (z·w)`. Suppose also that one of these is true:
* `(b₃₁ - b₂₁) (y·z) < (1 + b₃₁ - d₃ - d₂) (y·y)`,
* `0 ≤ 1 - d₂ + b₂₁ (1 - d₃ / b₃₁)` and `0 < 1 - d₃ + b₃₁ (1 - d₂ / b₂₁)`. This does not depend on the lengths and angles.

Then the solid is locally Rupert.

For example, let the solid be that of `TricappedWithCornerAtLevelOfHubLocally`. The first inequality is `1 < 2`, and the two numbers in the last condition are `1` and `1`.

Why: Look along `x 1 - a x 2 - (1 - a) x 3`, where `a = (y·z) / (y·y)`. In this view `2` and `3` have the same height, and the first inequality says that they are lower than the hub. Tilt the view a little, so that `1` is hidden and `3` is lower than `2`. The outline is the pentagon `2, 3, 6, 0, 4`, and the caps `4` and `6` are not lower than the hub, if the solid is not locally Rupert.
So the level of `2` leaves the shadow through the side `36`. The other condition says that `2` is farther than `4` from this side. The comparison of these distances is linear in `a`, and the two numbers in the last condition are its values at the ends of the interval in which `a` is. -/
def TricappedWithTwoCornersAtOneLevelLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ d₂ →
    let w := x 3 - x 0
    let y := x 3 - x 2
    let z := x 3 - x 1
    ⟪y, w⟫ * ⟪y, z⟫ < ⟪y, y⟫ * ⟪z, w⟫ →
    (b₃₁ - b₂₁) * ⟪y, z⟫ < (1 + b₃₁ - d₃ - d₂) * ⟪y, y⟫ ∨ 0 ≤ 1 - d₂ + b₂₁ * (1 - d₃ / b₃₁) ∧ 0 < 1 - d₃ + b₃₁ * (1 - d₂ / b₂₁) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two inequalities for the lengths and angles.** This is the form of the last two theorems for a solid that is not locally Rupert, with the conditions on the caps in front. Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`, and `y = w - m`, `z = w - l`.
* If `b₁₂ ≤ d₁ + d₃ - 1 < b₃₂`, then `(1 + b₃₂ - d₃ - d₁) (l·l - l·w) ≤ (b₃₂ - b₁₂) (l·m - l·w)`. This is linear in the scalar products.
* If `0 ≤ 1 - d₂ + b₂₁ (1 - d₃ / b₃₁)` and `0 < 1 - d₃ + b₃₁ (1 - d₂ / b₂₁)`, then `(y·y) (z·w) ≤ (y·w) (y·z)`.

For example, all these conditions on the caps are true for the solid of `TricappedWithCornerAtLevelOfHubLocally`. So a linear image of it that is not locally Rupert satisfies `4 (l·l - l·w) ≤ 5 (l·m - l·w)` and `(y·y) (z·w) ≤ (y·w) (y·z)`. (We do not say that there is one.)

Why: These are the last two theorems, the other way round. -/
def LevelsInTheBasePlaneOfTricappedNoperts : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ d₂ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    let w := x 3 - x 0
    let y := x 3 - x 2
    let z := x 3 - x 1
    (b₁₂ ≤ d₁ + d₃ - 1 → d₁ + d₃ - 1 < b₃₂ → (1 + b₃₂ - d₃ - d₁) * (g 1 1 - g 1 3) ≤ (b₃₂ - b₁₂) * (g 1 2 - g 1 3)) ∧
    (0 ≤ 1 - d₂ + b₂₁ * (1 - d₃ / b₃₁) → 0 < 1 - d₃ + b₃₁ * (1 - d₂ / b₂₁) → ⟪y, y⟫ * ⟪z, w⟫ ≤ ⟪y, w⟫ * ⟪y, z⟫)

end PathInTheBasePlane

section ViewsAlongAHubFace

/-! ## Views in the plane of the face `025`

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. By symmetry each statement is true for six numberings. -/

open scoped RealInnerProductSpace

/-- **The products with a corner of the base.** Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`. Suppose that the outer face `124` is closer to the hub than to `3` (`d₃ < 1`), and that `b₁₂ ≤ d₁` and `b₂₃ ≤ d₂`. (If a solid is not
locally Rupert, then some numbering satisfies these two conditions.) The outer face can also have the same distance from the hub and from `3` (`d₃ = 1`), if `b₁₂ < d₁` and `1 ≤ d₂`. If the solid is not locally Rupert, then `0 < m·w < l·w < w·w`. So the angle at the hub between `2` and `3` is acute, and the angle at `3` between the hub and `1` is acute. The fourth inequality is stronger than the third one, because `b₁₃ ≤ d₁`.

If `b₁₃ = d₁` and `d₂ = 1`, then the proof does not work. In this case the faces `025` and `136` are parallel.

For example, all conditions on the caps are true for the solid of `TricappedWithViewsAlongHubFaceLocally`. So a linear image of it that is not locally Rupert satisfies the four inequalities. (We do not say that there is one.)

Why: `m·w < l·w` follows from the views in the plane of the base, see `OuterFacesOfTricappedNoperts`. In the view along the edge from the hub to `3`, the cap `5` is not lower than `2`, and the cap `6` is not higher than `1` (`HeightsInTheViewAlongAHubEdge`). These are two bounds for `m·w`, one from above and one from below.
If `d₃ < 1`, we can assume that `1 ≤ d₂`, because of `TricappedWithTwoCloseOuterFacesLocally`. Then the two bounds contradict each other if `w·w ≤ l·w`, and the lower bound is positive if `l·w < w·w`. -/
def TricappedNopertOrderedProducts : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    0 < g 2 3 ∧ g 2 3 < g 1 3 ∧ g 1 3 < g 3 3 ∧ d₁ * (g 1 3 - g 2 3) < b₁₃ * (g 3 3 - g 2 3)

/-- **Two comparisons in one view.** Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`. Look along `u = (d₁ - b₁₃) d₂ m + (d₂ - 1) (b₁₃ w - d₁ l)`. If `1 < d₂`, this is the direction of the line in which the planes of the faces `025` and `136` meet. If `d₂ = 1`, it is the direction of the edge from the hub to `2`.
If the corner `1` and the cap `4` are both higher than the corner `3` in this view, then the solid is locally Rupert. (The height of a vertex is its product with `u`.) Each of the two comparisons is one inequality, linear in the scalar products of `l`, `m`, `w`.

The conditions for the numbers of the caps are:
* `b₁₂ ≤ d₁` and `b₂₃ ≤ d₂`. If a solid is not locally Rupert, then some numbering satisfies them.
* `d₃ < 1`: The outer face `124` is closer to the hub than to `3`. (If also `d₂ < 1`, then the comparisons are not needed, see `TricappedWithTwoCloseOuterFacesLocally`.)
* `b₁₂ < b₃₂`.
* `b₁₃ (d₂ + d₃ - 1) < d₁ d₃`. This says that there are views in the plane of the face `025` in which the face `124` is visible and the face `136` is hidden.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(2,1,0)`, `(0,0,2)`, with the caps `4`, `5`, `6` at `(41,4,-2)/38`, `(6,7,10)/8`, `(-4,-5,4)/7`. The numbers are `d₁, b₁₂, b₁₃ = 2, 7/4, 5/4`, and `d₂, b₂₁, b₂₃ = 5/4, 3/2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/2, 33/2, 2`.
Then `u = (22,15,10)/16`, and the heights of `1`, `4`, `3` are `11/8`, `471/304`, `5/4`. For this solid with this numbering, the last conditions of `TricappedUnimodalAtCornerLevelLocally`, `TricappedWithAnAcuteAngleLocally` and `TricappedWithTwoSimilarCapsLocally` are wrong.

Why: Suppose that it is not locally Rupert. Then `1 ≤ d₂`. Look along `y m - l + (b₁₃ / d₁) w`, for a number `y`. These views are in the plane of the face `025`, and `3` is higher than the hub in all views that we need, because of `TricappedNopertOrderedProducts`. The number `y` begins where the view is also in the plane of `124`. There `1` is not higher than `3`:
After a small tilt the outline is `3, 1, 2, 5`, and the segment `23` is in front. At the end the view is `u`, and `1` and `4` are higher than `3`. Take the last view in which `1` or `4` has the height of `3`. There `5` is lower than `3`, or `4` is higher than `1`. Now go a little further, so that `1` and `4` are higher than `3`.
There are three cases:
* `5` is lower than `3`, and `2` is higher. Tilt the view so that the face `025` is visible. The outline is the hexagon `3, 1, 4, 2, 0, 5`. The level of `3` separates `1`, `4`, `2` from `0`, `5` and leaves the shadow through the side `20`. The corner `3` is farther from this side than its neighbors, so `LevelLineOfRimLocally` applies.
* `5` is lower than `3`, and `2` is not higher. Tilt the view so that the face `025` is hidden. The outline is the pentagon `3, 1, 4, 2, 5`, and only `1` and `4` can be peaks. So the view is unimodal.
* `5` is not lower than `3`, and `4` is higher than `1`. Then `2` is higher than `5`. With the same pentagon, only `4` and `2` can be peaks. -/
def TricappedWithViewsAlongHubFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → b₁₂ < b₃₂ → d₃ < 1 → b₁₃ * (d₂ + d₃ - 1) < d₁ * d₃ →
    let u := ((d₁ - b₁₃) * d₂) • (x 2 - x 0) + (d₂ - 1) • (b₁₃ • (x 3 - x 0) - d₁ • (x 1 - x 0))
    let h := fun i => ⟪u, x i⟫
    h 3 < h 1 → h 3 < h 4 → IsLocallyRupert (Finset.univ.image x)

end ViewsAlongAHubFace

section FourViews

/-! ## Four views of a tetrahedron with three caps, with two free coefficients

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`.
Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`. We look along `u = y m - l + z w` (or `y m - l - z w`). The *height* of a vertex is its product with `u`.

In each statement there are two kinds of conditions. The inequalities for `y`, `z` and the numbers of the caps say which faces are visible, so they give the outline. The others compare a few heights. The lengths and angles are free, except for these comparisons.
All conditions are linear in `y` and `z`. By symmetry each statement is true for six numberings: Apply it to `x ∘ σ`, for a renumbering `σ` of the solid. -/

open scoped RealInnerProductSpace

/-- **The hub is between a corner and a cap.** Look along `u = y m - l + z w`. Suppose that the outline is the pentagon `1, 2, 0, 6, 3`. If the corner `2` is not higher than the hub, the cap `6` is not lower than the hub, and the corner `1` is not higher than `3`, then the solid is locally Rupert.
So we need only three comparisons. All of them may be equalities.

The six inequalities for `y`, `z` say in this order: The faces `123` and `036` are visible, `024` is hidden, `025` is visible, and `136` and `124` are hidden. The other four faces are then clear: `035` and `235` are visible, and `014` and `016` are hidden.

In the second part these inequalities may also be equalities: The view may be parallel to some of the faces. Then we need the three comparisons with `<`, and `d₃ < b₃₁`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(7,0,9)`, `(6,6,8)`, `(0,0,11)`. Let `d₁, b₁₂, b₁₃ = 9/4, 2, 2`, and `d₂, b₂₁, b₂₃ = 3/2, 2, 5/4`, and `d₃, b₃₁, b₃₂ = 9/4, 15/4, 11/4`. Take `y = 1/4` and `z = 17/20`.
The heights of `2`, `0`, `6` are `-26/5`, `0`, `433/220`, and those of `1`, `3` are `-347/20`, `517/20`.

Why: On the outline, the heights rise from `2` to `0` and to `6`, and from `1` to `3`. Only the sides `12` and `63` are left. So only `6` and `3` can be peaks, and they are neighbors: The view is unimodal. If some of the heights are equal, then tilt the view a little. This is possible because the three vectors
`-m`, `x 6 - x 0` and `w - l` are linearly independent, so some direction has a positive product with each of them. For the second part, suppose that the solid is not locally Rupert. Then there are pairs `(y, z)` with this outline (otherwise the solid has a triangular shadow), and we can move the view a little toward one of them. -/
def TricappedHubBetweenCornerAndCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ,
    let u := y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    (1 < y + z → b₂₁ * y < d₂ → d₃ < b₃₁ * z → d₁ * z < b₁₃ → d₂ * (y + z - 1) < y → d₃ * (y + z - 1) < z →
      h 2 ≤ h 0 → h 0 ≤ h 6 → h 1 ≤ h 3 → IsLocallyRupert (Finset.univ.image x)) ∧
    (d₃ < b₃₁ → 1 ≤ y + z → b₂₁ * y ≤ d₂ → d₃ ≤ b₃₁ * z → d₁ * z ≤ b₁₃ → d₂ * (y + z - 1) ≤ y → d₃ * (y + z - 1) ≤ z →
      h 2 < h 0 → h 0 < h 6 → h 1 < h 3 → IsLocallyRupert (Finset.univ.image x))

/-- **The level line of a corner.** Look along `u = y m - l + z w`. Suppose that the outline is the hexagon `3, 1, 4, 2, 0, 5`. If the corner `3` is not higher than `1`, `2` and `4`, and not lower than the hub and `5`, then the solid is locally Rupert.

The inequalities for `y`, `z` have these meanings.
* `d₃ < b₃₁ z`: The face `024` is hidden. `d₁ (1 - z) < 1 + b₁₂`: On the screen, `3` is farther than `5` from the line `02`. (For `z = b₁₃ / d₁` the cap `5` is on this line.)
* `b₁₂ < d₁ y`: The face `035` is hidden. `z < d₃ (y + z - 1)`: `124` is visible. `d₂ (y + z - 1) < y`: `136` is hidden. `d₁ z < b₁₃`: `025` is visible.
* `z < 1`: `3` is farther than `1` from the line `02`.

In the second part, the last five inequalities may be equalities, and the comparisons of the heights are strict. This contains the hexagon of `TricappedWithViewsAlongHubFaceLocally`: There `z = b₁₃ / d₁`, and `u` is in the plane of the face `025`. Now `z` can be smaller.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(-5,0,4)`, `(-5,-3,3)`, `(0,0,6)`. Let `d₁, b₁₂, b₁₃ = 7/4, 3/2, 1`, and `d₂, b₂₁, b₂₃ = 7/4, 9/4, 5/4`, and `d₃, b₃₁, b₃₂ = 7/4, 19/4, 9/2`. Take `y = 5/4` and `z = 9/20`.
The heights of `1`, `4`, `2` are `321/20`, `12987/680`, `497/20`. The height of `3` is `147/10`, and those of `0`, `5` are `0`, `273/20`.

Why: The level of `3` separates `1`, `4`, `2` from `0`, `5`. So it meets the outline only in `3` and in the side `20`. The corner `3` is farther from this side than its neighbors `1` and `5`, so `LevelLineOfRimLocally` applies. If there are equalities, then tilt the view a little. In the second part, increase `y` and decrease `z` by the same amount. -/
def TricappedWithLevelOfCornerLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, d₃ < b₃₁ * z → d₁ * (1 - z) < 1 + b₁₂ →
    let u := y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    (b₁₂ < d₁ * y → z < d₃ * (y + z - 1) → d₂ * (y + z - 1) < y → d₁ * z < b₁₃ → z < 1 →
      h 3 ≤ h 1 → h 3 ≤ h 2 → h 3 ≤ h 4 → h 0 ≤ h 3 → h 5 ≤ h 3 → IsLocallyRupert (Finset.univ.image x)) ∧
    (b₁₂ ≤ d₁ * y → z ≤ d₃ * (y + z - 1) → d₂ * (y + z - 1) ≤ y → d₁ * z ≤ b₁₃ → z ≤ 1 →
      h 3 < h 1 → h 3 < h 2 → h 3 < h 4 → h 0 < h 3 → h 5 < h 3 → IsLocallyRupert (Finset.univ.image x))

/-- **Four falling heights.** Look along `u = y m - l + z w`. Suppose that the outline is the pentagon `2, 1, 3, 5, 0`. If the heights of `2`, `1`, `3`, `5` do not increase in this order, then the solid is locally Rupert. The height of the hub does not matter.

The inequalities for `y`, `z` say in this order: The faces `035` and `024` are hidden, `025` is visible, and `136` and `124` are hidden. The base is then visible (`1 < y + z`), or the solid has a triangular shadow, and it is locally Rupert by `TriangularShadowLocally`.

In the second part, the last three inequalities may be equalities, and the comparisons are strict. For example, `u` may be the direction of the line in which the planes of `124` and `136` meet, `(1 - d₂ - d₃) l + d₂ m + d₃ w`, divided by `d₂ + d₃ - 1`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(4,0,7)`, `(5,-3,6)`, `(0,0,8)`. Let `d₁, b₁₂, b₁₃ = 11/4, 2, 2`, and `d₂, b₂₁, b₂₃ = 2, 13/4, 5/4`, and `d₃, b₃₁, b₃₂ = 1, 9/4, 11/4`. Take `y = 19/20` and `z = 9/20`.
The heights of `2`, `1`, `3`, `5` are `261/10`, `191/10`, `92/5`, `1459/90`.

Why: On the outline, only the sides next to the hub are left. So only `2` and the hub can be peaks, and they are neighbors: The view is unimodal. If there are equalities, then tilt the view a little. -/
def TricappedWithFourFallingHeightsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, b₁₂ < d₁ * y → d₃ < b₃₁ * z →
    let u := y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    (d₁ * z < b₁₃ → d₂ * (y + z - 1) < y → d₃ * (y + z - 1) < z →
      h 1 ≤ h 2 → h 3 ≤ h 1 → h 5 ≤ h 3 → IsLocallyRupert (Finset.univ.image x)) ∧
    (d₁ * z ≤ b₁₃ → d₂ * (y + z - 1) ≤ y → d₃ * (y + z - 1) ≤ z →
      h 1 < h 2 → h 3 < h 1 → h 5 < h 3 → IsLocallyRupert (Finset.univ.image x))

/-- **The level line of a cap.** Look along `u = y m - l - z w`, with positive `y` and `z`. All six faces at the hub are visible, and the other four are hidden. So the outline is the hexagon `4, 2, 5, 3, 6, 1`. If the cap `4` is higher than the cap `6`, and lower than its neighbor `2` and the cap `5`, then the solid is locally Rupert.

The first five inequalities for `y`, `z` say: The faces `036`, `016` and `014` are visible, and `235` and `124` are hidden. The other five faces are then clear. The two inequalities with `p` and `q` say that on the screen, `4` is not closer than `1` and `2` to the line `35`. The numbers `p`, `q` and `b₁₂ - d₁ y` are the distances
of `1`, `2` and the hub from this line, up to a common factor.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(-4,0,2)`, `(-4,3,0)`, `(0,0,4)`. Let `d₁, b₁₂, b₁₃ = 3, 2, 2`, and `d₂, b₂₁, b₂₃ = 3/2, 5/2, 1`, and `d₃, b₃₁, b₃₂ = 2, 9/2, 7/2`. Take `y = 1/2` and `z = 2/5`. Then `p = 13/10` and `q = 17/10`.
The heights of `6`, `4`, `2`, `5` are `-943/60`, `-1037/140`, `-7/2`, `49/10`.

Why: This is `ThreeHeightsOfAHexagon`, with `2` and `3` exchanged, and `4` and `6` exchanged. There the condition for the distances is a condition for a linear function on the screen. Here we calculate this function from the numbers of the caps. -/
def TricappedWithLevelOfACapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, 0 < y → 0 < z → b₂₁ * y < d₂ → b₂₃ * y < d₂ * z → d₃ * y < b₃₂ * z → 1 < d₁ * (1 - y + z) → z < d₃ * (1 - y + z) →
    let p := b₁₂ * (1 - y + z) - y
    let q := d₁ * (1 - y + z) - 1
    (1 - d₃ + b₃₂) * p ≤ b₃₂ * q + (b₁₂ - d₁ * y) → (1 - d₃ + b₃₁) * q ≤ b₃₁ * p + (b₁₂ - d₁ * y) →
    let u := y • (x 2 - x 0) - (x 1 - x 0) - z • (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    h 6 < h 4 → h 4 < h 2 → h 4 < h 5 → IsLocallyRupert (Finset.univ.image x)

end FourViews

section OneCloseOuterFace

/-! ## One outer face close to the hub

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`.

In this section the outer face `124` is closer to the hub than to `3` (`d₃ < 1`). It can also have the same distance from both (`d₃ = 1`), if `b₁₂ < d₁` and `1 ≤ d₂`. If a second outer face is also closer to the hub, then the solid is locally Rupert (`TricappedTwoOuterFacesCloserToHubLocally`). So `d₃ < 1` is the case with exactly one close outer face. The conditions `b₁₂ ≤ d₁` and `b₂₃ ≤ d₂` fix the numbering:
If a solid is not locally Rupert, then some numbering satisfies them. -/

open scoped RealInnerProductSpace

/-- **Heights in five views.** The solid is a tetrahedron with three caps that is not locally Rupert, with `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, and `d₃ < 1` (or `d₃ = 1`, `b₁₂ < d₁` and `1 ≤ d₂`). (If `b₁₃ = d₁` and `d₂ = 1`, then the proof does not work.) The height of a vertex is its product with the direction of the view `p l + q m + r w`.
1. Look along the line in which the planes of `036` and `024` meet. Then `2` and `3` are not lower than `1` and the hub.
2. Look along the line in which the planes of `025` and `016` meet. Then the caps `5` and `6` are not lower than `3` and the hub.
3. Look along the line in which the planes of `136` and `235` meet. Then again `5` and `6` are not lower than `3` and the hub.
4. Look along the line in which the planes of `025` and `136` meet, if the face `036` is visible there. Then `2` and `6` are not lower than `1` and the hub.
5. Look along a direction in the plane of `025` in which the face `035` is hidden, and `136` and `124` are not visible. Then `2` and `3` are not lower than `1` and `5`.

Each of these inequalities is linear in the scalar products of `l`, `m`, `w`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(9,6,-1)/18`, `(-16,15,15)/26`, `(9,-8,2)/7`. Then `d₁, b₁₂, b₁₃ = 4/3, 5/4, 5/4`, and `d₂, b₂₁, b₂₃ = 2, 9/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 9/4, 3/2`. The conditions for the numbers are true. The first view is `(-9,8,1)/9`.

Why: After a small tilt, the outline is a quadrilateral in each of these views. The two vertices that are named first are opposite corners, and the segment between them is in front of the other diagonal. So a point of the first diagonal is higher than a point of the second one. By `QuadrilateralOutlineAlternates`, both ends of the first diagonal are then at least as high as both ends of the second one.
The conditions for the numbers say that the other faces are on the right sides. They follow from older theorems for these solids: `1 ≤ d₂`, `b₂₃ < b₁₃ < d₁`, and `d₂ d₃ < b₃₁`. -/
def HeightsInFiveViewsOfTricappedNoperts : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let height := fun (p q r : ℝ) (i : Fin 7) => ⟪p • (x 1 - x 0) + q • (x 2 - x 0) + r • (x 3 - x 0), x i⟫
    (let h := height (-1) (d₂ / b₂₁) (d₃ / b₃₁); max (h 0) (h 1) ≤ min (h 2) (h 3)) ∧
    (let h := height 1 (b₁₃ * d₂ / (d₁ * b₂₃)) (-(b₁₃ / d₁)); max (h 0) (h 3) ≤ min (h 5) (h 6)) ∧
    (let h := height d₁ d₂ (1 - d₁ - d₂); max (h 0) (h 3) ≤ min (h 5) (h 6)) ∧
    (∀ y : ℝ, (d₂ - 1) * y = d₂ * (1 - b₁₃ / d₁) → b₂₁ * y < d₂ →
      let h := height (-1) y (b₁₃ / d₁); max (h 0) (h 1) ≤ min (h 2) (h 6)) ∧
    (∀ y : ℝ, b₁₂ < d₁ * y → (d₂ - 1) * y ≤ d₂ * (1 - b₁₃ / d₁) → d₃ * (y - 1) ≤ (1 - d₃) * (b₁₃ / d₁) →
      let h := height (-1) y (b₁₃ / d₁); max (h 1) (h 5) ≤ min (h 2) (h 3))

/-- **An acute angle between two caps.** Let `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `d₃ < 1` (or `d₃ = 1`, `b₁₂ < d₁` and `1 ≤ d₂`), and `b₁₃ < d₁` or `1 < d₂`. Consider the two half-planes that begin at the line `02` and contain the caps `5` and `6`. If the angle between them is acute, then the solid is locally Rupert. The inequality says that the angle is acute:
`m`, `s`, `t` are the vectors from the hub to `2`, `5`, `6`, and `(m·m) (s·t) - (m·s) (m·t)` is the product of the components of `s` and `t` perpendicular to `m`, times `m·m`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(-1,-2,2)`, `(0,-3,1)`, `(0,0,3)`, with the caps `4`, `5`, `6` at `(-30,-114,51)/49`, `(9,-6,14)/15`, `(-6,3,16)/9`. Then `d₁, b₁₂, b₁₃ = 9/8, 1, 1`, and `d₂, b₂₁, b₂₃ = 1, 6/5, 3/5`, and `d₃, b₃₁, b₃₂ = 9/10, 3, 9/5`. The two sides of the inequality are `224/135` and `1520/135`.
An example with `d₃ = 1`: Let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,-1)`, `(2,3,-2)`, `(0,0,3)`, with the caps `4`, `5`, `6` at `(25,15,-31)/20`, `(4,18,17)/9`, `(-1,-6,4)/4`. Then `d₁, b₁₂, b₁₃ = 2, 3/2, 7/4`, and `d₂, b₂₁, b₂₃ = 1, 3/2, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 15/2, 5/2`. The two sides are `-196/9` and `-187/9`.
For the numbers of the first example the conditions of `TricappedWithTwoSimilarCapsLocally`, `TricappedUnimodalAtCornerLevelLocally` and `TricappedWithImpossibleProductsLocally` are wrong.

Why: Suppose that it is not locally Rupert. Look along the plane of the face `025`, perpendicular to the edge `02`: `u = y m - l + (b₁₃ / d₁) w`. This is the direction of the altitude of the triangle `025` at the cap `5`. So `2` has the height of the hub, and the angle is acute if and only if the cap `6` is higher than the hub.
Now use `TricappedHubBetweenCornerAndCapLocally`, with a slightly smaller number `y`, so that `2` is lower than the hub. By the views of `HeightsInFiveViewsOfTricappedNoperts` and one view in the plane of the base, `y` is in the range that this theorem needs, and `1` is lower than `3`. -/
def TricappedAcuteAngleBetweenTwoCapsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ →
    let m := x 2 - x 0
    let s := x 5 - x 0
    let t := x 6 - x 0
    ⟪m, s⟫ * ⟪m, t⟫ < ⟪m, m⟫ * ⟪s, t⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **A condition for the numbers of the caps alone.** Let `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `d₃ < 1` (or `d₃ = 1`, `b₁₂ < d₁` and `1 ≤ d₂`), and `b₁₃ < d₁` or `1 < d₂`. Suppose that no symmetric table `g` of 3 by 3 numbers satisfies the linear inequalities below. Then the solid is locally Rupert, for all lengths and angles.

The inequalities are those for the scalar products of the vectors `l`, `m`, `w` in a solid that is not locally Rupert: `g 0 0 = l·l`, `g 0 1 = l·m`, and so on. For two vectors with the coordinates `v` and `p`, the number `B v p` is their product. The vectors `L`, `M`, `W` go from the hub to the caps `5`, `6`, `4`, multiplied by `D₁`, `D₂`, `1 - d₃ + b₃₁ + b₃₂`.
The coefficients are formulas in the nine numbers of the caps. So for given numbers this is a question of linear programming: A contradiction is a sum of the inequalities with positive weights that is `0 < 0`.

In this order, the inequalities are:
* The order of the products: `0 < m·w < l·w < w·w`, `l·w < l·m`, `l·w < l·l`, and `m·w < m·m`.
* `HeightsInTheViewAlongAHubEdge`: Along the edge from the hub to `3`, `2` is not higher than `5`, and `6` is not higher than `1`.
* In the direction from `1` to `3`, the cap `6` is not lower than the hub.
* In the plane of the base: The cap `4` is not lower than the hub in the view parallel to `035`, and `2` is not lower than the hub in the view parallel to `024`.
* The five views of `HeightsInFiveViewsOfTricappedNoperts`.

For example, let `d₁, b₁₂, b₁₃ = 4/3, 5/4, 5/4`, and `d₂, b₂₁, b₂₃ = 2, 9/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 9/4, 3/2`. Take `m·w < l·w` with the weight `1`, the inequality for `6` and `1` in the view along the edge with the weight `61/90`, the one for `6` in the direction from `1` to `3` with the weight `8/45`,
those for `2` and `3` in the first of the five views with the weights `3/2` and `3/8`, and the one for `6` and `3` in the second one with the weight `14/45`. The sum is `0 < 0`. So every solid with these numbers is locally Rupert. For these numbers the conditions of `TricappedWithTwoSimilarCapsLocally` and
`TricappedUnimodalAtCornerLevelLocally` are wrong.

Why: If the solid is not locally Rupert, then the products of `l`, `m`, `w` satisfy all inequalities. -/
def TricappedWithImpossibleProductsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ →
    let l : Fin 3 → ℝ := ![1, 0, 0]
    let m : Fin 3 → ℝ := ![0, 1, 0]
    let w : Fin 3 → ℝ := ![0, 0, 1]
    let L := ![-d₁, b₁₂, b₁₃]
    let M := ![b₂₁, -d₂, b₂₃]
    let W := ![b₃₁, b₃₂, -d₃]
    let D₁ := 1 - d₁ + b₁₂ + b₁₃
    let D₂ := 1 - d₂ + b₂₁ + b₂₃
    (∀ g : Fin 3 → Fin 3 → ℝ, (∀ i j, g i j = g j i) →
      let B := fun v p : Fin 3 → ℝ => ∑ i, ∑ j, v i * p j * g i j
      (0 < B m w ∧ B m w < B l w ∧ B l w < B w w ∧ B l w < B l m ∧ B l w < B l l ∧ B m w < B m m) →
      (D₁ * B w m ≤ B w L ∧ B w M ≤ D₂ * B w l) →
      0 ≤ B (w - l) M →
      (0 ≤ B ![1, -(b₁₂ / d₁), -(1 - b₁₂ / d₁)] W ∧ 0 ≤ B ![1, -(1 - d₃ / b₃₁), -(d₃ / b₃₁)] m) →
      (let h := B ![-1, d₂ / b₂₁, d₃ / b₃₁]; max 0 (h l) ≤ min (h m) (h w)) →
      (let h := B ![1, b₁₃ * d₂ / (d₁ * b₂₃), -(b₁₃ / d₁)]; max 0 (h w) ≤ min (h L / D₁) (h M / D₂)) →
      (let h := B ![d₁, d₂, 1 - d₁ - d₂]; max 0 (h w) ≤ min (h L / D₁) (h M / D₂)) →
      (∀ y : ℝ, (d₂ - 1) * y = d₂ * (1 - b₁₃ / d₁) → b₂₁ * y < d₂ →
        let h := B ![-1, y, b₁₃ / d₁]; max 0 (h l) ≤ min (h m) (h M / D₂)) →
      (∀ y : ℝ, b₁₂ < d₁ * y → (d₂ - 1) * y ≤ d₂ * (1 - b₁₃ / d₁) → d₃ * (y - 1) ≤ (1 - d₃) * (b₁₃ / d₁) →
        let h := B ![-1, y, b₁₃ / d₁]; max (h l) (h L / D₁) ≤ min (h m) (h w)) →
      False) →
    IsLocallyRupert (Finset.univ.image x)

/-- **The hub is hidden.** Look along `u = y m - l + z w`, as in `TricappedHubBetweenCornerAndCapLocally`. Suppose that the outline is the pentagon `1, 2, 5, 3, 6`. If `1` is lower than `2`, `2` is lower than the cap `5`, and the cap `6` is lower than `3`, then the solid is locally Rupert. Equal heights are allowed.

The inequalities for `y`, `z` say in this order: The faces `035` and `025` are hidden, `136` is visible, and `124` is hidden. The other faces are then clear: The faces `123` and `235` are visible, and the faces at the hub are all hidden.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(0,1,0)`, `(-4,0,1)`, `(0,0,2)`, with the caps `4`, `5`, `6` at `(-28,4,5)/14`, `(-8,-3,4)/2`, `(8,5,0)/6`. Then `d₁, b₁₂, b₁₃ = 3/2, 1, 1/2`, and `d₂, b₂₁, b₂₃ = 1, 5/2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 1, 7/4`. Take `y = z = 3`.
Then `u = (-12,-1,9)`. The heights of `1`, `2`, `5` are `-1`, `57`, `135/2`, and those of `6`, `3` are `-101/6`, `18`.

Why: On the outline, the heights rise from `1` to `2` and `5`, and from `6` to `3`. Only the sides `53` and `61` are left. So only `5` and `3` can be peaks, and they are neighbors: The view is unimodal. If some heights are equal, then tilt the view a little. -/
def TricappedWithHiddenHubLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, b₁₂ < d₁ * y → b₁₃ < d₁ * z → y < d₂ * (y + z - 1) → d₃ * (y + z - 1) < z →
    let u := y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    h 1 ≤ h 2 → h 2 ≤ h 5 → h 6 ≤ h 3 → IsLocallyRupert (Finset.univ.image x)

end OneCloseOuterFace

end MinimalityExtra
