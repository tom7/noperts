module

public import MinimalityExtra.Statements.Basics

/-!
# Local passages read off the outline

Conditions on the corners of a shadow and their heights that make a solid locally Rupert. Start with
`QuadrilateralShadowAlternates`, `TwoOutlinesWithOppositeTurnsLocally` and
`SeveralOutlinesWithBalancedTurnsLocally`. Then follow level lines, sliding sides, pentagonal and hexagonal
outlines, roofs, and views that are combined with each other.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

section QuadrilateralShadow

open scoped RealInnerProductSpace

/-! ## Quadrilateral shadows -/

/-- **In a quadrilateral shadow of a nopert, the depths alternate.** Suppose that the shadow of a solid along
`u` is a convex quadrilateral with the corners `a`, `b`, `c`, `d` in this order, and that all other vertices project into
its interior. The diagonals `ac` and `bd` cross in the shadow. Let `ac` be the one that passes above the
other, or meets it. If the solid is not locally Rupert, then `a` and `c` are both higher than `b` and `d`. (Up is the
direction `u`.)

All inequalities are strict. So the only possible ties are between `a` and `c`, and between `b` and `d`. In
particular the four corners do not lie in one plane.

Why: Four different depths around a quadrilateral have two peaks only if one of the two opposite pairs is above the
other pair, and a view whose rim has one peak has a small passage. Since the vertices inside are strictly inside, every
small tilt of the view has the same rim. So if `a` is level with `b`, we may tilt the view and put `b` above `a`.
The pair `a`, `c` is not below `b`, `d` after the tilt, since `ac` still passes above `bd`. -/
def QuadrilateralShadowAlternates : Prop :=
  ∀ (V : Finset ℝ³) (a b c d u : ℝ³), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    AffineIndependent ℝ ![a, b, d, a + u] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, 0 ≤ t ∧ y - t • u ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) →
    ¬ IsLocallyRupert V →
    max ⟪b, u⟫ ⟪d, u⟫ < min ⟪a, u⟫ ⟪c, u⟫

/-- **A quadrilateral shadow with vertices over two sides.** As in `QuadrilateralShadowAlternates`, but other vertices
may project to the two sides at the corner `a`, or to `a` itself. This happens when we look along a line that is parallel
to a face at the edge `ab` and to a face at the edge `ad`. We ask that the vertices over `ab` are all above this side or
all below it (the sign of `σ`), and the same for `ad` (the sign of `τ`). Then the depths alternate too, but ties are
possible: One of the pairs `a`, `c` and `b`, `d` is nowhere below the other pair.

The Septopert shows that the ties cannot be excluded: For `a = (7, 7, 7)`, `b = (-7, 7, 7)`, `c = (-4, -4, 3)`,
`d = (7, -7, 7)` and `u = (0, 0, -1)`, with the vertex `(7, 7, -7)` over `a`, the corners `a`, `b`, `d` are level.

Why: Tilt the view a little so that the vertices over the two sides move inside. The two sides are not parallel, so there is
such a tilt for all choices of the signs. If the depths do not alternate, then the tilted view has one peak. -/
def QuadrilateralShadowWithTwoSides : Prop :=
  ∀ (V : Finset ℝ³) (a b c d u : ℝ³) (σ τ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    AffineIndependent ℝ ![a, b, d, a + u] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, y - t • u ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) ∨
      (∃ t : ℝ, 0 < σ * t ∧ v + t • u ∈ openSegment ℝ a b) ∨
      (∃ t : ℝ, 0 < τ * t ∧ v + t • u ∈ openSegment ℝ a d) ∨
      (∃ t : ℝ, 0 < σ * t ∧ 0 < τ * t ∧ v + t • u = a)) →
    ¬ IsLocallyRupert V →
    max ⟪b, u⟫ ⟪d, u⟫ ≤ min ⟪a, u⟫ ⟪c, u⟫ ∨ max ⟪a, u⟫ ⟪c, u⟫ ≤ min ⟪b, u⟫ ⟪d, u⟫

/-- **A quadrilateral shadow along an edge.** The conditions on the shadow are those of `AcuteCornerLocally`:
We look from the vertex `c` to `d`, and call this direction up. The shadow is the quadrilateral `c`, `p`, `q`, `r`, and
`cq` does not pass below `pr`. The other vertices project into the interior, or lie above the sides at `c` or below the
sides at `q`. If one of `c`, `q` is lower than one of `p`, `r`, then the solid is locally Rupert.

An acute angle `pcd` says that `c` is lower than `p`. So this contains the acute corner theorem, and it also
compares `q` with `p` and `r`. -/
def QuadrilateralCornerLocally : Prop :=
  ∀ (V : Finset ℝ³) (c d p q r : ℝ³), c ∈ V → p ∈ V → q ∈ V → r ∈ V →
    AffineIndependent ℝ ![c, p, r, d] →
    (∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, 0 ≤ t ∧ y - t • (d - c) ∈ openSegment ℝ p r) →
    (∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r →
      (∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) ∨
      (∃ t : ℝ, 0 < t ∧ v - t • (d - c) ∈ {c} ∪ openSegment ℝ c p ∪ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < t ∧ v + t • (d - c) ∈ {q} ∪ openSegment ℝ p q ∪ openSegment ℝ q r)) →
    min ⟪c, d - c⟫ ⟪q, d - c⟫ < max ⟪p, d - c⟫ ⟪r, d - c⟫ →
    IsLocallyRupert V

/-- **A quadrilateral shadow with a level side.** The shadow of a solid along `u` is a convex quadrilateral with the corners `a`, `b`, `c`,
`d` in this order, and `a` and `b` have the same height (up is the direction `u`). Other vertices project into the interior, or to the inner
points of the side `ab`. We ask that the vertices over `ab` are all above this side or all below it (the sign of `σ`). Then the solid is
locally Rupert, without exceptions for the heights of `c` and `d`.

Compare `QuadrilateralShadowWithTwoSides`: There other vertices may also lie over the side `ad` or over the corner `a`, but nothing is concluded if
one of `c`, `d` is not below the level of `ab` and the other one is not above it. We cannot allow a vertex over the corner `a` here, because then the
statement would apply to the Septopert, with `a = (7, 7, 7)`, `b = (-7, 7, 7)`, `c = (-4, -4, 3)`, `d = (7, -7, 7)` and `u = (0, 0, -1)`:
The side `ab` is level, and the vertex `(7, 7, -7)` is over `a`.

Why: Tilt the view such that the vertices over `ab` move inside. This leaves one free parameter, so we can put `a` above `b` or `b` above `a`.
If `c` is above the level of `ab` and `d` is below, put `b` above `a`. Then the heights increase from `a` to `b` to `c`, so there is one peak. If
all four corners have the same height, they lie in a plane, and then there is one peak after every tilt. -/
def QuadrilateralShadowWithLevelSideLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d u : ℝ³) (σ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    AffineIndependent ℝ ![a, b, d, a + u] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, y - t • u ∈ openSegment ℝ b d) →
    ⟪b - a, u⟫ = 0 →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) ∨
      (∃ t : ℝ, 0 < σ * t ∧ v + t • u ∈ openSegment ℝ a b)) →
    IsLocallyRupert V

/-- **The view along an altitude of a face.** Let `abe` be a triangular face with acute angles at `a` and `b`. Look along its altitude from `e`.
If the shadow is a quadrilateral `a`, `b`, `c`, `d`, and all vertices except these four and `e` project into its interior, then the solid is
locally Rupert.

The foot `f` of the altitude is an inner point of the side `ab`, since the two angles are acute. We do not have to say that `abe` is a
face, since this follows from the shadow. The angle at `e` may be anything. Right angles at `a` or `b` are not allowed:
The Septopert has a face with a right angle and such a shadow, see `QuadrilateralShadowWithLevelSideLocally`.

Why: The side `ab` is perpendicular to the altitude, so it is level, and `QuadrilateralShadowWithLevelSideLocally` applies. -/
def AltitudeViewQuadrilateralShadowLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e f : ℝ³), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    f ∈ openSegment ℝ a b → ⟪e - f, b - a⟫ = 0 →
    AffineIndependent ℝ ![a, b, d, a + (e - f)] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, y - t • (e - f) ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d → v ≠ e →
      ∃ t : ℝ, v + t • (e - f) ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) →
    IsLocallyRupert V

end QuadrilateralShadow

section LevelLine

/-- **A level line from a vertex to the opposite edge.** Look at a solid along `u`. A corner `T` of the
outline is opposite to an edge `rs` of the outline: No vertex is farther from the line `rs` on the screen.
Suppose that the points of the outline on one side, between `T` and `r`, are all deeper than `T`, and those on
the other side, between `T` and `s`, are all less deep (or the other way around; this is the sign of `σ`). In
other words, the plane parallel to the screen through `T` meets the outline only in `T` and in one inner point
of `rs`. Then the solid is locally Rupert.

Why: Turn the solid a little about the axis through `T` that is parallel to the screen and perpendicular to
`rs`. On the screen, each point moves parallel to `rs`, and the speed is its depth relative to `T`. So the two
sides of the outline move in opposite directions. With the right sense of the turn, both move towards the
axis, that is, into the shadow. Only `T`, which stays, and the edge `rs`, which slides along itself, are not
strictly inside. A second, much smaller motion moves both of them into the shadow. It exists unless the axis
meets the edge `rs`, and then the axis misses the edge after a small change of `u`.

The hypotheses are signs of determinants, one vertex at a time:

- `s`, `r`, `T` turn counterclockwise on the screen.
- No vertex is beyond the line `rs`. If another vertex is over this line, then the line is in front of it
  (seen from the side of `u`).
- No vertex is farther from the line `rs` than `T`. If another one is equally far, then the line through `T`
  parallel to `rs` is behind it or contains it.
- Each vertex except `T` is of one of three kinds. It is strictly inside the shadow (not extreme in any
  direction of the screen); or it is strictly on the right of the line `sT`, and on the first side of the
  level of `T`; or it is strictly on the left of the line `rT`, and on the second side of this level.

The conditions about ties hide the other vertices after a small tilt of the view. If they hold with front and
back exchanged, use `-u`, and exchange `r` and `s`. Several vertices may have the same shadow, if they are not
over `T`. `LevelLineOfRimLocally` is the version for a list of the corners of the outline.

This contains the case of `FaceAxisLocally` where an edge `rs` of the face is in front of the other
vertices of the face, and where the depth of `T` is strictly between those of `r` and `s`. The exception there
is not needed here. -/
def LevelLineLocally : Prop :=
  ∀ (V : Finset ℝ³) (u r s T : ℝ³) (σ : ℝ), r ∈ V → s ∈ V → T ∈ V → 0 < det3 (r - s) (T - s) u →
    (∀ v ∈ V, 0 ≤ det3 (r - s) (v - s) u ∧
      (det3 (r - s) (v - s) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v + t • u = s + c • (r - s))) →
    (∀ v ∈ V, det3 (r - s) (v - T) u ≤ 0 ∧
      (det3 (r - s) (v - T) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v - t • u = T + c • (r - s))) →
    (∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < det3 (T - r) (v - r) u ∧ σ * ⟪u, v - T⟫ < 0)) →
    IsLocallyRupert V

/-- **A level line, read off the outline.** Let `y 0, …, y (k - 1)` be the corners of the shadow along `u`,
counterclockwise, with all other vertices strictly inside. Suppose that the corners `y 1, …, y a` are on one
side of the level of `y 0` (less deep or deeper), and `y (a + 1), …, y (k - 1)` are on the other side, with at
least one corner on each side. Suppose also that neither of the two neighbors of `y 0` is farther than `y 0`
from the line through `y a` and `y (a + 1)`. Then the solid is locally Rupert.

There is no exception: The neighbors may be equally far, and the axis of the turn may meet the edge.

Why: This is `LevelLineLocally` with `T = y 0`, `s = y a` and `r = y (a + 1)`. Since the outline is
convex, a corner next to which nothing is farther from the line is a farthest corner. -/
def LevelLineOfRimLocally : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (σ : ℝ) (k a : ℕ) (y : ℕ → ℝ³), 1 ≤ a → a + 1 < k → y k = y 0 →
    (∀ i < k, y i ∈ V) → (∀ i < k, ∀ j < k, y i = y j → i = j) →
    (∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u) →
    (∀ i, 1 ≤ i → i ≤ a → σ * ⟪u, y i - y 0⟫ < 0) →
    (∀ i, a < i → i < k → 0 < σ * ⟪u, y i - y 0⟫) →
    det3 (y (a + 1) - y a) (y 1 - y 0) u ≤ 0 →
    det3 (y (a + 1) - y a) (y (k - 1) - y 0) u ≤ 0 →
    IsLocallyRupert V

end LevelLine

section TurningBlock

/-- **Half a turn of the outline in a block of deep corners.** Let `y 0, y 1, …` be the corners of the shadow along `u`, counterclockwise and
with period `k`, with all other vertices strictly inside. Suppose that the corners `y 1, …, y b` are deeper than all other corners of the outline, that
their depths rise up to `y q` and then fall, and that no two of them have the same depth. Suppose also that there are two parallel
lines that touch the shadow on opposite sides, each of them at a corner of the block. Then the solid is locally Rupert.

The other corners may have any number of peaks. The number `σ` is a sign: With `σ < 0` the block is less deep than the other corners.

Why: The outline turns by at least 180 degrees between the edge before the block and the edge after it. Take the corners of the block in the order of their depths, the
deepest first, until they turn the outline by at least 180 degrees. The level of the last corner taken meets the outline only
there and in one edge, and no corner is farther from this edge. So this is a case of `LevelLineOfRimLocally`. -/
def TurningBlockLocally : Prop :=
  ∀ (V : Finset ℝ³) (u m : ℝ³) (σ : ℝ) (k b q c d : ℕ) (y : ℕ → ℝ³), 3 ≤ k → b < k → (∀ n, y (n + k) = y n) →
    (∀ i < k, y i ∈ V) → (∀ i < k, ∀ j < k, y i = y j → i = j) →
    (∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u) →
    (∀ i, 1 ≤ i → i ≤ b → ∀ j, b < j → j ≤ k → σ * ⟪u, y j⟫ < σ * ⟪u, y i⟫) →
    1 ≤ q → q ≤ b → (∀ i, 1 ≤ i → i < q → σ * ⟪u, y i⟫ < σ * ⟪u, y (i + 1)⟫) →
    (∀ i, q ≤ i → i < b → σ * ⟪u, y (i + 1)⟫ < σ * ⟪u, y i⟫) →
    (∀ i j, 1 ≤ i → i < j → j ≤ b → ⟪u, y i⟫ ≠ ⟪u, y j⟫) →
    m ≠ 0 → ⟪m, u⟫ = 0 → 1 ≤ c → c ≤ b → 1 ≤ d → d ≤ b → (∀ i < k, ⟪m, y d⟫ ≤ ⟪m, y i⟫ ∧ ⟪m, y i⟫ ≤ ⟪m, y c⟫) →
    IsLocallyRupert V

end TurningBlock

section SlidingSides

/-- The height of `v` above the plane through `p` and `q` that contains the direction perpendicular to `pq` and `u`,
up to a positive factor. Here `u` is up. This is the least steep plane through `pq`. -/
noncomputable def heightAboveSide (p q u v : ℝ³) : ℝ :=
  ⟪cross u (q - p), cross (v - p) (q - p)⟫

/-- The conditions of `FiveSidedShadowWithSlidingSidesIsFree` on the corners `a`, `b`, `c`, `d`, `e` of a shadow with five
sides, counterclockwise, seen from the side of `u`. Take `u` as up if `σ` is positive, and as down if it is negative.
- In the shadow, the direction from `a` to `b` is less than half a turn counterclockwise from the direction from `d` to `e`.
- `a` and `c` are higher than `b`, and `b` is higher than `d`. Also, `e` is higher than `d`.
- Through each of the lines `de` and `ab` take the plane that contains the horizontal direction perpendicular to the
  line. Then `b` is above the plane at `de`, `a` is below the plane at `de`, and `e` is above the plane at `ab`.
- The last inequality compares the heights of `c` above the two planes. In the motion for which the lines `ab` and
  `de` slide along themselves, it says that `c` moves to the inner side of the line `cd`. -/
def HasSlidingSides (a b c d e u : ℝ³) (σ : ℝ) : Prop :=
  0 < det3 (e - d) (b - a) u ∧
  (0 < σ * ⟪u, a - b⟫ ∧ 0 < σ * ⟪u, c - b⟫ ∧ 0 < σ * ⟪u, b - d⟫ ∧ 0 < σ * ⟪u, e - d⟫) ∧
  0 < σ * heightAboveSide d e u b ∧ σ * heightAboveSide d e u a < 0 ∧ 0 < σ * heightAboveSide a b u e ∧
  det3 (d - c) (e - d) u * ⟪u, e - d⟫ * heightAboveSide a b u c <
    det3 (b - a) (d - c) u * ⟪u, a - b⟫ * heightAboveSide d e u c

/-- **A shadow with five sides that opens.** Let the shadow along `u` be a pentagon `abcde`, with all other vertices
strictly inside. If the strict inequalities `HasSlidingSides` hold, then the view is free, and so the solid is locally
Rupert.

Why: Turn the solid about `u`, and add a velocity on the screen that depends linearly on the height. There is exactly
one such motion for which the lines `ab` and `de` both slide along themselves on the screen. The solid gets a small
passage if each end of each side moves to the inner side of the (old) line of this side. For the sides `bc`, `cd` and `ea` these
are six conditions. Four of them are in `HasSlidingSides`, and the other two (`c` at the side `bc`, and `d` at the side
`cd`) follow. For `ab` and `de` the ends stay on the lines, and a small shift moves them to the inside. -/
def FiveSidedShadowWithSlidingSidesIsFree : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e u : ℝ³) (σ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V → e ∈ V →
    IsStrictSide V a b u → IsStrictSide V b c u → IsStrictSide V c d u → IsStrictSide V d e u → IsStrictSide V e a u →
    HasSlidingSides a b c d e u σ → FreeAt V u ∧ IsLocallyRupert V

/-- **A view next to a given view, with five sides.** Tilt the view `u` a little toward `w`, and suppose that the shadow is
then the pentagon `abcde`, with all other vertices strictly inside. At `u` itself some vertices may be on the sides. If the
strict inequalities `HasSlidingSides` hold at `u`, then the solid is locally Rupert. -/
def SlidingSidesNextToAViewLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e u w : ℝ³) (σ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V → e ∈ V →
    (∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ v ∈ V, v ≠ s.1 → v ≠ s.2 →
      0 < det3 (s.2 - s.1) (v - s.1) u ∨ det3 (s.2 - s.1) (v - s.1) u = 0 ∧ 0 < det3 (s.2 - s.1) (v - s.1) w) →
    HasSlidingSides a b c d e u σ → IsLocallyRupert V

/-- **A shadow with five sides, and vertices over a sliding side.** As `FiveSidedShadowWithSlidingSidesIsFree`, but now
other vertices may project into the side `ab`, if all of them are above the edge `ab`, or all of them are below it. (This is
the sign of `τ`.) Then the solid is locally Rupert.

Why: Tilt the view about the line `ab`, so that these vertices move to the inside. -/
def SlidingSideWithVerticesOverItLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e u : ℝ³) (σ τ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V → e ∈ V →
    (∀ v ∈ V, v ≠ a → v ≠ b →
      0 < det3 (b - a) (v - a) u ∨ ∃ t : ℝ, 0 < τ * t ∧ v + t • u ∈ openSegment ℝ a b) →
    IsStrictSide V b c u → IsStrictSide V c d u → IsStrictSide V d e u → IsStrictSide V e a u →
    HasSlidingSides a b c d e u σ → IsLocallyRupert V

/-- **A level side of the shadow, with a higher neighbor.** Let `r 0`, `r 1`, … be the corners of the shadow along `u`, counterclockwise. The side
from `r 0` to `r 1` is level (up is the direction `u`). Other vertices may project to this side, if they are all above it or all below it (the sign of
`σ`). All other vertices are strictly inside. Suppose that one of the two neighbors `r (-1)` and `r 2` of the side is higher than the side.
Suppose also that among the corners except `r 0` and `r 1` there are no two that are not neighbors and are both peaks (not lower than either
neighbor). Then the solid is locally Rupert.

So the level side counts as one corner. If both neighbors are lower, use `-u` in place of `u` and go around in the opposite order. A level side
occurs in the view along an altitude of a triangular face, if the foot of the altitude is an inner point of the side. For shadows with four corners
see also `QuadrilateralShadowWithLevelSideLocally`, where the heights are arbitrary.

Why: Tilt the view such that the vertices over the side move inside, and such that the end of the side next to the higher neighbor gets above the
other end. Then neither end is a peak. -/
def LevelSideWithHigherNeighborLocally : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (σ : ℝ) (k : ℕ) (r : ZMod k → ℝ³), 3 ≤ k → Function.Injective r → (∀ i, r i ∈ V) →
    (∀ i, i ≠ 0 → IsStrictSide V (r i) (r (i + 1)) u) →
    (∀ v ∈ V, v ≠ r 0 → v ≠ r 1 →
      0 < det3 (r 1 - r 0) (v - r 0) u ∨ det3 (r 1 - r 0) (v - r 0) u = 0 ∧ 0 < σ * ⟪v - r 0, u⟫) →
    ⟪r 1 - r 0, u⟫ = 0 →
    (⟪r 0, u⟫ < ⟪r (-1), u⟫ ∨ ⟪r 1, u⟫ < ⟪r 2, u⟫) →
    (∀ i j, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ → ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ →
      ⟪r (j - 1), u⟫ ≤ ⟪r j, u⟫ → ⟪r (j + 1), u⟫ ≤ ⟪r j, u⟫ → False) →
    IsLocallyRupert V

end SlidingSides

section AnySlidingSides

/-- Take the motion for which two lines `ab` and `cd` of the shadow along `u` both slide along themselves on the screen (a turn about
`u`, plus a velocity on the screen that depends linearly on the height). This is the component of the velocity of the point `v` across
the direction `w`. The motion is determined up to a factor (of either sign), and here it is scaled so that everything is a polynomial.
The velocities of `v` across `ab` and across `cd` are the two heights (`heightAboveSide`), up to factors. -/
noncomputable def slidingVelocity (a b c d u w v : ℝ³) : ℝ :=
  det3 (b - a) w u * ⟪u, b - a⟫ * heightAboveSide c d u v + det3 w (d - c) u * ⟪u, d - c⟫ * heightAboveSide a b u v

/-- Two sides of the outline `r 0, r 1, …`, from `r i` to `r (i + 1)` and from `r j` to `r (j + 1)`, *can slide*: They are not parallel
on the screen, and in the motion for which both of them slide along themselves, both ends of every other side move to the inner side of
the line of that side. Or both ends of every other side move to the outer side, and then the opposite motion will do. (This is the sign
of `σ`.) The two sides may have a corner in common. -/
def SidesCanSlide {k : ℕ} (r : ZMod k → ℝ³) (u : ℝ³) (i j : ZMod k) (σ : ℝ) : Prop :=
  det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0 ∧
  ∀ m, m ≠ i → m ≠ j →
    0 < σ * slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u (r (m + 1) - r m) (r m) ∧
    0 < σ * slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u (r (m + 1) - r m) (r (m + 1))

/-- **A shadow with two sliding sides opens.** Let the shadow along `u` be a polygon with the corners `r 0, r 1, …`, counterclockwise,
with all other vertices strictly inside. If two of its sides can slide (`SidesCanSlide`), then the view is free, and so the solid is
locally Rupert. The polygon may have any number of corners. In `FiveSidedShadowWithSlidingSidesIsFree` there are five, and the
heights have one particular order.

Why: Two lines on the screen slide along themselves, and all other sides open. Now add a small shift that moves the two sides to the
inside as well. This is possible because they are not parallel. A side whose ends have the same height can only slide if it does
not move at all; this is the case where the motion has no turn about `u`, and it is included for one of the two sides. -/
def ShadowWithSlidingSidesIsFree : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) (r : ZMod k → ℝ³) (u : ℝ³) (i j : ZMod k) (σ : ℝ), k ≠ 0 → (∀ m, r m ∈ V) →
    (∀ m, IsStrictSide V (r m) (r (m + 1)) u) → SidesCanSlide r u i j σ → FreeAt V u ∧ IsLocallyRupert V

/-- **A view next to a given view, with two sliding sides.** Tilt the view `u` a little toward `w`, and suppose that the shadow is then
the polygon `r 0, r 1, …`, with all other vertices strictly inside. At `u` itself some vertices may be on the sides, or two sides may be
on one line. If two sides can slide at `u`, then the solid is locally Rupert. -/
def AnySlidingSidesNextToViewLocally : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) (r : ZMod k → ℝ³) (u w : ℝ³) (i j : ZMod k) (σ : ℝ), k ≠ 0 → (∀ m, r m ∈ V) →
    (∀ m, ∀ v ∈ V, v ≠ r m → v ≠ r (m + 1) →
      0 < det3 (r (m + 1) - r m) (v - r m) u ∨
        det3 (r (m + 1) - r m) (v - r m) u = 0 ∧ 0 < det3 (r (m + 1) - r m) (v - r m) w) →
    SidesCanSlide r u i j σ → IsLocallyRupert V

/-- **Where the area of the shadow is stationary, the view is not free.** Let `r 0, r 1, …` be the outline of the shadow along `u`
(other vertices may be on its sides), and suppose that the shadow is not contained in a line. Half the sum of the cross products
`r m × r (m + 1)` is the area vector of the outline, a closed polygon in space. If it is parallel to `u`, then the view is not free.

Why: The area of the shadow along a unit vector near `u` is the inner product with the area vector, so it is stationary at `u`. In
a motion that moves all corners to the inside, the area would shrink at a positive rate. -/
def ViewWithStationaryAreaIsNotFree : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) [NeZero k] (r : ZMod k → ℝ³) (u : ℝ³) (c : ℝ), (∀ m, r m ∈ V) →
    (∀ m, ∀ v ∈ V, 0 ≤ det3 (r (m + 1) - r m) (v - r m) u) →
    (∃ m, ∃ v ∈ V, 0 < det3 (r (m + 1) - r m) (v - r m) u) →
    ∑ m, cross (r m) (r (m + 1)) = c • u → ¬ FreeAt V u

/-- **A zigzag outline is not free.** Let `r 0, r 1, …` be the outline of the shadow along `u` (other vertices may be on its sides), and
suppose that the shadow is not contained in a line. If the middles of all sides have the same height, then the view is not free. So
the corners alternate between two heights, or all have the same height.

Why: The area of the shadow is stationary (`ViewWithStationaryAreaIsNotFree`). -/
def ZigzagShadowIsNotFree : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) [NeZero k] (r : ZMod k → ℝ³) (u : ℝ³) (s : ℝ), (∀ m, r m ∈ V) →
    (∀ m, ∀ v ∈ V, 0 ≤ det3 (r (m + 1) - r m) (v - r m) u) →
    (∃ m, ∃ v ∈ V, 0 < det3 (r (m + 1) - r m) (v - r m) u) →
    (∀ m, ⟪u, r m⟫ + ⟪u, r (m + 1)⟫ = s) → ¬ FreeAt V u

end AnySlidingSides

section PerpendicularChordsAtPentagon

open scoped RealInnerProductSpace in
/-- **Two chords perpendicular to a pentagon.** The points `p 0, …, p 4` are the corners of a strictly convex pentagon, in this order. Its plane has the unit normal `n`.
The solid is the hull of the three corners `p 1`, `p 2`, `p 4` and of two chords perpendicular to the plane. The chord over `p 0` goes from the height `-b₁` to `b₂`, and
the chord over `p 3` from `-a₁` to `a₂`. Let `v = p 3 - p 0`, and let `d ≥ 0` be at least `b₂ - a₂` and `a₁ - b₁`. If
- `⟪v, p 1 - p 0⟫` or `⟪v, p 4 - p 0⟫` is greater than `b₁ d`, and
- `⟪v, p 2 - p 0⟫` or `⟪v, p 4 - p 0⟫` is less than `|v|² - a₂ d`,

then the solid is locally Rupert. (The vector `m` only fixes the orientation of the pentagon. It can be `n` or `-n`.)

If both chords have their middle in the plane, then `d` is the difference of half their lengths.

Why: Look along `n - v / k`, with `k` a little greater than `d`. In this view the chords are on one line. The lower end over `p 0` and the upper end over `p 3` are the two ends of this line,
and the other two ends are strictly inside the shadow. So the outline has at most five corners, and the two conditions say that it is unimodal. -/
def ChordsPerpendicularToPentagonLocally : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ d : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) →
    0 < b₁ → 0 < a₂ → -b₁ < b₂ → -a₂ < a₁ → 0 ≤ d → b₂ - a₂ ≤ d → a₁ - b₁ ≤ d →
    (b₁ * d < ⟪p 3 - p 0, p 1 - p 0⟫ ∨ b₁ * d < ⟪p 3 - p 0, p 4 - p 0⟫) →
    (⟪p 3 - p 0, p 2 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d ∨ ⟪p 3 - p 0, p 4 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d) →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n}

open scoped RealInnerProductSpace in
/-- **Two equal chords perpendicular to a pentagon.** The solid is as in `ChordsPerpendicularToPentagonLocally`. Suppose that the chord over `p 0` reaches at least as
far down as the chord over `p 3`, and that the chord over `p 3` reaches at least as far up as the chord over `p 0`. For example, the two chords are equal and at the same height. Then
the solid is locally Rupert, without any further condition.

Why: Here `d = 0`, and the two conditions say that the lines `p 1 p 4` and `p 2 p 4` cross the diagonal `p 0 p 3` inside. -/
def PentagonWithEqualChordsLocally : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) →
    0 < b₁ → 0 < a₂ → -b₁ < b₂ → -a₂ < a₁ → b₂ ≤ a₂ → a₁ ≤ b₁ →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n}

open scoped RealInnerProductSpace in
/-- **A chord that is higher than all points of the plane.** The solid is the hull of finitely many points `F` of a plane with unit normal `n` and of two chords
perpendicular to the plane, over `B` and over `A`. Let `e` and `f` be perpendicular directions in the plane. The *height* of a point `q` is `⟪f, q - B⟫`. Suppose that
all points of `F` have positive heights, or height `0` and are ahead of `B` in the direction `e`. (For example, a face contains the chord over `B` and a point `X`, and `e = X - B`.)
If `A` is higher than all points of `F`, then the solid is locally Rupert.

Why: Look along `e`, tilted a little toward `-f`. The outline consists of the four ends of the chords, and it is unimodal. -/
def HighChordLocally : Prop :=
  ∀ (F : Finset ℝ³) (B A n f e : ℝ³) (b₁ b₂ a₁ a₂ : ℝ), ‖n‖ = 1 → e ≠ 0 → f ≠ 0 → ⟪e, f⟫ = 0 → ⟪e, n⟫ = 0 → ⟪f, n⟫ = 0 →
    0 < b₁ → 0 < b₂ → 0 < a₁ → 0 < a₂ → ⟪n, A - B⟫ = 0 → (∀ q ∈ F, ⟪n, q - B⟫ = 0) →
    (∀ q ∈ F, 0 < ⟪f, q - B⟫ ∨ 0 = ⟪f, q - B⟫ ∧ 0 < ⟪e, q - B⟫) →
    0 < ⟪f, A - B⟫ → (∀ q ∈ F, ⟪f, q - B⟫ < ⟪f, A - B⟫) →
    IsLocallyRupert (F ∪ {B - b₁ • n, B + b₂ • n, A - a₁ • n, A + a₂ • n})

open scoped RealInnerProductSpace in
/-- **The altitude wall.** The solid is as in `HighChordLocally`, and the plane contains the middles `B` and `A` of the chords. Half their lengths are `b` and `a`. The *height* of `q`
is `h q = ⟪f, q - B⟫` and its *depth* is `d q = ⟪e, q - B⟫`. Let `Y` be the highest point of `F` (if there are several, the deepest of them). The solid is locally Rupert if
- `a (h Y) < b (h Y - h A)`, or
- `A` is lower than `Y`, `b (h Y - h A) < a (h Y)`, and the depth of `A` is between `0` and the depth of `Y`.

Why: Look along `e`, tilted a little toward `-f`. In the first case the outline is the triangle of the chord over `B` and the point `Y`. In the second case it is the pentagon of the two
chords and `Y`, and the depths increase, or decrease, from the chord over `B` through that over `A` to `Y`. -/
def AltitudeWallLocally : Prop :=
  ∀ (F : Finset ℝ³) (B A Y n f e : ℝ³) (b a : ℝ) (h d : ℝ³ → ℝ), (∀ q, h q = ⟪f, q - B⟫) → (∀ q, d q = ⟪e, q - B⟫) →
    ‖n‖ = 1 → e ≠ 0 → f ≠ 0 → ⟪e, f⟫ = 0 → ⟪e, n⟫ = 0 → ⟪f, n⟫ = 0 → 0 < b → 0 < a →
    ⟪n, A - B⟫ = 0 → (∀ q ∈ F, ⟪n, q - B⟫ = 0) → (∀ q ∈ F, 0 < h q ∨ 0 = h q ∧ 0 < d q) → 0 < h A →
    Y ∈ F → (∀ q ∈ F, h q ≤ h Y ∧ (h q = h Y → d q ≤ d Y)) →
    (a * h Y < b * (h Y - h A) ∨
      h A < h Y ∧ b * (h Y - h A) < a * h Y ∧ (0 < d A ∧ d A < d Y ∨ d Y ≤ d A ∧ d A ≤ 0)) →
    IsLocallyRupert (F ∪ {B - b • n, B + b • n, A - a • n, A + a • n})

end PerpendicularChordsAtPentagon

section TricappedNoperts

/-! ## Caps near a hub

Let `0123` be a tetrahedron with caps `4`, `5`, `6` on its three faces at the vertex `0`, the *hub*. The face `123` is the *base*. A cap
is a vertex of degree 3. -/

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

/-- **A pentagon with a level side.** The shadow of seven points along `u` is a pentagon `r 0, …, r 4`. The corners `r 0` and `r 1` have the same height, and no
corner is higher than they are, or no corner is lower. The feet of the corners on the line through `r 0` and `r 1` are in the order `r 1, r 2, r 3, r 4, r 0`.
Then the solid is locally Rupert. -/
def PentagonWithLevelSideLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 5 → Fin 7), HasOutline x u r → ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∨ ∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) →
    (∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0) → IsLocallyRupert (Finset.univ.image x)

/-- **A shadow with a level chord.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`. The two corners `a = r 0` and `b = r c` have the
same height. They divide the outline into two chains. The feet of the corners on the line `ab` are in order along both chains. No corner of one chain is lower than
`a` and `b`, and no corner of the other chain is higher. Then the solid is locally Rupert.

If `ab` is a side of the shadow, one chain has no other corners. For seven points and a pentagon this is `PentagonWithLevelSideLocally`. For a quadrilateral compare
`QuadrilateralShadowWithLevelSideLocally`: There the feet and the heights of the other two corners are arbitrary, but `ab` must be a side.

Why: Tilt the view a little about `ab`. Then the corners of the first chain are strictly higher than `a` and `b`, and those of the second chain strictly lower. Turn
the solid about the line `ab`. On the screen all these corners move perpendicular to `ab`, toward `ab`. Because the feet are in order, this direction points into the
shadow at each of them. -/
def ShadowWithLevelChordLocally : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n) (c : Fin (k + 3)), Function.Injective r → HasOutline x u r →
    ⟪u, x (r c) - x (r 0)⟫ = 0 →
    (∀ i, i < c → 0 < ⟪x (r c) - x (r 0), x (r (i + 1)) - x (r i)⟫) →
    (∀ i, c ≤ i → ⟪x (r c) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0) →
    ((∀ i, i < c → 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∧ (∀ i, c < i → ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨
      (∀ i, i < c → ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∧ (∀ i, c < i → 0 ≤ ⟪u, x (r i) - x (r 0)⟫)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **In a quadrilateral outline of a nopert, two opposite corners are above the two others.** The shadow of seven points along `u` is a quadrilateral `a b c d`, and the
other three points project strictly inside. If the solid is not locally Rupert, then `a` and `c` are at least as high as `b` and `d`, or `b` and `d` are at
least as high as `a` and `c`. (Up is the direction `u`.) Compare `QuadrilateralShadowAlternates`, where it is known which diagonal is above. -/
def QuadrilateralOutlineAlternates : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 4 → Fin 7), Function.Injective x → Function.Injective r → HasOutline x u r →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    max ⟪x (r 1), u⟫ ⟪x (r 3), u⟫ ≤ min ⟪x (r 0), u⟫ ⟪x (r 2), u⟫ ∨ max ⟪x (r 0), u⟫ ⟪x (r 2), u⟫ ≤ min ⟪x (r 1), u⟫ ⟪x (r 3), u⟫

open scoped RealInnerProductSpace NNReal in
/-- **A pentagon with a triangle in front.** The shadow of a solid along `u` is the pentagon `r 0, …, r 4`. Suppose that the plane of `r 0`, `r 2`, `r 3` is in front of the corners `r 1` and `r 4`:
It has a normal `m` toward the viewer, and `r 1` and `r 4` are behind it. For example, this holds if `r 0`, `r 2`, `r 3` is a visible face. If the heights increase strictly along one of the paths
`r 0, r 1, r 2` or `r 0, r 4, r 3` or `r 3, r 2, r 1` or `r 2, r 3, r 4`, then the solid is locally Rupert. (Up is the direction `u`, toward the viewer.)

Why: On such a path, two corners have a higher neighbor. So only one pair of corners that are not neighbors can still be two peaks. The other diagonal of these four corners is `r 0 r 2` or
`r 0 r 3`. It is in the front plane, so at the crossing it is above the segment between the two peaks. But its ends are not higher than the peaks. This is a contradiction, so the outline is
unimodal. -/
def PentagonWithTriangleInFrontLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin 5 → Fin n), Function.Injective r → HasOutline x u r →
    ∀ m : ℝ³, 0 < ⟪m, u⟫ → ⟪m, x (r 2) - x (r 0)⟫ = 0 → ⟪m, x (r 3) - x (r 0)⟫ = 0 → ⟪m, x (r 1) - x (r 0)⟫ < 0 → ⟪m, x (r 4) - x (r 0)⟫ < 0 →
    let h := fun i => ⟪x (r i), u⟫
    (h 0 < h 1 ∧ h 1 < h 2 ∨ h 0 < h 4 ∧ h 4 < h 3 ∨ h 3 < h 2 ∧ h 2 < h 1 ∨ h 2 < h 3 ∧ h 3 < h 4) →
    IsLocallyRupert (Finset.univ.image x)

section PentagonalOutlines

open scoped RealInnerProductSpace

/-- **What a pentagonal outline tells about the heights.** Five vertices `r 0, …, r 4` of a solid satisfy the affine relation
`p • x (r 2) + q • x (r 4) = a • x (r 0) + b • x (r 1) + x (r 3)` with `a, b ≥ 0`. Let `O` be the set of the views in which they are the corners of the outline, in this order, and
the diagonal from `r 0` to `r 3` is in front of the diagonal from `r 1` to `r 4`. Suppose that the solid is not locally Rupert. Then in every view in `O`, with `k = q - a`:
* `r 0` is higher than `r 1`.
* If `k ≤ 1`, then `r 2` is higher than `r 1`. If `k ≥ 0`, then `r 0` is higher than `r 4`.
* One more linear inequality holds between these three differences of heights. It depends on whether `k ≤ 0`, `0 ≤ k ≤ 1` or `1 ≤ k`.

(Up is the direction `u`, toward the viewer. The statement says which vectors `d` point upward.) On the closure of `O` the same inequalities hold with `≥`.
(If `O` is not empty, then `p, q > 0` follows.) Every pentagonal outline with corners that are not coplanar can be numbered in this way (`PentagonalOutlineHasNumbering`), and coplanar corners are impossible
(`FlatOutlineLocally`). The condition about the diagonals is necessary: The mirror image in a plane perpendicular to `u` has the same outline and the
same relation, but all differences of heights change their signs.

An example is the Septopert with `r = ![0, 6, 1, 3, 4]`, `u = (-1, -1, 1)`, `p = a = 1 / 2`, `q = 1`, `b = 0`.

Why: The outline is not unimodal, so two corners that are not neighbors are peaks. For any four of the corners, the relation tells which diagonal is in front, and the two ends of
the diagonal behind cannot both be higher than the two ends of the diagonal in front. This leaves five orders of the heights. In three of them `r 2` is higher than `r 1`
and `r 0` is higher than `r 4`. The relation also holds for the heights, and so one of the two other orders needs `k < 0`, and the last one needs `k > 1`. -/
def PentagonalOutlineInequalities : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 5 → Fin n) (a b p q : ℝ), Function.Injective r → 0 ≤ a → 0 ≤ b → p + q = 1 + a + b →
    p • x (r 2) + q • x (r 4) = a • x (r 0) + b • x (r 1) + x (r 3) → ¬ IsLocallyRupert (Finset.univ.image x) →
    let O := {u | HasOutline x u r ∧ ∃ y ∈ segment ℝ (x (r 0)) (x (r 3)), ∃ z ∈ segment ℝ (x (r 1)) (x (r 4)), ∃ t : ℝ, 0 < t ∧ y - z = t • u}
    let k := q - a
    let Z := x (r 0) - x (r 1)
    let X := x (r 2) - x (r 1)
    let Y := x (r 0) - x (r 4)
    ∀ d, (d = Z ∨ k ≤ 1 ∧ d = X ∨ 0 ≤ k ∧ d = Y ∨ k ≤ 0 ∧ d = q • Y - k • Z ∨
        (0 ≤ k ∧ k ≤ 1) ∧ d = (p * k) • X + (q * (1 - k)) • Y - (k * (1 - k)) • Z ∨ 1 ≤ k ∧ d = p • X - (1 - k) • Z) →
      (∀ u ∈ O, 0 < ⟪u, d⟫) ∧ ∀ u ∈ closure O, 0 ≤ ⟪u, d⟫

/-- **The numbering for `PentagonalOutlineInequalities` exists.** The outline of a view is a pentagon, and its five corners are not coplanar. Then the corners can be numbered again, by a rotation and perhaps a
reversal of the cyclic order, such that the affine relation between them has the form `p • y 2 + q • y 4 = a • y 0 + b • y 1 + y 3` with `p, q > 0` and `a, b ≥ 0`, and the diagonal from `y 0` to
`y 3` is in front of the diagonal from `y 1` to `y 4`.

Why: The coefficient of a corner in the affine relation is positive if and only if one of the two diagonals of the other four corners is in front, and which one is given by the cyclic order. Among
three consecutive corners there are always a positive and a negative coefficient, because a line separates these three from the other two on the screen. So the signs
alternate around the pentagon, except at one place, where two neighbors have the same sign or one coefficient is zero. Reversing the order exchanges the two signs. -/
def PentagonalOutlineHasNumbering : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin 5 → Fin n), Function.Injective r → HasOutline x u r → ¬ Coplanar ℝ (Set.range fun i => x (r i)) →
    ∃ (c : Fin 5) (r' : Fin 5 → Fin n), ((r' = fun i => r (c + i)) ∨ r' = fun i => r (c - i)) ∧ HasOutline x u r' ∧
      (∃ y ∈ segment ℝ (x (r' 0)) (x (r' 3)), ∃ z ∈ segment ℝ (x (r' 1)) (x (r' 4)), ∃ t : ℝ, 0 < t ∧ y - z = t • u) ∧
      ∃ a b p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < p ∧ 0 < q ∧ p + q = 1 + a + b ∧ p • x (r' 2) + q • x (r' 4) = a • x (r' 0) + b • x (r' 1) + x (r' 3)

/-- **A flat outline.** The outline of a view is a polygon with three or more corners, and all its corners are in one plane. Then the solid is locally Rupert. The other vertices may be anywhere in front
of the plane or behind it.

Why: The height is an affine function on the polygon, so a corner that is not lower than its two neighbors is a highest corner. If the plane is not perpendicular to the view, there are at most two highest corners, and
they are neighbors: The outline is unimodal. Otherwise tilt the view a little. -/
def FlatOutlineLocally : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → HasOutline x u r →
    Coplanar ℝ (Set.range fun i => x (r i)) → IsLocallyRupert (Finset.univ.image x)

end PentagonalOutlines

section PairOfOutlines

open scoped RealInnerProductSpace in
/-- **Three consecutive corners of an outline.** Let `r 0, r 1, …` be the outline of a view `u`, with any number of corners. For three consecutive corners, `b i` is a linear function of the view: `b i u` is twice the signed area of
the triangle of `r i`, `r (i + 1)`, `r (i + 2)` on the screen, times the length of `u`. The outline is convex, so all `b i u` have the same sign. Let `z` be any vector such that no `b i z` has the opposite sign.
If the solid is not locally Rupert, then the angle between `u` and `z` is acute (for `z ≠ 0`), and it is at most 90 degrees if `u` is only a limit of such views.

The vector `z` does not have to be a view with this outline. There is no other condition: The outline may have parallel sides, and corners may have equal heights.

Why: Suppose that `⟪u, z⟫ < 0`. Then a view `y` strictly between `u` and `z` is perpendicular to `u`. On the way from `u` to `y` all `b i` keep their sign, so the shadow of the closed path `r 0, r 1, …` remains strictly convex.
(It changes continuously, so it cannot wind around twice.) But the height `⟪u, x⟫` does not change in the direction `y`. So it is a linear function on the screen of `y`, and a linear function on a strictly convex polygon is unimodal.
Therefore the view `u` is unimodal. If `⟪u, z⟫ = 0`, move `u` a little.

Compare `ClosedCellQ4`: For four corners, it says that four differences of corners have the same sign on all views with this outline. Here the number of corners is arbitrary. -/
def ConsecutiveCornersOfAnOutline : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → ¬ IsLocallyRupert (Finset.univ.image x) →
    let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    ∀ z : ℝ³, (∀ u, HasOutline x u r → (∀ i, 0 ≤ b i u * b i z) → z ≠ 0 → 0 < ⟪u, z⟫) ∧
      ∀ u ∈ closure {u | HasOutline x u r ∧ ∀ i, 0 ≤ b i u * b i z}, 0 ≤ ⟪u, z⟫

/-- **Two outlines, and no lengths or angles.** Let `v` be a view of a solid with the outline `r`, and let `w ≠ 0` be a view with the outline `r'`, or a limit of such views. Both outlines may have any number of corners. As in
`ConsecutiveCornersOfAnOutline`, the numbers `b i u` are the signed areas for three consecutive corners of `r`, and `b' i u` are those for `r'`. Suppose:
* No `b i w` has the sign opposite to `b i v`.
* No `b' i v` has the sign of `b' i` on the views near `w` with the outline `r'`.

Then the solid is locally Rupert, and so is its image under every linear bijection `A`.

So this is a test for the shape up to linear maps. The two conditions are independent of each other. They use only the signs of determinants. An example is `BipyramidOverFoldedPentagonLocally`.

How this is related to `InvisibilitySignPair`: The last step is the same. Two views that are not unimodal fix opposite signs of one inner product, and this is impossible, because the inner product is symmetric. In that
statement the order of the heights at each of the two views is given, and one has to show that this order fixes the sign. Here `ConsecutiveCornersOfAnOutline` does this for all orders that are not unimodal together. So no
orders have to be listed, equal heights are allowed, `w` may be a limit of views, and there is one condition on the outline `r` and another one on `r'`.

Why: If the solid is not locally Rupert, then `ConsecutiveCornersOfAnOutline` for `r` gives `⟪v, w⟫ > 0`, and for `r'` it gives `⟪w, -v⟫ ≥ 0`. A linear bijection multiplies all the determinants by the same number, and outlines remain outlines. -/
def TwoOutlinesWithOppositeTurnsLocally : Prop :=
  ∀ (n k l : ℕ) (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (r' : Fin (l + 3) → Fin n) (v w : ℝ³), Function.Injective r → Function.Injective r' →
    let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    let b' := fun i => det3 (x (r' (i + 1)) - x (r' i)) (x (r' (i + 2)) - x (r' (i + 1)))
    HasOutline x v r → (∀ i, 0 ≤ b i v * b i w) →
    w ≠ 0 → w ∈ closure {w' | HasOutline x w' r' ∧ ∀ i, b' i v * b' i w' ≤ 0} →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end PairOfOutlines

section TripleOfOutlines

/-- **Three or more outlines, and no lengths or angles.** This extends `TwoOutlinesWithOppositeTurnsLocally`. There are `m` outlines `r j` of one solid, with any number of corners. For each of them there are two vectors:
* `u j` is a view with the outline `r j`, or a limit of such views.
* `z j` is any vector such that the turns of `r j` do not have the wrong sign. As in `ConsecutiveCornersOfAnOutline`, `b j i` is the signed area for three consecutive corners of `r j`, and `b j i (z j)` must not have the
  sign opposite to `b j i` on the views near `u j`.

Suppose that the pairs are balanced: The sum of the products `u j p * z j q + u j q * z j p` is zero for all coordinates `p` and `q`. (In other words, the sum of `B (u j) (z j)` is zero for every symmetric bilinear form `B`.)
Suppose also that one pair is strict: `u j` is a view with the outline `r j` and `z j ≠ 0`, or `u j ≠ 0` and no turn `b j i (z j)` is zero.

Then the solid is locally Rupert, and so is its image under every linear bijection `A`.

The simplest balanced pairs `(u, z)` are:
* Two outlines: `(v, w)` and `(w, -v)`. This is `TwoOutlinesWithOppositeTurnsLocally`.
* A middle outline: `(u, -(v + w))`, `(v, u)` and `(w, u)`. There are two separate conditions, one on `u` and one on `v + w`.
* A cycle: `(u, v - w)`, `(v, w - u)` and `(w, u - v)`. An example is `BipyramidWithThreeOutlinesLocally`.

The two vectors of a pair have different roles, but the sum does not change if they are exchanged. So in each list any pair may be written in the other order. The signs are free, too: `-u` has the same outline as `u`.

Why: Suppose that the image of the solid under `A` is not locally Rupert. Then `ConsecutiveCornersOfAnOutline` gives `⟪A (u j), A (z j)⟫ ≥ 0` for each `j`, and `> 0` for the strict pair. But the sum of these inner products is zero, because
`⟪A u, A z⟫` is a symmetric bilinear form in `u` and `z`. -/
def SeveralOutlinesWithBalancedTurnsLocally : Prop :=
  ∀ (n m : ℕ) (x : Fin n → ℝ³) (k : Fin m → ℕ) (r : ∀ j, Fin (k j + 3) → Fin n) (u z : Fin m → ℝ³), (∀ j, Function.Injective (r j)) →
    let b := fun j i => det3 (x (r j (i + 1)) - x (r j i)) (x (r j (i + 2)) - x (r j (i + 1)))
    (∀ j, u j ∈ closure {u' | HasOutline x u' (r j) ∧ ∀ i, 0 ≤ b j i u' * b j i (z j)}) →
    (∀ p q, ∑ j, (u j p * z j q + u j q * z j p) = 0) →
    (∃ j, (HasOutline x (u j) (r j) ∧ z j ≠ 0) ∨ (u j ≠ 0 ∧ ∀ i, b j i (z j) ≠ 0)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TripleOfOutlines

section CrossingOnASegment

open scoped RealInnerProductSpace in
/-- **A corner that passes between two others, along a segment of views.** Each point of the segment from `w₀` to `w₁` is a view with the pentagon `b, c, p, e, q` as the outline, or a limit of such views. Suppose:
* At both ends of the segment, `p` is lower than `q`. (The height is measured along the view.)
* At `w₀`, the corner `e` is not lower than `q`. At `w₁` it is lower.
* At the vector `x b - x c`, no turn of the outline has the wrong sign. As in `ConsecutiveCornersOfAnOutline`, `a i` is the signed area for three consecutive corners. Two of the five numbers `a i (x b - x c)` are zero in any case.
  This condition does not use lengths or angles.

Then the solid is locally Rupert. No view of the segment is named, and equal heights at `w₀` are allowed.

Why: On the segment, `e` comes down through the height of `q`. There `p` is lower than both. So a little later `p < e < q` (heights), and this is still true for a view next to the segment with this outline. If the solid is not locally
Rupert, then `ConsecutiveCornersOfAnOutline` says that `b` is higher than `c` at this view. Now `p, e, q` go up and `b, c` go down. Whatever the other two sides do, the outline is unimodal. -/
def CornerThatPassesBetweenTwoOthersLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (b c p e q : Fin n) (w₀ w₁ : ℝ³), let r := ![b, c, p, e, q]
    let a := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    Function.Injective r → segment ℝ w₀ w₁ ⊆ closure {w | HasOutline x w r ∧ ∀ i, 0 ≤ a i w * a i (x b - x c)} →
    ⟪w₀, x p⟫ < ⟪w₀, x q⟫ → ⟪w₀, x q⟫ ≤ ⟪w₀, x e⟫ →
    ⟪w₁, x p⟫ < ⟪w₁, x q⟫ → ⟪w₁, x e⟫ < ⟪w₁, x q⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- A pair of vectors `(u, z)` is a *row* of the solid if there is one of these two reasons for `⟪A u, A z⟫ ≥ 0`, for all linear images (under `A`) that are not locally Rupert:
* `z` is a multiple of `u`, and the factor is not negative.
* `u` is a view with an outline `r`, or a limit of such views, and no turn of `r` at `z` has the wrong sign. This is `ConsecutiveCornersOfAnOutline`.

An example of the second kind: The outline is a quadrilateral, and `z = x i - x j`, where `i` is an end of the front diagonal and `j` is an end of the other diagonal (`CrossingOnASegment.front_diagonal`). -/
def IsRow {n : ℕ} (x : Fin n → ℝ³) (u z : ℝ³) : Prop :=
  (∃ s : ℝ, 0 ≤ s ∧ z = s • u) ∨
  ∃ (k : ℕ) (r : Fin (k + 3) → Fin n), Function.Injective r ∧
    let a := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ a i u' * a i z}

/-- A row `(u, z)` is *strict* if `u` and `z` are not zero and, in the second case, `u` itself is a view with the outline `r`, or no turn is zero at `z`. Then `⟪A u, A z⟫ > 0`. -/
def IsStrictRow {n : ℕ} (x : Fin n → ℝ³) (u z : ℝ³) : Prop :=
  u ≠ 0 ∧ z ≠ 0 ∧ ((∃ s : ℝ, 0 ≤ s ∧ z = s • u) ∨
  ∃ (k : ℕ) (r : Fin (k + 3) → Fin n), Function.Injective r ∧
    let a := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ a i u' * a i z} ∧ (HasOutline x u r ∨ ∀ i, a i z ≠ 0))

/-- The pair `(w, d)` is a sum of rows `(u j, z j)`: The symmetric matrix `w * dᵀ + d * wᵀ` is the sum of the matrices `u j * (z j)ᵀ + z j * (u j)ᵀ`. (Positive factors can be put into `z j`.) -/
def IsSumOfRows {n : ℕ} (x : Fin n → ℝ³) (w d : ℝ³) : Prop :=
  ∃ (m : ℕ) (u z : Fin m → ℝ³), (∀ j, IsRow x (u j) (z j)) ∧ ∀ s t, w s * d t + w t * d s = ∑ j, (u j s * z j t + u j t * z j s)

/-- A sum of rows with at least one strict row. -/
def IsStrictSumOfRows {n : ℕ} (x : Fin n → ℝ³) (w d : ℝ³) : Prop :=
  ∃ (m : ℕ) (u z : Fin m → ℝ³), (∀ j, IsRow x (u j) (z j)) ∧ (∃ j, IsStrictRow x (u j) (z j)) ∧
    ∀ s t, w s * d t + w t * d s = ∑ j, (u j s * z j t + u j t * z j s)

open scoped RealInnerProductSpace in
/-- **Sums of rows give comparisons of heights.** Suppose that the image of the solid under `A` is not locally Rupert. If `(w, d)` is a sum of rows, then `⟪A w, A d⟫ ≥ 0`, and `> 0` if one of the rows is strict. For `d = x i - x j`
this says that `i` is higher than `j` in the view `A w` of the image. The sum does not depend on `A`.

Why: This is true for each row, by `ConsecutiveCornersOfAnOutline`. The inner product `⟪A w, A d⟫` is linear in the symmetric matrix `w * dᵀ + d * wᵀ`. Compare `SeveralOutlinesWithBalancedTurnsLocally`: There the sum of the rows is
zero, which is a contradiction. -/
def SumsOfRowsAreNonnegative : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (w d : ℝ³) (A : ℝ³ ≃ₗ[ℝ] ℝ³), ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
    (IsSumOfRows x w d → 0 ≤ ⟪A w, A d⟫) ∧ (IsStrictSumOfRows x w d → 0 < ⟪A w, A d⟫)

/-- **A crossing on a segment, and no lengths or angles.** The outline and the segment are as in `CornerThatPassesBetweenTwoOthersLocally`. Each of the four comparisons of heights (`p < q` at both ends, `q ≤ e` at `w₀` and
`e < q` at `w₁`) is a sum of rows. Then the solid is locally Rupert, and so is its image under every linear bijection `A`.

Why: Suppose that the image under `A` is not locally Rupert. By `SumsOfRowsAreNonnegative` the four comparisons are true for the image. The other conditions are the same for the solid and for its image. So
`CornerThatPassesBetweenTwoOthersLocally` applies to the image.

The unimodal view is somewhere on the segment, but its place depends on `A`. This is the difference from `SeveralOutlinesWithBalancedTurnsLocally`. -/
def CrossingFromRowsLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (b c p e q : Fin n) (w₀ w₁ : ℝ³), let r := ![b, c, p, e, q]
    let a := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    Function.Injective r → segment ℝ w₀ w₁ ⊆ closure {w | HasOutline x w r ∧ ∀ i, 0 ≤ a i w * a i (x b - x c)} →
    IsStrictSumOfRows x w₀ (x q - x p) → IsSumOfRows x w₀ (x e - x q) →
    IsStrictSumOfRows x w₁ (x q - x p) → IsStrictSumOfRows x w₁ (x q - x e) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end CrossingOnASegment

/-- **Two perpendicular planes through a diagonal.** Let `a` and `b` be vertices of a solid, and let `u` and `w` be two directions such that `u`, `w` and `ab` are perpendicular
to each other. So the planes through `ab` perpendicular to `u` and to `w` divide space into four quadrants. Look along `u`. Suppose that each other vertex is hidden
strictly inside the shadow, or else its foot on the line `ab` is strictly between `a` and `b`, and it is strictly inside one of two opposite quadrants (the same two
for all vertices). Then the solid is locally Rupert. At least one vertex must be off the plane perpendicular to `w`.

If no vertex is hidden and all are in one quadrant, then `ab` is an edge with an acute angle.

Why: Turn the solid about the line `ab`. On the screen each vertex moves perpendicular to `ab`. In one of the two quadrants it moves to one side, and in the other to the other
side, always toward the line `ab`. An outline corner whose foot is between `a` and `b` moves into the shadow in this way, since it moves toward a point of the
segment `ab`. -/
def OppositeQuadrantsAtDiagonalLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b u w : ℝ³), a ∈ V → b ∈ V → u ≠ 0 → ⟪b - a, u⟫ = 0 → ⟪b - a, w⟫ = 0 → ⟪w, u⟫ = 0 → (∃ v ∈ V, ⟪w, v - a⟫ ≠ 0) →
    (∀ v ∈ V, v ≠ a → v ≠ b → (∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      0 < ⟪b - a, v - a⟫ ∧ ⟪b - a, v - b⟫ < 0 ∧ 0 < ⟪u, v - a⟫ * ⟪w, v - a⟫) → IsLocallyRupert V

/-- **A pentagon with a level side and two acute angles.** The same as `PentagonWithLevelSideLocally`, but only two conditions on the feet: The angles
between the level side `r 0`, `r 1` and the segments from its ends to the next corners are acute.

Why: The outline is convex, and the feet of the two neighbors are on the inner side of the ends. So the feet of all corners are in order. -/
def PentagonLevelSideAndAcuteAnglesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 5 → Fin 7), Function.Injective r → HasOutline x u r → ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∨ ∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) →
    ⟪x (r 1) - x (r 0), x (r 2) - x (r 1)⟫ < 0 → 0 < ⟪x (r 1) - x (r 0), x (r 4) - x (r 0)⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **A level side with a wide angle.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`, and all other vertices are strictly inside. The
side `r 0`, `r 1` is level, and all other corners are lower than this side, or all are higher. (Up is the direction `u`.) Suppose:
* The two sides next to the level side come closer to each other away from it: On the screen, the ray from `r 0` through its other neighbor `r (-1)` meets the
  line through `r 1` and `r 2`. In other words, the angles of the shadow at `r 0` and `r 1` add up to less than 180 degrees.
* One of these two angles is more than 90 degrees. (The side is perpendicular to `u`, so this can be seen from the angle in space.)

Then the view `u` is free, and so the solid is locally Rupert. If both angles are acute, compare `ShadowWithLevelChordLocally`: There the feet of the corners must be in order.
An example is given by the points `(0, 0, 0)`, `(4, 0, 0)`, `(5, 3, -2)`, `(4, 5, -1)`, `(2, 5, -3)`, `(3, 2, -6)`, with `u = (0, 0, 1)` and the first five as the outline.

What is new here is that the view `u` itself is free. That the solid is locally Rupert needs no wide angle: See `LevelSideWithConvergingNeighborsLocally`, which uses a view next to `u`.

Why: Because of the first condition, one direction `b` on the screen points to the inner side of every side except the level one. Turn the solid about the axis on the screen that is
perpendicular to `b`, at the height of the level side. Then each corner moves in the direction `b`, with a speed proportional to its depth below the level side. So all lower corners move into the
shadow, and `r 0` and `r 1` stand still. Forces at `r 0` and `r 1` alone are in balance only if they act along the line `r 0 r 1`. At a wide angle no such force is possible, since the
forces there push to the inner sides of the two sides. So `MotionWithoutCounterforcesIsFree` applies. -/
def LevelSideWithWideAngleIsFree : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → HasOutline x u r →
    ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫) →
    (∃ s t c : ℝ, 0 < s ∧ x (r 0) + s • (x (r (-1)) - x (r 0)) = x (r 1) + t • (x (r 2) - x (r 1)) + c • u) →
    (⟪x (r 1) - x (r 0), x (r (-1)) - x (r 0)⟫ < 0 ∨ ⟪x (r 0) - x (r 1), x (r 2) - x (r 1)⟫ < 0) →
    FreeAt (Finset.univ.image x) u ∧ IsLocallyRupert (Finset.univ.image x)

/-- **A level side between two parallel sides.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`, and all other vertices are strictly inside. The
side `r 0`, `r 1` is level, and all other corners are lower than this side, or all are higher. On the screen, the sides `r 0 r (-1)` and `r 1 r 2` are parallel, and the
angle at `r 0` is acute. This is the limit case of `LevelSideWithWideAngleIsFree`, and here one more inequality is needed. Let `z i` be the position of `r i` in the direction from `r 0` to
`r (-1)`, and `d i` the depth, both measured from `r 0`. Suppose that `z 2 / d 2 > z (-1) / d (-1)`, or that this holds with all positions measured from `r 1`. Then the view `u` is free,
and so the solid is locally Rupert.

The meaning of the inequality: Take a point of the side `r 0 r (-1)` and a point of the side `r 1 r 2` with the same depth. Then the second one is always farther in the direction
of the two sides. An example is given by the points `(0, 0, 0)`, `(4, 0, 0)`, `(5, 3, -2)`, `(4, 6, -1)`, `(2, 6, -4)`, `(3, 2, -6)`, with `u = (0, 0, 1)` and the first five as the outline.

The last inequality is needed only for the freedom of the view `u` itself. `LevelSideWithConvergingNeighborsLocally` shows without it that the solid is locally Rupert.

Why: Turn the solid such that each corner moves parallel to the two sides, from `r (-1)` to `r 0`, with a speed proportional to its depth. Then only the ends of the three sides at `r 0` and `r 1`
stay on their lines, and all others move to the inner side. Forces at these ends in balance consist of two opposite forces, perpendicular to the parallel sides. They act along a
common line, so the points where they act have the same depth and the same position in the direction of the sides. The inequality excludes this, and `MotionWithoutCounterforcesIsFree` applies. -/
def LevelSideBetweenParallelSidesIsFree : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → HasOutline x u r →
    ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫) →
    det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0 →
    0 < ⟪x (r 1) - x (r 0), x (r (-1)) - x (r 0)⟫ →
    let z := fun i => ⟪x (r (-1)) - x (r 0), x (r i) - x (r 0)⟫
    let d := fun i => |⟪u, x (r i) - x (r 0)⟫|
    (z (-1) / d (-1) < z 2 / d 2 ∨ (z (-1) - z 1) / d (-1) < (z 2 - z 1) / d 2) →
    FreeAt (Finset.univ.image x) u ∧ IsLocallyRupert (Finset.univ.image x)

/-- **A level side whose neighbors come together.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`, and all other vertices are strictly inside. The
side `r 0`, `r 1` is level. No other corner is higher than this side, or no other corner is lower. (Up is the direction `u`.) Suppose that one of these holds:
* The angles of the shadow at `r 0` and `r 1` add up to less than 180 degrees: On the screen, the ray from `r 0` through its other neighbor `r (-1)` meets the
  line through `r 1` and `r 2`.
* They add up to 180 degrees, so the sides `r 0 r (-1)` and `r 1 r 2` are parallel on the screen, and no other corner has the same height as the level side.

Then the solid is locally Rupert.

If both angles are acute, the feet of the corners on the line `r 0 r 1` are in order, and this is the case of `ShadowWithLevelChordLocally` where the chord is a side. It contains
`PentagonWithLevelSideLocally` and `PentagonLevelSideAndAcuteAnglesLocally`. If one angle is wide, compare `LevelSideWithWideAngleIsFree`, where the view `u` itself is free.
Here only a view next to `u` is used. So a right angle is allowed, other corners may be level with the side, and for parallel sides the last inequality of
`LevelSideBetweenParallelSidesIsFree` is not needed. An example with two right angles is given by the points `(0, 0, 0)`, `(4, 0, 0)`, `(4, 3, -2)`, `(2, 5, -1)`, `(0, 3, -2)`,
`(2, 2, -6)`, with `u = (0, 0, 1)` and the first five as the outline.

Why: Say that no corner is higher than the side. Tilt the view a little about the side, such that all other corners become lower than it. Tilt again, such that one end of the side
gets lower than the other end, but not as low as the other corners. If this end is `r 1`, then only `r 0` is above it. The condition on the angles says that `r 2` is not farther than `r 1`
from the line through `r (-1)` and `r 0`. So `LevelLineOfRimLocally` applies at the corner `r 1`. If the sides are parallel, the tilt can change this, but not for the worse at
both ends: Choose the end to be lowered.

If the angles add up to more than 180 degrees, this argument fails. An example is the outline `(0, 0, 0)`, `(4, 0, 0)`, `(5, 3, -2)`, `(2, 5, -1)`, `(-1, 3, -2)`, with
`u = (0, 0, 1)`. The fourth corner is higher than its two neighbors. So in all views near `u`, only at an end of the level side are the higher and the lower corners not mixed, and
there a neighbor is too far away. -/
def LevelSideWithConvergingNeighborsLocally : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → HasOutline x u r →
    ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) →
    ((∃ s t c : ℝ, 0 < s ∧ x (r 0) + s • (x (r (-1)) - x (r 0)) = x (r 1) + t • (x (r 2) - x (r 1)) + c • u) ∨
      det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0 ∧ ∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ ≠ 0) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A vertex of degree 3 with a quadrilateral shadow.** Let `c` be a vertex of a solid with exactly three neighbors `d`, `p`, `r`. Look along the edge from `c` to `d`.
Suppose that the shadow has at most four corners: `c`, `p`, `r` and perhaps one more vertex `q`, and that all other vertices except `d` project
into its interior. If one of the angles `pcd` and `rcd` is acute, then the solid is locally Rupert.

In the statement `l`, `m` and `n` are zero on the faces `cdp`, `cdr` and `cpr`. There is no condition on the position of `q`: It may project into the triangle
`cpr`, or onto its side `pr`.

Why: If `q` projects outside the triangle `cpr`, this is `AcuteCornerLocally`: The segment `cq` passes above `pr`, since `cpr` is a face. If `q` projects
into the triangle, the shadow is a triangle (`TriangularCornerLocally`). If `q` is over the side `pr`, turn the view a little, so that `q` moves
out of the triangle and `d` moves into it. The angle is still acute. -/
def DegreeThreeTipQuadrilateralLocally : Prop :=
  ∀ (V : Finset ℝ³) (c d p q r : ℝ³) (l m n : ℝ³ →ᵃ[ℝ] ℝ), c ∈ V → d ∈ V → p ∈ V → q ∈ V → r ∈ V →
    (l c = 0 ∧ l d = 0 ∧ l p = 0 ∧ l q < 0 ∧ l r < 0) →
    (m c = 0 ∧ m d = 0 ∧ m r = 0 ∧ m p < 0 ∧ m q < 0) →
    (n c = 0 ∧ n p = 0 ∧ n r = 0 ∧ n d < 0 ∧ n q < 0) →
    (∀ v ∈ V, v ≠ c → v ≠ d → v ≠ p → v ≠ q → v ≠ r →
      ∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) →
    0 < ⟪p - c, d - c⟫ ∨ 0 < ⟪r - c, d - c⟫ → IsLocallyRupert V

end TricappedNoperts

section ChordsAtACorner

open scoped RealInnerProductSpace in
/-- **Two chords perpendicular to a pentagon, over the ends of two sides that do not meet.** The points `p 0, …, p 4` are the corners of a strictly convex pentagon, in this order.
Its plane has the unit normal `n`. The solid is the hull of the three corners `p 1`, `p 2`, `p 4` and of two chords perpendicular to the plane, with their middles at `p 0` and `p 3`.
Extend the sides `p 1 p 0` and `p 2 p 3` beyond `p 0` and `p 3`. If they are parallel or move apart, then the solid is locally Rupert, for all lengths of the chords.
(The vector `m` only fixes the orientation of the pentagon. It can be `n` or `-n`.)

Why: If they move apart, then there is a direction in the plane such that `p 0` is the lowest and `p 3` the highest corner (`HighChordLocally`). If they are parallel, look nearly along
them. The outline consists of the four ends of the chords and of `p 1` or `p 2`, whatever we want. If `p 3` is ahead of `p 0`, take `p 1`: The depths increase from `p 1` over the
ends of the first chord to those of the second. If `p 0` is ahead, take `p 2`. If they are level, the lengths of the chords decide, and equal chords are
`PentagonWithEqualChordsLocally`. -/
def ChordsAtOpenSidesLocally : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) → 0 < b → 0 < a →
    det3 (p 0 - p 1) (p 3 - p 2) m ≤ 0 →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n}

open scoped RealInnerProductSpace in
/-- **Two chords perpendicular to a pentagon, and an obtuse corner.** The solid is as in `ChordsAtOpenSidesLocally`. Suppose that `p 4` and the upper end `p 3 + a • n` of the second chord
are strictly on the same side of the plane through `p 1`, `p 2` and the upper end `p 0 + b • n` of the first chord. (For example, these three points span a face.) If
- the angle of the pentagon at `p 1` is at least 90 degrees, and
- the two ends of the first chord are seen from `p 1` under an angle of less than 90 degrees, that is, `b < ‖p 0 - p 1‖`,

then the solid is locally Rupert. The seven points can be the vertices of an octahedron with a capped face that has a mirror. (The Septopert has
these faces, but its three angles at the tip are equal, so the conditions are not satisfied.) Then `p 1` is the tip of the cap.

Why: By `ChordsAtOpenSidesLocally`, the sides `p 1 p 0` and `p 2 p 3` meet if we extend them. Look along the edge from `p 1` to `p 0 + b • n`, and tilt the view such that `p 1` is
a corner of the outline. The upper end of the second chord is hidden. The outline is `p 1`, `p 0 - b • n`, `p 4`, `p 3 - a • n`, `p 2`, or a part of it. The first angle says that `p 2` is not
deeper than `p 1`, and the second one says that `p 0 - b • n` is deeper. So if there are two peaks, then `p 4` is a valley between its neighbors. But then the two sides would not meet. -/
def ChordsAtAnObtuseCornerLocally : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) → 0 < b → 0 < a →
    0 < det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 4 - p 1) * det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 3 + a • n - p 1) →
    ⟪p 2 - p 1, p 0 - p 1⟫ ≤ 0 → b < ‖p 0 - p 1‖ →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n}

end ChordsAtACorner

section LeverAlongAnEdge

open scoped RealInnerProductSpace in
/-- **A lever along an edge.** Look at a solid with seven vertices along `e = x 5 - x 1`, so that `5` is seen exactly in front of `1`. Let `Q` be the set of views in which the outline is
a quadrilateral with the side `15`, and in which the diagonal from `5` is in front of the diagonal from `1`. Call a linear function `n` on the space admissible if it is positive at `e` and not
negative on `Q`. Suppose that for each admissible `n` there is a polygon `c` such that
* next to `e` there are views with the outline `c`, and
* the values of `n` are unimodal along `c`: Outside one side of `c`, each corner has a neighbor with a larger value.

Then the solid is locally Rupert. The polygon may depend on `n`. Next to `e`, one of the corners `1` and `5` is on the outline and hides the other one, and we can choose which one. The
hypothesis is about the shape only: It does not change under linear maps. So the conclusion is true for all lengths and angles. Examples are all folded roofs (`FoldedRoofLocally`), where
one polygon is enough, and many tilted roofs (`TiltedRoofLocally`), where both are needed.

Why: Suppose that it is not locally Rupert. In a quadrilateral outline, one pair of opposite corners is then above the other pair (`QuadrilateralOutlineAlternates`), and it is the pair in
front. So `5` is not below `1`, which says `⟪e, u⟫ ≥ 0`, for all `u` in `Q`. Therefore the height at the view `e` itself, `n = e`, is admissible. So the heights are unimodal along a polygon `c`.
The inequalities are strict, so they are still true for a view next to `e` with the outline `c`. But a unimodal outline makes the solid locally Rupert. (Compare
`LeverAtAVertexLocally`.) -/
def LeverAlongAnEdgeLocally : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    let e := x 5 - x 1
    let Q := {u : ℝ³ | ∃ i j : Fin 7, Function.Injective ![1, 5, i, j] ∧ HasOutline x u ![1, 5, i, j] ∧
      ∃ y ∈ segment ℝ (x 5) (x j), ∃ z ∈ segment ℝ (x 1) (x i), ∃ t : ℝ, 0 < t ∧ y - z = t • u}
    (∀ n : ℝ³, 0 < ⟪n, e⟫ → (∀ u ∈ Q, 0 ≤ ⟪n, u⟫) →
      ∃ (k : ℕ) (c : Fin (k + 3) → Fin 7), Function.Injective c ∧ e ∈ closure {w | HasOutline x w c} ∧
        ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → ⟪n, x (c i)⟫ < ⟪n, x (c (i - 1))⟫ ∨ ⟪n, x (c i)⟫ < ⟪n, x (c (i + 1))⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- A roof whose ridge need not be parallel to the base. The base has the diagonals from `-e` to `e`, where `e = p - s f`, and from `-f` to `f`. The ridge from `-R p + g` to
`r p + g` has the direction `p`. The last vertex is near `-f`, on the other side of the base. For `s = 0` and `R = r` this is `roof p f g r a b d`. -/
noncomputable def foldedRoof (p f g : ℝ³) (s r R a b d : ℝ) : Fin 7 → ℝ³ :=
  ![p - s • f, -f + d • (a • p + b • f - g), -(p - s • f), -(R • p) + g, r • p + g, f, -f]

/-- **Folded roofs are locally Rupert.** Let `p`, `f`, `g` be any three independent vectors, with any lengths and angles. The solid has the base `e`, `f`, `-e`, `-f` with
`e = p - s f`, a ridge with the direction `p` above it, and one more vertex a little below it. If `s ≠ 0`, the ridge is not parallel to the diagonal `e`, so `e`, `-e` and the ends of
the ridge are not in one plane. The conditions are:
* `|s| < 1`: The projection of the base along the ridge is the segment from `-f` to `f`.
* The plane through `f`, `-f` and the last vertex meets the line of the ridge. This point divides the ridge into two parts with the lengths `r + a` and `R - a` (times the length of `p`).
  Both are positive and at most 1.
* The last vertex is displaced toward `f`, and not too far: `0 < b` and `d (b + 1) ≤ 1`.

Why: We may assume `a = 0`: Replace `g` by `g - a p`. Look along the edge from the last vertex `1` to `f` (`LeverAlongAnEdgeLocally`). The outline is the ring `1, 0, 4, 3, 2`. The
views in `Q` are close to the ridge, in both directions: `p + ε (g - k f)` and `-p + ε (g - k f)`, where `|s| < k < 1` and `ε` is small. One end of the ridge is just inside the outline,
and the other one is a corner. The outline is a quadrilateral, and its diagonal from `f` to `-f` is in front. So an admissible function `n` is zero at `p`: The ridge is level. Also
`n(g) ≥ k n(f)`. It follows that the ridge is higher than `0` and `2`, and that `1` is lower than one of them. So only the ends of the ridge can be peaks. -/
def FoldedRoofLocally : Prop :=
  ∀ (p f g : ℝ³) (s r R a b d : ℝ), LinearIndependent ℝ ![p, f, g] → |s| < 1 → 0 < r + a → r + a ≤ 1 → 0 < R - a → R - a ≤ 1 →
    0 < b → 0 < d → d * (b + 1) ≤ 1 → IsLocallyRupert (Finset.univ.image (foldedRoof p f g s r R a b d))

/-- A roof whose ridge is neither parallel to the base nor in one plane with a diagonal of it. The base has the diagonal from `-f` to `f`, and the other diagonal has the direction `e` and is
lifted by `m g` (its midpoint is `p e + q f + m g`). The ridge has the midpoint `g` and the direction `r e - h f - t g`. The last vertex is near `-f`, on the other side of the base. Up to
translations, each solid with seven vertices such that `e`, `f`, `g` are independent has this form. -/
noncomputable def tiltedRoof (e f g : ℝ³) (r h t p q m a b d : ℝ) : Fin 7 → ℝ³ :=
  ![(1 + p) • e + q • f + m • g, -f + d • (a • e + b • f - g), (-1 + p) • e + q • f + m • g, -(r • e) + h • f + (1 + t) • g, r • e - h • f + (1 - t) • g, f, -f]

/-- **Folded and tilted roofs are locally Rupert.** Let `e`, `f`, `g` be any three independent vectors, with any lengths and angles. The nine numbers are the shape of the solid `tiltedRoof` up to
linear maps. The conditions are:
* The ridge is a little shorter than the diagonal below it: `3/4 ≤ r ≤ 19/20`. It is folded (`h`) and tilted (`t`) by at most `3/20`, both in the positive direction, with `0 < t ≤ 4 h`.
* The two diagonals of the base pass each other at a small distance, near their midpoints: `|p| ≤ 1/10`, `|q| ≤ 1/5` and `0 < m ≤ 1/5`.
* The last vertex is near `-f`: `0 < d ≤ 1/5`, `d b ≤ 3/5`, `-1/3 ≤ b`, `-1 ≤ a` and `a (1 + t) < r`. The last one says that the diagonal `56` is in front of `13` in the views `e - κ f` below.

So the interior of this region is an open set of shapes, and no bound on the angles is needed.

Why: Look along the edge from the last vertex `1` to `5` (`LeverAlongAnEdgeLocally`). In a shadow close to this view, the outline is `1, 0, 4, 3, 2` or `5, 0, 4, 3, 2`. Both occur. Let
`k = (h + t) / r`. The views in `Q` that we need are `e - κ f`, where `κ` is a little less than `k`: The outline is `1, 5, 3, 6`, and `4` is just inside, next to the side `53`. So an admissible
function has `n(e) ≥ k n(f)`. The rest is linear. If `n` is larger at `0` than at `4`, then it is larger at `4` than at `3`, and at `5` than at `2`: Take the outline with `5`. Only `5` and `0` can be
peaks. If `n` is larger at `4` than at `0`, then it is larger at `3` than at `2`, and at `0` than at `1`: Take the outline with `1`. Only `4` and `3` can be peaks. If the values at `0` and `4` are
equal, all these inequalities are true, and in the outline with `1` only `0` and `4` can be peaks. (To check the inequalities, write `n` as a combination of the three functions that are zero at two
of the vectors `x 5 - x 1`, `e - k f`, `x 0 - x 4`. The condition `t ≤ 4 h` is used for `n(x 3) > n(x 2)`.) -/
def TiltedRoofLocally : Prop :=
  ∀ (e f g : ℝ³) (r h t p q m a b d : ℝ), LinearIndependent ℝ ![e, f, g] →
    3 / 4 ≤ r → r ≤ 19 / 20 → h ≤ 3 / 20 → 0 < t → t ≤ 3 / 20 → t ≤ 4 * h →
    |p| ≤ 1 / 10 → |q| ≤ 1 / 5 → 0 < m → m ≤ 1 / 5 →
    0 < d → d ≤ 1 / 5 → d * b ≤ 3 / 5 → -1 / 3 ≤ b → -1 ≤ a → a * (1 + t) < r →
    IsLocallyRupert (Finset.univ.image (tiltedRoof e f g r h t p q m a b d))

open scoped RealInnerProductSpace in
/-- **Two corners become level on a path of views.** Take a solid with any number of vertices and a segment of views from `u₁` to `u₂`. (Up is the direction of the view.) The vertex `A` is not lower than `B` at
`u₁`, and lower than `B` at `u₂`. The outline may change on the way. But for each view of the open segment, up to finitely many exceptions, there is a side of the outline (from the corner `p` to `p + 1`), such that
every corner `i` that is not on this side has a neighbor `j` with one of these properties:
* `i` is `A` and `j` is `B`.
* `i` is not higher than `j` at `u₁`, and lower than `j` at `u₂`.
* `j` is `A`, and `i` is lower than `B` at both ends of the path.

Then the solid is locally Rupert.

Why: The differences of heights are linear on the path. So there is a view where `A` and `B` are level. Just after it, `A` is lower than `B`, but still higher than each vertex that is lower than `B` at both ends.
So only the two corners `p` and `p + 1` can be peaks, and they are neighbors. This is a unimodal view. Where it is depends on the angles of the solid. So this can work where no fixed finite list of views does. -/
def TwoCornersBecomeLevelOnAPathOfViews : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u₁ u₂ : ℝ³) (A B : Fin n) (S : Set ℝ³), S.Finite → ⟪x B, u₁⟫ ≤ ⟪x A, u₁⟫ → ⟪x A, u₂⟫ < ⟪x B, u₂⟫ →
    (∀ u ∈ openSegment ℝ u₁ u₂, u ∉ S → ∃ (k : ℕ) (c : Fin (k + 3) → Fin n) (p : Fin (k + 3)), Function.Injective c ∧ HasOutline x u c ∧
      ∀ i, i ≠ p → i ≠ p + 1 → ∃ j, (j = i - 1 ∨ j = i + 1) ∧
        (c i = A ∧ c j = B ∨ ⟪x (c i), u₁⟫ ≤ ⟪x (c j), u₁⟫ ∧ ⟪x (c i), u₂⟫ < ⟪x (c j), u₂⟫ ∨ c j = A ∧ ⟪x (c i), u₁⟫ < ⟪x B, u₁⟫ ∧ ⟪x (c i), u₂⟫ < ⟪x B, u₂⟫)) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **A pentagon or a quadrilateral on a path of views.** On a segment of views from `u₁` to `u₂`, the outline is the pentagon `c 0`, ..., `c 4` or the quadrilateral without `c 1`, up to finitely many exceptions. At
both ends of the path `c 2` is lower than `c 4`, and `c 4` is lower than `c 0` (at `u₁`, `c 4` and `c 0` can be level). If `c 3` is not lower than `c 4` at `u₁`, and lower than `c 4` at `u₂`, then the solid is locally
Rupert. The height of `c 1` does not matter.

Why: This is a case of `TwoCornersBecomeLevelOnAPathOfViews`. Just after the view where `c 3` and `c 4` are level, the corners `c 0`, `c 4`, `c 3`, `c 2` descend. So only `c 0` and `c 1` can be peaks. -/
def PentagonOrQuadrilateralOnAPathOfViews : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u₁ u₂ : ℝ³) (c : Fin 5 → Fin n) (S : Set ℝ³), Function.Injective c → S.Finite →
    (∀ u ∈ openSegment ℝ u₁ u₂, u ∉ S → HasOutline x u c ∨ HasOutline x u ![c 0, c 2, c 3, c 4]) →
    ⟪x (c 4), u₁⟫ ≤ ⟪x (c 3), u₁⟫ → ⟪x (c 3), u₂⟫ < ⟪x (c 4), u₂⟫ → ⟪x (c 4), u₁⟫ ≤ ⟪x (c 0), u₁⟫ → ⟪x (c 4), u₂⟫ < ⟪x (c 0), u₂⟫ →
    ⟪x (c 2), u₁⟫ < ⟪x (c 4), u₁⟫ → ⟪x (c 2), u₂⟫ < ⟪x (c 4), u₂⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Roofs with a small tilt are locally Rupert.** Let `e`, `f`, `g` be any three independent vectors, with any lengths and angles. The solid is `tiltedRoof`. The conditions are:
* The tilt `t` can be zero: `|t| ≤ 3/20`. The fold `h` is on the other side, and so `t ≤ 0 ≤ h` or `h ≤ 0 ≤ t`. (In `TiltedRoofLocally`, both are positive.)
* The ridge is shorter than the diagonal below it: `3/5 ≤ r ≤ 4/5`, `|h| ≤ 3/25` and `r + |h| ≤ 43/50`.
* The two diagonals of the base nearly intersect at their midpoints: `|p|`, `|q|` are at most `1/200`, and `0 < m ≤ 1/1000`.
* The last vertex is very close to `-f`: `0 < d ≤ 1/200`. The displacement has the direction `a e + b f - g`, where `a` has the same sign as `h`, with `|a| ≤ 4/5` and `|a| + 3/20 ≤ b ≤ 3`.

There is no condition on the ratio of the two small numbers `d` and `m`, and no bound on the angles is needed.

Why: Reflect such that `t = -s ≤ 0`. Suppose that the solid is not locally Rupert. In a view with a quadrilateral outline, the diagonal in front is then higher than the other one. The views `g + x e + y f` with small `x`, `y`
(the outline is `0`, `5`, `2`, `6`) bound all products of `e`, `f`, `g` except `⟪g, g⟫`. Then look along `e + y f - l g` with small `l ≥ 0`. If `|h + r y| < s + r l` and `l` is small, then the outline is `1`, `5`, `4`, `6`, and `14` is in
front. If `l` increases, the vertex `2` comes out between `1` and `5`. Take the path where `y` is just above the lower end `-(h + s)/r - l` of this interval (`3` is just inside the side `46`), and `l` increases to `1/50`. At
first, `4` is not lower than `6`. At the end it is lower, because `g` is long. On the whole path `5` is lower than `6`, and `6` is lower than `1`. So `PentagonOrQuadrilateralOnAPathOfViews` applies.

If the tilt is zero, it is not clear that `5` is lower than `6`. The view with `l` close to `m + d/2`, just before `2` comes out, is good enough, because the interval of `y` has the length `2 (s/r + l)`. For this one also needs that `⟪f, f⟫` is
not much smaller than `⟪e, e⟫`. This follows from the view `f - 91/100 e - 9/500 g`, where the outline is `1`, `0`, `4`, `3`, `2`. -/
def RoofWithSmallTiltLocally : Prop :=
  ∀ (e f g : ℝ³) (r h t p q m a b d : ℝ), LinearIndependent ℝ ![e, f, g] → 3 / 5 ≤ r → r ≤ 4 / 5 → (t ≤ 0 ∧ 0 ≤ h ∧ 0 ≤ a ∨ 0 ≤ t ∧ h ≤ 0 ∧ a ≤ 0) →
    |h| ≤ 3 / 25 → r + |h| ≤ 43 / 50 → |t| ≤ 3 / 20 → |p| ≤ 1 / 200 → |q| ≤ 1 / 200 → 0 < m → m ≤ 1 / 1000 → 0 < d → d ≤ 1 / 200 →
    |a| ≤ 4 / 5 → |a| + 3 / 20 ≤ b → b ≤ 3 → IsLocallyRupert (Finset.univ.image (tiltedRoof e f g r h t p q m a b d))

/-- **Tilted roofs that are nearly flat at the base are locally Rupert.** Let `K` be a compact set of parameters `(r, h, t, a, b)`. For each of them the tilt `t` is not zero, the ridge is above the interior of the base
(`r + |h| < 1`), the tilt and the fold are small compared with the length of the ridge (`|t| + |h| < r`), and the last vertex moves from `-f` toward the interior (`|a| < b`). For `t > 0` we also need `a (1 + t) < r`, and for `t < 0`,
`-a (1 + |t|) < r`. Then there is an `ε > 0` such that every `tiltedRoof` with these parameters, and with `|p|`, `|q|`, `m`, `d` less than `ε` (`m` and `d` are positive), is locally Rupert. The vectors `e`, `f`, `g` are any three independent
vectors, and `ε` does not depend on them. There is no condition on the ratio of `d` and `m`.

Why: Suppose that there are counterexamples with `ε → 0`. Reflect such that `t = -s < 0`, and scale such that `⟪g, g⟫ = 1/m`. The views next to `g` bound the other products of `e`, `f`, `g`. So we can pass to a limit. There, the views `e + y f + z g`
with `|h + r y| < s` and `|z| < m` give linear inequalities for the products. Together with a view next to `f - e / 2` they show that `⟪f, f⟫` is positive in the limit, and that `5` is lower than `6` in the view `e - (h/r) f`. Now take the
path from `e - (h/r) f - 9/10 m g` to `e - (h/r) f - k m g`, for a large number `k`. The vertices `4` and `6` become level (`PentagonOrQuadrilateralOnAPathOfViews`). -/
def NearlyFlatTiltedRoofLocally : Prop :=
  ∀ K : Set (Fin 5 → ℝ), IsCompact K →
    (∀ c ∈ K, let r := c 0; let h := c 1; let t := c 2; let a := c 3; let b := c 4
      t ≠ 0 ∧ r + |h| < 1 ∧ |t| + |h| < r ∧ |a| < b ∧ t * (a * (1 + |t|)) < |t| * r) →
    ∃ ε > 0, ∀ c ∈ K, ∀ p q m d : ℝ, |p| < ε → |q| < ε → 0 < m → m < ε → 0 < d → d < ε → ∀ e f g : ℝ³, LinearIndependent ℝ ![e, f, g] →
      IsLocallyRupert (Finset.univ.image (tiltedRoof e f g (c 0) (c 1) (c 2) p q m (c 3) (c 4) d))

open scoped RealInnerProductSpace in
/-- **Two slopes of a pentagon give a third one.** In a view of a solid with a pentagonal outline `c 0`, ..., `c 4`, suppose that `c 2` is lower than its neighbor `c 1`, and that `c 3` is lower than its
other neighbor `c 4`. If the solid is not locally Rupert, then `c 0` is not higher than `c 1`, and not higher than `c 4`.

Why: The vertices `c 2` and `c 3` are not peaks. If `c 0` were higher than `c 1`, then `c 1` would not be a peak either. Only the neighbors `c 0` and `c 4` could be peaks. This is a unimodal view. -/
def TwoSlopesOfAPentagonGiveAThird : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (c : Fin 5 → Fin n), Function.Injective c → HasOutline x u c → ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪x (c 2), u⟫ < ⟪x (c 1), u⟫ → ⟪x (c 3), u⟫ < ⟪x (c 4), u⟫ → ⟪x (c 0), u⟫ ≤ ⟪x (c 1), u⟫ ∧ ⟪x (c 0), u⟫ ≤ ⟪x (c 4), u⟫

/-- **Roofs that are tilted against the fold are locally Rupert.** Let `e`, `f`, `g` be any three independent vectors, with any lengths and angles. The solid is `tiltedRoof` with the tilt `t = -s < 0`.
(In `TiltedRoofLocally`, the tilt and the fold are positive. Here the fold `h` can have both signs.) The conditions are:
* The ridge is shorter than the diagonal below it: `1/2 ≤ r` and `r + |h| ≤ 9/10`, with `|h| ≤ 1/4`. The tilt is not very small: `1/25 ≤ s ≤ 1/5`.
* The two diagonals of the base nearly intersect at their midpoints: `|p|`, `|q|` are at most `1/200`, and `0 < m ≤ 1/1000`.
* The last vertex is very close to `-f`: `0 < d ≤ 1/200`. The displacement has the direction `a e + b f - g` with `0 ≤ a ≤ b - 3/5` and `1 ≤ b ≤ 5/2`, and `a` is not large:
  `a (1 + s) + r + |h| ≤ 47/50 + (3/2) b s / r`.

So the interior of this region is an open set of shapes, and no bound on the angles is needed.

Why: Suppose that the solid is not locally Rupert. In a view with a quadrilateral outline, the diagonal in front is then higher than the other one. We use two kinds of these views:
* `g + x e + y f` with small `x`, `y`: The outline is `0`, `5`, `2`, `6`, and `02` is in front. If `g` has the length `1/√m`, this bounds all products of `e`, `f`, `g` except `⟪g, g⟫`.
* `e + y f + z g` with `|h + r y| ≤ s - r z` and `|z| < m`: The outline is `1`, `5`, `4`, `6`, and `14` is in front. The vertex `3` is just inside. At one end of this interval of `y`, it follows that
  `⟪e, f⟫` is at most a little larger than `-(s - h) / r ⟪f, f⟫`. The other end gives a lower bound for `⟪e, e⟫`, and with the view `g - u e` an upper bound for `⟪f, f⟫` in terms of `⟪e, e⟫`.

In the view `f - 4/5 e - 1/25 g` the outline is `1`, `0`, `4`, `3`, `2`. Here `4` is lower than `0`, and `3` is lower than `2`, because `g` is long. So `1` is not higher than `0`
(`TwoSlopesOfAPentagonGiveAThird`). This says that `⟪f, f⟫` is not much smaller than `4/5 ⟪e, e⟫`, and it contradicts the upper bound. -/
def TiltedBackRoofLocally : Prop :=
  ∀ (e f g : ℝ³) (r h s p q m a b d : ℝ), LinearIndependent ℝ ![e, f, g] →
    1 / 2 ≤ r → |h| ≤ 1 / 4 → r + |h| ≤ 9 / 10 → 1 / 25 ≤ s → s ≤ 1 / 5 →
    |p| ≤ 1 / 200 → |q| ≤ 1 / 200 → 0 < m → m ≤ 1 / 1000 → 0 < d → d ≤ 1 / 200 →
    0 ≤ a → a + 3 / 5 ≤ b → 1 ≤ b → b ≤ 5 / 2 → r * (a * (1 + s) + r + |h| - 47 / 50) ≤ 3 / 2 * (b * s) →
    IsLocallyRupert (Finset.univ.image (tiltedRoof e f g r h (-s) p q m a b d))

end LeverAlongAnEdge

section ReciprocalViews

open scoped RealInnerProductSpace

/-- **Two views that talk back to each other.** In the view `u` the direction `v` rises, and in the view `v` the direction `-u` rises. (Each view is the difference of two points of the solid: `v` points from
one diagonal of the outline at `u` to the other one, and `u` from one diagonal of the outline at `v` to the other one.) Then the solid is locally Rupert, for all lengths and angles. The number of
vertices is arbitrary.

Why: The height of `v` in the view `u` is `⟪v, u⟫`. This is also the height of `u` in the view `v`: The product is symmetric. Suppose that the solid is not locally Rupert. In a quadrilateral outline the
diagonal in front is then higher than the other one, with all its points. So the first view says that `⟪v, u⟫` is positive, and the second view says that it is negative. No length or angle is needed for this
contradiction. -/
def ReciprocalViewsLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u v : ℝ³), RisesInView x u v → RisesInView x v (-u) → IsLocallyRupert (Finset.univ.image x)

/-- **Views that no metric allows.** In each view `u i` the direction `w i` rises. If the quadratic form `∑ i, ⟪w i, y⟫ * ⟪u i, y⟫` is nowhere positive, then the solid is locally Rupert. (One of the `w i` must
not be zero.) This condition is about the shape only: As `y` varies, `⟪·, y⟫` is an arbitrary linear function.

For two views with `w 0 = u 1` and `w 1 = -u 0` the form is zero. This is `ReciprocalViewsLocally`.

Why: If the solid is not locally Rupert, then `0 < ⟪w i, u i⟫` for all `i` with `w i ≠ 0`. The sum of these numbers is the trace of the form, that is, the sum of its values at three perpendicular unit
vectors `y`. So it is not positive. -/
def ViewsWithoutMetricLocally : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u w : Fin k → ℝ³), (∀ i, RisesInView x (u i) (w i)) → (∃ i, w i ≠ 0) →
    (∀ y : ℝ³, ∑ i, ⟪w i, y⟫ * ⟪u i, y⟫ ≤ 0) → IsLocallyRupert (Finset.univ.image x)

/-- **The middle pair of an octahedron with a cap.** The solid has the tip `0`, its three neighbors `e 0`, `e 1`, `e 2`, and three more vertices `q 0`, `q 1`, `q 2` in the cone of the `e i` (`a i j` are the
coordinates). The three faces at the tip are `0`, `e i`, `e j`. The other faces are `e j`, `e k`, `q i` (normal `f i`), `e i`, `q j`, `q k` (normal `g i`), for `{i, j, k} = {0, 1, 2}`, and
`q 0`, `q 1`, `q 2` (normal `h`). The normals are scaled such that the product is `1` on the face, and it is less than `1` at all other vertices.

The three segments from `e i` to `q i` are the pairs. Let `P` and `R` be two points inside the middle pair, from `e 1` to `q 1`. We look along `u = q 2 - P` and along `v = q 0 - R`. Suppose:
* The faces `f 0`, `f 1`, `g 2` are hidden in the view `u`, and the third coordinate of `u` is positive.
* The faces `f 2`, `f 1`, `g 0` are hidden in the view `v`, and the first coordinate of `v` is positive.
* The tetrahedra `e 0, q 0, e 1, q 1` and `e 1, q 1, e 2, q 2` have the same orientation, or one of them is flat. (So if the pair `0` is in front of the pair `1` in the view `u`, then the pair `1` is in front
  of the pair `2` in the view `v`, and conversely.)

Then the solid is locally Rupert, for all lengths and angles. For given `P` each condition on `u` is one linear inequality for the place of `P` on the segment, so the good places form an interval. The
same holds for `R` and `v`. An example is `cyclic_isLocallyRupert` in `MinimalityExtra/ReciprocalViews.lean`.

Why: In the view `u` the outline is `e 0, q 1, q 0, e 1`. Its diagonals are the pairs `0` and `1`, and `v` points from one to the other. In the view `v` the outline is `e 2, q 1, q 2, e 1`. Its
diagonals are the pairs `2` and `1`, and `u` points from one to the other. If the pair `0` is in front of `1`, and `1` in front of `2`, then `v` rises in the view `u`, and `-u` rises in the view `v`. This
is impossible for a solid that is not locally Rupert (`ReciprocalViewsLocally`). In the other case both signs change. -/
def MiddlePairLocally : Prop :=
  ∀ (e q f g : Fin 3 → ℝ³) (h : ℝ³) (a : Fin 3 → Fin 3 → ℝ) (s r : ℝ), LinearIndependent ℝ e → (∀ i, q i = ∑ j, a i j • e j) → (∀ i j, 0 < a i j) →
    (∀ i, ⟪f i, q i⟫ = 1 ∧ ⟪f i, e i⟫ < 1 ∧ ∀ j ≠ i, ⟪f i, e j⟫ = 1 ∧ ⟪f i, q j⟫ < 1) →
    (∀ i, ⟪g i, e i⟫ = 1 ∧ ⟪g i, q i⟫ < 1 ∧ ∀ j ≠ i, ⟪g i, q j⟫ = 1 ∧ ⟪g i, e j⟫ < 1) →
    (∀ i, ⟪h, q i⟫ = 1 ∧ ⟪h, e i⟫ < 1) →
    0 < s → s < 1 → 0 < r → r < 1 →
    let u := q 2 - ((1 - s) • e 1 + s • q 1)
    let v := q 0 - ((1 - r) • e 1 + r • q 1)
    ⟪f 0, u⟫ < 0 → ⟪f 1, u⟫ < 0 → ⟪g 2, u⟫ < 0 → s * a 1 2 < a 2 2 →
    ⟪f 2, v⟫ < 0 → ⟪f 1, v⟫ < 0 → ⟪g 0, v⟫ < 0 → r * a 1 0 < a 0 0 →
    0 ≤ det3 (q 0 - e 0) (q 1 - e 1) (e 0 - e 1) * det3 (q 1 - e 1) (q 2 - e 2) (e 1 - e 2) →
    IsLocallyRupert (Finset.univ.image ![e 0, e 1, e 2, q 0, q 1, q 2, 0])

/-- **Three views that cancel.** `v`, `v'`, `T` are three vectors, not all equal. In the view `-T` the direction `v' - v` rises, in the view `v'`
the direction `T - v` rises, and in the view `v` the direction `v' - T` rises. Then the solid is locally Rupert, for all lengths and angles. The
number of vertices is arbitrary.

This is the case of three views of `ViewsWithoutMetricLocally` where the quadratic form vanishes identically. An example with numbers is a
bipyramid in `BipyramidWithThreeViewsThatCancelLocally`.

Why: `⟪v' - v, -T⟫ + ⟪T - v, v'⟫ + ⟪v' - T, v⟫ = 0` for every inner product. -/
def ThreeViewsThatCancelLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (v v' T : ℝ³), RisesInView x (-T) (v' - v) → RisesInView x v' (T - v) → RisesInView x v (v' - T) →
    v' - v ≠ 0 ∨ T - v ≠ 0 → IsLocallyRupert (Finset.univ.image x)

end ReciprocalViews

section AnEdgeAndOneMoreView

open scoped RealInnerProductSpace

/-- **A quadrilateral shadow along an edge, with a level plane.** Look along the edge from `p = x (c 0)` to `a`, such that `a` hides `p`. The shadow is a convex quadrilateral `p, B, Q, E` (the corners `x (c i)`),
and all other points are strictly inside. Suppose that the plane of `B`, `Q`, `E` meets the edge, so that `p` and `a` are not strictly on the same side. If the solid is not locally Rupert, then the edge is
perpendicular to this plane. The number of points is arbitrary, and there is no condition on lengths and angles.

Why: Next to this view, the outline has the corner `a` or the corner `p`, and we can choose which one. Let `s` be the point where the plane meets the edge. The four points `s, B, Q, E` are in one plane, so the
segments `s Q` and `B E` really meet, not only in the shadow. Look at the heights in the view along the edge. In an outline of a solid that is not locally Rupert, one diagonal is not lower than the other one. If `a, Q`
is not higher than `B, E`, then neither is `s, Q`, since `s` is not higher than `a`. But these segments meet, so all four are level. If `p, Q` is not lower than `B, E`, it is the same. Otherwise `B` and `E` are
not lower than `Q` (from the outline with `p`) and not higher than `Q` (from the outline with `a`). So `B`, `Q`, `E` always have the same height. -/
def QuadrilateralAtAnEdgeIsPerpendicular : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a : ℝ³) (c : Fin 4 → Fin n), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (segment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 3)}).Nonempty → ¬ IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³)) →
    ⟪a - x (c 0), x (c 1) - x (c 2)⟫ = 0 ∧ ⟪a - x (c 0), x (c 3) - x (c 2)⟫ = 0

/-- **A quadrilateral shadow along an edge, and one more view.** The edge from `p` to `a` and the shadow `p, B, Q, E` are as in `QuadrilateralAtAnEdgeIsPerpendicular`. In addition there is a view `r` in which the
direction from `p` to `a` rises (`RisesInView`), or a limit `r` of such views. Suppose that the direction `r` and the direction from `p` to `a` cross the plane of `B`, `Q`, `E` in opposite directions. (This is the
last inequality.) Then the solid is locally Rupert, for all lengths and angles.

Why: Suppose that it is not locally Rupert. Then the edge is perpendicular to the plane of `B`, `Q`, `E`. In the view `r` the edge rises, so the angle between `r` and the edge is not obtuse. But then both cross the
plane in the same direction, or `r` is parallel to the plane. -/
def QuadrilateralAtEdgeWithRowLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a r : ℝ³) (c : Fin 4 → Fin n), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (segment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 3)}).Nonempty →
    r ∈ closure {u | RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0))} →
    det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 0)) * det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) r < 0 →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

/-- **An edge that meets the plane of the other three corners of its shadow.** The solid has at most seven points. Look along the edge from `p = x (c 0)` to `a`, such that `a` hides `p`. Suppose:
* The shadow is a convex quadrilateral `p, A, Q, C` (the corners `x (c i)`), and all other points are strictly inside.
* The plane of `A`, `Q`, `C` meets the edge. So the edge pierces the plane, or one of its ends is in the plane.
Then the solid is locally Rupert, and so is every linear image of it. There is no condition on lengths and angles: The two assumptions do not change under a linear map. So a nopert with seven vertices has no such edge.

For example, take the edge from `(0, 0, -20)` to `(0, 0, 10)`, and the points `(5, 4, 0)`, `(10, 0, 0)`, `(5, -4, 0)`, `(5, 1, 20)`, `(5, -1, 20)`. The shadow along the edge is the quadrilateral
`(0, 0), (5, 4), (10, 0), (5, -4)`. The last two points are inside, at `(5, 1)` and `(5, -1)`. The plane of `A`, `Q`, `C` is level and meets the edge in `(0, 0, 0)`. So all linear images of this solid are locally Rupert.

Why: Suppose that it is not locally Rupert. Then the edge is perpendicular to the plane of `A`, `Q`, `C` (`QuadrilateralAtAnEdgeIsPerpendicular`). Call this plane level, and let `O` be the point where the line of the
edge meets it. Next to the view along the edge, the outline has only one end of the edge. Since it is not unimodal, `O` is between the ends, and the angles `O A Q` and `O C Q` are at least 90 degrees. So there are many
level views in which the edge is the left side of the shadow, `Q` is the point on the right, and `A` and `C` are hidden, since they are strictly between. In such a view the outline has at most five corners: the ends of
the edge, `Q`, and the two other points `D` and `E`. The ends of the edge and `Q` have almost the same height or can be moved to the same side of `D` and `E`, and a small tilt puts them in any order. If one of `D`, `E` is
above the plane and the other one is below, or if they are at different places in the shadow, then this gives a unimodal outline. The last case is that `D` and `E` are at the same place in the level view
perpendicular to `O Q`. If they are high and on different sides of `O Q`, it is possible that no tilt of this view is unimodal. But then almost along `O Q` the outline is the pentagon of `A`, `D`, `E`, `C` and the lower
end of the edge, and it is unimodal after a tilt. -/
def EdgeThroughPlaneOfItsShadowLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a : ℝ³) (c : Fin 4 → Fin n), n ≤ 6 → Function.Injective c → HasOutline x (a - x (c 0)) c →
    (segment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 3)}).Nonempty →
    ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => L ((Fin.cons a x : Fin (n + 1) → ℝ³) i))

/-- **The same with determinants.** `EdgeThroughPlaneOfItsShadowLocally`, with assumptions that are signs of determinants:
* Seen along the edge from `p = x (c 0)` to `a`, all other points are on the same side of each side of the quadrilateral `p, A, Q, C`. (`σ` is `1` or `-1`, for the two orientations.)
* `p` and `a` are not strictly on the same side of the plane of `A`, `Q`, `C`.

Why: The first assumption says that the shadow is a convex quadrilateral. The second one says that the plane meets the edge. -/
def EdgeThroughPlaneItsShadowByDeterminants : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a : ℝ³) (c : Fin 4 → Fin n) (σ : ℝ), n ≤ 6 → Function.Injective c →
    (∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * det3 (x (c (i + 1)) - x (c i)) (x j - x (c i)) (a - x (c 0))) →
    det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (x (c 0) - x (c 2)) * det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 2)) ≤ 0 →
    ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => L ((Fin.cons a x : Fin (n + 1) → ℝ³) i))

/-- The heights of two pentagons `p, b, c, d, e` and `q, b, c, d, e` that differ in one corner, `p < q`. In each of these four cases, and only then, neither pentagon is unimodal (`EdgeRow.twoPeaks_iff` in
`MinimalityExtra/AnEdgeAndOneMoreView.lean`):
* `b` and `e` are not above `p`, and `c` or `d` is a highest one of `b, c, d, e`, with the chain falling to both sides,
* `b` and `e` are not below `q`, and `c` or `d` is a lowest one of `b, c, d, e`, with the chain rising to both sides,
* `c` is not above `b` and `d`, `e` is not above `d`, and `b` is not below `q`, or `e` is not above `p`, or `b` is not below `p` and `e` is not above `q`,
* the mirror image of the third case. -/
def TwoPeaksAtAnEdge (p q b c d e : ℝ) : Prop :=
  (b ≤ p ∧ e ≤ p ∧ (b ≤ c ∧ d ≤ c ∧ e ≤ d ∨ e ≤ d ∧ c ≤ d ∧ b ≤ c)) ∨ (q ≤ b ∧ q ≤ e ∧ (c ≤ b ∧ c ≤ d ∧ d ≤ e ∨ d ≤ e ∧ d ≤ c ∧ c ≤ b)) ∨
  (c ≤ b ∧ c ≤ d ∧ e ≤ d ∧ (q ≤ b ∨ e ≤ p ∨ p ≤ b ∧ e ≤ q)) ∨ (d ≤ e ∧ d ≤ c ∧ b ≤ c ∧ (q ≤ e ∨ b ≤ p ∨ p ≤ e ∧ b ≤ q))

/-- **A pentagon shadow along an edge.** Look along the edge from `p = x (c 0)` to `a`, such that `a` hides `p`. The shadow is a convex pentagon `p, B, C, D, E` (the corners `x (c i)`), and all other points are
strictly inside. Call a linear function `m` admissible if it is positive at the direction from `p` to `a`, and at all views in which this direction rises. If no admissible `m` has values as in `TwoPeaksAtAnEdge`, then
the solid is locally Rupert, for all lengths and angles. The number of points is arbitrary. This contains `TwoFacesAtPoleWithIntervalLocally` (`EdgeRow.twoFaces_of_pentagon`).

Why: Next to this view the outline is one of two pentagons, with the corner `p` or the corner `a`. If neither is unimodal, the heights are in one of the four cases. The rest is `LeverInAnyDirectionLocally`. -/
def PentagonAtAnEdgeLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a : ℝ³) (c : Fin 5 → Fin n), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (∀ m : ℝ³, 0 < ⟪m, a - x (c 0)⟫ → (∀ u, RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0)) → 0 < ⟪m, u⟫) →
      ¬ TwoPeaksAtAnEdge ⟪m, x (c 0)⟫ ⟪m, a⟫ ⟪m, x (c 1)⟫ ⟪m, x (c 2)⟫ ⟪m, x (c 3)⟫ ⟪m, x (c 4)⟫) →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

/-- **A pentagon shadow along an edge, and one more view.** The edge from `p` to `a` and the shadow `p, B, C, D, E` are as in `PentagonAtAnEdgeLocally`. Suppose:
* The planes `B C E` and `B D E` separate `p` and `a`.
* The lines `B C` and `E D`, prolonged beyond `C` and `D`, cross in the shadow, and there `E D` is in front of `B C`. (This is the equation with `f`, `g`, `h`. If `0 < g`, divide by `g`.)
* There is a view `r` in which the direction from `p` to `a` rises, or a limit `r` of such views. Going from `C` in the direction `r`, we stay in the shadow between the prolonged sides `B C` and `D C`, and the edge
  and `r` cross the plane `B C D` in opposite directions. (This is the equation with `s`, `k`, `l`.)

Then the solid is locally Rupert, for all lengths and angles.

Why: We exclude the four cases of `TwoPeaksAtAnEdge`. If `B` and `E` are not above `p`, then they are below the point where the plane `B C E` meets the edge. The segment from this point to `C` meets the segment
`B E`, so `C` is lower than `B` or `E`. It is the same for `D`, and also if `B` and `E` are not below `a`. So the first two cases are impossible. In the last case all terms on the right side of the equation with `f`, `g`,
`h` have heights `≥ 0`, but `p - a` has a negative height. In the third case it is the same for the equation with `s`, `k`, `l`: The direction from `p` to `a` rises in the view `r`, so `r` has a height `≥ 0`. -/
def PentagonAtAnEdgeWithARowLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a r : ℝ³) (c : Fin 5 → Fin n) (f g h s k l : ℝ), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (openSegment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 4)}).Nonempty → (openSegment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 3), x (c 4)}).Nonempty →
    0 ≤ f → 0 ≤ g → 0 ≤ h → x (c 0) - a = f • (x (c 2) - x (c 1)) + g • (x (c 2) - x (c 3)) + h • (x (c 4) - x (c 3)) →
    r ∈ closure {u | RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0))} →
    0 ≤ s → 0 ≤ k → 0 ≤ l → x (c 0) - a = s • r + k • (x (c 1) - x (c 2)) + l • (x (c 3) - x (c 2)) →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

end AnEdgeAndOneMoreView

section FreePentagon

open scoped RealInnerProductSpace

-- At the end of the section `AffineImagesOfTheFamily`, or in a new section:
/-- **A free view whose shadow is a pentagon.** In the direction `u` the shadow of the solid is a pentagon with the corners `r 0`, …, `r 4`, in counterclockwise order, and all other points are strictly inside. The solid can have any number of points. Suppose that
* the corners `r 2`, `r 3`, `r 4` have increasing distances from the line through `r 0` and `r 1`,
* the lowest corner is `r 0`, and the second lowest one is `r 4`,
* the angle at `r 0` between the directions to `r 1` and `r 4` is at least 90 degrees (in space, not on the screen).
Then the solid is locally Rupert. The three other corners can have their heights in any order, so there can be two peaks.

Why: Tilt the solid so that all points move along the side from `r 1` to `r 0`, in proportion to their height, and add a translation back that stops `r 4`. Then `r 1`, `r 2`, `r 3` move to the inside and `r 0` moves along its side. Now turn the picture
slowly, and correct the translation so that `r 4` stays on its side to `r 0`. On the screen the angle at `r 0` is larger than 90 degrees, also if it is 90 degrees in space, because `r 1` and `r 4` are both higher than `r 0`. So `r 4` moves to the inner side of
the line to `r 3`. A much smaller translation moves `r 0` and `r 4` away from the last two sides. -/
def FreePentagonLocally : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (r : ZMod 5 → ℝ³), (∀ i, r i ∈ V) →
    (∀ i, ∀ x ∈ V, x ≠ r i → x ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (x - r i) u) →
    0 < det3 (r 1 - r 0) (r 2 - r 0) u → det3 (r 1 - r 0) (r 2 - r 0) u < det3 (r 1 - r 0) (r 3 - r 0) u → det3 (r 1 - r 0) (r 3 - r 0) u < det3 (r 1 - r 0) (r 4 - r 0) u →
    ⟪r 0, u⟫ < ⟪r 4, u⟫ → ⟪r 4, u⟫ < ⟪r 1, u⟫ → ⟪r 4, u⟫ < ⟪r 2, u⟫ → ⟪r 4, u⟫ < ⟪r 3, u⟫ → ⟪r 1 - r 0, r 4 - r 0⟫ ≤ 0 → IsLocallyRupert V

end FreePentagon

section LevelSideInAFacePlane

open scoped RealInnerProductSpace

/-- **A level side in the plane of a face.** The outline has the five corners `r 0, …, r 4`, next to the view `u`. The side from `r 2` to `r 3` is level (perpendicular to `u`), and it is an edge of a face with the outer normal `m`. Usually `u` is in the plane of
this face. Then the other vertices of the face are on the line of this side on the screen, and `u` itself does not have this outline. We need it for the views that are tilted a little to the hidden side of the face. In the statement:
* Each triangle of a side of the pentagon and another point `x j` has the orientation given by the sign of `σ`. The exception is a point on the line of the side from `r 2` to `r 3`. Then the triangle has this orientation after a tilt in the direction `-m`.
* The corner `r 1` is lower than `r 2` and `r 3`, and `r 4` is at least as high as these two.

Then the solid is locally Rupert. The height of `r 0` does not matter. The solid can have any number of vertices.

Why: Tilt the view in the direction `-m`, and by a much smaller amount in the direction from `r 2` to `r 3`. Then `r 3` is higher than `r 2`. If `r 4` had the same height, it is now higher than `r 3`, because it is behind the plane of the face. So the heights
increase from `r 1` to `r 2` to `r 3` to `r 4`, and the outline is unimodal for any height of `r 0`. (At the view `u` itself, `r 2` and `r 4` can be two peaks that are not neighbors. So `UnimodalOutlineNextToViewLocally` does not apply directly.) -/
def LevelSideInAFacePlaneLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 5 → Fin n) (u m : ℝ³) (σ : ℝ), Function.Injective r →
    let area := fun i j => det3 (x (r (i + 1)) - x (r i)) (x j - x (r i))
    (∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < σ * area i j u ∨ i = 2 ∧ area i j u = 0 ∧ 0 < σ * area i j (-m)) →
    ⟪u, x (r 3) - x (r 2)⟫ = 0 → ⟪m, x (r 3) - x (r 2)⟫ = 0 → ⟪m, x (r 4) - x (r 2)⟫ < 0 →
    ⟪u, x (r 1)⟫ < ⟪u, x (r 2)⟫ → ⟪u, x (r 3)⟫ ≤ ⟪u, x (r 4)⟫ →
    IsLocallyRupert (Finset.univ.image x)

end LevelSideInAFacePlane

section PlaneQuadrilateralOutline

open scoped RealInnerProductSpace

/-! ## A quadrilateral outline that lies in a plane -/

/-- **A quadrilateral outline in a plane.** The shadow of seven points along `u` is a quadrilateral, and the lines through its two pairs of opposite corners meet in space. (So the four corners
lie in a plane.) Then every image of the solid under a linear bijection is locally Rupert.

The theorem `CoplanarSilhouetteIsRupert` applies to such solids too: the four corners are in a plane, and the other points project into the interior of their convex hull. It gives that the solid is
Rupert. The present statement gives more, namely that it is locally Rupert.

Why: If a solid is not locally Rupert, then in every view with a quadrilateral outline two opposite corners are at least as high as the two others. The diagonals meet, so all four corners have the same
height. This means that the view is perpendicular to both diagonals. But the outline is the same in all nearby views, and they cannot all be perpendicular to a diagonal. -/
def SolidPlaneQuadrilateralOutlineLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 4 → Fin 7) (l μ : ℝ), Function.Injective x → Function.Injective r → HasOutline x u r →
    l • x (r 1) + (1 - l) • x (r 3) = μ • x (r 0) + (1 - μ) • x (r 2) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end PlaneQuadrilateralOutline

section HexagonalContacts

open scoped RealInnerProductSpace

/-! ## An outline with six corners and a motion with four contacts -/

/-- **A hexagonal outline with four contacts that can be released.** Take a finite solid and a view `u` whose outline is a hexagon with the
corners `l, M, w, L, m, W` in this order (the path `r` lists them as `m, L, w, M, l, W`). We turn the solid about an axis given by a vector `c`
with `⟪c, u⟫ = 1`. The vector `c` is chosen such that the velocity of `M` on the screen is parallel to the side `lM`, and the velocity of `L`
to the side `Lm`; these are the two equations for `c`. Then the velocity of `m` is parallel to both of its sides, so there are four contacts.
Whether the velocity of a vertex `v` points into the outline at the side `d` is the sign of `⟪d, v - m⟫ - ⟪c, d⟫ * ⟪u, v - m⟫`. If this is
positive at the remaining eight pairs of a side and one of its ends, the solid is locally Rupert: A small change of `c` and a translation
release the four contacts.

The conditions `⟪u, m - M⟫ ≠ 0`, `⟪u, m - L⟫ ≠ 0` and `det3 (l - M) (m - L) u ≠ 0` say that the release is possible.

For example, this applies to a tetrahedron with three caps with all of `d₁, d₂, d₃ ≥ 1`, in the views `a + y b + z c` with `y, z ≥ 0` and
`y + z > 0`, where `a`, `b`, `c` are the edges from the hub to the corners of the base: There the outline is the hexagon of the six other
vertices. -/
def HexagonsWithFourContactsLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u c l M w L m W : ℝ³), Function.Injective r → HasOutline x u r →
    (fun i => x (r i)) = ![m, L, w, M, l, W] → ⟪c, u⟫ = 1 → ⟪u, m - M⟫ ≠ 0 → ⟪u, m - L⟫ ≠ 0 → det3 (l - M) (m - L) u ≠ 0 →
    ⟪c, l - M⟫ * ⟪u, m - M⟫ = ⟪l - M, m - M⟫ → ⟪c, m - L⟫ * ⟪u, m - L⟫ = ⟪m - L, m - L⟫ →
    0 < ⟪M - l, l - m⟫ - ⟪c, M - l⟫ * ⟪u, l - m⟫ → 0 < ⟪w - M, M - m⟫ - ⟪c, w - M⟫ * ⟪u, M - m⟫ →
    0 < ⟪w - M, w - m⟫ - ⟪c, w - M⟫ * ⟪u, w - m⟫ → 0 < ⟪L - w, w - m⟫ - ⟪c, L - w⟫ * ⟪u, w - m⟫ →
    0 < ⟪L - w, L - m⟫ - ⟪c, L - w⟫ * ⟪u, L - m⟫ → 0 < ⟪W - m, W - m⟫ - ⟪c, W - m⟫ * ⟪u, W - m⟫ →
    0 < ⟪l - W, W - m⟫ - ⟪c, l - W⟫ * ⟪u, W - m⟫ → 0 < ⟪l - W, l - m⟫ - ⟪c, l - W⟫ * ⟪u, l - m⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A hexagonal outline with contacts at both ends of one side.** Let `n S = det3 u (L - m) S` and
`B v S = ⟪u, L - m⟫ * ⟪S, v - m⟫ - ⟪u, v - m⟫ * ⟪S, L - m⟫`. Suppose that there are numbers `α`, `β`, `s` such that
`n S * (α + β * ⟪u, v - m⟫) + s * B v S` is positive at the ten pairs of one of the other five sides `S` and one of its ends `v`. Then the
solid is locally Rupert. (At the two ends of the side `Lm` this number is zero, and these two contacts can be released.) -/
def HexagonsWithTwoContactsOnASideLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u l M w L m W : ℝ³) (α β s : ℝ), Function.Injective r → HasOutline x u r →
    (fun i => x (r i)) = ![m, L, w, M, l, W] →
    let row : ℝ³ → ℝ³ → ℝ := fun S v =>
      det3 u (L - m) S * (α + β * ⟪u, v - m⟫) + s * (⟪u, L - m⟫ * ⟪S, v - m⟫ - ⟪u, v - m⟫ * ⟪S, L - m⟫)
    0 < row (L - w) L → 0 < row (L - w) w → 0 < row (w - M) w → 0 < row (w - M) M → 0 < row (M - l) M → 0 < row (M - l) l →
    0 < row (l - W) l → 0 < row (l - W) W → 0 < row (W - m) W → 0 < row (W - m) m →
    IsLocallyRupert (univ.image x)

/-- **A hexagonal outline with contacts at both ends of one side and at two more corners.** As above, and in addition `M` moves along the
side `lM` and `w` along the side `wL`. This determines the motion: With `n₁ = n (M - l)`, `n₂ = n (L - w)`, `δ = ⟪u, w - m⟫ - ⟪u, M - m⟫`,
`D = n₁ * n₂ * δ` and `Q v = -(B M (M - l) * n₂ * (⟪u, w - m⟫ - ⟪u, v - m⟫) + B w (L - w) * n₁ * (⟪u, v - m⟫ - ⟪u, M - m⟫))` the
remaining eight tests are `0 < D * (s * (n S * Q v + D * B v S))`. Only the sign of `s` matters. No further condition is needed: Each test
implies that `n₁`, `n₂`, `δ`, `s` are not zero. -/
def HexagonalSideContactsTwoCornersLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u l M w L m W : ℝ³) (s : ℝ), Function.Injective r → HasOutline x u r →
    (fun i => x (r i)) = ![m, L, w, M, l, W] →
    let nS : ℝ³ → ℝ := fun S => det3 u (L - m) S
    let B : ℝ³ → ℝ³ → ℝ := fun v S => ⟪u, L - m⟫ * ⟪S, v - m⟫ - ⟪u, v - m⟫ * ⟪S, L - m⟫
    let D : ℝ := nS (M - l) * nS (L - w) * (⟪u, w - m⟫ - ⟪u, M - m⟫)
    let Q : ℝ³ → ℝ := fun v => -(B M (M - l) * nS (L - w) * (⟪u, w - m⟫ - ⟪u, v - m⟫) +
      B w (L - w) * nS (M - l) * (⟪u, v - m⟫ - ⟪u, M - m⟫))
    let test : ℝ³ → ℝ³ → ℝ := fun S v => D * (s * (nS S * Q v + D * B v S))
    0 < test (L - w) L → 0 < test (w - M) w → 0 < test (w - M) M → 0 < test (M - l) l →
    0 < test (l - W) l → 0 < test (l - W) W → 0 < test (W - m) W → 0 < test (W - m) m →
    IsLocallyRupert (univ.image x)

/-- **Two parallel sides of a hexagon, and corners of the two arcs at different heights.** Take a finite solid and a hexagon `l M w L m W` of its
vertices (the path `r` lists it as `m, L, w, M, l, W`). The opposite sides `wL` and `Wl` cut the hexagon into the arcs `l M w` and `L m W`. The
view `u` is a view in which these two sides are parallel on the screen, reached from both sides: There are views `v` arbitrarily near `u` with
this outline in which the turn from `wL` to `Wl`, the sign of `det3 v (w - L) (l - W)`, is positive, and others in which it is negative. (`u`
itself need not have this outline.) The three conditions with products say that in `u` the other four sides turn as in a convex hexagon, and
`cross u (l - W) ≠ 0` that `l` and `W` are not at the same point of the screen. If there is a height `τ` with `L`, `m`, `W` below it and `l`,
`M`, `w` above it, then the solid is locally Rupert.

Why: We turn the solid such that the two ends of the side `wL` move along this side. The remaining choice is a linear function of the height,
which says how fast a vertex moves. We let it vanish at the height `τ` and make it steep, of the size of `1 / det3 v (w - L) (l - W)`. Then at
the corners on the four other sides it dominates and has the right sign, because of the heights. At the side `Wl` this large factor cancels
against the determinant, and what remains can be made positive. For this we need views on one side of the parallel position, and which side
depends on the solid, hence both are assumed to exist. -/
def HexagonalParallelSidesUnequalArcsLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u l M w L m W : ℝ³) (τ : ℝ), Function.Injective r →
    (fun i => x (r i)) = ![m, L, w, M, l, W] →
    (∀ ε > 0, ∃ v, ‖v - u‖ < ε ∧ HasOutline x v r ∧ 0 < det3 v (w - L) (l - W)) →
    (∀ ε > 0, ∃ v, ‖v - u‖ < ε ∧ HasOutline x v r ∧ det3 v (w - L) (l - W) < 0) →
    0 < det3 u (w - L) (w - M) * det3 u (w - L) (M - l) → det3 u (w - L) (w - M) * det3 u (w - L) (W - m) < 0 →
    det3 u (w - L) (w - M) * det3 u (w - L) (m - L) < 0 → cross u (l - W) ≠ 0 →
    ⟪u, L⟫ < τ → ⟪u, m⟫ < τ → ⟪u, W⟫ < τ → τ < ⟪u, l⟫ → τ < ⟪u, M⟫ → τ < ⟪u, w⟫ →
    IsLocallyRupert (univ.image x)

/-- **A farthest corner of a hexagon, at a height that separates the other corners.** Take a finite solid and a view `u` whose outline is a
hexagon with the corners `r 0, …, r 5`. Fix the side with the ends `r 5` and `r 0`, and let `r k` be any of the other four corners. Suppose
that `r k` is the farthest corner from the line of this side on the screen: The distance from the line increases along the way from `r 0` to
`r k` and decreases from `r k` to `r 5`. This is what the signs of the determinants say; `σ` is the orientation of the outline. Suppose that
all corners on the way from `r 0` to `r k` are higher than `r k`, and all corners on the other way, from `r k` to `r 5`, are lower. Then the
solid is locally Rupert. The corners `r 0` and `r 5` themselves are among these.

Why: We turn the solid such that the two ends of the fixed side move along this side. The remaining choice is a linear function of the height,
which says how fast a vertex moves. We let it vanish at the height of `r k` and make it steep. Then it dominates at all contacts away from
`r k`, with the right sign because of the heights. The two contacts at `r k` do not depend on the steepness, and the two other parameters of
the motion make both of them positive. This needs that the horizontal chord of the screen from `r k` to the line of the side is not
perpendicular to the side. If it is, we first move the view a little. -/
def HexagonalSeparatingFarthestCornerLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u : ℝ³) (k : Fin 6), Function.Injective r → HasOutline x u r → k ≠ 0 → k ≠ 5 →
    ∀ σ : ℝ, (∀ i, i < k → 0 < σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1)))) →
    (∀ i, k ≤ i → i ≠ 5 → σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) < 0) →
    (∀ i, i < k → ⟪u, x (r k)⟫ < ⟪u, x (r i)⟫) → (∀ i, k < i → ⟪u, x (r i)⟫ < ⟪u, x (r k)⟫) →
    IsLocallyRupert (univ.image x)

/-- **A hexagonal outline near a view with three corners at one height.** In the view `u` the corners `m`, `M`, `W` of the outline `l M w L m W` have
the same height, `L` is lower, `l` and `w` are higher. The three products of determinants fix the directions of the sides `lM`, `mW`, `Wl` relative
to the side `wL` (either orientation of the outline is allowed). Then the solid is locally Rupert, unless the point of the line `Lw` at the height
of `m` and the corner `W` have the same projection on that line.

The last hypothesis says that the product of `w - L` with `W` minus that point is not `0`. Its sign does not matter: The motion turns the solid,
and the proof takes the direction of this rotation from the sign of the number. -/
def HexagonalThreeLevelCornersLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u l M w L m W : ℝ³), Function.Injective r → HasOutline x u r →
    (fun i => x (r i)) = ![l, M, w, L, m, W] → ⟪u, m - M⟫ = 0 → ⟪u, W - M⟫ = 0 →
        ⟪u, L⟫ < ⟪u, m⟫ → ⟪u, m⟫ < ⟪u, l⟫ → ⟪u, m⟫ < ⟪u, w⟫ →
    det3 (l - M) (w - M) u * det3 (l - M) (w - L) u < 0 → det3 (l - M) (w - M) u * det3 (W - m) (w - L) u < 0 →
    0 < det3 (l - M) (w - M) u * det3 (l - W) (w - L) u →
    ⟪w - L, W - (L + ((⟪u, m⟫ - ⟪u, L⟫) / (⟪u, w⟫ - ⟪u, L⟫)) • (w - L))⟫ ≠ 0 → IsLocallyRupert (univ.image x)

/-- **A hexagonal outline near a view with two parallel sides.** In the view `u` the corners `m`, `M` of the outline `l M w L m W` have the same
height, `L` and `W` are lower, `l` and `w` are higher, and the sides `Wl`, `wL` are parallel on the screen. Then the solid is locally Rupert, unless
the point of the line `Lw` at the height of `m` and the point of the line `Wl` at this height have the same projection on the line `Lw`.

The condition on the cross product says: The two sides are parallel in space, or the edge `Mm` is not perpendicular to both of them.

The last hypothesis says that the product of `w - L` with the difference of those two points is not `0`. Its sign does not matter: The motion
turns the solid, and the proof takes the direction of this rotation from the sign of the number. -/
def HexagonsWithTwoParallelSidesLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 6 → Fin n) (u l M w L m W : ℝ³), Function.Injective r → HasOutline x u r →
    (fun i => x (r i)) = ![l, M, w, L, m, W] → ⟪u, m - M⟫ = 0 →
        ⟪u, L⟫ < ⟪u, m⟫ → ⟪u, m⟫ < ⟪u, l⟫ → ⟪u, m⟫ < ⟪u, w⟫ → ⟪u, W⟫ < ⟪u, m⟫ →
    det3 (l - W) (w - L) u = 0 → det3 (l - M) (w - M) u * det3 (l - M) (w - L) u < 0 → det3 (l - M) (w - M) u * det3 (W - m) (w - L) u < 0 →
    (cross (l - W) (w - L) = 0 ∨ det3 (m - M) (cross (l - W) (w - L)) u ≠ 0) →
    ⟪w - L, (W + ((⟪u, m⟫ - ⟪u, W⟫) / (⟪u, l⟫ - ⟪u, W⟫)) • (l - W)) -
        (L + ((⟪u, m⟫ - ⟪u, L⟫) / (⟪u, w⟫ - ⟪u, L⟫)) • (w - L))⟫ ≠ 0 →
    IsLocallyRupert (univ.image x)

end HexagonalContacts

section SeparatingHeights

/-! ## Outlines with any number of corners, separated by height -/

/-- **A farthest corner, at a height that separates the other corners.** Take a finite solid and a view `u` whose outline has the corners
`r 0, …, r K`. Fix the side with the ends `r K` and `r 0`, and let `r t` be the farthest corner from the line of this side on the screen: The
distance from the line increases from `r 0` to `r t` and decreases from `r t` to `r K` (this is what the signs of the determinants say; `σ` is the
orientation). If all corners before `r t` are higher than `r t` and all corners after it are lower, then the solid is locally Rupert.

Why: The two ends of the fixed side move along it. The remaining choice is a linear function of the height; it vanishes at the height of `r t` and
is steep. -/
def FarthestCornerAtSeparatingHeightLocally : Prop :=
  ∀ (n K : ℕ) (x : Fin n → ℝ³) (r : Fin (K + 1) → Fin n) (u : ℝ³), Function.Injective r → HasOutline x u r →
    ∀ t : Fin (K + 1), t ≠ 0 → t ≠ Fin.last K →
    ∀ σ : ℝ, (∀ i, i < t → 0 < σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1)))) →
    (∀ i, t ≤ i → i ≠ Fin.last K → σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) < 0) →
    (∀ i, i < t → ⟪u, x (r t)⟫ < ⟪u, x (r i)⟫) → (∀ i, t < i → ⟪u, x (r i)⟫ < ⟪u, x (r t)⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two parallel sides, and a gap in height between the two arcs.** The outline of the view `u` has the corners `r 0, …, r K`, and the sides
with the first ends `r 0` and `r b` are parallel on the screen. The other sides turn as in a convex polygon, and the corners `r 1, …, r b` are all
higher, or all lower, than the corners `r (b + 1), …, r K, r 0`. The only excluded case is that the two sides are parallel in space and lie in one
plane in which the direction across them on the screen lies. Then the solid is locally Rupert.

Why: Both ends of the first side move along it. The motion is a linear function of the height that is steep and vanishes at the level of the gap. -/
def ParallelSidesAndArcsApartLocally : Prop :=
  ∀ (n K : ℕ) (x : Fin n → ℝ³) (r : Fin (K + 1) → Fin n) (u : ℝ³), Function.Injective r → HasOutline x u r →
    ∀ b : Fin (K + 1), b ≠ 0 → b ≠ Fin.last K → ∀ σ τ : ℝ, det3 u (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = 0 →
    (cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) ≠ 0 ∨
      ⟪u, x (r 1) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r b) - x (r 0)⟫ -
        ⟪u, x (r b) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r 1) - x (r 0)⟫ ≠ 0) →
    (∀ i, i ≠ 0 → i < b → 0 < σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1)))) →
    (∀ i, b < i → σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))) < 0) →
    ((∀ i, i ≠ 0 → i ≤ b → τ < ⟪u, x (r i)⟫) ∧ (∀ i, i = 0 ∨ b < i → ⟪u, x (r i)⟫ < τ)) ∨
      ((∀ i, i ≠ 0 → i ≤ b → ⟪u, x (r i)⟫ < τ) ∧ (∀ i, i = 0 ∨ b < i → τ < ⟪u, x (r i)⟫)) →
    IsLocallyRupert (Finset.univ.image x)

end SeparatingHeights

section TwoOutlinesAtAnEdge

open scoped RealInnerProductSpace

/-! ## An edge at which two quadrilateral outlines cross in two orders -/

/-- **The diagonals swap at an edge.** Take a finite solid and an edge direction `m = x v2 - x v1`. Suppose that next to the view `m` there are views with the
outline `A`, `v1`, `C`, `B` and views with the outline `A`, `v2`, `C`, `B` (`m` is in the closure of each of the two sets of views). Along `m` the corners `v1` and
`v2` fall on one point of the screen. Suppose that a point of the diagonal `A C` minus a point of the diagonal `B v1` is `l • m` with `0 < l < t`, where `t` is the
weight of `v1` in the second point; then the two outlines have their diagonals in the two orders. If the solid is not locally Rupert, then `A`, `B` and `C` have
the same height in the direction `m`, that is, the edge is perpendicular to the plane through these three points.

It is not claimed that any solid which is not locally Rupert meets these hypotheses.

Why: A quadrilateral view is unimodal unless the diagonal in front has both of its ends at least as high as the other two corners. The two orders give opposite
inequalities between the same heights. -/
def DiagonalSwapEdgePerpendicularOrLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (A B C v1 v2 : Fin n), Function.Injective ![A, v1, C, B] → Function.Injective ![A, v2, C, B] →
    x v2 - x v1 ∈ closure {u | HasOutline x u ![A, v1, C, B]} → x v2 - x v1 ∈ closure {u | HasOutline x u ![A, v2, C, B]} →
    ∀ s t l : ℝ, 0 ≤ s → s ≤ 1 → t ≤ 1 → 0 < l → l < t → (1 - s) • x A + s • x C - ((1 - t) • x B + t • x v1) = l • (x v2 - x v1) →
    ¬ IsLocallyRupert (Finset.univ.image x) → ⟪x A, x v2 - x v1⟫ = ⟪x B, x v2 - x v1⟫ ∧ ⟪x C, x v2 - x v1⟫ = ⟪x B, x v2 - x v1⟫

end TwoOutlinesAtAnEdge

section ShearAndRotation

open scoped RealInnerProductSpace

/-- **A shear and a rotation that open an outline.** The solid has the vertices `x i`. Seen along `z`, its outline has the corners `r 0`, …, `r k`. A corner `x i` has the screen
coordinates `X i`, `Y i` in the directions `x₀`, `y₀` and the depth `Z i`, all from the vertex `x o`. Its height along `z` is `c + h i`. In these coordinates the corners turn in the
positive direction. Choose a level `H₀` and a rate `ω`. The velocity of a corner on the screen is `(U, V)`: a shear along `x₀` by the height over `H₀`, and a rotation by `ω`
that fixes `x₀`. Suppose that at both ends of every side but one this velocity points to the inner side. The remaining side `p` goes in the direction of `x₀`, and the velocities at its
ends are parallel to `x₀`. Then the solid is locally Rupert. The numbers of vertices and of corners can be arbitrary.

Why: `(U, V)` are the velocities of a rigid motion of space. A small translation along `y₀` moves the side `p` inward, too. -/
def ShearAndRotationThatOpenOutlineLocally : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (r : Fin (k + 1) → Fin n) (z x₀ y₀ : ℝ³) (o : Fin n) (X Y Z h : Fin n → ℝ) (c H₀ ω : ℝ) (p : Fin (k + 1)),
    2 ≤ k → Function.Injective r → HasOutline x z r → (∀ i, x (r i) - x o = X (r i) • x₀ + Y (r i) • y₀ - Z (r i) • z) → (∀ i, ⟪z, x (r i)⟫ = c + h (r i)) →
    (∃ i j, 0 < (X (r (i + 1)) - X (r i)) * (Y (r j) - Y (r i)) - (Y (r (i + 1)) - Y (r i)) * (X (r j) - X (r i))) →
    let D := ⟪x₀, x₀⟫ * ⟪z, z⟫ - ⟪x₀, z⟫ ^ 2
    let U := fun v => h v - H₀ + ω * ((⟪x₀, z⟫ * ⟪y₀, y₀⟫ - ⟪x₀, y₀⟫ * ⟪y₀, z⟫) / D * Y v + (⟪z, z⟫ * ⟪x₀, y₀⟫ - ⟪x₀, z⟫ * ⟪y₀, z⟫) / D * Z v)
    let V := fun v => ω * ((⟪x₀, x₀⟫ * ⟪y₀, z⟫ - ⟪x₀, z⟫ * ⟪x₀, y₀⟫) / D * Y v - Z v)
    (∀ i, i ≠ p → ∀ v, v = r i ∨ v = r (i + 1) → 0 < (X (r (i + 1)) - X (r i)) * V v - (Y (r (i + 1)) - Y (r i)) * U v) →
    X (r p) < X (r (p + 1)) → Y (r (p + 1)) = Y (r p) → V (r p) = 0 → V (r (p + 1)) = 0 → IsLocallyRupert (Finset.univ.image x)

end ShearAndRotation

end MinimalityExtra
