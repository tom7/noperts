module

public import MinimalityExtra.Statements.Basics

/-!
# Local passages from faces and edges

Conditions on faces, edges and angles of a solid that make it Rupert or locally Rupert. Start with
`TwoFacesHoldAllVerticesLocally`, `FlatSolidLocally`, `HingeLocally` and `AcuteEdgeLemma`. Then follow shadows along
an edge, views perpendicular to a plane, pairs and triples of faces that contain all vertices, and levers.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-! ## An edge of a quadrilateral seen end-on -/

section QuadEdge

open Matrix

/-- **The quad-edge lemma: Lemma E with a point in the middle.**  Look along an edge `ab` of a
convex quadrilateral `a b m f`, with two more points `c` and `g`, so that `b` is deeper than `a`.
Lemma E (`Minimality/EdgePair.lean`) says that when the segment through `f` and `g` pierces the
triangle `abc`, then dropping `a` or dropping `b` leaves a four-corner rim whose depths are
unimodal. Here the edge `ab` also has the point `m` of the quadrilateral behind it, so dropping
`a` leaves the five-corner rim `b, m, f, c, g` instead of four corners. The lemma says that Lemma
E's conclusion survives, at the price of one more inequality. Either `b` is at least as far from the
plane `acf` as `g` is, or `c` is no higher than `f` over the plane `bgm`. Then at every view along
which `b` is deeper than `a`, one of the two rims, `a, f, c, g` or `b, m, f, c, g`, has no weak
alternation, except at the three directions in which three of the depths coincide. The strict form
says that when both inequalities are strict, only the normal of the plane `cfg` can fail.

This is a statement about six points in space, not about a polytope. The cycles are unimodal
in the sense of `WeakAlternationFree`, which allows ties. -/
def QuadEdgeLemma : Prop :=
  ∀ a b m f c g : Fin 3 → ℝ,
    (∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ (1 - t) • a + t • m = (1 - u) • b + u • f) →
    (∃ p q r s : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r = 1 ∧ 0 < s ∧ s < 1 ∧
      p • a + q • b + r • c = (1 - s) • f + s • g) →
    ((∃ (n : Fin 3 → ℝ) (k : ℝ), n ⬝ᵥ a = k ∧ n ⬝ᵥ c = k ∧ n ⬝ᵥ f = k ∧
        k < n ⬝ᵥ g ∧ n ⬝ᵥ g ≤ n ⬝ᵥ b) ∨
     (∃ (n : Fin 3 → ℝ) (k : ℝ), n ⬝ᵥ b = k ∧ n ⬝ᵥ g = k ∧ n ⬝ᵥ m = k ∧
        k < n ⬝ᵥ f ∧ n ⬝ᵥ c ≤ n ⬝ᵥ f)) →
    ∀ w : Fin 3 → ℝ, 0 < w ⬝ᵥ (b - a) →
      WeakAlternationFree (fun i : ZMod 4 => w ⬝ᵥ (![a, f, c, g] : ZMod 4 → Fin 3 → ℝ) i) ∨
      WeakAlternationFree (fun i : ZMod 5 => w ⬝ᵥ (![b, m, f, c, g] : ZMod 5 → Fin 3 → ℝ) i) ∨
      (w ⬝ᵥ c = w ⬝ᵥ f ∧ w ⬝ᵥ f = w ⬝ᵥ g) ∨ (w ⬝ᵥ a = w ⬝ᵥ c ∧ w ⬝ᵥ c = w ⬝ᵥ f) ∨
      (w ⬝ᵥ b = w ⬝ᵥ g ∧ w ⬝ᵥ g = w ⬝ᵥ m)

/-- **The quad-edge lemma, strict form.**  With the two inequalities of `QuadEdgeLemma` strict, the
only direction (along which `b` is deeper than `a`) at which neither rim is unimodal can be the
normal of the plane `cfg`, where `c`, `f`, `g` have equal depth. So the failure set is one ray. -/
def QuadEdgeLemmaStrict : Prop :=
  ∀ a b m f c g : Fin 3 → ℝ,
    (∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ (1 - t) • a + t • m = (1 - u) • b + u • f) →
    (∃ p q r s : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r = 1 ∧ 0 < s ∧ s < 1 ∧
      p • a + q • b + r • c = (1 - s) • f + s • g) →
    ((∃ (n : Fin 3 → ℝ) (k : ℝ), n ⬝ᵥ a = k ∧ n ⬝ᵥ c = k ∧ n ⬝ᵥ f = k ∧
        k < n ⬝ᵥ g ∧ n ⬝ᵥ g < n ⬝ᵥ b) ∨
     (∃ (n : Fin 3 → ℝ) (k : ℝ), n ⬝ᵥ b = k ∧ n ⬝ᵥ g = k ∧ n ⬝ᵥ m = k ∧
        k < n ⬝ᵥ f ∧ n ⬝ᵥ c < n ⬝ᵥ f)) →
    ∀ w : Fin 3 → ℝ, 0 < w ⬝ᵥ (b - a) → ¬ (w ⬝ᵥ c = w ⬝ᵥ f ∧ w ⬝ᵥ f = w ⬝ᵥ g) →
      WeakAlternationFree (fun i : ZMod 4 => w ⬝ᵥ (![a, f, c, g] : ZMod 4 → Fin 3 → ℝ) i) ∨
      WeakAlternationFree (fun i : ZMod 5 => w ⬝ᵥ (![b, m, f, c, g] : ZMod 5 → Fin 3 → ℝ) i)

end QuadEdge

/-- **The Acute Edge Lemma.**  Let the points `x 0, …, x (n-1)` be the vertices of a polytope, and
let `ab` be an edge at which two supporting planes meet at an *acute dihedral angle*: `nF` and `nF'`
are normals of two planes through `a` and `b`, with every point on the side `⟪nF, x i - x a⟫ ≤ 0`
and `⟪nF', x i - x a⟫ ≤ 0`, and the outward normals make an obtuse angle, `⟪nF, nF'⟫ < 0`. Only `a`
and `b` lie on both planes, and some point lies strictly inside the first half-space. Suppose every
other vertex `x i` projects into the segment `ab`, that is, lies in the slab between the planes
through `a` and `b` perpendicular to `ab`: strictly on the `a` side of the plane through `b`, and
weakly (equality allowed) on the `b` side of the plane through `a`. Then the polytope is Rupert.

Why: Because the dihedral is acute, there is a direction `w` perpendicular to the edge, in the plane
of the first face, from which every vertex other than `a` and `b` lies strictly behind the line
`ab`, so the edge is the front of the polytope. (At a right dihedral the second face is seen exactly
edge-on, at depth zero, and this fails.) The slab condition says more: Every other vertex sits
behind the segment `ab` itself, not beyond its ends. Look along a slight tilt of `w`. A small
rotation about the edge's direction, with a small translation, then moves every vertex of a second
copy strictly into the shadow of the first: A vertex `p ≠ a, b` is pushed in by the angle it makes
with `a` and `b`, and `a`, `b` themselves by a vertex below the first plane. So the polytope is
first-order free at that view, hence Rupert. The faces may be any polygons.

Note that the general statement is false: "Every polytope with an acute dihedral angle is
Rupert" does not hold. `ChipM18K5`, the Septopert M18 with three vertices chipped off (six
edges at 81.95°), is a Nopert. Its acute edges are the short edges at the cuts, and the rest
of the polytope reaches far beyond their ends, so the slab condition fails there. Its
right-angled apex edges satisfy the slab condition but have dihedral exactly 90°, so
`⟪nF, nF'⟫ < 0` fails. Both hypotheses are needed. -/
def AcuteEdgeLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a b : Fin n) (nF nF' : ℝ³),
    (∀ i, ⟪nF, x i - x a⟫ ≤ 0) → ⟪nF, x b - x a⟫ = 0 →
    (∀ i, ⟪nF', x i - x a⟫ ≤ 0) → ⟪nF', x b - x a⟫ = 0 →
    ⟪nF, nF'⟫ < 0 → (∃ q, ⟪nF, x q - x a⟫ < 0) →
    (∀ i, i ≠ a → i ≠ b → 0 ≤ ⟪x i - x a, x b - x a⟫) →
    (∀ i, i ≠ a → i ≠ b → 0 < ⟪x i - x b, x a - x b⟫) →
    (∀ i, i ≠ a → i ≠ b → ⟪nF, x i - x a⟫ < 0 ∨ ⟪nF', x i - x a⟫ < 0) →
    IsRupert (Finset.univ.image x)

/-- **The Slide Lemma.** Let the points `x 0, …, x (n-1)` be the vertices of a polytope with a
rectangular facet `a b b' a'`: `e = x b - x a` and `g = x a' - x a` are orthogonal, `x b' - x a = e + g`,
and `nQ` is orthogonal to both (a normal of the rectangle). Every other vertex lies strictly on the
positive side of the rectangle's plane (`⟪x i - x a, nQ⟫ > 0`, the vertices *in front of* the
rectangle). Every vertex lies in the slab between the two planes through `a b` and through `a' b'`
orthogonal to `g` (these are the two supporting planes at the long sides of the rectangle, so the
facet stands perpendicular between two parallel walls, and the polytope is flat in the direction `g`).
Every vertex in front of the rectangle lies strictly beyond the plane through `a` orthogonal to `e`
(the slab hypothesis, here at the end `a`; the end `b` is the mirror image, by relabelling). Some vertex
in front lies on the far wall (the plane through `a'`). Finally there is a slope `κ` separating the
two walls: On the far wall every vertex in front lies strictly below the line of slope `κ` through the
origin of the coordinates `(⟪x i - x a, e⟫, ⟪x i - x a, nQ⟫)`, and on the near wall every vertex in front
beyond the plane through `b` lies strictly above the line of slope `κ` through `b`. Then the polytope is
Rupert.

Why: This is the companion of the Acute Edge Lemma at a *right* dihedral angle. There the rotation
about the edge fails (the second face is seen exactly edge-on), and instead the first-order motion
*slides* the rectangle along its long edge: In the view `(s, 1, s²)` in coordinates
(along `e`, in front of the rectangle, along `-g`), a small rotation about the axis `(κ s², -s², 1)` combined with a small
translation along `e` pushes every vertex of a second copy strictly into the shadow of the first.
The slope `κ` is what makes the vertices of the two walls compatible; the hypothesis of the
rectangle is essential: For right dihedrals whose second face is a general polygon, numerical
searches find exact rigid examples (every nearby view is blocked at both faces), so the statement is
false without it. See `SlideLemmaTriangularWalls` for a version without the slope. -/
def SlideLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a b a' b' : Fin n) (e g nQ : ℝ³),
    x b - x a = e → x a' - x a = g → x b' - x a = e + g → e ≠ 0 → g ≠ 0 → nQ ≠ 0 →
    ⟪e, g⟫ = 0 → ⟪e, nQ⟫ = 0 → ⟪g, nQ⟫ = 0 →
    (∀ i, i ≠ a → i ≠ b → i ≠ a' → i ≠ b' → 0 < ⟪x i - x a, nQ⟫) →
    (∀ i, 0 ≤ ⟪x i - x a, g⟫ ∧ ⟪x i - x a, g⟫ ≤ ⟪g, g⟫) →
    (∀ i, 0 < ⟪x i - x a, nQ⟫ → 0 < ⟪x i - x a, e⟫) →
    (∃ q, 0 < ⟪x q - x a, nQ⟫ ∧ ⟪x q - x a, g⟫ = ⟪g, g⟫) →
    (∃ κ : ℝ, (∀ i, 0 < ⟪x i - x a, nQ⟫ → ⟪x i - x a, g⟫ = ⟪g, g⟫ →
        ⟪x i - x a, nQ⟫ < κ * ⟪x i - x a, e⟫) ∧
      (∀ i, 0 < ⟪x i - x a, nQ⟫ → ⟪x i - x a, g⟫ = 0 → ⟪e, e⟫ < ⟪x i - x a, e⟫ →
        κ * (⟪x i - x a, e⟫ - ⟪e, e⟫) < ⟪x i - x a, nQ⟫)) →
    IsRupert (Finset.univ.image x)

/-- **The Slide Lemma with triangular walls** (no slope hypothesis). The setting of `SlideLemma`: A
rectangular facet `a b b' a'` (`e = x b - x a ⟂ g = x a' - x a`, `x b' - x a = e + g`, normal `nQ`) with
every other vertex strictly in front of its plane, and every vertex in the slab between the planes
through `a b` and `a' b'` orthogonal to `g`. Now each of the two parallel walls has exactly one vertex
in front of the rectangle: `p` on the plane through `a` and `q` on the plane through `a'` (a rectangle
standing perpendicular between two parallel triangular facets, together with whatever lies strictly
between the walls). Suppose all vertices in front lie strictly beyond the plane through `a`
orthogonal to `e`, or all lie strictly before the plane through `b` orthogonal to `e`. Then the
polytope is Rupert.

Why: The slope of `SlideLemma` is not needed: Of the two walls, one admits a slope `κ` by an
elementary two-line dichotomy (if the slope fails at both walls, then multiplying the four failing
inequalities gives `Y₃ (X₀ - ℓ) ≥ Y₀ X₃ > Y₀ (X₃ - ℓ) ≥ Y₃ X₀ > Y₃ (X₀ - ℓ)`, a contradiction, where
`(Xᵢ, Yᵢ)` are the coordinates along `e` and in front of the deep vertices and `ℓ = ⟪e, e⟫`), and the
other wall is the same configuration viewed from the other side (`g ↦ -g`); the second slab case is the
first with the edge reversed (`e ↦ -e`). With quadrilateral walls (two vertices in front on a wall) the
slope can fail at both walls; the lemma is not claimed there. -/
def SlideLemmaTriangularWalls : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a b a' b' p q : Fin n) (e g nQ : ℝ³),
    x b - x a = e → x a' - x a = g → x b' - x a = e + g → e ≠ 0 → g ≠ 0 → nQ ≠ 0 →
    ⟪e, g⟫ = 0 → ⟪e, nQ⟫ = 0 → ⟪g, nQ⟫ = 0 →
    (∀ i, i ≠ a → i ≠ b → i ≠ a' → i ≠ b' → 0 < ⟪x i - x a, nQ⟫) →
    (∀ i, 0 ≤ ⟪x i - x a, g⟫ ∧ ⟪x i - x a, g⟫ ≤ ⟪g, g⟫) →
    0 < ⟪x p - x a, nQ⟫ → ⟪x p - x a, g⟫ = 0 →
    (∀ i, 0 < ⟪x i - x a, nQ⟫ → ⟪x i - x a, g⟫ = 0 → i = p) →
    0 < ⟪x q - x a, nQ⟫ → ⟪x q - x a, g⟫ = ⟪g, g⟫ →
    (∀ i, 0 < ⟪x i - x a, nQ⟫ → ⟪x i - x a, g⟫ = ⟪g, g⟫ → i = q) →
    ((∀ i, 0 < ⟪x i - x a, nQ⟫ → 0 < ⟪x i - x a, e⟫) ∨
      (∀ i, 0 < ⟪x i - x a, nQ⟫ → ⟪x i - x a, e⟫ < ⟪e, e⟫)) →
    IsRupert (Finset.univ.image x)

/-- **The Corner Slide Lemma.** Let the points `x 0, …, x (n-1)` be the vertices of a polytope with a
corner `c` and two of its edge ends `J`, `M`, where `e = x J - x c` and `f = x M - x c` are nonzero and
orthogonal, and `g ≠ 0` is orthogonal to both (the inner normal of the face `c J M`). Measure each
vertex `y` by its depth `⟪y - x c, g⟫` and its coordinates `⟪y - x c, e⟫`, `⟪y - x c, f⟫` along the
two edges. Suppose every vertex other than `c`, `J`, `M` has positive depth; every vertex has both
coordinates nonnegative; no vertex other than `J` reaches `⟪y - x c, e⟫ = ⟪e, e⟫`; and some vertex lies
beyond `⟪y - x c, f⟫ = ⟪f, f⟫`. Then the polytope is Rupert.

Why: In the frame `(g, e, f)` normalized and centered at `x c`, the right-angled corner with legs `e`
and `f` slides through the polytope along a first-order motion that tips the corner into the region
of positive depth. The slope that makes the two legs compatible exists because the far vertex beyond
`⟪f, f⟫` leaves room on the `f` side, while on the `e` side only `J` reaches the end of the leg. -/
def CornerSlideLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (c J M : Fin n) (e f g : ℝ³),
    x J - x c = e → x M - x c = f → e ≠ 0 → f ≠ 0 → g ≠ 0 →
    ⟪e, f⟫ = 0 → ⟪e, g⟫ = 0 → ⟪f, g⟫ = 0 →
    (∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < ⟪x i - x c, g⟫) →
    (∀ i, 0 ≤ ⟪x i - x c, e⟫ ∧ 0 ≤ ⟪x i - x c, f⟫) →
    (∀ i, i ≠ J → ⟪x i - x c, e⟫ < ⟪e, e⟫) →
    (∃ q, ⟪f, f⟫ < ⟪x q - x c, f⟫) →
    IsRupert (Finset.univ.image x)

/-- **The Level Corner Slide Lemma.** Let the points `x 0, …, x (n-1)` be the vertices of a polytope
with a corner `c` and two of its edge ends `J`, `M`, where `e = x J - x c` and `f = x M - x c` are
nonzero and orthogonal, and `g ≠ 0` is orthogonal to both (the inner normal of the face `c J M`).
Measure each vertex `y` by its depth `⟪y - x c, g⟫` and its coordinates `⟪y - x c, e⟫`, `⟪y - x c, f⟫`
along the two edges. Suppose every vertex other than `c`, `J`, `M` has positive depth and every vertex
has both coordinates nonnegative. Suppose one vertex `P` is level with `J` (`⟪x P - x c, e⟫ = ⟪e, e⟫`)
and off the wall `⟪y - x c, f⟫ = 0`, and every vertex other than `J`, `P` is short of `J`. Suppose one
vertex `W` lies on the wall `⟪y - x c, e⟫ = 0` beyond `M` (`⟪x W - x c, f⟫ > ⟪f, f⟫`), and no other
vertex on that wall is beyond `M`. Then the polytope is Rupert.

Why: The view is the Corner Slide Lemma's `e_k - ψ e_j - ψ² e_m` (`e_k` along `g`). The motion is
mainly a rotation about the `e` axis, so every deep vertex slides straight down the screen, towards
the edge `c J`, at a speed equal to its depth; a small in-plane turn and a small tilt, chosen in a
window that is never empty, push `P` past the edge `J P` and keep `W` inside the edge `W M`. -/
def LevelCornerSlideLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (c J M P W : Fin n) (e f g : ℝ³),
    x J - x c = e → x M - x c = f → e ≠ 0 → f ≠ 0 → g ≠ 0 →
    ⟪e, f⟫ = 0 → ⟪e, g⟫ = 0 → ⟪f, g⟫ = 0 →
    (∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < ⟪x i - x c, g⟫) →
    (∀ i, 0 ≤ ⟪x i - x c, e⟫ ∧ 0 ≤ ⟪x i - x c, f⟫) →
    ⟪x P - x c, e⟫ = ⟪e, e⟫ → 0 < ⟪x P - x c, f⟫ →
    (∀ i, i ≠ J → i ≠ P → ⟪x i - x c, e⟫ < ⟪e, e⟫) →
    ⟪x W - x c, e⟫ = 0 → ⟪f, f⟫ < ⟪x W - x c, f⟫ →
    (∀ i, i ≠ W → ⟪x i - x c, e⟫ = 0 → ⟪x i - x c, f⟫ ≤ ⟪f, f⟫) →
    IsRupert (Finset.univ.image x)

/-- **Patch-edge lemma, geometric part.** Look along the segment from `v` to `w`. Suppose that
`v a c` is a supporting plane of `V` with `w` strictly off it, and that `b` is off it too. Then `v`
lies strictly beyond the plane `a b c`. How `w` sits relative to that plane is a hypothesis of the
edge pair theorem (Lemma E), not something this lemma decides. -/
def PatchEdgeBeyondPlane : Prop :=
  ∀ (V : Finset ℝ³) (v w a b c : ℝ³), v ∈ V → w ∈ V → a ∈ V → b ∈ V → c ∈ V →
    0 < det3 (a - v) (c - v) (w - v) →
    ((∀ z ∈ V, 0 ≤ det3 (a - v) (c - v) (z - v)) ∨
      (∀ z ∈ V, det3 (a - v) (c - v) (z - v) ≤ 0)) →
    det3 (a - v) (c - v) (b - v) ≠ 0 →
    0 < det3 (b - a) (c - a) (v - a)

/-! ## The corner wedge -/

/-- The seven vertices of the corner wedge `{0 ≤ X ≤ A, 0 ≤ Z ≤ B, 0 ≤ y ≤ (H1/A) X + (H6/B) Z}`, in
coordinates `(X, y, Z)`: a box over the rectangle `[0,A] × [0,B]` cut by a plane through the base
corner `(0,0,0)`. -/
noncomputable def cornerWedgeVertices (A B H1 H6 : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[A, 0, 0], !₂[A, H1, 0], !₂[0, 0, 0], !₂[A, 0, B], !₂[A, H1 + H6, B],
    !₂[0, 0, B], !₂[0, H6, B]]

open Classical in
/-- **Corner wedges are Rupert (Theorem 02.W).** Every box over a rectangle cut by a plane through a
base corner is Rupert, for all four parameters: a whole family of 7-vertex shapes with one proof, by
first-order freedom with spin at views near the `Z` axis. -/
def CornerWedgeRupert : Prop :=
  ∀ A B H1 H6 : ℝ, 0 < A → 0 < B → 0 < H1 → 0 < H6 →
    IsRupert (Finset.univ.image (cornerWedgeVertices A B H1 H6))

/-- **Two disjoint faces (Lemma Q).** Look along the line where the planes of two disjoint faces
meet. Both faces are then edge-on. Suppose the shadow is a strictly convex quadrilateral with these
two faces as opposite sides, a single vertex over each corner, the other vertices of the faces over
the open sides, and every remaining vertex strictly inside. If the depths are distinct and the same
face is the deeper one across both remaining sides, then `V` is Rupert. The sign `σ = ±1` is the
orientation of the cycle `xa₁ xa₂ xb₂ xb₁`. -/
def LemmaQTwoDisjointFaces : Prop :=
  ∀ (V F₁ F₂ : Finset ℝ³) (n₁ n₂ u₀ : ℝ³) (h₁ h₂ σ : ℝ) (xa₁ xa₂ xb₁ xb₂ : ℝ³),
    (∀ p ∈ V, p ∉ convexHull ℝ ((V.erase p : Finset ℝ³) : Set ℝ³)) →
    F₁ ⊆ V → F₂ ⊆ V → Disjoint F₁ F₂ → 3 ≤ F₁.card → 3 ≤ F₂.card →
    (∀ p ∈ V, ⟪n₁, p⟫ ≤ h₁ ∧ (⟪n₁, p⟫ = h₁ ↔ p ∈ F₁)) →
    (∀ p ∈ V, ⟪n₂, p⟫ ≤ h₂ ∧ (⟪n₂, p⟫ = h₂ ↔ p ∈ F₂)) →
    cross n₁ n₂ ≠ 0 → u₀ ≠ 0 → ⟪n₁, u₀⟫ = 0 → ⟪n₂, u₀⟫ = 0 →
    xa₁ ∈ F₁ → xa₂ ∈ F₁ → xb₁ ∈ F₂ → xb₂ ∈ F₂ →
    (∀ y ∈ F₁, y ≠ xa₁ → y ≠ xa₂ →
      ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ y = xa₁ + t • (xa₂ - xa₁) + s • u₀) →
    (∀ y ∈ F₂, y ≠ xb₁ → y ≠ xb₂ →
      ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ y = xb₁ + t • (xb₂ - xb₁) + s • u₀) →
    (σ = 1 ∨ σ = -1) →
    (0 < σ * det3 (xa₂ - xa₁) (xb₂ - xa₁) u₀ ∧ 0 < σ * det3 (xa₂ - xa₁) (xb₁ - xa₁) u₀ ∧
     0 < σ * det3 (xb₂ - xa₂) (xb₁ - xa₂) u₀ ∧ 0 < σ * det3 (xb₂ - xa₂) (xa₁ - xa₂) u₀ ∧
     0 < σ * det3 (xb₁ - xb₂) (xa₁ - xb₂) u₀ ∧ 0 < σ * det3 (xb₁ - xb₂) (xa₂ - xb₂) u₀ ∧
     0 < σ * det3 (xa₁ - xb₁) (xa₂ - xb₁) u₀ ∧ 0 < σ * det3 (xa₁ - xb₁) (xb₂ - xb₁) u₀) →
    (∀ p ∈ V, p ∉ F₁ → p ∉ F₂ →
      0 < σ * det3 (xa₂ - xa₁) (p - xa₁) u₀ ∧ 0 < σ * det3 (xb₂ - xa₂) (p - xa₂) u₀ ∧
      0 < σ * det3 (xb₁ - xb₂) (p - xb₂) u₀ ∧ 0 < σ * det3 (xa₁ - xb₁) (p - xb₁) u₀) →
    Set.InjOn (fun x => ⟪u₀, x⟫) (V : Set ℝ³) →
    0 < (⟪u₀, xa₁⟫ - ⟪u₀, xb₁⟫) * (⟪u₀, xa₂⟫ - ⟪u₀, xb₂⟫) →
    IsRupert V

section AcuteCorner

open scoped RealInnerProductSpace

/-! ## A corner with an acute angle -/

/-- **The acute corner theorem.** Look at a solid along the direction from its vertex `c` to a point `d`
(usually the other end of an edge at `c`), and call this direction up. Suppose that

- the shadow is a convex quadrilateral with the corners `c`, `p`, `q`, `r` in this order: The diagonals
  `cq` and `pr` cross in the shadow. At the crossing `cq` is not below `pr`;
- every other vertex projects into the interior of the shadow, or lies above `c` or above one of the sides
  `cp`, `cr`, or lies below `q` or below one of the sides `pq`, `qr`. (If `d` is a vertex, it is above `c`.)

If one of the angles `pcd`, `rcd` is acute, then the solid is locally Rupert.

If `c` has degree 3, with the neighbors `p`, `r`, `d`, then `cq` is never below `pr`, since `cpr` is the
plane of a face, and no vertex projects outside the two sides at `c`.

The vertices `c = (7, 7, 7)`, `d = (7, 7, -7)`, `p = (-7, 7, 7)`, `q = (-4, -4, 3)`, `r = (7, -7, 7)` of the
Septopert satisfy all conditions except the last one: Both angles are right angles. The Septopert is a
Nopert, so "acute" cannot be weakened to "not obtuse".

Why: Tilt the view a little, away from `q`. Then the rim is `c`, `p`, `q`, `r`, and every other
vertex is strictly inside. The view has two peaks only if `c` and `q` are both above `p` and `r`, or both
below. The acute angle excludes the first. If both angles are acute, then `q` is higher than the lower one
of `p` and `r`, because `cq` passes above `pr` and `c` is lower than both. -/
def AcuteCornerLocally : Prop :=
  ∀ (V : Finset ℝ³) (c d p q r : ℝ³), c ∈ V → p ∈ V → q ∈ V → r ∈ V →
    AffineIndependent ℝ ![c, p, r, d] →
    (∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, 0 ≤ t ∧ y - t • (d - c) ∈ openSegment ℝ p r) →
    (∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r →
      (∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) ∨
      (∃ t : ℝ, 0 < t ∧ v - t • (d - c) ∈ {c} ∪ openSegment ℝ c p ∪ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < t ∧ v + t • (d - c) ∈ {q} ∪ openSegment ℝ p q ∪ openSegment ℝ q r)) →
    0 < ⟪p - c, d - c⟫ ∨ 0 < ⟪r - c, d - c⟫ →
    IsLocallyRupert V

/-- **A triangular shadow with hidden vertices.** Suppose that the shadow of a solid along the direction
from `c` to `d` is the triangle `cpr`, and that every other vertex projects into its interior, or lies
above `c` or above one of the sides `cp`, `cr`, or below the side `pr`. Then the solid is locally Rupert.
There is no condition on the angles. In `TriangularShadowLocally` all other vertices project into
the interior. -/
def TriangularCornerLocally : Prop :=
  ∀ (V : Finset ℝ³) (c d p r : ℝ³), c ∈ V → p ∈ V → r ∈ V →
    AffineIndependent ℝ ![c, p, r, d] →
    (∀ v ∈ V, v ≠ c → v ≠ p → v ≠ r →
      (∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, r})) ∨
      (∃ t : ℝ, 0 < t ∧ v - t • (d - c) ∈ {c} ∪ openSegment ℝ c p ∪ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < t ∧ v + t • (d - c) ∈ openSegment ℝ p r)) →
    IsLocallyRupert V

end AcuteCorner

section EdgeShadow

open scoped RealInnerProductSpace

/-! ## A triangular shadow along an edge -/

/-- **A triangular shadow along an edge.** Let `V` be the vertices of a solid, and look along its edge `pq`.
Suppose that the shadow is the triangle `pab`, and that no vertex lies below the side `ab` (`q` is above `p`).
If `a` and `b` have different heights, then the solid is locally Rupert. If they have the same height, then this is
still true if `q` is higher. The two faces at `pq` are seen from the side, and they may have any number of vertices.

Why, for different heights: Let `b` be higher than `a`. Tilt the view a little, so that the face over `pa` becomes visible
from below, and the face over `pb` from above. Then the rim consists of the lower boundary of the first face from `a` to `p`,
the edge `pq`, the upper boundary of the second face from `q` to `b`, and the edge `ba`. The first is convex
and the second is concave, so the rim has only one peak.

Why, for the same height: Tilt the view so that both faces become visible from above. Then all vertices of the rim
except `a` and `b` are higher than these two. Turn the solid so that the high points move inward. Then `a` and `b` hardly move, and
a small motion in the plane of the shadow takes them inside as well. If the shadow has a right angle at `a`, this fails, and
the plane has to move more: It turns about `b`, so that `a` moves along the side `ap`. This side is not straight in the tilted view, so
`a` moves inward.

See also `TriangularCornerLocally`, which has no condition on the heights but asks that no vertex lies below
the sides `pa` and `pb`. -/
def TriangularEdgeShadowLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q a b : ℝ³), p ∈ V → q ∈ V → a ∈ V → b ∈ V →
    ConvexIndependent ℝ ((↑) : V → ℝ³) → AffineIndependent ℝ ![p, a, b, q] →
    (∀ v ∈ V, ∃ y ∈ convexHull ℝ {p, a, b}, ∃ t : ℝ, v = y + t • (q - p) ∧ (y ∈ segment ℝ a b → 0 ≤ t)) →
    (⟪a - b, q - p⟫ = 0 → 0 < ⟪q - a, q - p⟫) →
    IsLocallyRupert V

/-- **Two neighboring faces that contain all vertices.** Suppose that every vertex of a solid lies on one of two
faces with a common edge `pq`. (The faces are given by affine functions `φ` and `ψ` that are zero on them and
negative on the other vertices.) Then the solid is locally Rupert.

All pyramids are of this kind: Take the base and one of the other faces. An example that is not a
pyramid is the solid with 8 vertices and the faces 157, 5162, 75234, 430, 2603, 17406: The two pentagons contain
all the vertices. -/
def TwoFacesWithAllVerticesLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (p q : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    p ∈ V → q ∈ V → p ≠ q → φ p = 0 → φ q = 0 → ψ p = 0 → ψ q = 0 →
    (∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (φ v = 0 ∨ ψ v = 0)) → (∃ v ∈ V, φ v ≠ 0) → (∃ v ∈ V, ψ v ≠ 0) →
    IsLocallyRupert V

/-- **Two edges of a face.** Suppose that every vertex of a solid lies on one of three faces `χ = 0`, `φ = 0`, `ψ = 0`.
(The affine functions are not positive on the solid.) The face `χ` has the edge `pq` in common with `φ`, and the edge `rs` in
common with `ψ`. These edges are not parallel, and `q`, `p`, `s`, `r` is the order around the face `χ`: The segments `pr` and `qs`
meet. The faces `φ` and `ψ` have a vertex `m` in common outside of `χ`, and `mq` is an edge of the face `φ`: Another
supporting plane contains `m` and `q`, but not `p`. In the same way `n` is a common vertex, and `ns` is an edge of the face `ψ`.
(`n = m` is allowed.)

Then the shadow along `pq` or the shadow along `rs` is a triangle, and the solid is locally Rupert.

An example is every solid with 8 vertices and the faces 157, 5162, 752, 304, 2603, 17406, 7234 in which the edges 16 and 47
are not parallel: Take `χ` = 17406, `φ` = 5162, `ψ` = 7234, `p`, `q` = 1, 6, `r`, `s` = 4, 7 and
`m = n` = 2. -/
def TwoEdgesOfAFaceLocally : Prop :=
  ∀ (V : Finset ℝ³) (χ φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (p q r s m n : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    p ∈ V → q ∈ V → r ∈ V → s ∈ V → m ∈ V → n ∈ V →
    (∀ v ∈ V, χ v ≤ 0 ∧ φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (χ v = 0 ∨ φ v = 0 ∨ ψ v = 0)) →
    (χ p = 0 ∧ χ q = 0 ∧ φ p = 0 ∧ φ q = 0) → (χ r = 0 ∧ χ s = 0 ∧ ψ r = 0 ∧ ψ s = 0) →
    φ r ≠ φ s → ψ p ≠ ψ q → (segment ℝ p r ∩ segment ℝ q s).Nonempty →
    (φ m = 0 ∧ ψ m = 0 ∧ χ m < 0) → (φ n = 0 ∧ ψ n = 0 ∧ χ n < 0) →
    (∃ α : ℝ³ →ᵃ[ℝ] ℝ, (∀ v ∈ V, α v ≤ 0) ∧ α m = 0 ∧ α q = 0 ∧ α p < 0) →
    (∃ β : ℝ³ →ᵃ[ℝ] ℝ, (∀ v ∈ V, β v ≤ 0) ∧ β n = 0 ∧ β s = 0 ∧ β r < 0) → IsLocallyRupert V

/-- **Two neighboring faces that contain all vertices but one.** Suppose that every vertex of a solid, except `w`, lies on
one of two faces `φ = 0` and `ψ = 0` with a common edge `pq`. Suppose that `w` lies on a common face with `p` that does not
contain `q`, and on one with `q` that does not contain `p`. (A supporting plane is enough in place of a face.) Then the
solid is locally Rupert, if it is not in a special position: Each of the two faces has only one vertex farthest from the edge,
`a` and `b`. The vertices `a`, `b`, `w` do not all have the same height along `pq`. If `w` is level with `a`, then the line `wa`
is not normal to the face with `a`, and the same for `b`.

An example is every solid with 8 vertices and the faces 154, 51627, 457, 304, 2603, 1406, 7234 outside of these positions:
Take the faces 51627 and 2603. The vertex `w` = 4 is on the face 7234 with `p` = 2, and on the face 1406 with `q` = 6. -/
def TwoFacesWithAllVerticesButOneLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (p q a b w : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    p ∈ V → q ∈ V → a ∈ V → b ∈ V → w ∈ V → φ p = 0 → φ q = 0 → ψ p = 0 → ψ q = 0 →
    (∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (v ≠ w → φ v = 0 ∨ ψ v = 0)) → φ w < 0 → ψ w < 0 →
    (φ a = 0 ∧ ψ a < 0 ∧ ∀ v ∈ V, v ≠ w → v ≠ a → ψ a < ψ v) →
    (ψ b = 0 ∧ φ b < 0 ∧ ∀ v ∈ V, v ≠ w → v ≠ b → φ b < φ v) →
    (∃ α : ℝ³ →ᵃ[ℝ] ℝ, (∀ v ∈ V, α v ≤ 0) ∧ α p = 0 ∧ α w = 0 ∧ α q < 0) →
    (∃ β : ℝ³ →ᵃ[ℝ] ℝ, (∀ v ∈ V, β v ≤ 0) ∧ β q = 0 ∧ β w = 0 ∧ β p < 0) →
    ¬ (⟪a, q - p⟫ = ⟪w, q - p⟫ ∧ ⟪b, q - p⟫ = ⟪w, q - p⟫) →
    (⟪a, q - p⟫ = ⟪w, q - p⟫ → ⟪w - a, a - p⟫ ≠ 0) → (⟪b, q - p⟫ = ⟪w, q - p⟫ → ⟪w - b, b - p⟫ ≠ 0) →
    IsLocallyRupert V

/-- The level position of two faces `φ = 0` and `ψ = 0`: All common vertices of the two faces, and all vertices
farthest from one of the two planes, have the same height along the line where the planes meet (its direction is `d`). -/
def TwoFacesAreLevel (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∃ d : ℝ³, d ≠ 0 ∧ φ.linear d = 0 ∧ ψ.linear d = 0 ∧ ∃ h : ℝ, ∀ v ∈ V,
    (φ v = 0 ∧ ψ v = 0) ∨ (∀ u ∈ V, φ v ≤ φ u) ∨ (∀ u ∈ V, ψ v ≤ ψ u) → ⟪v, d⟫ = h

/-- **Two faces with a common vertex that contain all vertices.** Suppose that every vertex of a solid lies on one of two
faces, and that the two faces have a vertex `c` in common. Then the solid is locally Rupert. The exception is a position of
codimension 2: The vertex `c` and the vertices farthest from the two faces have the same height along the line where the planes
of the faces meet.

Why: Look along this line. Both faces are seen from the side, so the shadow is a triangle, and this is the case of
`TwoFacesWithAllVerticesLocally`. (If the faces have an edge in common, then there is no exception.) Here the line is
usually not an edge of the solid.

An example is every solid with 8 vertices and the faces 154, 516, 4523, 430, 3270, 14076, 5672 outside of the exception: Take the
faces 4523 and 14076 with the vertex 4. -/
def TwoFacesWithACommonVertexLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (c : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    c ∈ V → φ c = 0 → ψ c = 0 →
    (∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (φ v = 0 ∨ ψ v = 0)) → (∃ v ∈ V, φ v ≠ 0) → (∃ v ∈ V, ψ v ≠ 0) →
    ¬ TwoFacesAreLevel V φ ψ → IsLocallyRupert V

/-- The three faces `φ₀ = 0`, `φ₁ = 0`, `φ₂ = 0` have a side of sign `σ`: Each two of them have a common vertex, `x i` on the
faces `i + 1` and `i + 2`, and one of the three faces has no vertex on one side of the plane through the three points `x i`. The sign `σ`
says which side this is. -/
def HasSide (V : Finset ℝ³) (φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ) (σ : ℝ) : Prop :=
  ∃ x : ZMod 3 → ℝ³, (∀ i, x i ∈ V ∧ φ i (x i) < 0 ∧ φ (i + 1) (x i) = 0 ∧ φ (i + 2) (x i) = 0) ∧
    ∃ i, ∀ v ∈ V, φ i v = 0 →
      0 ≤ σ * Matrix.det (Matrix.of ![(x 1 - x 0 : ℝ³).ofLp, (x 2 - x 0 : ℝ³).ofLp, (v - x 0 : ℝ³).ofLp])

/-- **Three faces that meet in pairs and contain all vertices.** Suppose that every vertex of a solid lies on one of three
faces, and that each two of the faces have a common vertex. Connect three such common vertices by chords of the three faces. The chords form a
closed curve on the surface. Suppose that on each of the two sides of the curve, one of the three faces has no vertices. (For the two
sides, the common vertices may be chosen differently.) Then the solid is locally Rupert, outside of two kinds of special positions: The planes
of the three faces have no common point, or two of the faces are level (`TwoFacesAreLevel`).

Why: The planes meet in a point `o`, and the solid is in a cone with the apex `o` and three sides. The common vertices are on the three edges
of this cone. Take the side of the curve that is away from `o`, and a face with no vertices there. Look along the line of
the other two planes. These two faces are seen from the side, and the vertices of the first face are in the triangle between them. So the
shadow is a triangle.

The condition says: One of the faces has an edge from a common vertex with the second face to one with the third face, and one of the faces has such an
edge in the other sense of rotation. An example is every solid with 8 vertices and the faces 1754, 716, 4523, 430, 3260, 1406, 5762 outside
of these positions: Take the faces 4523, 1406, 5762. The edge 45 of 4523 leads from 1406 to 5762, and the edge 62 of 5762
leads from 1406 to 4523. -/
def ThreeFacesWithAllVerticesLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (∀ v ∈ V, (∀ i, φ i v ≤ 0) ∧ ∃ i, φ i v = 0) → HasSide V φ 1 → HasSide V φ (-1) →
    (∃ o, ∀ i, φ i o = 0) → (∀ i, ¬ TwoFacesAreLevel V (φ i) (φ (i + 1))) → IsLocallyRupert V

/-- The side from `c i k` to `c i (k + 1)` of the face `i` is also a side of the face `j`, in the opposite direction. The two faces do not
have the next vertices in common. -/
def OppositeSides {m : ℕ} (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) {n : Fin m → ℕ} (c : ∀ i, ZMod (n i) → ℝ³)
    (i : Fin m) (k : ZMod (n i)) (j : Fin m) (l : ZMod (n j)) : Prop :=
  c j l = c i (k + 1) ∧ c j (l + 1) = c i k ∧ φ j (c i (k + 2)) ≠ 0 ∧ φ i (c j (l + 2)) ≠ 0

/-- **The faces of a solid, all with the same sense of rotation.** The face `i` is in the plane `φ i = 0`, and `c i` lists its vertices in the
order around the face. Each side of a face is a side of another face, in the opposite direction. One can go from each face to each other one
over common sides. (This is what one can read off from a list of faces such as 1754, 716, 4523, 430, 3260, 1406, 5762.) -/
structure FaceCycles (V : Finset ℝ³) {m : ℕ} (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) {n : Fin m → ℕ}
    (c : ∀ i, ZMod (n i) → ℝ³) : Prop where
  nonpos : ∀ i, ∀ v ∈ V, φ i v ≤ 0
  face : ∀ i k, c i k ∈ V ∧ φ i (c i k) = 0
  side_ne : ∀ i k, c i k ≠ c i (k + 1)
  side : ∀ i k, ∃ j l, OppositeSides φ c i k j l
  connected : ∀ i j, Relation.ReflTransGen (fun i j => ∃ k l, OppositeSides φ c i k j l) i j

/-- The cycle of the face `f` has a side that leads from the face `g` to the face `h`. -/
def HasSideFromTo {m : ℕ} (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) {n : Fin m → ℕ} (c : ∀ i, ZMod (n i) → ℝ³) (f g h : Fin m) : Prop :=
  ∃ k, φ g (c f k) = 0 ∧ φ h (c f k) ≠ 0 ∧ φ h (c f (k + 1)) = 0 ∧ φ g (c f (k + 1)) ≠ 0

/-- The planes of the three faces are parallel to a line, and three common vertices, one for each two of the faces, have the same height
along this line. -/
def ThreeFacesAreLevel (V : Finset ℝ³) (φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∃ d : ℝ³, d ≠ 0 ∧ (∀ i, (φ i).linear d = 0) ∧ ∃ (x : ZMod 3 → ℝ³) (h : ℝ),
    ∀ i, x i ∈ V ∧ φ (i + 1) (x i) = 0 ∧ φ (i + 2) (x i) = 0 ∧ ⟪x i, d⟫ = h

/-- **Three faces around a prism.** The planes of three faces of a solid are parallel to a line, and each two of the faces have a common
vertex. Suppose that on each side of a plane through three such vertices, one of the three faces has no vertices (`HasSide`). Then the solid is
locally Rupert, unless three common vertices are level. The other vertices of the solid need not be on the three faces.

Why: Along the line, the shadow is the triangle between the three planes. The face without vertices on one side is one side of this triangle, and no vertex is
below it. So this is the case of `TriangularEdgeShadowLocally`. -/
def ThreeParallelFacesLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (∀ v ∈ V, ∀ i, φ i v ≤ 0) → HasSide V φ 1 → HasSide V φ (-1) →
    (∃ d : ℝ³, d ≠ 0 ∧ ∀ i, (φ i).linear d = 0) → ¬ ThreeFacesAreLevel V φ → IsLocallyRupert V

/-- **Three faces that contain all vertices, by the list of faces.** The faces of a solid are given by their vertices, all in the same sense of
rotation (`FaceCycles`; it does not matter which sense). Three of the faces, `a 0`, `a 1`, `a 2`, contain all vertices, and
each two of them have a vertex in common that is not on the third. One of the three has a side that leads from the next face to the one after it,
and one of the three has a side that leads the other way. Then the solid is locally Rupert, except if two of the
three faces are level, or if their planes are parallel to a line and three common vertices are level.

In the solid with the faces 1754, 716, 4523, 430, 3260, 1406, 5762 take `a` = 4523, 1406, 5762. The side 45 of `a 0` leads from
`a 1` to `a 2`. The side 62 of `a 2` leads from `a 1` to `a 0`, which is the other way. -/
def ThreeFacesWithSidesLocally : Prop :=
  ∀ (V : Finset ℝ³) (m : ℕ) (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) (n : Fin m → ℕ) (c : ∀ i, ZMod (n i) → ℝ³) (a : ZMod 3 → Fin m),
    ConvexIndependent ℝ ((↑) : V → ℝ³) → FaceCycles V φ c → (∀ v ∈ V, ∃ i, φ (a i) v = 0) →
    (∀ i, ∃ x ∈ V, φ (a i) x ≠ 0 ∧ φ (a (i + 1)) x = 0 ∧ φ (a (i + 2)) x = 0) →
    (∃ i, HasSideFromTo φ c (a i) (a (i + 1)) (a (i + 2))) → (∃ i, HasSideFromTo φ c (a i) (a (i + 2)) (a (i + 1))) →
    (∀ i, ¬ TwoFacesAreLevel V (φ (a i)) (φ (a (i + 1)))) → ¬ ThreeFacesAreLevel V (fun i => φ (a i)) → IsLocallyRupert V

/-- The face `φ = 0` is higher than the face `ψ = 0` at both ends, where up is the direction `d`. Look along `d`, the direction of
the line where the two planes meet. Each face is seen as a segment. The ends of the two segments that are nearest to this line are one pair of ends,
and the farthest ones are the other pair. In each pair, every vertex over the end of the first face is higher than every
vertex over the end of the second face. -/
def IsHigherAtBothEnds (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (d : ℝ³) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, φ x = 0 → ψ y = 0 →
    ((∀ v ∈ V, φ v = 0 → ψ v ≤ ψ x) ∧ (∀ v ∈ V, ψ v = 0 → φ v ≤ φ y)) ∨
      ((∀ v ∈ V, φ v = 0 → ψ x ≤ ψ v) ∧ (∀ v ∈ V, ψ v = 0 → φ y ≤ φ v)) → ⟪y, d⟫ < ⟪x, d⟫

/-- **Two disjoint faces that contain all vertices.** Suppose that every vertex of a solid lies on one of two faces, that
the faces have no common vertex, and that their planes are not parallel. Look along the line where the planes meet. Both faces are seen from the
side, so the shadow is a quadrilateral, and the two faces are opposite sides of it. If one of the faces is higher than the other at
both ends (`IsHigherAtBothEnds`), then the solid is locally Rupert.

There may be further vertices, if they are seen inside the shadow: Seen along the line, they are in front of or behind an interior point
of the convex hull of the two faces. The condition that `ψ` is not constant on the face `φ = 0`, and the reverse, says that the planes are not
parallel. (It also excludes a "face" that is only an edge along the line.)

Why: Let the face `φ` be the higher one. Tilt the view a little, so that `φ` becomes visible from below and `ψ` from above. Then the rim
consists of the upper boundary of `φ`, the lower boundary of `ψ`, and two connections at the ends. The upper boundary has one peak. The lower boundary has
no peak inside, and its ends are lower than their neighbors on `φ`. So the rim has one peak.

If the faces have a common vertex, see `TwoFacesWithACommonVertexLocally`. -/
def TwoDisjointFacesLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (d : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    φ.linear d = 0 → ψ.linear d = 0 →
    (∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ ¬ (φ v = 0 ∧ ψ v = 0)) →
    (∀ v ∈ V, φ v = 0 ∨ ψ v = 0 ∨
      ∃ t : ℝ, v + t • d ∈ interior (convexHull ℝ {u : ℝ³ | u ∈ V ∧ (φ u = 0 ∨ ψ u = 0)})) →
    (∃ u ∈ V, ∃ v ∈ V, φ u = 0 ∧ φ v = 0 ∧ ψ u ≠ ψ v) → (∃ u ∈ V, ∃ v ∈ V, ψ u = 0 ∧ ψ v = 0 ∧ φ u ≠ φ v) →
    IsHigherAtBothEnds V φ ψ d ∨ IsHigherAtBothEnds V ψ φ d → IsLocallyRupert V

/-- **Two opposite sides of a quadrilateral shadow.** The shadow of a solid along `d` is a quadrilateral with the sides `φ = 0`, `α = 0`,
`ψ = 0`, `β = 0` in this order. Other vertices may lie over the sides `φ` and `ψ`, but not over the inside of the sides `α` and `β`. If
at both of the sides `α` and `β` the vertices over the end on `φ` are higher than those over the end on `ψ`, then the solid is locally Rupert.

This contains `TwoDisjointFacesLocally`. It also applies to two parallel faces that contain all vertices. Then `d` can be any
direction in their planes. -/
def TwoSidesOfQuadrilateralShadowLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ α β : ℝ³ →ᵃ[ℝ] ℝ) (d : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    φ.linear d = 0 → ψ.linear d = 0 → α.linear d = 0 → β.linear d = 0 →
    (∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ α v ≤ 0 ∧ β v ≤ 0) →
    (∀ v ∈ V, ¬ (φ v = 0 ∧ ψ v = 0) ∧ ¬ (α v = 0 ∧ β v = 0)) →
    (∀ v ∈ V, α v = 0 ∨ β v = 0 → φ v = 0 ∨ ψ v = 0) →
    (∃ v ∈ V, φ v = 0 ∧ α v = 0) → (∃ v ∈ V, φ v = 0 ∧ β v = 0) →
    (∃ v ∈ V, ψ v = 0 ∧ α v = 0) → (∃ v ∈ V, ψ v = 0 ∧ β v = 0) →
    (∀ x ∈ V, ∀ y ∈ V, φ x = 0 → ψ y = 0 → (α x = 0 ∧ α y = 0) ∨ (β x = 0 ∧ β y = 0) → ⟪y, d⟫ < ⟪x, d⟫) →
    IsLocallyRupert V

/-- The shadows of `v` and `w` along `u` lie on one side of the shadow of `V` (or in one corner): A line on the screen through both
has the whole shadow on one side. Here `m` is a normal of this line. -/
def IsOverOneSide (V : Finset ℝ³) (u v w : ℝ³) : Prop :=
  ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧ ⟪m, v⟫ = ⟪m, w⟫ ∧ ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, v⟫

/-- **Depths that go up and down like a linear function on the screen.** Look at a solid along `u`, and let `l` be a
direction on the screen. Suppose that along each side of the shadow the depth `⟪u, x⟫` and the
coordinate `⟪l, x⟫` change in the same sense. Then the solid is locally Rupert. A side along which both change by the same amount is
allowed, too, also if this amount is zero.

Why: A linear function on a convex polygon is unimodal when we go around the boundary. So the depths are unimodal. The condition
survives a small change of the view, and so ties do not matter.

There is nothing to check for vertices whose shadow is inside of the shadow of the solid. -/
def DepthsLikeALinearFunctionLocally : Prop :=
  ∀ (V : Finset ℝ³) (u l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → u ≠ 0 → ⟪l, u⟫ = 0 →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → IsOverOneSide V u v w →
      ⟪u, w - v⟫ = ⟪l, w - v⟫ ∨ 0 < ⟪l, w - v⟫ * ⟪u, w - v⟫) →
    IsLocallyRupert V

/-- **Two parallel faces, seen at an angle.** The vertices of a solid lie in the parallel planes `⟪n, x⟫ = 0` and `⟪n, x⟫ = 1`. Look along a
direction `u` with `⟪n, u⟫ > 0`. A *bridge* is a side of the shadow from a vertex `g` of the first plane to a vertex `f` of the
second one. If at every bridge `⟪u, f - g⟫` is negative or greater than `⟪u, u⟫ / ⟪n, u⟫`, then the solid is locally Rupert.
There is no condition on the other sides, and none if there is no bridge. Vertices outside of the two planes are allowed if their
shadows are strictly inside.

For `n = (0, 0, 1 / h)` and `u = (-w, h)` the condition says that the horizontal vector from `g` to `f` has a product with `w` that is
greater than `h ^ 2` or less than `-‖w‖ ^ 2`.

Why: Let `l = u - (⟪u, u⟫ / ⟪n, u⟫) n`. This is a direction on the screen, and on each of the planes `⟪l, x⟫` and `⟪u, x⟫` differ by a constant.
At a bridge they change in the same sense by assumption. So this is a case of `DepthsLikeALinearFunctionLocally`. -/
def TwoParallelFacesAtAnAngleLocally : Prop :=
  ∀ (V : Finset ℝ³) (n u : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → 0 < ⟪n, u⟫ →
    (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1 ∨ v ∈ interior {x : ℝ³ | ∃ t : ℝ, x + t • u ∈ convexHull ℝ (V : Set ℝ³)}) →
    (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V u g f →
      ⟪u, f - g⟫ < 0 ∨ ⟪u, u⟫ < ⟪n, u⟫ * ⟪u, f - g⟫) →
    IsLocallyRupert V

/-- The width of a finite set of points in the direction `m` (times the length of `m`): the greatest difference of the values `⟪m, x⟫`. -/
noncomputable def widthAlong (F : Finset ℝ³) (m : ℝ³) : ℝ :=
  ⨆ t : F × F, ⟪m, (t.1 : ℝ³) - t.2⟫

/-- The *end* of a finite set of points in the direction `m`: the convex hull of the points at which `⟪m, x⟫` is greatest. For the vertices of
a polygon, and `m` in its plane, this is a vertex or an edge. -/
def endToward (F : Finset ℝ³) (m : ℝ³) : Set ℝ³ :=
  convexHull ℝ {x | x ∈ F ∧ ∀ v ∈ F, ⟪m, v⟫ ≤ ⟪m, x⟫}

/-- **Two parallel faces seen from the side: two chords on two sides of a plane.** All vertices of a solid are in the parallel planes
`⟪n, x⟫ = a` (these are `F`) and `⟪n, x⟫ = b` (these are `G`). We look along the direction `d = cross n l`, which is parallel to these planes, so
that both faces are seen from the side. The direction `l` points to the right on the screen. Take a point of `F` over the right end `p` and one over the left end `q`,
and points `r` and `s` of `G` in the same way. They can be vertices or points on an edge. Suppose that

- both right points are deeper than both left points (`t` is a depth in between), and
- a plane perpendicular to the two faces separates `p`, `q` from `r`, `s`.

Then the solid is locally Rupert.

Why: The four points have the same shadow as the solid, and so it is enough to move them inward (`FreeViewOfSomeVerticesIsEnough`). Turn the solid
quickly about an axis perpendicular to the faces, at the depth `t`. This moves the right side to the left and the left side to the right, and keeps
all heights. Add a slow rotation about a line of the separating plane that is parallel to the faces. It moves the points on one side of this plane down and those on the other side up. -/
def ChordsOnTwoSidesOfAPlaneLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l m p q r s : ℝ³) (a b c t : ℝ), a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → ⟪l, q⟫ < ⟪l, p⟫ → ⟪l, s⟫ < ⟪l, r⟫ →
    p ∈ convexHull ℝ (F : Set ℝ³) → q ∈ convexHull ℝ (F : Set ℝ³) →
    r ∈ convexHull ℝ (G : Set ℝ³) → s ∈ convexHull ℝ (G : Set ℝ³) →
    (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) → (∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫) →
    t < ⟪cross n l, p⟫ → t < ⟪cross n l, r⟫ → ⟪cross n l, q⟫ < t → ⟪cross n l, s⟫ < t →
    ⟪m, n⟫ = 0 → c < ⟪m, p⟫ → c < ⟪m, q⟫ → ⟪m, r⟫ < c → ⟪m, s⟫ < c → IsLocallyRupert (F ∪ G)

/-- **Two parallel faces with a largest ratio of the widths.** The vertices of a solid are in two parallel planes, `F` in one of them and `G` in the
other. For a direction `m` in these planes, compare the widths of the two faces in the direction `m`. Suppose that at `m = l` the ratio of the widths of
`F` and `G` is at least as large as for all directions close to `l`. (Exchange `F` and `G` for a smallest ratio.)
Both faces have two ends in the direction `l`, right and left, and each end is a vertex or an edge. Look
at the solid from above, along the normal `n` of the planes. If no line on the screen meets all four ends, then the solid is locally Rupert.

If both faces have inner points, then the ratio has a largest value, by compactness. So there is always at least one such `l`.

Why: Look along the direction `d` that is parallel to the planes and perpendicular to `l`. The ratio does not increase when we turn `l` a little. This says that for any
two points over the ends of `F` there are two points over the ends of `G` such that the two chords are parallel, seen from above. They are not on one line.

Suppose first that the chords are not perpendicular to `d`, so that both right points are deeper than the left points of the same chord, say. If they are also deeper
than the left points of the other chord, then `ChordsOnTwoSidesOfAPlaneLocally` applies. If not, then one chord is as a whole at least as deep as the other. Move the two points that are
in the wrong order along their edges, until they are at almost the same depth but in the right order. If this is possible, then we have chords as in that
theorem again. If not, then after a small turn of `d` one face is deeper than the other at both ends, and `TwoSidesOfQuadrilateralShadowLocally` applies.

Now suppose that all chords of `F` over the ends are perpendicular to `d`. Then the ends of `F` are two vertices at the same depth. The
line through them does not meet both ends of `G`. So again one face is deeper than the other at both ends, after a small turn of `d` to one of the two sides. -/
def TwoParallelFacesWithLargestRatioLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → 0 < widthAlong F l → 0 < widthAlong G l →
    IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l →
    (¬ ∃ (m : ℝ³) (c : ℝ), m ≠ 0 ∧ ⟪m, n⟫ = 0 ∧ (∃ x ∈ endToward F l, ⟪m, x⟫ = c) ∧ (∃ x ∈ endToward F (-l), ⟪m, x⟫ = c) ∧
      (∃ x ∈ endToward G l, ⟪m, x⟫ = c) ∧ (∃ x ∈ endToward G (-l), ⟪m, x⟫ = c)) →
    IsLocallyRupert (F ∪ G)

/-- **Two parallel faces, outside of special positions.** The vertices of a solid are in two parallel planes, at least two of them (`F`) in one plane and at least three (`G`)
in the other. Look at the solid from above, along the normal `n` of the planes. Suppose that on the screen

- no line through two vertices of one face contains a vertex of the other face, and
- no two lines through two vertices of one face each, with four different vertices, are parallel. The two lines can belong to the same face or to different faces.

Then the solid is locally Rupert. The two faces can have any numbers of vertices, and nothing is assumed on their distance.

The other solids with all vertices in two parallel planes are pyramids, for which see `FaceThatHidesTheRestLocally`, and tetrahedra, for which
see `TetrahedronChainLocally`.

Why: Take the direction with the largest ratio of the widths (`TwoParallelFacesWithLargestRatioLocally`). Edges over two of the four ends would be parallel. So at least three of
the ends are vertices, and no line contains these three. -/
def GenericParallelFacesLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → 2 ≤ F.card → 3 ≤ G.card →
    (∀ p ∈ F ∪ G, ∀ q ∈ F ∪ G, ∀ r ∈ F ∪ G, p ≠ q → ⟪n, p⟫ = ⟪n, q⟫ → ⟪n, r⟫ ≠ ⟪n, p⟫ → det3 n (q - p) (r - p) ≠ 0) →
    (∀ p ∈ F ∪ G, ∀ q ∈ F ∪ G, ∀ r ∈ F ∪ G, ∀ s ∈ F ∪ G, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      ⟪n, p⟫ = ⟪n, q⟫ → ⟪n, r⟫ = ⟪n, s⟫ → det3 n (q - p) (s - r) ≠ 0) →
    IsLocallyRupert (F ∪ G)

/-- **Two parallel faces with their ends on two sides of a plane.** The vertices of a solid are in the parallel planes `⟪n, x⟫ = 1` (the
upper face) and `⟪n, x⟫ = 0` (the lower face). Look along a direction `u` parallel to them, so that both faces are seen from the side. The
direction `cross n u` is horizontal on the screen, and we call it "right". Suppose that

- `f₁` and `f₂` are vertices over the left and right end of the upper face, and `g₁` and `g₂` over the ends of the lower face;
- in the direction `u`, all vertices over the two right ends are beyond a depth `o`, and all vertices over the two left ends are before it;
- a plane `⟪b, x⟫ = β` is perpendicular to the faces and not parallel to `u`. The points `f₁`, `f₂` are on one side of it, or on the
  plane, and `g₁`, `g₂` are on the other side, or on the plane;
- some vertex `p` of the upper face is strictly on the side of the upper face, and some vertex `q` of the lower face strictly on the other side.

Then the solid is locally Rupert. No condition is needed on the depths of the upper ends compared with the lower ends.

Why: Turn the solid about a vertical axis at the depth `o`. This moves all four ends inward and does not change any height.
Tilt the view a little, so that we see the upper face from the side on which `f₁ p f₂` bulges toward the viewer. Then the outline contains the
chain of the upper face on the side of `p` and the chain of the lower face on the side of `q`. Add a much smaller rotation that moves each point up or
down, by its distance from the plane times a large factor, and by a second term that compensates the turn along the plane. Between the
ends, this moves the chains inward. At an end, the chain is steeper than the plane, and so the turn moves the end below the chain. -/
def EndsOnTwoSidesOfAPlaneLocally : Prop :=
  ∀ (V : Finset ℝ³) (n u b f₁ f₂ g₁ g₂ p q : ℝ³) (o β : ℝ), ⟪n, u⟫ = 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) →
    (f₁ ∈ V ∧ ⟪n, f₁⟫ = 1) → (f₂ ∈ V ∧ ⟪n, f₂⟫ = 1) → (g₁ ∈ V ∧ ⟪n, g₁⟫ = 0) → (g₂ ∈ V ∧ ⟪n, g₂⟫ = 0) →
    (∀ v ∈ V, ⟪n, v⟫ = 1 → ⟪cross n u, f₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, f₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, f₂⟫ → o < ⟪u, v⟫)) →
    (∀ v ∈ V, ⟪n, v⟫ = 0 → ⟪cross n u, g₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, g₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, g₂⟫ → o < ⟪u, v⟫)) →
    ⟪b, n⟫ = 0 → ⟪b, u⟫ ≠ 0 → β ≤ ⟪b, f₁⟫ → β ≤ ⟪b, f₂⟫ → ⟪b, g₁⟫ ≤ β → ⟪b, g₂⟫ ≤ β →
    (p ∈ V ∧ ⟪n, p⟫ = 1) → β < ⟪b, p⟫ → (q ∈ V ∧ ⟪n, q⟫ = 0) → ⟪b, q⟫ < β → IsLocallyRupert V

/-- **Two parallel faces with their ends on one plane.** As in `EndsOnTwoSidesOfAPlaneLocally`, but the four end
points `f₁`, `f₂`, `g₁`, `g₂` are all on the plane `⟪b, x⟫ = β`. If the solid has vertices on both sides of this plane, and neither face lies in it, then
the solid is locally Rupert.

Why: One of the faces has a vertex on one side of the plane, and the other face has a vertex on the other side. -/
def EndsOnAPlaneLocally : Prop :=
  ∀ (V : Finset ℝ³) (n u b f₁ f₂ g₁ g₂ : ℝ³) (o β : ℝ), ⟪n, u⟫ = 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) →
    (f₁ ∈ V ∧ ⟪n, f₁⟫ = 1) → (f₂ ∈ V ∧ ⟪n, f₂⟫ = 1) → (g₁ ∈ V ∧ ⟪n, g₁⟫ = 0) → (g₂ ∈ V ∧ ⟪n, g₂⟫ = 0) →
    (∀ v ∈ V, ⟪n, v⟫ = 1 → ⟪cross n u, f₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, f₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, f₂⟫ → o < ⟪u, v⟫)) →
    (∀ v ∈ V, ⟪n, v⟫ = 0 → ⟪cross n u, g₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, g₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, g₂⟫ → o < ⟪u, v⟫)) →
    ⟪b, n⟫ = 0 → ⟪b, u⟫ ≠ 0 → ⟪b, f₁⟫ = β → ⟪b, f₂⟫ = β → ⟪b, g₁⟫ = β → ⟪b, g₂⟫ = β →
    (∃ v ∈ V, ⟪b, v⟫ < β) → (∃ v ∈ V, β < ⟪b, v⟫) →
    (∃ v ∈ V, ⟪n, v⟫ = 1 ∧ ⟪b, v⟫ ≠ β) → (∃ v ∈ V, ⟪n, v⟫ = 0 ∧ ⟪b, v⟫ ≠ β) → IsLocallyRupert V

/-- **Two parallel faces with parallel tangents at a common depth.** All vertices of a solid are in the parallel planes `⟪n, x⟫ = a` (these are `F`) and
`⟪n, x⟫ = b` (these are `G`). The direction `l` is parallel to these planes and points to the right, and `d = cross n l` is the direction of the
view, so that both faces are seen from the side. Depths are measured along `d`. Suppose that

- all vertices over the right ends of both faces are deeper than `c`, and all vertices over their left ends are less deep than `c`;
- seen from above, along `n`, the two faces have parallel tangents that touch them at points `p` and `q` of the depth `c`, and the two faces are on opposite sides
  of their tangents: `⟪m, x⟫` is least at `p` on `F`, and greatest at `q` on `G`;
- if both tangents are one line, then neither face is contained in it.

Then the solid is locally Rupert. The points `p` and `q` can be vertices or points on edges. Nothing is assumed on the distance of the two planes, or on the
order of the ends of one face and those of the other one from left to right.

Why: Turn the solid about an axis along `n` at the depth `c`. This moves all four ends inward. Add a much smaller turn, about a horizontal axis at the
depth `c`, and look along a direction that is tilted a little from `d`, so that the outline contains the chain of `F` with the point `p` and the chain of `G` with the
point `q`. Each of these chains crosses the depth `c` only once. If the speed of the second turn fits the slope of the tangents, then the two motions together
move all other points of the chains inward, and the points on the tangents along the tangents. A still smaller turn separates the tangents. If they are one
line, use `EndsOnTwoSidesOfAPlaneLocally` instead, for the two other chains. -/
def ParallelTangentsAtCommonDepthLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l m p q : ℝ³) (a b c : ℝ), a ≠ b → (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 →
    (∀ x ∈ F, (∀ y ∈ F, ⟪l, y⟫ ≤ ⟪l, x⟫) → c < ⟪cross n l, x⟫) → (∀ x ∈ F, (∀ y ∈ F, ⟪l, x⟫ ≤ ⟪l, y⟫) → ⟪cross n l, x⟫ < c) →
    (∀ x ∈ G, (∀ y ∈ G, ⟪l, y⟫ ≤ ⟪l, x⟫) → c < ⟪cross n l, x⟫) → (∀ x ∈ G, (∀ y ∈ G, ⟪l, x⟫ ≤ ⟪l, y⟫) → ⟪cross n l, x⟫ < c) →
    ⟪m, n⟫ = 0 → p ∈ convexHull ℝ (F : Set ℝ³) → q ∈ convexHull ℝ (G : Set ℝ³) → ⟪cross n l, p⟫ = c → ⟪cross n l, q⟫ = c →
    (∀ x ∈ F, ⟪m, p⟫ ≤ ⟪m, x⟫) → (∀ x ∈ G, ⟪m, x⟫ ≤ ⟪m, q⟫) →
    (⟪m, p⟫ = ⟪m, q⟫ → (∃ x ∈ F, ⟪m, p⟫ < ⟪m, x⟫) ∧ ∃ x ∈ G, ⟪m, x⟫ < ⟪m, q⟫) → IsLocallyRupert (F ∪ G)

/-- **Two parallel faces seen from the side: chords that can touch the plane between them.** All vertices of a solid are in the parallel planes
`⟪n, x⟫ = a` (these are `F`) and `⟪n, x⟫ = b` (these are `G`). We look along the direction `d = cross n l`, which is parallel to these planes, so
that both faces are seen from the side. The direction `l` points to the right on the screen. Take a point of `F` over the right end `p` and one over the left end `q`,
and points `r` and `s` of `G` in the same way. They can be vertices or points on an edge. Suppose that

- both right points are deeper than both left points (`t` is a depth in between), and
- a plane `⟪m, x⟫ = c` perpendicular to the two faces has `p`, `q` on one side and `r`, `s` on the other side. Some or all of the four points can be on
  the plane. But not all vertices of the solid are on it.

Then the solid is locally Rupert. This contains `ChordsOnTwoSidesOfAPlaneLocally`, where none of the four points is on the plane. It also applies if all four points
are on one line, seen from above.

Why: Turn the view a little, so that the deepest vertices over the right ends and the shallowest vertices over the left ends are the only ones over the ends. Then tilt it
by a much smaller angle, so that the outline contains the near chain of `F` and the far chain of `G`, if `F` is on the near side of the plane.
The motion is a quick turn about an axis perpendicular to the faces, and a slow motion that moves each point up or down by its distance from the plane, times a large factor.
All conditions at the four ends hold because the axis is between the right and the left points of the plane. The chain that lies on the plane, if there is one,
is moved inward by a small vertical translation. -/
def TouchingChordsLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l m p q r s : ℝ³) (a b c t : ℝ), a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → ⟪l, q⟫ < ⟪l, p⟫ → ⟪l, s⟫ < ⟪l, r⟫ →
    p ∈ convexHull ℝ (F : Set ℝ³) → q ∈ convexHull ℝ (F : Set ℝ³) →
    r ∈ convexHull ℝ (G : Set ℝ³) → s ∈ convexHull ℝ (G : Set ℝ³) →
    (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) → (∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫) →
    t < ⟪cross n l, p⟫ → t < ⟪cross n l, r⟫ → ⟪cross n l, q⟫ < t → ⟪cross n l, s⟫ < t →
    ⟪m, n⟫ = 0 → c ≤ ⟪m, p⟫ → c ≤ ⟪m, q⟫ → ⟪m, r⟫ ≤ c → ⟪m, s⟫ ≤ c → (∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c) → IsLocallyRupert (F ∪ G)

/-- **Chords in two parallel planes, with other vertices hidden inside the shadow.** As `TouchingChordsLocally`, but the solid can have more vertices
`M`, which do not have to be on the two planes. Each of them is strictly inside the shadow of `F ∪ G` along the view `d = cross n l`: in every direction `m'`
on the screen, some point of `F ∪ G` is farther than it. Then the solid is locally Rupert. With `M = ∅` this is `TouchingChordsLocally`.

Why: The passage of `F ∪ G` moves all points only a little, and a point strictly inside the shadow stays inside. -/
def TouchingChordsWithHiddenVerticesLocally : Prop :=
  ∀ (F G M : Finset ℝ³) (n l m p q r s : ℝ³) (a b c t : ℝ), a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → ⟪l, q⟫ < ⟪l, p⟫ → ⟪l, s⟫ < ⟪l, r⟫ →
    p ∈ convexHull ℝ (F : Set ℝ³) → q ∈ convexHull ℝ (F : Set ℝ³) →
    r ∈ convexHull ℝ (G : Set ℝ³) → s ∈ convexHull ℝ (G : Set ℝ³) →
    (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) → (∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫) →
    t < ⟪cross n l, p⟫ → t < ⟪cross n l, r⟫ → ⟪cross n l, q⟫ < t → ⟪cross n l, s⟫ < t →
    ⟪m, n⟫ = 0 → c ≤ ⟪m, p⟫ → c ≤ ⟪m, q⟫ → ⟪m, r⟫ ≤ c → ⟪m, s⟫ ≤ c → (∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c) →
    (∀ v ∈ M, ∀ m' : ℝ³, m' ≠ 0 → ⟪m', cross n l⟫ = 0 → ∃ y ∈ F ∪ G, ⟪m', v⟫ < ⟪m', y⟫) → IsLocallyRupert (F ∪ G ∪ M)

/-- The *level position* of two parallel faces `F` and `G`, seen from the side along `d = cross n l`. Depths are measured along `d`.

- All points over the two ends of `F` have the same depth `c`. So these ends are two vertices, and the line through them is perpendicular to the view.
- Some chord between the two ends of `G` is deeper at the right end, and another one is deeper at the left end.
- At the right end, `G` has points at the depth `c`. Either `c` is strictly between the depths of two points of this end (an edge that crosses the line), or this end of `G` is not farther
  to the right than the one of `F`.
- The same for the left end. -/
def IsLevelPosition (F G : Finset ℝ³) (n l : ℝ³) : Prop :=
  ∃ c : ℝ, (∀ x ∈ endToward F l, ⟪cross n l, x⟫ = c) ∧ (∀ x ∈ endToward F (-l), ⟪cross n l, x⟫ = c) ∧
    (∃ r ∈ endToward G l, ∃ s ∈ endToward G (-l), ⟪cross n l, s⟫ < ⟪cross n l, r⟫) ∧
    (∃ r ∈ endToward G l, ∃ s ∈ endToward G (-l), ⟪cross n l, r⟫ < ⟪cross n l, s⟫) ∧
    (∃ r ∈ endToward G l, ⟪cross n l, r⟫ = c ∧
      ((∃ r₁ ∈ endToward G l, ∃ r₂ ∈ endToward G l, ⟪cross n l, r₁⟫ < c ∧ c < ⟪cross n l, r₂⟫) ∨ ∀ p ∈ endToward F l, ⟪l, r⟫ ≤ ⟪l, p⟫)) ∧
    (∃ s ∈ endToward G (-l), ⟪cross n l, s⟫ = c ∧
      ((∃ s₁ ∈ endToward G (-l), ∃ s₂ ∈ endToward G (-l), ⟪cross n l, s₁⟫ < c ∧ c < ⟪cross n l, s₂⟫) ∨ ∀ q ∈ endToward F (-l), ⟪l, q⟫ ≤ ⟪l, s⟫))

/-- **Two parallel faces at a largest ratio of the widths.** The vertices of a solid are in two parallel planes, `F` in one of them and `G` in the
other, and not all vertices are on one plane perpendicular to these. Suppose that at `m = l` the ratio of the widths of
`F` and `G` in the direction `m` is at least as large as for all directions close to `l`. (Exchange `F` and `G` for a smallest ratio.)
Then the solid is locally Rupert, or the two faces are in the level position `IsLevelPosition F G n l`. Nothing is assumed on the distance of the planes.

This contains `TwoParallelFacesWithLargestRatioLocally`: In the level position, the line through the two ends of `F` also meets both ends of `G`.

Why: The ratio does not increase when we turn `l` a little. So each chord between the ends of `F` has a parallel chord between the ends of `G`. If the chords are not
perpendicular to the view, then a line separates them, or they are on one line, and `TouchingChordsLocally` applies, maybe after moving the end points along
their edges; or one face is deeper than the other at both ends, and `TwoSidesOfQuadrilateralShadowLocally` applies.
If all chords of `F` are perpendicular to the view, look at the depths of the ends of `G`, after a small turn of the view to either side. Again one face is deeper at both ends, or all four
ends are vertices on one line, or we are in the level position. -/
def TwoParallelFacesAtLargestRatioLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → 0 < widthAlong F l → 0 < widthAlong G l →
    (∀ (m : ℝ³) (c : ℝ), ⟪m, n⟫ = 0 → (∀ x ∈ F ∪ G, ⟪m, x⟫ = c) → m = 0) →
    IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l →
    ¬ IsLevelPosition F G n l → IsLocallyRupert (F ∪ G)

/-- **Two parallel faces, seen from above.** The vertices of a solid lie in the parallel planes `⟪n, x⟫ = 0` and `⟪n, x⟫ = 1`. Look at it from above, along `n`. A *bridge* is a pair of
vertices `g` in the first plane and `f` in the second one that are over the same side of the shadow. If there is a direction `l` parallel to the planes such that `⟪l, f - g⟫ < 0`
for all bridges, then the solid is locally Rupert.

In other words: Seen from above, the vectors `f - g` of all bridges are in one open half-plane. The distance of the two planes does not matter. An example are two faces side by side. In a prism we have `f - g = 0`
at each vertex, so this does not apply.

Why: Tilt the view a little, from `n` toward `-l`. Each bridge of the new view is also a bridge of the view along `n`. So this is a case of `TwoParallelFacesAtAnAngleLocally`. -/
def TwoParallelFacesFromAboveLocally : Prop :=
  ∀ (V : Finset ℝ³) (n l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → n ≠ 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) → ⟪l, n⟫ = 0 →
    (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → ⟪l, f - g⟫ < 0) → IsLocallyRupert V

/-- **Two parallel faces with two bridges.** The vertices of a solid lie in the parallel planes `⟪n, x⟫ = 0` and `⟪n, x⟫ = 1`. We look at it from above, along `n`, and *bridges* are as in
`TwoParallelFacesFromAboveLocally`. Suppose that there are at most two bridges, from `g₁` to `f₁` and from `g₂` to `f₂`, that they are not on one line, and that `f` is not exactly above
`g` at a bridge. Then the solid is locally Rupert.

So the outline from above consists of one chain of vertices of the lower face and one of the upper face. For example, this is so if a corner of one face sticks out of the other face, and the rest is inside.

Why: The bridges are two different sides of a convex polygon. Go around it. One bridge leads from the lower face to the upper one, and the other one leads back. Two different sides do not have the same
direction, so the vectors `f - g` do not have opposite directions, and `TwoParallelFacesFromAboveLocally` applies. -/
def TwoBridgesFromAboveLocally : Prop :=
  ∀ (V : Finset ℝ³) (n g₁ f₁ g₂ f₂ : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → n ≠ 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) →
    (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → (g = g₁ ∧ f = f₁ ∨ g = g₂ ∧ f = f₂) ∧ ∀ t : ℝ, f ≠ g + t • n) →
    (¬ ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, n⟫ = 0 ∧ ⟪m, g₁⟫ = ⟪m, f₁⟫ ∧ ⟪m, f₁⟫ = ⟪m, g₂⟫ ∧ ⟪m, g₂⟫ = ⟪m, f₂⟫) → IsLocallyRupert V

/-- **An edge with a parallel support line.** The vertices of a solid are in two parallel planes, `F` in one of them and `G` in the other. The direction `l` is parallel to these
planes, and `d = cross n l`. Suppose that, seen from above,

- in the directions `l` and `-l`, the only farthest vertices of `F` are `p` and `q`, and they have the same depth `⟪d, x⟫ = c`;
- in the direction `l`, the only farthest vertex of `G` is `g`. It has the depth `c`, too, and it is not farther out than `p`, but farther than `q`;
- in the direction `-l`, the end of `G` contains points on both sides of the depth `c`, and it is less far out than `q`;
- an edge of `G` at `g` has the outer normal `m`, and the line through `q` with this normal supports `F` from the other side.

Then the solid is locally Rupert, for every distance of the two planes.

Why: Look almost along `d`, but so that the far edge of `G` appears on one line with `q`. Then one of the ends of this edge is hidden, and we can forget it
(`FreeViewOfSomeVerticesIsEnough`). Now turn the solid about an axis parallel to the planes, and shear it a little on the screen. The assumption about `m` says that a
speed for this motion exists that is good for the two chains of the outline. -/
def EdgeWithParallelSupportLineLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l m p q g g' s₁ s₂ : ℝ³) (a b c : ℝ), a ≠ b → (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 →
    p ∈ F → q ∈ F → g ∈ G → g' ∈ G → s₁ ∈ G → s₂ ∈ G →
    (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫ ∧ (⟪l, x⟫ = ⟪l, p⟫ → ⟪cross n l, x⟫ = c) ∧ (⟪l, x⟫ = ⟪l, q⟫ → ⟪cross n l, x⟫ = c)) →
    (∀ x ∈ G, ⟪l, s₁⟫ ≤ ⟪l, x⟫) → ⟪l, s₂⟫ = ⟪l, s₁⟫ → ⟪cross n l, s₁⟫ < c → c < ⟪cross n l, s₂⟫ →
    (∀ x ∈ G, x ≠ g → ⟪l, x⟫ < ⟪l, g⟫) → ⟪cross n l, g⟫ = c → ⟪l, g⟫ ≤ ⟪l, p⟫ → ⟪l, q⟫ < ⟪l, s₁⟫ →
    ⟪n, m⟫ = 0 → m ≠ 0 → g' ≠ g → ⟪m, g'⟫ = ⟪m, g⟫ → (∀ x ∈ G, ⟪m, x⟫ ≤ ⟪m, g⟫) → (∀ x ∈ F, ⟪m, q⟫ ≤ ⟪m, x⟫) →
    IsLocallyRupert (F ∪ G)

/-- What is left of the level position `IsLevelPosition F G n l` of two parallel faces. The words refer to the view from above, along `n`.

- The faces are not side by side: Neither of them is before the other one in the direction `l`.
- One of the following two holds.
  - An end of `G`, in the direction `l` or `-l`, is an edge (it contains two vertices), and the end of `F` in this direction is not farther out.
  - An end of `G`, in one of these directions `e`, is a single vertex `g`. Let `q` be the opposite end of `F`. For each edge of `G` at `g`, the parallel line through `q` does not support
    `F` on the other side. (Here `k` is the outer normal of the edge.) -/
def IsOpenLevelPosition (F G : Finset ℝ³) (n l : ℝ³) : Prop :=
  IsLevelPosition F G n l ∧ (∃ x ∈ F, ∃ y ∈ G, ⟪l, y⟫ < ⟪l, x⟫) ∧ (∃ x ∈ F, ∃ y ∈ G, ⟪l, x⟫ < ⟪l, y⟫) ∧
    ((∃ e : ℝ³, (e = l ∨ e = -l) ∧ ∃ r₁ ∈ G, ∃ r₂ ∈ G, r₁ ≠ r₂ ∧ ⟪e, r₁⟫ = ⟪e, r₂⟫ ∧ (∀ x ∈ G, ⟪e, x⟫ ≤ ⟪e, r₁⟫) ∧ ∀ x ∈ F, ⟪e, x⟫ ≤ ⟪e, r₁⟫) ∨
      ∃ e : ℝ³, (e = l ∨ e = -l) ∧ ∃ g ∈ G, ∃ q ∈ F, (∀ x ∈ G, x ≠ g → ⟪e, x⟫ < ⟪e, g⟫) ∧ (∀ x ∈ F, ⟪e, q⟫ ≤ ⟪e, x⟫) ∧
        ∀ k : ℝ³, ∀ g' ∈ G, k ≠ 0 → ⟪n, k⟫ = 0 → g' ≠ g → ⟪k, g'⟫ = ⟪k, g⟫ → (∀ x ∈ G, ⟪k, x⟫ ≤ ⟪k, g⟫) → ∃ x ∈ F, ⟪k, x⟫ < ⟪k, q⟫)

/-- **Two parallel faces in level position.** Two parallel faces that contain all vertices are in the level position `IsLevelPosition F G n l`. Then the solid is locally Rupert, except
perhaps in the position `IsOpenLevelPosition F G n l`. Nothing is assumed on the distance of the planes.

Together with `TwoParallelFacesAtLargestRatioLocally`: If two parallel faces contain all vertices of a solid that is not locally Rupert, then they are in the position
`IsOpenLevelPosition` at each direction where the ratio of their widths has a local maximum or (after exchanging the faces) a local minimum.

Why: If the faces are side by side, use `TwoSidesOfQuadrilateralShadowLocally` for a view close to `l`. If one end of `G` is a single vertex, use
`EdgeWithParallelSupportLineLocally`. If both are edges, they contain points on the same side of the plane through the two ends of `F`. Look at them from this side, almost along
`cross n l`, but so that an end of `G` appears on one line with an end of `F`. This view (without the hidden vertex) is free. -/
def TwoParallelFacesInLevelPositionLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n l : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → 3 ≤ F.card → 3 ≤ G.card → IsLevelPosition F G n l →
    ¬ IsOpenLevelPosition F G n l → IsLocallyRupert (F ∪ G)

/-- **What is left for two parallel faces.** The faces `F` and `G` contain all vertices of a solid that is not locally Rupert. Choose `n` such that `⟪n, x⟫` is `0` on one face and `1` on the other.
Suppose that at `m = l` the ratio of the widths of `F` and `G` in the direction `m` is at least as large as for all directions close to `l`. (Exchange `F` and `G` for a smallest ratio.) Then

- the faces are in the position `IsOpenLevelPosition F G n l`, and
- seen from above, along `n`, the vectors from one end of a bridge to the other one are not in an open half-plane: For each direction `k` there is a side of the shadow that contains vertices
  `f ∈ F` and `g ∈ G` with `⟪k, f - g⟫ ≥ 0`.

This follows from `TwoParallelFacesAtLargestRatioLocally`, `TwoParallelFacesInLevelPositionLocally` and `TwoParallelFacesFromAboveLocally`. -/
def TwoParallelFacesNotLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (n l : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → (a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1) →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → 3 ≤ F.card → 3 ≤ G.card → ⟪n, l⟫ = 0 → l ≠ 0 →
    IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l → ¬ IsLocallyRupert (F ∪ G) →
    IsOpenLevelPosition F G n l ∧ ∀ k : ℝ³, ⟪k, n⟫ = 0 → ∃ f ∈ F, ∃ g ∈ G, IsOverOneSide (F ∪ G) n g f ∧ 0 ≤ ⟪k, f - g⟫

/-- **A face that hides the rest.** Suppose that along some direction `d` all vertices that are not on the face `⟪n, x⟫ = c` project to the inside
of this face. Then the solid is locally Rupert.

Examples are all pyramids, all pyramids cut off parallel to the base, and more generally all solids with the vertices on two parallel faces
such that a translate of one face is in the inside of the other.

Why: Choose `d` not perpendicular to the face. The outline is a plane polygon, seen at an angle. So the depth is a linear function on the screen. -/
def FaceThatHidesTheRestLocally : Prop :=
  ∀ (V : Finset ℝ³) (n d : ℝ³) (c : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → ⟪n, d⟫ ≠ 0 →
    (∀ v ∈ V, ⟪n, v⟫ = c ∨
      v ∈ interior {x : ℝ³ | ∃ t : ℝ, x + t • d ∈ convexHull ℝ {y : ℝ³ | y ∈ V ∧ ⟪n, y⟫ = c}}) →
    IsLocallyRupert V

/-- **Some vertices with the same shadow are enough.** Look at a solid `V` along `d`. Let `W` be a set of vertices with the same shadow. If the
view `d` of `W` is free, then `V` has a free view close to `d`, and `V` is locally Rupert.

For example, `W` can consist of one vertex over each corner of the shadow. If several vertices lie over a corner, we may choose. Vertices over a
side need no condition, and so faces that are seen from the side may have any number of vertices.

Why: Let `ω` be the rotation of a strictly inward motion of `W` at `d`. Tilt the view from `d` toward `ω × d`. Let `v = m + s d` be a vertex
over the boundary of the shadow, with `m` in the convex hull of `W`. The motion moves `m` inward. The velocity of `v` differs from that of `m`
by `s (ω × d)`. If this difference points outward, then the tilt moves `v` away from the boundary to the inside of the shadow. So `v` is still on the
rim only if it moves inward. -/
def FreeViewOfSomeVerticesIsEnough : Prop :=
  ∀ (V W : Finset ℝ³) (d : ℝ³), W ⊆ V → W.Nonempty →
    (∀ v ∈ V, ∃ s : ℝ, v + s • d ∈ convexHull ℝ (W : Set ℝ³)) → FreeAt W d → IsLocallyRupert V

/-- `v` and `w` are the ends of an edge of the solid `V`: One can put a plane at the solid that touches it in no other vertices. -/
def IsEdge (V : Finset ℝ³) (v w : ℝ³) : Prop :=
  v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ ∃ χ : ℝ³ →ᵃ[ℝ] ℝ, χ v = 0 ∧ χ w = 0 ∧ ∀ x ∈ V, x ≠ v → x ≠ w → χ x < 0

/-- The vertices `v` and `w` and all common vertices of the faces `φ = 0` and `ψ = 0` have the same height along the line where the planes of
the two faces meet (its direction is `d`). -/
def IsLevelTriangle (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (v w : ℝ³) : Prop :=
  ∃ d : ℝ³, d ≠ 0 ∧ φ.linear d = 0 ∧ ψ.linear d = 0 ∧ ⟪v, d⟫ = ⟪w, d⟫ ∧ ∀ c ∈ V, φ c = 0 → ψ c = 0 → ⟪c, d⟫ = ⟪w, d⟫

/-- **A face and a vertex.** The vertex `v` is not on the face `φ = 0`. It is on another face `ψ = 0` that has a common vertex `c` with
the first face. Two more supporting planes `χ₁ = 0` and `χ₂ = 0` at `v` contain only one other vertex `w` together, and `w` is on the face `φ = 0`. Suppose
that the inner normal of `φ = 0` is a combination of the outer normals of the other three planes, and that the coefficients `β₁`, `β₂` of the last
two are not negative. (Then `v` is a vertex farthest from the face `φ = 0`.) Then the solid is locally Rupert, except if `v`, `w` and `c` are
level.

Why: Look along the line where the planes `φ = 0` and `ψ = 0` meet. The shadow is a triangle: Its third side goes through `v` and `w`, with the outer normal
`β₁ χ₁ + β₂ χ₂`. If `β₁` or `β₂` is zero, then the third side is a whole face. This face has the edge `vw`, so its other
vertices are all on one side of `vw`, and this is enough. -/
def FaceAndFarthestVertexLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ ψ χ₁ χ₂ : ℝ³ →ᵃ[ℝ] ℝ) (v w c : ℝ³) (α β₁ β₂ : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (∀ x ∈ V, φ x ≤ 0 ∧ ψ x ≤ 0 ∧ χ₁ x ≤ 0 ∧ χ₂ x ≤ 0) → v ∈ V → w ∈ V → c ∈ V →
    φ v < 0 → ψ v = 0 → χ₁ v = 0 → χ₂ v = 0 → φ w = 0 → χ₁ w = 0 → χ₂ w = 0 → φ c = 0 → ψ c = 0 →
    (∀ x ∈ V, χ₁ x = 0 → χ₂ x = 0 → x = v ∨ x = w) → 0 ≤ β₁ → 0 ≤ β₂ →
    (∀ x, φ x + α * ψ x + β₁ * χ₁ x + β₂ * χ₂ x = φ v) → ¬ IsLevelTriangle V φ ψ v w → IsLocallyRupert V

/-- The vertex `v` is on a face `ψ = 0` that has a common vertex with the face `φ = 0`, and each edge at `v` that is not on the face
`ψ = 0` ends on the face `φ = 0`. The last line excludes level triangles. -/
def IsGoodFor (V : Finset ℝ³) (φ : ℝ³ →ᵃ[ℝ] ℝ) (v : ℝ³) : Prop :=
  ∃ ψ : ℝ³ →ᵃ[ℝ] ℝ, (∀ x ∈ V, ψ x ≤ 0) ∧ (∃ x ∈ V, ψ x ≠ 0) ∧ ψ v = 0 ∧ (∃ c ∈ V, φ c = 0 ∧ ψ c = 0) ∧
    (∀ w, IsEdge V v w → ψ w ≠ 0 → φ w = 0) ∧
    ∀ w, IsEdge V v w → ψ w ≠ 0 → ¬ IsLevelTriangle V φ ψ v w

/-- **One face with a neighbor face at each vertex.** Let `φ = 0` be a face of a solid. Suppose that each vertex `v` that is not on this face
lies on a face that has a common vertex with it, and that all edges at `v` that are not on this second face end on the first face. Then the solid
is locally Rupert, outside of special positions of codimension 2 (`IsLevelTriangle`). It is enough to know this for one of the vertices farthest
from the face.

Why: Let `v` be a vertex farthest from the first face. Turn a plane about the point `v`, from the position parallel to the first face toward the second face, until
it touches the solid in a vertex that is not on the second face. Then it contains an edge `vw` that is not on the second face. So `w` is on the first face. The two faces and
the plane are parallel to one line, and along this line the shadow is a triangle.

`TwoFacesWithACommonVertexLocally` is a case of this, up to the special positions: If two faces contain all vertices, then every vertex that is not on the first one
is on the second one, and every edge that is not on the second one has an end on the first one. -/
def OneFaceWithNeighborsLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ : ℝ³ →ᵃ[ℝ] ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → (∀ x ∈ V, φ x ≤ 0) →
    (∃ v ∈ V, φ v ≠ 0 ∧ (∀ x ∈ V, φ v ≤ φ x) ∧ IsGoodFor V φ v) → IsLocallyRupert V

/-- The vertex `v` has degree 3: It is on the three faces `χ i = 0`, and the edge at `v` that is not on the face `i` ends at the vertex `y i`. -/
def IsVertexOfDegreeThree (V : Finset ℝ³) (v : ℝ³) (χ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ) (y : ZMod 3 → ℝ³) : Prop :=
  v ∈ V ∧ ∀ i, (∀ x ∈ V, χ i x ≤ 0) ∧ χ i v = 0 ∧ y i ∈ V ∧ χ i (y i) < 0 ∧ χ (i + 1) (y i) = 0 ∧ χ (i + 2) (y i) = 0

/-- **One face, if the other vertices have degree 3.** Let `φ = 0` be a face of a solid. Suppose that each vertex `v` that is not on this face has degree 3,
that one of the faces at `v` has a common vertex with the face `φ = 0`, and that the edge at `v` that is not on this face ends on the face `φ = 0`. Then the solid is
locally Rupert, outside of special positions of codimension 2.

An example is every solid with 8 vertices and the faces 1754, 716, 4523, 430, 3260, 1406, 5762 outside of these positions: Take the face
1406. The other vertices are 2, 3, 5, 7. The edges 26, 34, 54, 71 end on 1406, and the faces 4523, 3260, 5762, 5762 opposite to them have a vertex in common with 1406. -/
def OneFaceAndDegreeThreeLocally : Prop :=
  ∀ (V : Finset ℝ³) (φ : ℝ³ →ᵃ[ℝ] ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → (∀ x ∈ V, φ x ≤ 0) → (∃ v ∈ V, φ v ≠ 0) →
    (∀ v ∈ V, φ v ≠ 0 → ∃ χ y, IsVertexOfDegreeThree V v χ y ∧ (∃ c ∈ V, φ c = 0 ∧ χ 0 c = 0) ∧ φ (y 0) = 0 ∧
      ¬ IsLevelTriangle V φ (χ 0) v (y 0)) → IsLocallyRupert V

/-- The vertex `v` is behind the face `g`, seen from the face `f`: It is in a set `S` of vertices that contains no vertex of any other neighbor
of `f` in the graph `T`, and one can leave `S` only over edges that end on `f` or are common edges of `g` and another neighbor of `g`. -/
def IsBehind (V : Finset ℝ³) {ι : Type} (φ : ι → ℝ³ →ᵃ[ℝ] ℝ) (T : SimpleGraph ι) (f g : ι) (v : ℝ³) : Prop :=
  ∃ S : Set ℝ³, v ∈ S ∧ (∀ x ∈ S, ∀ f', T.Adj f f' → f' ≠ g → φ f' x ≠ 0) ∧
    ∀ x ∈ S, ∀ y, IsEdge V x y → y ∈ S ∨ φ f y = 0 ∨
      ∃ g', T.Adj g g' ∧ g' ≠ f ∧ φ g x = 0 ∧ φ g y = 0 ∧ φ g' x = 0 ∧ φ g' y = 0

/-- **A tree of faces.** Choose some faces `φ i = 0` of a solid and connect some pairs of them by a graph `T` without cycles. Connected
faces have a common vertex, and neither of them contains the other. At least one face has two neighbors in `T`. Suppose that for each
face `f` with at least two neighbors, some vertex farthest from `f` is good for `f` (`IsGoodFor`) or is behind some neighbor of `f`
(`IsBehind`). Then the solid is locally Rupert.

Why: Turn a direction from the inner normal of `f` to the outer normal of another neighbor `f'`. The highest vertex moves from the vertex farthest from `f`
to the face `f'`. If the farthest vertex is behind `g`, then the highest vertex must go over an edge of `g` and some neighbor `g'` of `g`. Suppose that the
vertex farthest from `g` is also behind `f`. Then in the same way each `g'` leads to some `f'`, and one would go on forever among finitely many faces. So
two faces cannot block each other. In a graph without cycles, one cannot walk forever without turning back. So for one of the faces the
farthest vertex is not behind a neighbor. Then it is good, and this is the case of `OneFaceWithNeighborsLocally`. -/
def TreeOfFacesLocally : Prop :=
  ∀ (V : Finset ℝ³) (ι : Type) (_ : Finite ι) (φ : ι → ℝ³ →ᵃ[ℝ] ℝ) (T : SimpleGraph ι), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    T.IsAcyclic → (∀ i, ∀ x ∈ V, φ i x ≤ 0) →
    (∀ i j, T.Adj i j → (∃ x ∈ V, φ i x = 0 ∧ φ j x = 0) ∧ ∃ x ∈ V, φ i x = 0 ∧ φ j x ≠ 0) →
    (∃ f g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') →
    (∀ f, (∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') → ∃ v ∈ V, (∀ x ∈ V, φ f v ≤ φ f x) ∧
      (IsGoodFor V (φ f) v ∨ ∃ g, T.Adj f g ∧ IsBehind V φ T f g v)) →
    IsLocallyRupert V

/-- **The edges of a solid are the sides of its faces.** If the faces of a solid are given by their cycles (`FaceCycles`, at least one face), then two vertices
are the ends of an edge (`IsEdge`) exactly if they are neighbors in one of the cycles. So the list has all edges. (This makes it possible to check
the hypotheses of `TreeOfFacesLocally` with the list of faces.) -/
def EdgesAreSidesOfFaces : Prop :=
  ∀ (V : Finset ℝ³) (m : ℕ) (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) (n : Fin m → ℕ) (c : ∀ i, ZMod (n i) → ℝ³) (v w : ℝ³),
    ConvexIndependent ℝ ((↑) : V → ℝ³) → FaceCycles V φ c → 0 < m →
    (IsEdge V v w ↔ ∃ i k, c i k = v ∧ c i (k + 1) = w)

/-- **Only the edges count.** This is `DepthsLikeALinearFunctionLocally` with a weaker assumption: The condition is needed only for the two ends
of an edge of the solid that lies over a side of the shadow. If a face is seen from the side, then other pairs of its vertices are free.

Why: After a small change of the view, each side of the shadow is the shadow of one edge. -/
def EdgeDepthsLikeLinearFunctionLocally : Prop :=
  ∀ (V : Finset ℝ³) (u l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → u ≠ 0 → ⟪l, u⟫ = 0 →
    (∀ v w, IsEdge V v w → IsOverOneSide V u v w →
      ⟪u, w - v⟫ = ⟪l, w - v⟫ ∨ 0 < ⟪l, w - v⟫ * ⟪u, w - v⟫) →
    IsLocallyRupert V

/-- **All edges rise in two orthogonal directions together.** Let `u` and `l` be orthogonal. If each edge of a solid that rises in the direction `u` also
rises in the direction `l`, and the other way round, and no edge is orthogonal to `u` or `l`, then the solid is locally Rupert.

Why: Look along `u`. The depths change along the sides of the shadow like the linear function `l` on the screen. -/
def EdgesRiseTogetherLocally : Prop :=
  ∀ (V : Finset ℝ³) (u l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → ⟪l, u⟫ = 0 →
    (∀ v w, IsEdge V v w → 0 < ⟪l, w - v⟫ * ⟪u, w - v⟫) →
    IsLocallyRupert V

open Classical in
/-- **All edges make small angles with a plane.** Let `n` be a unit vector, and suppose that no edge of the solid has the direction `n`. Let `θ` be the angle
of an edge with the plane orthogonal to `n`. If the sum of `arcsin (tan θ)` over all edges is less than `π / 2`, then the solid is locally Rupert.
(The sum below has each edge twice, once from each end, and so the bound is `π`.) The solid can have any number of vertices. For example, 15 edges with
angles of at most 5.9 degrees are enough.

Why: Let `a` be a unit vector in the plane. An edge with the part `p` in the plane and the height `h` rises together in the directions `a + n` and `a - n` if
`|⟪a, p⟫| > |h|`. This fails only for `a` in two arcs, each of the length `2 arcsin (tan θ)`. All these arcs together do not cover the circle. So there is a
direction `a` that is good for all edges; see `EdgesRiseTogetherLocally`. -/
def SmallAnglesWithAPlaneLocally : Prop :=
  ∀ (V : Finset ℝ³) (n : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → ‖n‖ = 1 →
    (∀ v w, IsEdge V v w → w - v ≠ ⟪n, w - v⟫ • n) →
    ∑ e ∈ (V ×ˢ V).filter (fun e => IsEdge V e.1 e.2),
      Real.arcsin (|⟪n, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪n, e.2 - e.1⟫ • n‖) < Real.pi →
    IsLocallyRupert V

/-- **Flat solids are locally Rupert, with a number.** A solid has `N` vertices, and `n` is a unit vector. For each edge, let `h` be the height of the edge in the
direction `n`, and let `p` be the length of its projection to the plane orthogonal to `n`. If `N (N - 1) h < 2 p` for all edges, then the
solid is locally Rupert.

For example, this is so if all vertices are between two planes with the distance `d`, and the projections of any two vertices to these planes have a distance
greater than `N (N - 1) d / 2`. For seven vertices this is `21 d`. A short steep edge is not allowed. -/
def FlatSolidLocally : Prop :=
  ∀ (V : Finset ℝ³) (n : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → ‖n‖ = 1 →
    (∀ v w, IsEdge V v w →
      (V.card * (V.card - 1) : ℝ) * |⟪n, w - v⟫| < 2 * ‖w - v - ⟪n, w - v⟫ • n‖) →
    IsLocallyRupert V

end EdgeShadow

/-! ## The view perpendicular to a plane through vertices -/

section PlaneView

open Finset

/-- **Looking perpendicular to a plane.** Cut a solid `V` by the plane `⟪n, y⟫ = c` and look along `n`. Let
`r` be the rim of the shadow: The points `r i` are its corners in counterclockwise order, and all other
vertices are strictly inside. Suppose that

* at most three corners of the rim are in the plane,
* the corners above the plane have one peak: Except for two neighbors `p` and `p + 1`, each of them has a
  higher neighbor,
* the corners below the plane have one valley, in the same sense.

Then `V` is locally Rupert. The depths above and below the plane may have ties at the peak and at the valley.
There is no condition on the vertices inside the shadow. The assumption `c ≤ ⟪n, r p⟫` only excludes that the
whole rim is below the plane.

Why: The corners in the plane are the only problem, since they have equal depths. They form at most two
chains on the rim, with at most two edges in all, and two such edges are not parallel. So a small tilt of the
view makes both chains descend from the side of the peak to the side of the valley. The tilted view is
unimodal. -/
def PlaneViewLocally : Prop :=
  ∀ (V : Finset ℝ³) (n : ℝ³) (c : ℝ) (k : ℕ) (_ : NeZero k) (r : ZMod k → ℝ³), 3 ≤ k →
    Function.Injective r → (∀ i, r i ∈ V) →
    (∀ i, ∀ v ∈ V, v ≠ r i → v ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (v - r i) n) →
    #{i | ⟪n, r i⟫ = c} ≤ 3 →
    (∃ p, c ≤ ⟪n, r p⟫ ∧ ∀ i, c < ⟪n, r i⟫ → i ≠ p → i ≠ p + 1 →
      ⟪n, r i⟫ < ⟪n, r (i - 1)⟫ ∨ ⟪n, r i⟫ < ⟪n, r (i + 1)⟫) →
    (∃ q, ∀ i, ⟪n, r i⟫ < c → i ≠ q → i ≠ q + 1 →
      ⟪n, r (i - 1)⟫ < ⟪n, r i⟫ ∨ ⟪n, r (i + 1)⟫ < ⟪n, r i⟫) →
    IsLocallyRupert V

/-- **An edge of a hub with an angle of at most 90 degrees.** The vertex `0` of a solid with seven vertices is
joined to all others, in the cyclic order `1, 4, 2, 5, 3, 6`, and the vertices `4` and `6` have degree 3: The
six triangles at `0` and the triangles `124` and `136` are faces. (An example is a tetrahedron `0123` with
caps on the three faces at `0`. Nothing is assumed about the rest of the surface.) Let `m` and `m'` be the
outer normals of the two faces at the edge `01`. If `⟪m, m'⟫ ≤ 0`, that is, if the dihedral angle at `01` is at
most 90 degrees, the solid is locally Rupert.

`AcuteEdgeLemma` is about any solid, but it needs all vertices between the two planes perpendicular to
the edge at its ends. There is no such condition here.

Why: Look perpendicular to the plane `E` through `0`, `1`, `5`. The vertices `2` and `4` are on one side of `E`,
and `3` and `6` on the other one. The angle at `01` makes `01` a side of the shadow. The edge `24` is a side of
the shadow too, or else the line through `2` and `4` separates `0` from `1` there, and then one of `2` and `4` is
inside the triangle that the other one forms with `0` and `1`. So `2` and `4` are neighbors on the rim or not
both on it. The same holds for `3` and `6`, so the view is unimodal, up to the order of `0`, `1`, `5`, which a
small tilt can choose (as in `PlaneViewLocally`).

A tilt also changes the rim, if three vertices have collinear shadows or two have the same one. Some small
tilt still works, with one exception: `2` and `3` can have the same shadow, a corner of the shadow. Then the
edge `23` is perpendicular to `E`, and it can happen that no view near this one is unimodal. In this case there
is another view, along a direction in `E`, with `0` as the lowest corner of the rim and `23` as a side of it. -/
def RightHubEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (m m' : ℝ³), IsOuterNormal x {0, 1, 4} m → IsOuterNormal x {0, 1, 6} m' →
    ⟪m, m'⟫ ≤ 0 →
    (∀ t ∈ ({{0, 4, 2}, {0, 2, 5}, {0, 5, 3}, {0, 3, 6}, {1, 2, 4}, {1, 3, 6}} : Finset (Finset (Fin 7))),
      ∃ l, IsOuterNormal x t l) →
    IsLocallyRupert (univ.image x)

end PlaneView

section Hinge

/-- **A solid with a hinge is locally Rupert.** Look at a solid along `u`, and turn it a little about a
line, as a door turns on its hinge. The line passes through `p` and has the direction `a`; often it is the
line through two vertices. Suppose that every vertex on the outline of the shadow moves strictly into the shadow,
except the vertices on the hinge, which do not move. Then the solid is locally Rupert.

A vertex `v` is on the outline if it is extreme in some screen direction `m`, and it moves strictly inward if its
velocity `a × (v - p)` has a negative component along each such `m`. This also covers special positions: Several
vertices can be extreme in the same direction, and several vertices can have the same shadow. Nothing is asked
of the vertices inside the shadow, and the number of peaks of the rim does not matter. The other sense of the turn is
the case `-a`. At least one vertex must be off the hinge.

Why: Only the vertices on the hinge need help. After the turn by a small angle, tilt the solid by a much
smaller angle, so that the shadow of the hinge gets shorter. If the hinge is not parallel to the screen, the tilt
makes it steeper. If it is parallel, every tilt shortens its shadow, but only to second order. Then shift the solid
such that each point of the hinge moves straight towards a fixed point inside the shadow. The
other vertices are already strictly inside, and the tilt and the shift are too small to push them out again.

A Nopert has no hinge at any view. In particular the Septopert has none. -/
def HingeLocally : Prop :=
  ∀ (V : Finset ℝ³) (u p a : ℝ³), u ≠ 0 → (∃ v ∈ V, cross a (v - p) ≠ 0) →
    (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      cross a (v - p) = 0 ∨ ⟪m, cross a (v - p)⟫ < 0) →
    IsLocallyRupert V

/-- **A turn about an axis parallel to the screen.** Look at a solid along `u`. The direction `n` is a direction on the
screen, and we call it up. Turn the solid a little about the line through `o` with the direction `n`. Then no vertex moves up or
down on the screen, and a vertex moves sideways if its depth is not the depth of `o`. Suppose that every vertex on the
outline moves strictly into the shadow, except

- the vertex `o`, if `o` is a vertex. It does not move;
- the lowest and the highest vertices, for the horizontal support lines. They move along these lines.

For the second kind, there are two lists: `A` for the bottom and `B` for the top. Every lowest vertex is in `A`, or some point
of the solid is straight in front of it (seen from the side of `u`). Every highest vertex is in `B`, or some point of the solid is straight behind it.
Suppose that no point of the hull of `A` is straight below or above a point of the hull of `B`. Then the solid is locally Rupert.

Why: Tilt the view a little, such that we see the solid from slightly above. Then a lowest vertex with a point in front of it is not
on the outline any more, and neither is a highest vertex with a point behind it. The hulls of `A` and `B` can be
separated by a plane that contains the direction `n`. So there is a second small motion (a tilt of the solid and a turn on the screen) that
moves `A` up and `B` down. Together with a shift, it also moves `o` into the shadow. Add it to the turn with a small factor.

The other sense of the turn is the case `-n`. If `n` is not orthogonal to `u`, then the second kind of exception does not
occur, and the statement is still true. One can take all lowest vertices for `A` and all highest
vertices for `B`; then nothing has to be hidden. -/
def ScreenAxisLocally : Prop :=
  ∀ (V A B : Finset ℝ³) (u n o : ℝ³), u ≠ 0 → (∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫) →
    (∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0) →
    (∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) →
      v ∈ A ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v + t • u ∈ convexHull ℝ (V : Set ℝ³))) →
    (∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) →
      v ∈ B ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v - t • u ∈ convexHull ℝ (V : Set ℝ³))) →
    (∀ x ∈ convexHull ℝ (A : Set ℝ³), ∀ y ∈ convexHull ℝ (B : Set ℝ³), ∀ t : ℝ, x + t • n ≠ y) →
    IsLocallyRupert V

/-- **The axis of a face.** Let `T` be the only vertex farthest from the plane of a face, and let `n` be the normal of the
face on the side of `T`. Look along a direction `u` parallel to the face, so that the face is seen from the side. Turn the solid
about the line through `T` with the direction `n`. Suppose that every vertex on the outline except `T` moves strictly into the shadow; for the
vertices of the face, only the support lines that are not in the plane of the face count. In other words: On one of the two
chains of the outline from the face to `T`, all vertices are deeper than `T`, and on the other chain, all are less deep.
The sign of `σ` is the sense of the turn, so it says which chain is the deeper one.

Let `C` be a set of vertices of the face, such that every other vertex of the face has a point of the solid straight in front of it.
If the foot of the perpendicular from `T` to the plane of the face is not in the hull of `C`, then the solid is locally Rupert.

If `pq` is an edge of the face and the other vertices of the face are behind it, then we can take `C = {p, q}`, and
the only exception is that the foot is on the segment `pq`. If the foot is not in the face, then we can take all
vertices of the face, and nothing has to be hidden.

Why: This is the case of `ScreenAxisLocally` with one highest vertex. The axis is usually not a line through two
vertices, so this is not a hinge as in `HingeLocally`. -/
def FaceAxisLocally : Prop :=
  ∀ (V C : Finset ℝ³) (u n T : ℝ³) (σ : ℝ), u ≠ 0 → T ∈ V → (∀ v ∈ V, v ≠ T → ⟪n, v⟫ < ⟪n, T⟫) →
    (∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = T ∨ σ * ⟪m, cross n (v - T)⟫ < 0) →
    (∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) →
      v ∈ C ∨ ∃ t : ℝ, 0 < t ∧ v + t • u ∈ convexHull ℝ (V : Set ℝ³)) →
    (∀ t : ℝ, T + t • n ∉ convexHull ℝ (C : Set ℝ³)) →
    IsLocallyRupert V

/-- **A quadrilateral shadow along an edge.** Look at a solid along the direction from its vertex `p` to its
vertex `q`. Suppose that

- the shadow is a quadrilateral with the corners `p`, `a`, `c`, `b` in this order, and all other vertices except `q`
  project into its interior;
- the segment `ab` passes through the interior of the triangle `pqc`;
- `a`, `b` and `c` do not all have the same height.

Then the solid is locally Rupert. There is no condition on angles. An example is a tetrahedron `pqcb` with a cap
`a` on the face `pqc`, and any other caps that project into the interior.

Why: Tilt the view a little. Then either `p` or `q` is a corner of the shadow, and we may choose. The rim has two
peaks only if one of the two pairs of opposite corners is above the other pair. At the crossing of `ab` with the
triangle, the height is strictly between the lowest and the highest height of `p`, `q`, `c`. So `a` and `b` are not
both below all three, and not both above all three. If both choices give two peaks, only equal heights of `a`, `b`, `c`
are left. -/
def QuadrilateralEdgeShadowLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q a b c : ℝ³), p ∈ V → q ∈ V → a ∈ V → b ∈ V → c ∈ V →
    AffineIndependent ℝ ![p, a, b, q] →
    (∃ y ∈ openSegment ℝ a b, y ∈ intrinsicInterior ℝ (convexHull ℝ {p, q, c})) →
    (∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c →
      ∃ t : ℝ, v + t • (q - p) ∈ intrinsicInterior ℝ (convexHull ℝ {p, a, c, b})) →
    ¬ (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0) →
    IsLocallyRupert V

/-- The shadow of the points `V` along `pq` is a convex quadrilateral with the corners `p`, `a`, `c`, `b` in this order (`q` has the same shadow as `p`), and all other
points project into its interior. The line from the point between `p` and `c` with the weights `1 - m`, `m` in the direction from `p` to `q` meets the segment `ab`, after `t` times the length of `pq`.
So `ab` passes below `pc` if `t < 0`, through the triangle `pqc` if `0 < t < 1 - m`, and above `qc` if `1 - m < t`. -/
def HasQuadrilateralShadowAlong (V : Finset ℝ³) (p q a b c : ℝ³) (m t : ℝ) : Prop :=
  (p ∈ V ∧ q ∈ V ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V) ∧ AffineIndependent ℝ ![p, a, b, q] ∧ 0 < m ∧ m < 1 ∧
    (1 - m) • p + m • c + t • (q - p) ∈ openSegment ℝ a b ∧
    ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c →
      ∃ s : ℝ, v + s • (q - p) ∈ intrinsicInterior ℝ (convexHull ℝ {p, a, c, b})

/-- **An edge decides where the angles of its two faces are.** Let `pqa` and `pqb` be the faces at the edge `pq` of a solid that is not locally Rupert, and suppose that the shadow
along `pq` is a quadrilateral `p`, `a`, `c`, `b`.
* If the segment `ab` passes below `pc` or meets it, both faces have an angle of at least 90 degrees at `p`, and `a` and `b` are not higher than `c`. (Up is the direction from `p` to `q`.)
* If `ab` passes above `qc` or meets it, both faces have an angle of at least 90 degrees at `q`, and `a` and `b` are not lower than `c`.
* If `ab` passes through the triangle `pqc`, both faces have acute angles at `p` and at `q`. The points `a`, `b`, `c` have the same height, and the triangles `pac` and `pbc` have an angle of at least 90 degrees at `a`
  and at `b`. The last two inequalities say the same with the edges `pb` and `pa` exchanged.

The case depends only on the positions of the points. It does not change if we apply an affine map to the solid.

Why: Tilt the view a little, such that `p` is a corner of the shadow and `q` is hidden, or the other way round. The outline is a quadrilateral, and it has two peaks only if one diagonal is higher than the other one. This gives the first
two cases, and the equal heights in the third case. If the heights are equal, the tilt decides whether `c` is higher than `a`. We can tilt in the direction of any point of the angle `a p b`. If one of the four
inequalities is wrong, some tilt puts `c` above `a` or above `b`, and there is only one peak. -/
def EdgeWithAQuadrilateralShadowOfANopert : Prop :=
  ∀ (V : Finset ℝ³) (p q a b c : ℝ³) (m t : ℝ), HasQuadrilateralShadowAlong V p q a b c m t → ¬ IsLocallyRupert V →
    (t ≤ 0 → ⟪a - p, q - p⟫ ≤ 0 ∧ ⟪b - p, q - p⟫ ≤ 0 ∧ ⟪a - c, q - p⟫ ≤ 0 ∧ ⟪b - c, q - p⟫ ≤ 0) ∧
    (1 - m ≤ t → ⟪a - q, p - q⟫ ≤ 0 ∧ ⟪b - q, p - q⟫ ≤ 0 ∧ 0 ≤ ⟪a - c, q - p⟫ ∧ 0 ≤ ⟪b - c, q - p⟫) ∧
    (0 < t → t < 1 - m →
      (0 < ⟪a - p, q - p⟫ ∧ 0 < ⟪b - p, q - p⟫ ∧ 0 < ⟪a - q, p - q⟫ ∧ 0 < ⟪b - q, p - q⟫) ∧
      (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0) ∧
      ⟪p - a, c - a⟫ ≤ 0 ∧ ⟪p - b, c - b⟫ ≤ 0 ∧ ⟪p - b, c - a⟫ ≤ 0 ∧ ⟪p - a, c - b⟫ ≤ 0)

/-- **Two edges that disagree.** Let `p`, `q`, `r` be three vertices of a solid, for example the corners of a face. Suppose that the view along `pq` demands an angle of at least 90 degrees at `p` in the triangle
`pqr` (the shadow is a quadrilateral `p`, `r`, `c`, `b`, and `rb` passes below `pc`). If the view along another side of the triangle demands an angle of at least 90 degrees at `q` or at `r`, or an acute angle at `p`, the solid is locally
Rupert. This holds for all lengths and angles: If the conditions hold, they also hold for all affine images of the solid.

Why: A triangle has at most one angle of at least 90 degrees. See `EdgeWithAQuadrilateralShadowOfANopert`. -/
def TwoEdgesThatDisagreeLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q r b c b' c' : ℝ³) (m t m' t' : ℝ), HasQuadrilateralShadowAlong V p q r b c m t → t ≤ 0 →
    HasQuadrilateralShadowAlong V q r p b' c' m' t' ∧ (t' ≤ 0 ∨ 1 - m' ≤ t') ∨
      HasQuadrilateralShadowAlong V p r q b' c' m' t' ∧ 0 < t' →
    IsLocallyRupert V

/-- **An edge with two rising faces.** Let `p` be a vertex of a solid at which exactly four faces meet, and let these be the
triangles `pqa`, `pac`, `pcb` and `pbq`. Call the direction from `p` to `q` up. Suppose that the faces beyond the sides `ac` and `bc` rise, that is, in the upward direction we
move out of their planes. Then the solid is locally Rupert, with two possible exceptions:

- both `a` and `b` are at least as high as `q` and `c`;
- `a`, `b` and `c` have the same height.

In the statement `α`, `β`, `γ`, `δ`, `ε`, `φ` are zero on the planes of the faces `pqa`, `pqb`, `pac`, `pbc` and of the faces beyond
`ac` and `bc`, and negative inside. The last two may have any number of vertices, and any supporting planes will do.

Why: Seen from above, `pqa` and `pqb` are edge-on, `pac` and `pbc` are hidden, and the faces beyond are visible. So the shadow is the
quadrilateral `p`, `a`, `c`, `b`, and all other vertices project into its interior. The segment `ab` passes above the edge `pc`. If it
passes below `qc`, it goes through the triangle `pqc`, and `QuadrilateralEdgeShadowLocally` applies. If it meets `qc` or passes
above it, `QuadrilateralCornerLocally` applies, seen from `q` to `p`. -/
def EdgeWithTwoRisingFacesLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q a b c : ℝ³) (α β γ δ ε φ : ℝ³ →ᵃ[ℝ] ℝ), p ∈ V → q ∈ V → a ∈ V → b ∈ V → c ∈ V →
    [p, q, a, b, c].Nodup →
    α p = 0 ∧ α q = 0 ∧ α a = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → α v < 0) →
    β p = 0 ∧ β q = 0 ∧ β b = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ q → v ≠ b → β v < 0) →
    γ p = 0 ∧ γ a = 0 ∧ γ c = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ a → v ≠ c → γ v < 0) →
    δ p = 0 ∧ δ b = 0 ∧ δ c = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ b → v ≠ c → δ v < 0) →
    ε a = 0 ∧ ε c = 0 ∧ (∀ v ∈ V, ε v ≤ 0) ∧ ε p < ε q →
    φ b = 0 ∧ φ c = 0 ∧ (∀ v ∈ V, φ v ≤ 0) ∧ φ p < φ q →
    min ⟪a, q - p⟫ ⟪b, q - p⟫ < max ⟪q, q - p⟫ ⟪c, q - p⟫ →
    ¬ (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0) →
    IsLocallyRupert V

/-- **An edge with a quadrilateral shadow.** Let `pqa` and `pqb` be the two faces at the edge `pq` of a solid. Call the direction from `p` to `q`
up. Let `ac` and `cb` be two more edges, and suppose that at each of them one face falls and the other one rises. (A face rises if we
move out of its plane when we go up.) Then the solid is locally Rupert, with three possible exceptions:

- both `a` and `b` are at least as high as `q` and `c`;
- both `a` and `b` are at most as high as `p` and `c`;
- `a`, `b` and `c` have the same height.

In the statement `α` and `β` are zero on the planes of `pqa` and `pqb` and negative inside. `γ` and `ε` belong to the falling and the rising
face at `ac`, and `δ` and `φ` to those at `bc`. These four faces may have any number of vertices, and any number of faces may meet at `p` and `q`.

Why: Seen from above, `pqa` and `pqb` are edge-on. A falling and a rising face with a common edge give a plane parallel to `pq`
through this edge. So the shadow is the quadrilateral `p`, `a`, `c`, `b`, and all other vertices except `q` project into its interior. If `ab` passes through the
triangle `pqc`, `QuadrilateralEdgeShadowLocally` applies. If it passes above `qc` or below `pc`,
`QuadrilateralCornerLocally` applies, seen from `q` to `p` or from `p` to `q`.

`EdgeWithTwoRisingFacesLocally` is the case where the falling faces are the triangles `pac` and `pcb`. Then `ab` passes above `pc`, and the second exception is
impossible. -/
def EdgeWithQuadrilateralShadowLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q a b c : ℝ³) (α β γ δ ε φ : ℝ³ →ᵃ[ℝ] ℝ), p ∈ V → q ∈ V → a ∈ V → b ∈ V → c ∈ V →
    [p, q, a, b, c].Nodup →
    α p = 0 ∧ α q = 0 ∧ α a = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → α v < 0) →
    β p = 0 ∧ β q = 0 ∧ β b = 0 ∧ (∀ v ∈ V, v ≠ p → v ≠ q → v ≠ b → β v < 0) →
    γ a = 0 ∧ γ c = 0 ∧ γ q < γ p →
    ε a = 0 ∧ ε c = 0 ∧ ε p < ε q →
    (∀ v ∈ V, γ v ≤ 0 ∧ ε v ≤ 0 ∧ (γ v = 0 → ε v = 0 → v = a ∨ v = c)) →
    δ b = 0 ∧ δ c = 0 ∧ δ q < δ p →
    φ b = 0 ∧ φ c = 0 ∧ φ p < φ q →
    (∀ v ∈ V, δ v ≤ 0 ∧ φ v ≤ 0 ∧ (δ v = 0 → φ v = 0 → v = b ∨ v = c)) →
    min ⟪a, q - p⟫ ⟪b, q - p⟫ < max ⟪q, q - p⟫ ⟪c, q - p⟫ →
    min ⟪p, q - p⟫ ⟪c, q - p⟫ < max ⟪a, q - p⟫ ⟪b, q - p⟫ →
    ¬ (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0) →
    IsLocallyRupert V

/-- **A unimodal view next to a given view.** Take a closed path `r 0, r 1, …` of at least four edges of a solid. At each edge let `F i` and
`G i` be the outer normals of the two faces. Tilt the view `u` a little toward `v`, and suppose that `F i` is then visible and `G i` is hidden, for all `i`.
So the path is the outline of the tilted view. If no two vertices of the path that are not neighbors are both peaks (at the view `u`, not lower than
either neighbor), then the solid is locally Rupert.

This is the condition of `HasUnimodalView` with ties and edge-on faces allowed: equal heights are fine unless two corners that are not
neighbors could both be peaks, and a face seen edge-on counts as visible or hidden according to the tilt. For outlines with at least four
corners a small generic tilt toward `v` turns such a view into a unimodal view in the strict sense, and every strictly unimodal view
satisfies this condition. The conclusion here is stronger: locally Rupert.

Only the outline of the tilted view and the heights at `u` itself are needed, so everything can be read off from signs. The main case is a
view along an edge `pq`. The two faces at `pq` are edge-on, and there are tilts for all four choices of which of them are visible. So
the corner of the outline can be `p`, or `q`, or both of them. The shadow may have any number of corners.

Why: The outline and the strict inequalities between heights stay the same under small tilts, and a view whose outline has one peak has a small
passage. -/
def UnimodalOutlineNextToViewLocally : Prop :=
  ∀ (V : Finset ℝ³) (u v : ℝ³) (k : ℕ) (r F G : ZMod k → ℝ³), u ≠ 0 → 4 ≤ k → Function.Injective r →
    (∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < det3 (F i) (G i) (r (i + 1) - r i)) →
    (∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1))) →
    (∀ i, 0 < ⟪F i, u⟫ ∨ ⟪F i, u⟫ = 0 ∧ 0 < ⟪F i, v⟫) →
    (∀ i, ⟪G i, u⟫ < 0 ∨ ⟪G i, u⟫ = 0 ∧ ⟪G i, v⟫ < 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ → ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ →
      ⟪r (j - 1), u⟫ ≤ ⟪r j, u⟫ → ⟪r (j + 1), u⟫ ≤ ⟪r j, u⟫ → False) →
    IsLocallyRupert V

open scoped RealInnerProductSpace in
/-- **Looking perpendicular to a triangle whose corners are consecutive corners of the shadow.** Take a view
`u` with the outline `r 0, r 1, …`, no face on the outline edge-on, such that `r 0`, `r 1`, `r 2` have the
same height along `u`, and the corners next to these three have another height. Count the three corners as
one. A corner is a *possible peak* if neither of its neighbors in this shorter list is higher. If no two
possible peaks are apart from each other in the list, then the solid is locally Rupert.

Why: The heights of the three corners can be chosen freely by a small tilt of the view. Choose them to
increase or to decrease from `r 0` to `r 2`, such that they add at most one peak, next to none of the
others. Then the outline of the tilted view is unimodal, and `UnimodalOutlineNextToViewLocally` applies. -/
def UnimodalLevelTriangleLocally : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (k : ℕ) (r F G : ZMod k → ℝ³), 4 ≤ k → Function.Injective r →
    (∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < det3 (F i) (G i) (r (i + 1) - r i)) →
    (∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1))) →
    (∀ i, 0 < ⟪F i, u⟫ ∧ ⟪G i, u⟫ < 0) →
    ⟪r 0, u⟫ = ⟪r 1, u⟫ → ⟪r 2, u⟫ = ⟪r 1, u⟫ → ⟪r (-1), u⟫ ≠ ⟪r 1, u⟫ → ⟪r 3, u⟫ ≠ ⟪r 1, u⟫ →
    (∀ i j, i ≠ 0 → i ≠ 1 → i ≠ 2 → j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ → ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ →
      ⟪r (j - 1), u⟫ ≤ ⟪r j, u⟫ → ⟪r (j + 1), u⟫ ≤ ⟪r j, u⟫ → False) →
    (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ -1 →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ → ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ →
      ⟪r (-1), u⟫ ≤ ⟪r 1, u⟫ → ⟪r 3, u⟫ ≤ ⟪r 1, u⟫ → False) →
    IsLocallyRupert V

open scoped RealInnerProductSpace in
/-- **At most five corners.** Look perpendicular to a triangle whose three corners are consecutive corners of
the shadow. If the shadow has four or five corners, and no face on its outline is edge-on, then the solid is
locally Rupert. There is no condition on the heights of the other corners.

Why: With at most five corners, at most two are left beside the three. If the two neighbors of the three have
another height, there is nothing more to check. Otherwise four or five corners have the same height, and a
tilt along which the heights are unimodal can be chosen directly.

The condition on the faces cannot be dropped: Along its axis the shadow of the Septopert, a Nopert, is a
triangle, with the other vertices inside or at the midpoints of its sides. (For a shadow with three corners
and the other vertices strictly inside see `TriangularShadowLocally`.) -/
def LevelTriangleAtMostFiveCornersLocally : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (k : ℕ) (r F G : ZMod k → ℝ³), 4 ≤ k → k ≤ 5 → Function.Injective r →
    (∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < det3 (F i) (G i) (r (i + 1) - r i)) →
    (∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1))) →
    (∀ i, 0 < ⟪F i, u⟫ ∧ ⟪G i, u⟫ < 0) →
    ⟪r 0, u⟫ = ⟪r 1, u⟫ → ⟪r 2, u⟫ = ⟪r 1, u⟫ →
    IsLocallyRupert V

/-- **From a unimodal view to the plane of a face.** Take a view `u` of a solid whose outline `r 0, r 1, …` has at most five corners, and suppose that it is unimodal: No two corners
that are not neighbors are both peaks (not lower than either neighbor). As in `UnimodalOutlineNextToViewLocally`, `F i` and `G i` are the outer normals of the visible and the hidden face at the
side from `r i` to `r (i + 1)`. Then there is a view `u₀` in the plane of one of these faces, and a segment that ends at `u₀`, such that all other views on the segment have the same outline
and are unimodal. So to find a unimodal view and at most five corners, it is enough to search arbitrarily close to the planes of the faces.

Why: The views with this outline form a convex cone that contains no line. There are two strict linear inequalities that hold at `u` (perhaps after a small change of `u`) and that imply
unimodality at every view of the cone. Move `u` along a line on which both linear functions are constant. This line leaves the cone. For a quadrilateral, one inequality excludes that `r 0` and
`r 2` are both peaks, and the other one excludes this for `r 1` and `r 3`. For a pentagon, the inequalities say that some corner `r i` is between its two neighbors in height, in the direction such
that the other four corners cannot alternate. This direction depends only on the orientation of the tetrahedron of these four corners. The affine relation between the five corners shows that a unimodal
view has such a corner. -/
def UnimodalOutlineReachesAFacePlane : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (k : ℕ) (r F G : ZMod k → ℝ³), 3 ≤ k → k ≤ 5 → Function.Injective r →
    (∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < det3 (F i) (G i) (r (i + 1) - r i)) →
    (∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1))) →
    let outline := fun w => ∀ i, 0 < ⟪F i, w⟫ ∧ ⟪G i, w⟫ < 0
    let unimodalOutline := fun w => ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), w⟫ ≤ ⟪r i, w⟫ → ⟪r (i + 1), w⟫ ≤ ⟪r i, w⟫ →
      ⟪r (j - 1), w⟫ ≤ ⟪r j, w⟫ → ⟪r (j + 1), w⟫ ≤ ⟪r j, w⟫ → False
    outline u → unimodalOutline u →
    ∃ u₀ u₁ : ℝ³, u₀ ≠ 0 ∧ (∃ i, ⟪F i, u₀⟫ = 0 ∨ ⟪G i, u₀⟫ = 0) ∧ (∀ i, 0 ≤ ⟪F i, u₀⟫ ∧ ⟪G i, u₀⟫ ≤ 0) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → outline (u₀ + t • (u₁ - u₀)) ∧ unimodalOutline (u₀ + t • (u₁ - u₀))

end Hinge

section WidestPair

/-- **Two vertices with all others between their walls.** Let `p` and `q` be two vertices of a solid. The *walls* are
the planes through `p` and through `q` that are perpendicular to `pq`. Suppose that every other vertex is strictly
between the walls. This is so if `pq` is the unique longest diagonal, or if the solid has a mirror, and `p` and `q` are
a pair of mirror images that is farther from the mirror than all other vertices.

Look along a direction `u` perpendicular to `pq`, and hold the picture such that `pq` is horizontal. For a vertex `v`, the
number `⟪u × (q - p), v - p⟫` is its height above the line `pq`, up to a positive factor, and `⟪u, v - p⟫` is its depth
relative to this line. Suppose that on the outline all vertices above the line are deeper than the line, and all vertices
below it are less deep (or the other way around; this is the sign of `σ`). Then the solid is locally Rupert.

This can be checked on a drawing. Project the solid along `pq` to a plane; the line `pq` becomes a point `A`.
Draw two perpendicular lines through `A`, one in the direction of `u`. The vertices on the outline have to be in the
interiors of two opposite right angles. In particular, the solid is locally Rupert if the images of all other vertices are
in two opposite open right angles at `A`.

Vertices on the line `pq` are allowed, and nothing is asked of them, or of the vertices inside the shadow. No symmetry is
needed. For a solid with a mirror and a mirror pair `p`, `q`, the drawing is in the mirror plane, and `A` is
the midpoint of `pq`.

Why: Turn the solid about the line `pq`. On the screen every vertex moves straight up or down, and the speed is
its depth. So all vertices of the outline off the line move towards the line. This is inward, since `p` and `q` are the
leftmost and the rightmost point of the shadow: The normal of a support line at a vertex above `pq` points upward.
So `pq` is a hinge as in `HingeLocally`. -/
def WidestPairLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q u : ℝ³) (σ : ℝ), p ∈ V → q ∈ V → u ≠ 0 → ⟪u, q - p⟫ = 0 →
    (∃ v ∈ V, cross (q - p) (v - p) ≠ 0) →
    (∀ v ∈ V, cross (q - p) (v - p) ≠ 0 → 0 < ⟪q - p, v - p⟫ ∧ ⟪q - p, v - q⟫ < 0) →
    (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      cross (q - p) (v - p) = 0 ∨ 0 < σ * (⟪cross u (q - p), v - p⟫ * ⟪u, v - p⟫)) →
    IsLocallyRupert V

end WidestPair

section TwoDisjointCoveringFaces

/-- **Two faces, one of them longer than the other one.** All vertices lie in two half-planes with a common boundary line. The
first ones, in `F`, are the points `o + r • e + h • z` with `r > 0`, and the others, in `G`, are the points `o + r • f + h • z` with `r > 0`.
Suppose that there are two numbers `a` and `c` such that
- the values of `h - c * r` on `G` are strictly between the least and the greatest value of `h - a * r` on `F`,
- in the direction `e + a • z`, each point of `F` is deeper than each point of `G`.

Then the solid is locally Rupert. The vectors `e`, `f`, `z` need not be perpendicular, and need not have length 1. So
the test can be made with rational numbers. For given `a` and `c` it is a list of linear inequalities.

Why: Look along `e + a • z` and tilt the view a little toward `f + c • z`. The points of `F` are now the corners of the shadow on one side. Let `A` and `B` be the
two ends of `F`, where `h - a * r` is greatest and least, and let `B` be less deep than `A`. Then the level of `B` meets the outline only
in `B` and in the side from `A` to a point of `G`, and no point is farther from this side than `B`. This is a level line. -/
def LevelSlopesForTwoFacesLocally : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (a c : ℝ), det3 e f z ≠ 0 → G.Nonempty →
    (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) →
    (∀ q ∈ G, (∃ p ∈ F, h q - c * r q < h p - a * r p) ∧ ∃ p ∈ F, h p - a * r p < h q - c * r q) →
    (∀ p ∈ F, ∀ q ∈ G, ⟪e + a • z, q⟫ < ⟪e + a • z, p⟫) → IsLocallyRupert (F ∪ G)

/-- **Two faces, a unimodal view.** All vertices are in two half-planes, as in `LevelSlopesForTwoFacesLocally`. Suppose that for some number `a` and some
vertex `i` in `F` all vertices `q` in `G` satisfy `⟪u, q - o⟫ < ⟪u, i - o⟫ - r i * ⟪u, u⟫`, with `u = e + a • z`. Then the solid is locally Rupert.

If `e`, `f`, `z` have length 1 and `z` is perpendicular to `e` and `f`, then this is the inequality
`a * (h i - h q) - a ^ 2 * r i > ⟪e, f⟫ * r q`.

Why: Look along `u`, tilted a little toward `f`. Continue the depth on the plane of `G` to a linear function on the screen. In `F` it is less than the
depth. So a peak of the outline in `G` is the maximum of this function. But its value at `i` is greater than in `G`. In the same way, a peak in `F` is
the maximum of one linear function, and so there is only one peak. -/
def UnimodalOutlineForTwoFacesLocally : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z i : ℝ³) (r h : ℝ³ → ℝ) (a : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card →
    det3 e f z ≠ 0 →
    (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) → i ∈ F →
    (∀ q ∈ G, ⟪e + a • z, q - o⟫ < ⟪e + a • z, i - o⟫ - r i * ⟪e + a • z, e + a • z⟫) → IsLocallyRupert (F ∪ G)

/-- **Two disjoint faces that contain all vertices.** The vertices of a solid lie on two disjoint faces `F` and `G`, and the planes of the faces meet in
a line through `o` with the direction `z`. The unit vectors `e` and `f` are perpendicular to this line and point from it into the
two faces. So each vertex has a distance `r > 0` from the line and a height `h` along the line.

If the angle between `e` and `f` is at least 90 degrees, then the solid is locally Rupert (use `s = 0`). If it is acute, this is true if the distances
from the line are not too different: Let `k = ⟪e, f⟫` and `s ≥ √k`. For each `p` in `F` and `q` in `G`, both distances have to be greater than `k`
times the other one plus `s` times the difference of the heights.

There are no exceptions for special positions, such as parallel edges, equal heights, or a mirror that exchanges the faces.

Why: There is a slope `t` such that the greatest value of `h - t * r` on `F` is equal to the greatest value of `h + t * r` on `G`. If `t ^ 2 > k`, then
there is a unimodal view (`UnimodalOutlineForTwoFacesLocally`). Otherwise the second condition of `LevelSlopesForTwoFacesLocally` holds for both faces. One of them is at least as long as
the other one at both ends, and ties do not matter if the slopes are changed a little such that the upper ends remain equal. -/
def TwoFacesHoldAllVerticesLocally : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (s : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card →
    F.Nonempty → G.Nonempty → ⟪e, e⟫ = 1 → ⟪f, f⟫ = 1 → ⟪z, z⟫ = 1 → ⟪e, z⟫ = 0 → ⟪f, z⟫ = 0 → e ≠ -f →
    (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) →
    0 ≤ s → ⟪e, f⟫ ≤ s ^ 2 →
    (∀ p ∈ F, ∀ q ∈ G, ⟪e, f⟫ * r q + s * |h p - h q| < r p ∧ ⟪e, f⟫ * r p + s * |h p - h q| < r q) →
    IsLocallyRupert (F ∪ G)

/-- **The same with three numbers.** In the situation of `TwoFacesHoldAllVerticesLocally`, all distances from the common line are between `ρ > 0` and `L`,
and all heights differ by at most `W`. Let `k = ⟪e, f⟫`. If `k ≤ 0` or `k * L + √k * W < ρ`, then the solid is locally Rupert. -/
def TwoDisjointFacesFarFromTheirLineLocally : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (ρ L W : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card →
    F.Nonempty → G.Nonempty → ⟪e, e⟫ = 1 → ⟪f, f⟫ = 1 → ⟪z, z⟫ = 1 → ⟪e, z⟫ = 0 → ⟪f, z⟫ = 0 → e ≠ -f →
    (∀ p ∈ F, p = o + r p • e + h p • z) → (∀ q ∈ G, q = o + r q • f + h q • z) →
    0 < ρ → (∀ v ∈ F ∪ G, ρ ≤ r v ∧ r v ≤ L ∧ ∀ w ∈ F ∪ G, h v - h w ≤ W) →
    (⟪e, f⟫ ≤ 0 ∨ ⟪e, f⟫ * L + √⟪e, f⟫ * W < ρ) → IsLocallyRupert (F ∪ G)

/-- **Two disjoint faces at a right angle.** Every vertex of a solid lies on exactly one of two faces, and these are perpendicular. Then the solid is locally
Rupert. (For an obtuse angle, see `TwoFacesAtAnObtuseAngleLocally`, where common vertices are allowed.) -/
def TwoDisjointFacesAtRightAngleLocally : Prop :=
  ∀ (V : Finset ℝ³) (m n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → m ≠ 0 → n ≠ 0 → ⟪m, n⟫ = 0 →
    (∃ v ∈ V, ⟪m, v⟫ = a) → (∃ v ∈ V, ⟪n, v⟫ = b) →
    (∀ v ∈ V, ⟪m, v⟫ = a ∧ ⟪n, v⟫ < b ∨ ⟪m, v⟫ < a ∧ ⟪n, v⟫ = b) → IsLocallyRupert V

end TwoDisjointCoveringFaces

section CoveringFaces

/-- **Two faces at an obtuse angle that contain all vertices.** Every vertex of a solid lies on one of two faces, and the angle between
these faces, measured inside the solid, is greater than 90 degrees. (So the product of the two outer normals `m` and `n` is positive.) Then the
solid is locally Rupert. The faces may have common vertices, and nothing is assumed on the other faces.

Why: Look at the two faces from the side, along the line where their planes meet. They are two rays, with an angle greater than a right angle. So there are two perpendicular
directions `u` and `l` that both go up along the first ray and down along the second one. Now look along `u`. Whenever we go from a vertex to
another one, `⟪u, x⟫` and `⟪l, x⟫` change in the same sense, and `DepthsLikeALinearFunctionLocally` applies. -/
def TwoFacesAtAnObtuseAngleLocally : Prop :=
  ∀ (V : Finset ℝ³) (m n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → 0 < ⟪m, n⟫ →
    (∀ v ∈ V, ⟪m, v⟫ ≤ a ∧ ⟪n, v⟫ ≤ b ∧ (⟪m, v⟫ = a ∨ ⟪n, v⟫ = b)) → IsLocallyRupert V

/-- **Two parallel faces with common edge normals.** The vertices of a solid are in two parallel planes, `F` in one of them and `G` in the
other. Suppose that each outer normal of an edge of `G` is also the outer normal of an edge of `F`. Then the solid is locally Rupert, for every distance of the planes.

This is so if all other faces at the edges of `G` have an edge in common with `F`, too. Examples are prisms, and solids of the combinatorial type of a prism with two
parallel bases.

Why: Take the direction `l` in which the ratio of the widths of `F` and `G` is greatest. If the solid is not locally Rupert, then the faces are in the position
`IsLevelPosition F G n l`. So `G` has an edge at one of its two ends in the direction `l`, and `F` has a single vertex there. -/
def TwoParallelFacesCommonEdgeNormalsLocally : Prop :=
  ∀ (F G : Finset ℝ³) (n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → 3 ≤ F.card → 3 ≤ G.card →
    (∀ m : ℝ³, m ≠ 0 → ⟪n, m⟫ = 0 → (∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ ⟪m, x⟫ = ⟪m, y⟫ ∧ ∀ z ∈ G, ⟪m, z⟫ ≤ ⟪m, x⟫) →
      ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ ⟪m, x⟫ = ⟪m, y⟫ ∧ ∀ z ∈ F, ⟪m, z⟫ ≤ ⟪m, x⟫) →
    IsLocallyRupert (F ∪ G)

/-- **The front faces know the valleys of the outline.** Look at a solid along `u`, from the side where `⟪u, x⟫` is great: A face with the outer normal `n i` is a
*front face* if `⟪n i, u⟫ > 0`. Let `r 0, r 1, …` be the corners of the shadow in order, with all other vertices strictly
inside of the shadow. Each side of the shadow belongs to an edge of a front face (this is `f m`).

A corner `r m` is lower than both of its neighbors on the outline if and only if it is the only lowest vertex of each front face that contains it.

So we can find the valleys as follows: Mark the lowest vertex of each front face. A corner is a valley if all front faces at this corner mark it. The peaks belong in the
same way to the back faces and their highest vertices: Use `-u`. But a peak does not need to be the highest vertex of a front face.

This holds for faces with any number of vertices, for solids with any number of faces, and also if other vertices have equal depths. -/
def ValleyIffLowestOnFrontFaces : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) (r : ZMod k → ℝ³) (u : ℝ³) (ι : Type) (n : ι → ℝ³) (c : ι → ℝ) (f : ZMod k → ι), 3 ≤ k → Function.Injective r →
    (∀ m, r m ∈ V) → (∀ m, IsStrictSide V (r m) (r (m + 1)) u) → (∀ i, ∀ v ∈ V, ⟪n i, v⟫ ≤ c i) →
    (∀ m, 0 < ⟪n (f m), u⟫ ∧ ⟪n (f m), r m⟫ = c (f m) ∧ ⟪n (f m), r (m + 1)⟫ = c (f m)) →
    ∀ m, (⟪u, r m⟫ < ⟪u, r (m + 1)⟫ ∧ ⟪u, r m⟫ < ⟪u, r (m - 1)⟫) ↔
      ∀ i, 0 < ⟪n i, u⟫ → ⟪n i, r m⟫ = c i → ∀ v ∈ V, v ≠ r m → ⟪n i, v⟫ = c i → ⟪u, r m⟫ < ⟪u, v⟫

/-- **Not more valleys than front faces.** In the situation of `ValleyIffLowestOnFrontFaces`, the number of corners of the shadow that are lower than both of their neighbors is
at most the number of front faces. In the same way, the number of peaks is at most the number of back faces (use `-u`). So if there are only a few faces on one side of the
outline, then the outline has only a few peaks.

Why: Each valley is the only lowest vertex of a front face, and different valleys belong to different faces. -/
def AtMostOneValleyPerFrontFace : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) [NeZero k] (r : ZMod k → ℝ³) (u : ℝ³) (N : ℕ) (n : Fin N → ℝ³) (c : Fin N → ℝ) (f : ZMod k → Fin N), 3 ≤ k →
    Function.Injective r → (∀ m, r m ∈ V) → (∀ m, IsStrictSide V (r m) (r (m + 1)) u) → (∀ i, ∀ v ∈ V, ⟪n i, v⟫ ≤ c i) →
    (∀ m, 0 < ⟪n (f m), u⟫ ∧ ⟪n (f m), r m⟫ = c (f m) ∧ ⟪n (f m), r (m + 1)⟫ = c (f m)) →
    (univ.filter fun m => ⟪u, r m⟫ < ⟪u, r (m + 1)⟫ ∧ ⟪u, r m⟫ < ⟪u, r (m - 1)⟫).card ≤ (univ.filter fun i => 0 < ⟪n i, u⟫).card

/-- **Two faces that contain all vertices, seen along one of them.** Every vertex of a solid lies on the face `⟪n, x⟫ = α` or on the face `⟪m, x⟫ = β`. Look along a direction `u`
that is parallel to the first face, and such that the second face is hidden (`⟪m, u⟫ < 0`; the depth `⟪u, x⟫` is greater for points closer to us). The first face is seen
as a side `ab` of the shadow. Here `a` and `b` are its only vertices over the two ends of this side. The shadow has a side `bd` from `b` to a vertex `d` of the second
face. If `b` is higher than `a`, and `d` is higher than `b`, then the solid is locally Rupert, outside of the following special positions:

- two vertices outside of the first face are on a line that is parallel or perpendicular to this face;
- a vertex outside of the first face is on the plane through `a` and `b` that is perpendicular to this face.

There is no condition on the depths of the other vertices. The two faces may have common vertices. A direction `p` with `⟪p, u⟫ = 0` is a direction on the screen. So the
conditions with `p` say that `a` and `b` are the ends of the first face on the screen, and that `bd` is a side of the shadow.

Why: Forget the vertices of the first face over the inside of the side `ab`. On the second face, the depth is a linear function on the screen, and at `a` and `b` the depth is
greater than this function. The outline goes up from `a` to `b` and to `d`, so `a` and `b` are no peaks. A peak on the second face is also a peak of the linear function, and a linear
function on a convex polygon has only one. So the outline is unimodal, and one can find a small motion that opens the shadow. This is still so for the views next to `u` that are parallel
to the first face. For almost all of them the motion exists at exactly this view, and then the forgotten vertices do not matter. -/
def TwoFacesSeenAlongOneOfThemLocally : Prop :=
  ∀ (V : Finset ℝ³) (n m u a b d : ℝ³) (α β : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (∀ v ∈ V, ⟪n, v⟫ ≤ α ∧ ⟪m, v⟫ ≤ β ∧ (⟪n, v⟫ = α ∨ ⟪m, v⟫ = β)) → ⟪n, u⟫ = 0 → ⟪m, u⟫ < 0 →
    a ∈ V → b ∈ V → d ∈ V → a ≠ b → ⟪n, a⟫ = α → ⟪n, b⟫ = α → ⟪n, d⟫ < α →
    (∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ a → ⟪p, v⟫ < ⟪p, a⟫) →
    (∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ b → ⟪p, v⟫ < ⟪p, b⟫) →
    (∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ⟪p, d⟫ = ⟪p, b⟫ ∧ ∀ v ∈ V, v ≠ b → v ≠ d → ⟪p, v⟫ < ⟪p, b⟫) →
    ⟪u, a⟫ < ⟪u, b⟫ → ⟪u, b⟫ < ⟪u, d⟫ →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n) →
    (∀ v ∈ V, ⟪n, v⟫ < α → ∀ s r : ℝ, v ≠ a + s • (b - a) + r • n) →
    IsLocallyRupert V

/-- **A wall for two faces that contain all vertices.** Every vertex of a solid lies on the face `⟪n, x⟫ = α` or on the face `⟪m, x⟫ = β`. Let `z` be a direction parallel to both
faces, and let `e` be a direction parallel to the first face with `⟪m, e⟫ < 0`. (For example, `z` and `e` are perpendicular unit vectors, and `e` points from the line where the two planes meet into
the first face.) The vertices `a` and `b` are on the first face, and `d` is on the second face and not on the first one.

- `bd` is an edge, and `g₁` and `g₂` are the outer normals of its two faces, with `⟪g₁, z⟫ > 0 > ⟪g₂, z⟫`. (So `bd` is on the outline seen along `z`.)
- At `a` there are two faces with the outer normals `g₃` and `g₄` and `⟪g₃, z⟫ > 0 > ⟪g₄, z⟫`, that have no other vertex of the first face in common.
- `M` is at least as great as the four numbers `-⟪g, e⟫ / ⟪g, z⟫`.

Let `A = ⟪z, a - b⟫`, `B = ⟪z, d - b⟫ > 0`, `D = ⟪e, b - a⟫ > 0` and `J = ⟪e, b - d⟫`. If `A ≤ 0`, or if `M < D / A` and `J / B < D / A`, then the solid is locally Rupert, outside of the special
positions of `TwoFacesSeenAlongOneOfThemLocally`.

This also applies if the four ends of the two faces are crossed, that is, if seen along `z` the first face is higher at one end and the second face at the other one. Then the views next to `z` can be closed.
(If one face is higher at both ends, use `TwoDisjointFacesLocally`.)

Why: Look along `u = e + t z`, with `t` greater than `M` and `J / B`, and less than `D / A`. For `t > M` the four faces are visible or hidden as in the view along `z`. So `ab` and `bd` are still sides of the
shadow. The other two inequalities say that `d` is higher than `b`, and `b` is higher than `a`. -/
def WallForTwoFacesLocally : Prop :=
  ∀ (V : Finset ℝ³) (n m e z a b d g₁ g₂ g₃ g₄ : ℝ³) (α β M : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (∀ v ∈ V, ⟪n, v⟫ ≤ α ∧ ⟪m, v⟫ ≤ β ∧ (⟪n, v⟫ = α ∨ ⟪m, v⟫ = β)) →
    ⟪n, e⟫ = 0 → ⟪n, z⟫ = 0 → ⟪m, z⟫ = 0 → ⟪m, e⟫ < 0 →
    a ∈ V → b ∈ V → d ∈ V → a ≠ b → ⟪n, a⟫ = α → ⟪n, b⟫ = α → ⟪n, d⟫ < α →
    (∀ v ∈ V, ⟪g₁, v⟫ ≤ ⟪g₁, b⟫ ∧ ⟪g₂, v⟫ ≤ ⟪g₂, b⟫ ∧ (⟪g₁, v⟫ = ⟪g₁, b⟫ → ⟪g₂, v⟫ = ⟪g₂, b⟫ → v = b ∨ v = d)) →
    ⟪g₁, d⟫ = ⟪g₁, b⟫ → ⟪g₂, d⟫ = ⟪g₂, b⟫ →
    (∀ v ∈ V, ⟪g₃, v⟫ ≤ ⟪g₃, a⟫ ∧ ⟪g₄, v⟫ ≤ ⟪g₄, a⟫ ∧ (⟪n, v⟫ = α → ⟪g₃, v⟫ = ⟪g₃, a⟫ → ⟪g₄, v⟫ = ⟪g₄, a⟫ → v = a)) →
    0 < ⟪g₁, z⟫ → ⟪g₂, z⟫ < 0 → 0 < ⟪g₃, z⟫ → ⟪g₄, z⟫ < 0 →
    -⟪g₁, e⟫ / ⟪g₁, z⟫ ≤ M → -⟪g₂, e⟫ / ⟪g₂, z⟫ ≤ M → -⟪g₃, e⟫ / ⟪g₃, z⟫ ≤ M → -⟪g₄, e⟫ / ⟪g₄, z⟫ ≤ M →
    0 < ⟪z, d - b⟫ → 0 < ⟪e, b - a⟫ →
    (⟪z, a - b⟫ ≤ 0 ∨ M < ⟪e, b - a⟫ / ⟪z, a - b⟫ ∧ ⟪e, b - d⟫ / ⟪z, d - b⟫ < ⟪e, b - a⟫ / ⟪z, a - b⟫) →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n) →
    (∀ v ∈ V, ⟪n, v⟫ < α → ∀ s r : ℝ, v ≠ a + s • (b - a) + r • n) →
    IsLocallyRupert V

end CoveringFaces

section NeighborPlanes

/-! ## The three planes around a triangle

Let `x`, `y`, `z` be three vertices of a solid that are joined by edges, and take a supporting plane at each side
of the triangle, for example the plane of a face there. The three planes usually have one common point `w`. The
question is on which side of the triangle it lies. If it is on the side of the solid, then the solid has a
triangular shadow. So for a nopert it is always on the other side, or the planes have no common point. -/

/-- The planes `f = 0`, `g = 0`, `h = 0` support `V` at the sides `yz`, `zx`, `xy` of the triangle `xyz`, and none of
them is the plane of the triangle. -/
def AreSidePlanes (V : Finset ℝ³) (x y z : ℝ³) (f g h : ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  x ∈ V ∧ y ∈ V ∧ z ∈ V ∧ (∀ v ∈ V, f v ≤ 0 ∧ g v ≤ 0 ∧ h v ≤ 0) ∧
    (f x < 0 ∧ f y = 0 ∧ f z = 0) ∧ (g x = 0 ∧ g y < 0 ∧ g z = 0) ∧ (h x = 0 ∧ h y = 0 ∧ h z < 0)

/-- **The planes around a face.** Let `xyz` be a face in the plane `k = 0`. If supporting planes at its three
sides meet in a point `w` on the side of the solid, then the solid has a triangular shadow. An example is a
tetrahedron, where `w` is the fourth vertex.

Why: The solid lies in the tetrahedron `xyzw`. Look from `w` through a point inside `xyz`. -/
def FaceSidePlanesMeetHasTriangularShadow : Prop :=
  ∀ (V : Finset ℝ³) (x y z w : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ), AreSidePlanes V x y z f g h →
    k x = 0 → k y = 0 → k z = 0 → (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → k v < 0) →
    f w = 0 → g w = 0 → h w = 0 → k w < 0 → HasTriangularShadow V

/-- **The planes around a cap.** Let all vertices except `x`, `y`, `z` and `a` be on one side of the plane `k = 0`
of the triangle `xyz`, and `a` on the other side. If supporting planes at the three sides of the triangle do not
contain `a` and meet in a point `w` on the side of the other vertices, then the solid has a triangular shadow. An
example is a bipyramid over a triangle, where `w` is the other apex.

Why: Without `a`, the solid lies in the tetrahedron `xyzw`. The segment from `w` to `a` passes through the interior of
the triangle `xyz`. So in the direction of this segment all vertices project into the triangle. -/
def CapSidePlanesMeetHasTriangularShadow : Prop :=
  ∀ (V : Finset ℝ³) (a x y z w : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ), AreSidePlanes V x y z f g h →
    k x = 0 → k y = 0 → k z = 0 → (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ a → k v < 0) →
    0 < k a → f a < 0 → g a < 0 → h a < 0 →
    f w = 0 → g w = 0 → h w = 0 → k w < 0 → HasTriangularShadow V

/-- **The planes around a triangle at a cap, chosen freely.** As `CapSidePlanesMeetHasTriangularShadow`, but the plane at a side of the triangle
`xyz` may also contain the cap `a`. So if `a` is a vertex with the three neighbors `x`, `y`, `z`, then at each side we may take the plane of
either of the two faces there: the face at `a`, or the face beyond the side. If the three planes meet in a point `w` on the side of the other vertices, then
the solid has a triangular shadow, and it is locally Rupert.

The condition on each plane is that it does not contain `a`, or that it contains no vertex below the triangle. The plane of a triangular face `yza` is of the second kind.

Why: Let the plane at the side `yz` contain `a`. Turn it a little about `yz`, so that `a` is strictly inside. The point where the three planes meet moves on the line
through `x` and `w`, toward `x`, and stays below the triangle.

In a nopert, such planes never meet below the triangle. This gives the signs of seven determinants of three normals at each vertex of
degree three. -/
def PlanesAtCapMeetHasTriangularShadow : Prop :=
  ∀ (V : Finset ℝ³) (a x y z w : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ), AreSidePlanes V x y z f g h → a ∈ V →
    k x = 0 → k y = 0 → k z = 0 → (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ a → k v < 0) → 0 < k a →
    (f a < 0 ∨ ∀ v ∈ V, k v < 0 → f v < 0) → (g a < 0 ∨ ∀ v ∈ V, k v < 0 → g v < 0) →
    (h a < 0 ∨ ∀ v ∈ V, k v < 0 → h v < 0) →
    f w = 0 → g w = 0 → h w = 0 → k w < 0 → HasTriangularShadow V

/-- **A cap that is always hidden.** Let the vertex `a` be on the positive side of the plane `k = 0` of the triangle
`xyz`, and let supporting planes at the three sides of the triangle meet in a point `w` on the same side. Look in any
direction `u` from `w` into the triangle. If the view `u` of the other vertices is free (`FreeAt`), then the view
`u` of the solid is free with the same motion, and so the solid is locally Rupert. The directions do not depend
on `a`.

Why: `a` lies in the tetrahedron `xyzw`, so it projects strictly into the triangle `xyz`. -/
def CapIsHidden : Prop :=
  ∀ (V : Finset ℝ³) (a x y z w u : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ), a ∈ V → AreSidePlanes V x y z f g h →
    k x = 0 → k y = 0 → k z = 0 → 0 < k a → f w = 0 → g w = 0 → h w = 0 → 0 < k w →
    (∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ u = p • (x - w) + q • (y - w) + r • (z - w)) →
    FreeAt (V.erase a) u → FreeAt V u ∧ IsLocallyRupert V

/-- **The triangular faces of a nopert.** Let `xyz` be a face, in the plane `k = 0`, of a solid that is not locally
Rupert. If supporting planes at the three sides of the face have a common point, then it is outside, on the other
side of the face. So the neighboring faces open towards the solid, or they have a common direction. -/
def NopertFaceSidePlanes : Prop :=
  ∀ (V : Finset ℝ³) (x y z w : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ),
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ¬ IsLocallyRupert V → AreSidePlanes V x y z f g h →
    k x = 0 → k y = 0 → k z = 0 → (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → k v < 0) →
    f w = 0 → g w = 0 → h w = 0 → 0 < k w

/-- **The vertices of degree 3 of a nopert.** Let `a` be a vertex with only three faces `ayz`, `azx`, `axy`, in the
planes `l = 0`, `m = 0`, `n = 0`, of a solid that is not locally Rupert. Take supporting planes at `yz`, `zx`, `xy`
that do not contain `a`, for example the planes of the other faces there. If they have a common point `w`, then it
is on the same side of the plane `k = 0` through `x`, `y`, `z` as `a`. So `a` lies in the tetrahedron `xyzw`, and
`CapIsHidden` applies.

In the Septopert `a` is the apex, and the three planes are parallel to the axis. So they have no common point. -/
def NopertDegreeThreeVertex : Prop :=
  ∀ (V : Finset ℝ³) (a x y z w : ℝ³) (l m n f g h k : ℝ³ →ᵃ[ℝ] ℝ),
    ConvexIndependent ℝ ((↑) : V → ℝ³) → ¬ IsLocallyRupert V → a ∈ V → AreSidePlanes V x y z f g h →
    (l a = 0 ∧ l y = 0 ∧ l z = 0 ∧ ∀ v ∈ V, v ≠ a → v ≠ y → v ≠ z → l v < 0) →
    (m a = 0 ∧ m z = 0 ∧ m x = 0 ∧ ∀ v ∈ V, v ≠ a → v ≠ z → v ≠ x → m v < 0) →
    (n a = 0 ∧ n x = 0 ∧ n y = 0 ∧ ∀ v ∈ V, v ≠ a → v ≠ x → v ≠ y → n v < 0) →
    f a < 0 → g a < 0 → h a < 0 → k x = 0 → k y = 0 → k z = 0 → 0 < k a →
    f w = 0 → g w = 0 → h w = 0 → 0 < k w

/-- The vertex `x a` is a cap on the triangle `x p`, `x q`, `x r`. The faces at the sides of the triangle are the
triangles with the further corners `x s₁`, `x s₂`, `x s₃`. If their planes have a common point, then it is on the same
side of the triangle as the cap. -/
def CapOpensInward (x : Fin 7 → ℝ³) (a p q r s₁ s₂ s₃ : Fin 7) : Prop :=
  ∃ f g h k : ℝ³ →ᵃ[ℝ] ℝ,
    (∀ i, (i ∈ ({q, r, s₁} : Finset (Fin 7)) → f (x i) = 0) ∧ (i ∉ ({q, r, s₁} : Finset (Fin 7)) → f (x i) < 0)) ∧
    (∀ i, (i ∈ ({r, p, s₂} : Finset (Fin 7)) → g (x i) = 0) ∧ (i ∉ ({r, p, s₂} : Finset (Fin 7)) → g (x i) < 0)) ∧
    (∀ i, (i ∈ ({p, q, s₃} : Finset (Fin 7)) → h (x i) = 0) ∧ (i ∉ ({p, q, s₃} : Finset (Fin 7)) → h (x i) < 0)) ∧
    (∀ i, (i ∈ ({p, q, r} : Finset (Fin 7)) → k (x i) = 0) ∧ (i ∉ ({a, p, q, r} : Finset (Fin 7)) → k (x i) < 0)) ∧
    0 < k (x a) ∧ ∀ w, f w = 0 → g w = 0 → h w = 0 → 0 < k w

/-- The *free zone* of `P`: the points that are strictly inside the shadow of the solid `P` at some free view. -/
def freeZone (P : Finset ℝ³) : Set ℝ³ :=
  {v | ∃ u, FreeAt P u ∧ ∃ s : ℝ, v + s • u ∈ interior (convexHull ℝ (P : Set ℝ³))}

/-- A solid with a new vertex in its free zone is locally Rupert: The new vertex is hidden at a free view. -/
def NewVertexInFreeZoneLocally : Prop :=
  ∀ (P : Finset ℝ³) (v : ℝ³), v ∈ freeZone P → IsLocallyRupert (insert v P)

/-- **Pushing a vertex outward.** If the point `v` is not in the free zone of `P`, then it does not get there when it is
pushed away from a point `p` of the solid. So the free zone is star-shaped.

Why: `v` lies between `p` and the new place. In the shadow, a point between a point of a convex set and an interior
point is an interior point. -/
def PushOutwardStaysOutOfFreeZone : Prop :=
  ∀ (P : Finset ℝ³) (p v : ℝ³) (t : ℝ), p ∈ convexHull ℝ (P : Set ℝ³) → v ∉ freeZone P → 1 ≤ t →
    p + t • (v - p) ∉ freeZone P

end NeighborPlanes

section TricappedNoperts

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

section SelfPolarApex

/-- **A self-polar apex in a quadrilateral outline.** The vertex `5` of a solid with seven vertices is joined to `0 1 2 3 4`, in this cyclic order, by five triangles, and the edges from `5` to
`j` and to `j + 2` are perpendicular for all `j` (modulo 5). By `PentagonalConeIsSelfPolar` every solid with such a vertex has a linear image with this property, and
only one up to similarity. Suppose that the vertex and three neighbors in a row, `5`, `i`, `i + 1`, `i + 2`, are the outline of some view, and that the two sides `i, i + 1` and `i + 1, i + 2`
also belong to triangles with the last vertex `6`. (An example is a bipyramid over a pentagon with the apexes `5` and `6`. Nothing is assumed about the other faces at `6`.) Then the solid is
locally Rupert.

Why: Let `i = 0`, and measure heights from the vertex `5`. The edge from `5` to `j + 3` is perpendicular to the face `5, j, j + 1`. So the outline tells that `0` and `2` are lower than `5`, and that `3` and `4` are
higher, if `u` is directed properly. Turn the view toward `x 6 - x 5`. The outline stays the same, and all five heights increase, until `0` or `2` has the height of `5`. At this time
`1` is still lower than `5`, since `x 1 - x 5` is a positive combination of the edges to `0` and `2` minus a positive multiple of the edge to `3`. So shortly before, `1` is lower than `0` or lower than `2`, and `5` is higher than both. The
outline does not alternate (`QuadrilateralOutlineAlternates`). -/
def SelfPolarApexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (i : Fin 5), let r : Fin 5 → Fin 7 := Fin.castAdd 2
    (∀ j, ∃ m, IsOuterNormal x {r j, r (j + 1), 5} m) →
    (∀ j, ⟪x (r j) - x 5, x (r (j + 2)) - x 5⟫ = 0) →
    (∃ m, IsOuterNormal x {r i, r (i + 1), 6} m) → (∃ m, IsOuterNormal x {r (i + 1), r (i + 2), 6} m) →
    HasOutline x u ![5, r i, r (i + 1), r (i + 2)] → IsLocallyRupert (Finset.univ.image x)

end SelfPolarApex

open scoped RealInnerProductSpace NNReal in
/-- **A lever at a vertex of degree 5.** The vertex `5` of a solid with seven vertices is joined to `0 1 2 3 4`, in this cyclic order, by five triangles. The vertex `6` is the last one. (An example is
a bipyramid over a pentagon, with the apexes `5` and `6`. Nothing is assumed about the faces at `6`.) Let `e = x c - x 6`, where `c` is one of the five vertices. The
hypotheses are about the shape only. They do not change under linear maps:
* Next to `e` there are views with the pentagon `5, m + 1, m + 2, m + 3, m + 4` as the outline.
* `Q` is the set of views in which the quadrilateral `k - 1, 5, k + 1, 6` is the outline and its diagonal from `k - 1` to `k + 1` is in front of the diagonal `56`, for the two neighbors `k` of `c`.
* `above i j` says that `x i - x j` is the sum of a positive multiple of `e` and a vector in the closed convex cone of `Q`. This holds for the two steps of one of four paths of the pentagon.

Then the solid is locally Rupert. An example is given by the points `(-2, -2, -4)`, `(3, -3, -2)`, `(5, 1, 2)`, `(-2, 6, 7)`, `(-6, 2, 1)`, `(2, 1, -4)`, `(0, -4, -1)`, with `c = 3` and `m = 1`: `3` is
above `2`, and `2` is above `5`.

Why: Suppose that it is not locally Rupert. In a quadrilateral outline, one pair of opposite corners is then above the other pair (`QuadrilateralOutlineAlternates`), and it is the pair in front. So
`⟪u, e⟫ ≥ 0` for all `u` in `Q`. Therefore `x i - x j` has a positive product with `e` if `above i j`. This is the lever: At the view `e`, `i` is higher than `j`. The triangle
`5, m + 2, m + 3` is visible, because `6` is behind `c`. So `PentagonWithTriangleInFrontLocally` applies to a view next to `e`. -/
def LeverAtAVertexLocally : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    let v : Fin 5 → Fin 7 := Fin.castAdd 2
    (∀ i, ∃ n, IsOuterNormal x {v i, v (i + 1), 5} n) →
    ∀ c m : Fin 5, m ≠ c →
    let e := x (v c) - x 6
    e ∈ closure {w | HasOutline x w ![5, v (m + 1), v (m + 2), v (m + 3), v (m + 4)]} →
    let Q := {u : ℝ³ | ∃ k, (k = c - 1 ∨ k = c + 1) ∧ HasOutline x u ![v (k - 1), 5, v (k + 1), 6] ∧
      ∃ y ∈ segment ℝ (x (v (k - 1))) (x (v (k + 1))), ∃ z ∈ segment ℝ (x 5) (x 6), u = y - z}
    let above := fun i j => ∃ a : ℝ, 0 < a ∧ x i - x j - a • e ∈ closure (Submodule.span ℝ≥0 Q : Set ℝ³)
    (above (v (m + 1)) 5 ∧ above (v (m + 2)) (v (m + 1)) ∨ above (v (m + 4)) 5 ∧ above (v (m + 3)) (v (m + 4)) ∨
      above (v (m + 2)) (v (m + 3)) ∧ above (v (m + 1)) (v (m + 2)) ∨ above (v (m + 3)) (v (m + 2)) ∧ above (v (m + 4)) (v (m + 3))) →
    IsLocallyRupert (Finset.univ.image x)

end TricappedNoperts

section EdgeSlab

open scoped RealInnerProductSpace in
/-- **A turn about an axis parallel to the screen, with at most two lowest and at most two highest vertices.** This is
`ScreenAxisLocally` without its last hypothesis. Look at a solid along `u`, call the direction `n` up, and turn the solid a
little about the line through `o` with the direction `n`. Suppose that every vertex on the outline moves strictly into the shadow, except

- the vertex `o`, if `o` is a vertex;
- the lowest and the highest vertices, for the horizontal support lines.

In other words: On one of the two sides of the outline from the bottom to the top, all vertices are deeper than `o`, and on the other side, all are less deep.
Suppose that the lowest vertices are `c` and `d`, and the highest ones are `a` and `b`. (`c = d` and `a = b` are allowed.) Then the solid is
locally Rupert. The edges `ab` and `cd` may cross if we look along `n`, and they may be parallel.

Why: If the edges cross and are not parallel, tilt the view a little, such that we see the solid from slightly above or from slightly below. Then
the two edges are not horizontal on the screen any more, and their slopes change by different amounts. So the turn moves their ends a little inward or
outward. A small second motion (a tilt of the solid, a turn on the screen and a shift) corrects this for all four ends. It exists
for one of the two tilts, unless the crossing point has the same depth as the axis. But then we can move the axis a little to the front or to the back.

If the edges are parallel, or one of them is a single vertex, tilt the view, and also tilt the axis such that it is
perpendicular to the edges on the screen. After this, no point of one edge is straight above a point of the other one, and
`ScreenAxisLocally` applies.

If `n` is not orthogonal to `u`, then the axis is a hinge as in `HingeLocally`. -/
def EdgeSlabLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d u n o : ℝ³), (∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫) →
    (∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0) →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫} = {c, d} →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫} = {a, b} →
    IsLocallyRupert V

open scoped RealInnerProductSpace in
/-- **A double normal with all other vertices in two opposite right angles.** Let `p` and `q` be two points of a solid such that the
planes through `p` and through `q` perpendicular to `pq` have the solid between them. Suppose that the plane through `p` meets the solid in a vertex or
in an edge, and that `p` is not an end of this edge. Suppose the same for `q`.

Project the solid along `pq` to a plane; the line `pq` becomes a point `A`. If the images of all vertices that are not on the line `pq`
are in two opposite open right angles at `A`, then the solid is locally Rupert. (The ends of the edges count as well. The direction `u` is
a leg of the right angles. The number `⟪u × (q - p), v - p⟫` is the position of the vertex `v` along the other leg, up to a positive factor.)

The longest diagonal is such a segment. So in a Nopert, the picture along the longest diagonal does not have all vertices in two
opposite open right angles.

Why: If `p` and `q` are vertices, this is a case of `WidestPairLocally`. Otherwise, look along `u`, with `pq`
vertical. The vertices on the right side of `pq` are deeper than `pq`, and those on the left side are less deep. An edge through `p` or `q` has one end on
each side. So the turn about the line `pq` is as in `EdgeSlabLocally`. -/
def DoubleNormalLocally : Prop :=
  ∀ (V : Finset ℝ³) (a b c d p q u : ℝ³), ⟪u, q - p⟫ = 0 → (∃ v ∈ V, cross (q - p) (v - p) ≠ 0) →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪q - p, v⟫ ≤ ⟪q - p, w⟫} = {c, d} →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪q - p, w⟫ ≤ ⟪q - p, v⟫} = {a, b} →
    p ∈ openSegment ℝ c d → q ∈ openSegment ℝ a b →
    (∀ v ∈ V, cross (q - p) (v - p) ≠ 0 → 0 < ⟪cross u (q - p), v - p⟫ * ⟪u, v - p⟫) →
    IsLocallyRupert V

end EdgeSlab

section OuterFaces

open scoped RealInnerProductSpace in
/-- **A face is hidden along a line.** Look along the line in which the planes of the faces `t` and `s` meet, from the side from which the face `t'` is visible. Then the face `o` is hidden.
(For a face, all outer normals are multiples of each other, so it does not matter which ones we take.) -/
def IsHiddenAlong (x : Fin 7 → ℝ³) (t s t' o : Finset (Fin 7)) : Prop :=
  ∀ m n m' k : ℝ³, IsOuterNormal x t m → IsOuterNormal x s n → IsOuterNormal x t' m' → IsOuterNormal x o k →
    ∀ u : ℝ³, ⟪m, u⟫ = 0 → ⟪n, u⟫ = 0 → 0 < ⟪m', u⟫ → ⟪k, u⟫ < 0

end OuterFaces

section LeverInAnyDirection

open scoped RealInnerProductSpace

/-- **A lever in any direction.** Let `d` be a direction. Look at the views `u` in which `d` rises (`RisesInView x u d`): The outline is a quadrilateral, and `d` points from the diagonal behind to the
diagonal in front. Call a linear function `m` on the space admissible if it is positive at `d` and at all these views `u`. Suppose that for each admissible `m` there is a polygon `c` such that
* next to `d` there are views with the outline `c`, and
* the values of `m` are unimodal along `c`: Outside one side of `c`, each corner has a neighbor with a larger value.

Then the solid is locally Rupert. The hypothesis is about the shape only, so this is true for all lengths and angles. The number of vertices is arbitrary, and `d` need not be an edge.

How to use it: If `d` falls in the view `u` (that is, `-d` rises), then `d` rises in the view `-u`. So an admissible `m` is positive where `d` rises, and negative where `d` falls. Now let `u` be a view between
the two sets: `d` rises in the views `u + ε X` and falls in the views `u - ε X`. Then `m` is positive at `(u + ε X) - (u - ε X)`, so `m X > 0`. If this is true for all `X` in an open cone, then we know the
signs of `m` at many differences of vertices. In `EdgeToTheCapLocally` this is enough.

For the edge `d = x 5 - x 1` of a solid with seven vertices this contains `LeverAlongAnEdgeLocally`. For `d = v` it contains `ReciprocalViewsLocally`. (Both implications are proved in
`MinimalityExtra/LeverInAnyDirection.lean`.)

Why: Suppose that it is not locally Rupert. Then `⟪d, u⟫ > 0` for each view `u` in which `d` rises. The product is symmetric, so the height in the view `d`, `m = d`, is admissible. So the heights are unimodal
along a polygon `c`. The inequalities are strict, so they are still true for a view next to `d` with the outline `c`. But a unimodal outline makes the solid locally Rupert. -/
def LeverInAnyDirectionLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (d : ℝ³), d ≠ 0 →
    (∀ m : ℝ³, 0 < ⟪m, d⟫ → (∀ u, RisesInView x u d → 0 < ⟪m, u⟫) →
      ∃ (k : ℕ) (c : Fin (k + 3) → Fin n), Function.Injective c ∧ d ∈ closure {w | HasOutline x w c} ∧
        ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → ⟪m, x (c i)⟫ < ⟪m, x (c (i - 1))⟫ ∨ ⟪m, x (c i)⟫ < ⟪m, x (c (i + 1))⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Along an edge from a neighbor of the tip to the cap.** The solid is the octahedron with a cap of `MiddlePairLocally`, with the same normals `f i`, `g i`, `h` and the same coordinates `a i j`: The tip is
`0`, its neighbors are `e 0`, `e 1`, `e 2`, and the pairs are `e i`, `q i`. We look along the edge from `e 1` to `q 2`, `u = q 2 - e 1`, so that `q 2` is seen exactly in front of `e 1`. This edge is the
common edge of the faces `g 1` and `f 2`. Suppose:
* `g 1` is negative at `e 2`: If the face `g 1` is moved to the tip, `e 2` is still on the inner side.
* The faces `f 1` and `g 2` are hidden in the view `u`. (It follows that `f 2` is also negative at `e 2`.)
* The tetrahedron `e 0, q 0, e 1, q 1` has the same orientation as `0, e 0, e 1, e 2`, or it is flat. (So the pair `0` passes in front of the pair `1`, or meets it, in a view next to `u` in which both are
  diagonals of the outline.)
* One of the following two. The first is about the edge from `q 1` to `q 0`: Its first coordinate is negative, the two others are not, and the face `f 2` is not visible along it. The second is about the
  edge from `e 0` to `q 1`: Its first coordinate is negative, and the face `g 1` is not hidden along it.

Then the solid is locally Rupert, for all lengths and angles. The numbers `0`, `1`, `2` may be permuted. An example is `edgeToTheCap_isLocallyRupert` in `MinimalityExtra/EdgeToTheCap.lean`.

Why: Next to `u` there are two kinds of quadrilateral outlines. If `g 1` and `f 2` are visible, then the outline is `e 0, e 1, q 0, q 1`, and the pair `0` is in front of the pair `1`. If both are hidden, then the
outline is `e 0, q 2, q 0, q 1`, and the diagonal from `q 2` to `q 1` is in front of the pair `0`, since it is on the face `h`. So `q 0 - q 1` and `e 0 - q 1` rise in the first case and fall in the
second. Let `d` be one of the two. Suppose that the solid is not locally Rupert. Then `⟪d, X⟫ > 0` for each `X` with `g 1` and `f 2` positive at `X`: We go from the second kind to the first one in this
direction. This is true for `X = e 1`, `X = -e 2`, and `X = q 2 - q 1`. So in the view `d` we know that `e 1` is higher than the tip, that the tip is higher than `e 2`, and that `q 2` is higher than
`q 1`. Next to the view `d = q 0 - q 1`, or `-d = q 1 - e 0`, the outline is the pentagon `0, e 1, q 2, q 1, e 2`. The three comparisons say that it is unimodal (`LeverInAnyDirectionLocally`). -/
def EdgeToTheCapLocally : Prop :=
  ∀ (e q f g : Fin 3 → ℝ³) (h : ℝ³) (a : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ e → (∀ i, q i = ∑ j, a i j • e j) → (∀ i j, 0 < a i j) →
    (∀ i, ⟪f i, q i⟫ = 1 ∧ ⟪f i, e i⟫ < 1 ∧ ∀ j ≠ i, ⟪f i, e j⟫ = 1 ∧ ⟪f i, q j⟫ < 1) →
    (∀ i, ⟪g i, e i⟫ = 1 ∧ ⟪g i, q i⟫ < 1 ∧ ∀ j ≠ i, ⟪g i, q j⟫ = 1 ∧ ⟪g i, e j⟫ < 1) →
    (∀ i, ⟪h, q i⟫ = 1 ∧ ⟪h, e i⟫ < 1) →
    let u := q 2 - e 1
    ⟪g 1, e 2⟫ < 0 → ⟪f 1, u⟫ < 0 → ⟪g 2, u⟫ < 0 →
    0 ≤ det3 (q 0 - e 0) (q 1 - e 1) (e 0 - e 1) * det3 (e 0) (e 1) (e 2) →
    (a 0 0 < a 1 0 ∧ a 1 1 ≤ a 0 1 ∧ a 1 2 ≤ a 0 2 ∧ ⟪f 2, q 0⟫ ≤ ⟪f 2, q 1⟫) ∨ (a 1 0 < 1 ∧ ⟪g 1, e 0⟫ ≤ ⟪g 1, q 1⟫) →
    IsLocallyRupert (Finset.univ.image ![e 0, e 1, e 2, q 0, q 1, q 2, 0])

end LeverInAnyDirection

section TwoFacesAtAPole

/-- Seven points in coordinates that come from two faces at a pole. The pole is `0 = P`, and the points are `P, A, B, C, D, E, Q` in this order. Think of a ring `A, B, C, D, E` around the axis from
`P` to `Q`. The faces `P A B` and `P C D` do not share an edge, so their planes meet in a line through `P`. The vector `W` is the direction of this line: `B = m A + W` is in the plane of `A` and `W`,
and `C = r D + n W` is in the plane of `D` and `W`. The scale of `W` is chosen such that its coefficient in `B` is 1. The other two points are `E = l A + t D - k W` and `Q = u A + v D + h W`. If `A`,
`D`, `W` are independent, this is no restriction: Up to a translation, every solid with two such faces has this form. -/
noncomputable def twoFacesAtAPole (A D W : ℝ³) (m n r l t k u v h : ℝ) : Fin 7 → ℝ³ :=
  ![0, A, m • A + W, r • D + n • W, D, l • A + t • D - k • W, u • A + v • D + h • W]

/-- **Two shadows, a quadrilateral and a pentagon.** The solid is `twoFacesAtAPole`: `A`, `D`, `W` are any three independent vectors, with any lengths and angles, and the nine numbers are the shape.
`W` is the common direction of the two faces `P A B` and `P C D` at the pole `P`. We look along `W` and along the edge from `A` to `P`. The conditions say what these two shadows are:
* Along `W`, the shadow is the quadrilateral `P, A, Q, D` (`0 < v` and `1 < u + v`). `B` is on the side `P A` (`0 < m < 1`), and `C` is on the side `P D` (`0 < r < 1`). `E` is strictly inside (`0 <
  l`, `0 < t`, and the two inequalities with `l` and `t`). The diagonal `P Q` passes in front of `A D`, or meets it (`0 ≤ h`).
* Along the edge, `A` and `P` are seen at the same point, and the shadow is the pentagon `P, B, C, D, E` (`1 < n + r` and `0 < k`). `Q` is strictly inside (the two inequalities with `h` and `n`).
* In the shadow along `W`, `E` is beyond the line `A D`, on the side of `Q`: `1 < l + t`.

Then the solid is locally Rupert. These conditions do not change under linear maps, so no bound on the lengths and angles is needed.

Why: This is a case of `TwoFacesAtPoleWithIntervalLocally`, where the interval is empty. Suppose that the solid is not locally Rupert. Look along the edge, with `P` in front of `A`. The
height of `P` is 0, and we choose the unit such that the height of `A` is `-1`. Next to this view the outline has the corners `B, C, D, E` and one of `P` and `A`, and we can choose which one. In the
view along `W`, the diagonal `P Q` is higher than `A D`, so the direction from `A` to `P` rises. The product is symmetric, so `W` has a height `X ≥ 0` in the view along the edge. If neither of the two
pentagons is unimodal, then it follows that `E` is not lower than `A`, and not lower than `D`. But `1 - t` times the first difference of heights plus `t` times the second one is `1 - t - l - k X`,
which is negative. -/
def TwoFacesAtAPoleLocally : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 0 < m → m < 1 → 0 < r → r < 1 → 1 < n + r → 0 < l → 0 < t → 0 < k → 0 < v → 0 ≤ h → 1 < u + v →
    v * l + (1 - u) * t < v → (1 - v) * l + u * t < u → r * h + (1 - n) * v < r → (1 - r) * h + n * v < n → 1 < l + t →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

/-- **Two shadows, a quadrilateral and a pentagon, with an interval.** This is `TwoFacesAtAPoleLocally` without the condition that `E` is beyond the line `A D`. Instead, a function `F` is
positive on an interval: `F X = r (l + k X) + (1 - t) ((1 - n) X - m)`, for all `X` with `0 ≤ X ≤ m` and `l + t + k X ≤ 1`. If `1 < l + t`, there is no such `X`. Otherwise it is the interval from `0`
to the smaller one of `m` and `(1 - t - l) / k`. The function is affine, so it is enough that it is positive at the two ends (`TwoFaces.locallyRupert_of_ends` in
`MinimalityExtra/TwoFacesAtAPole.lean`).

Why: Take the heights in the view along the edge from `A` to `P`, as in `TwoFacesAtAPoleLocally`: `A` has the height `-1`, `P` has the height 0, and `W` has a height `X ≥ 0`. Let `y` be the
height of `D`. If `y ≥ 0`, then the pentagon with `A` is unimodal: only `B, C` or only `C, D` can be peaks. If `y < 0`, then `C` is higher than `D`, and `E` is lower than `P`. One of the two
pentagons is unimodal, except if `B` is not higher than `P` and `C`, and `E` is not lower than `A` and `D`. Then `X ≤ m`. The sum `(1 - t) (E - A) + t (E - D)` of differences of heights is `1 - t - l
- k X`, so this is not negative. And `r (D - E) + (1 - t) (B - C)` is `F X`, since `y` cancels. The first expression is not positive, but `F X` is. -/
def TwoFacesAtPoleWithIntervalLocally : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 0 < m → m < 1 → 0 < r → r < 1 → 1 < n + r → 0 < l → 0 < t → 0 < k → 0 < v → 0 ≤ h → 1 < u + v →
    v * l + (1 - u) * t < v → (1 - v) * l + u * t < u → r * h + (1 - n) * v < r → (1 - r) * h + n * v < n →
    (∀ X, 0 ≤ X → X ≤ m → l + t + k * X ≤ 1 → 0 < r * (l + k * X) + (1 - t) * ((1 - n) * X - m)) →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

end TwoFacesAtAPole

section RightAngledTip

open scoped RealInnerProductSpace

/-- **A corner of a box, its three neighbors, and a point on each of three diagonals.** Take a box with the corner `a` and the edges `p 0`, `p 1`, `p 2` there. The solid has the corner `a` and its three neighbors `a + p i`, and one point in
the interior of each of the three space diagonals that start at the neighbors. The number `d i` says where: The point is `a + p i` for `d i = 1`, and it is the other end of the diagonal for `d i = 0`. Then the solid is locally Rupert, for
all lengths of the edges and all `d i` between 0 and 1.

If the three `d i` are small, then the solid is close to the box without the corner opposite to `a`, and if they are less than `1 / 2`, then it has the type of the Septopert, with right angles at the tip `a`. No condition says so, and no
condition about faces is needed.

Why: Write `c i = d i / (1 - d i)`. If the sum of the three `c i` is larger than 1, then in some direction from `a` the shadow is the triangle of the three neighbors (`TriangularShadowLocally`). Otherwise look along `p i + t p j`,
in the plane of a face at `a`, and tilt the view a little toward `p k`. The shadow is a pentagon, and the sides from `a + p i` to `a + p j` and from `a + p k` to the point for `j` can slide along themselves
(`TwoSidesSlideNextToARightAngledTip`). This works if `c j` and `c i` are small enough for the lengths. For one of the six orders of the edges they are: If one `c` is at least `1 / 2`, then the other two are small, and if two orders failed,
the sum of the two inequalities would say that the sum of the `c` is larger than 1. -/
def PointsOnThreeDiagonalsOfBoxLocally : Prop :=
  ∀ (a : ℝ³) (p : Fin 3 → ℝ³) (d : Fin 3 → ℝ), (∀ i, p i ≠ 0) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) → (∀ i, 0 < d i ∧ d i < 1) →
    IsLocallyRupert ({a} ∪ Finset.univ.image (fun i => a + p i) ∪ Finset.univ.image fun i => a + (d i • p i + (1 - d i) • (∑ j, p j - p i)))

end RightAngledTip

section PlaneThroughTwoEdges

open scoped RealInnerProductSpace

/-- **The plane through the apexes and one vertex of a pentagonal bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. The plane through `5`, `6` and `0` contains the
edges from `0` to `5` and to `6`. Suppose that it forms an angle of less than 90 degrees with each of the four faces at these two edges. (Each angle is measured at the edge, between the face and the half-plane that contains the
other apex. In the statement it is the angle between two cross products.) Then the solid is locally Rupert, with one possible exception: One of the edges `12`, `23`, `34` is perpendicular to the plane, and the shadow of this edge, which
is a point `c`, forms angles of at least 90 degrees with `0` both at `5` and at `6`. Every vertex of the pentagon can have the name `0`.

In `BipyramidWithSplitRadiiLocally` the view is the same, but there the conditions are about the angles between the radii, and `2` and `3` have to be on different sides of the plane.

An example is given by the apexes `(0, 0, ±10)` and the pentagon `(10, 0, 0)`, `(3, 9, 1)`, `(-8, 6, 0)`, `(-7, -5, 2)`, `(2, -9, -1)`.

Why: Look perpendicular to the plane. By the condition on the angles, the edges `50` and `06` are sides of the outline. So `5`, `0`, `6` are consecutive corners, and they have the same height, say zero. The rest of the outline goes from `6` to `5` along
the pentagon, without `0`, in one of the two directions. The vertex `1` is above the plane and `4` is below. On the way from `1` to `4` the sign of the height changes only once, because the plane cuts the surface in a convex polygon.
A vertex above the plane is higher than one of its two neighbors in the pentagon, because the segment between these neighbors passes through the triangle of the vertex, `5` and `6`, or below the plane. In the same way a vertex below the plane is lower than one
of its neighbors. So this part of the outline has one peak above the plane at most, and one valley below it at most. If it has both, tilt the view a little, such that `5`, `0`, `6` go up or down in the direction that fits. This does not
work if the direction of this part of the outline depends on the tilt. That happens only if an edge of the pentagon is a point `c` on the screen. Then a tilt can make the outline a quadrilateral `5`, `0`, `6`, `c`. If the angle at `5` or `6` is acute, there is
such a tilt that is unimodal. -/
def PlaneThroughTwoEdgesAtSmallAnglesLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ k ∈ ({1, 4} : Finset (Fin 7)), 0 < ⟪cross (x k - x 0) (x 5 - x 0), cross (x 6 - x 0) (x 5 - x 0)⟫ ∧ 0 < ⟪cross (x k - x 0) (x 6 - x 0), cross (x 5 - x 0) (x 6 - x 0)⟫) →
    (∀ e ∈ ({(1, 2), (2, 3), (3, 4)} : Finset (Fin 7 × Fin 7)), ⟪x e.2 - x e.1, x 5 - x 0⟫ = 0 → ⟪x e.2 - x e.1, x 6 - x 0⟫ = 0 →
      0 < ⟪x 0 - x 5, x e.1 - x 5⟫ ∨ 0 < ⟪x 0 - x 6, x e.1 - x 6⟫) →
    IsLocallyRupert (Finset.univ.image x)

end PlaneThroughTwoEdges

end MinimalityExtra
