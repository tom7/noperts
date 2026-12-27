module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct
public import MainTheorem
public import Rupert.LocallyRupert
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.MetricSpace.Similarity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Side results of the work on 7-vertex Noperts

`MainTheorem.lean` defines the Rupert property and states the target
`AnySevenVertexNopertIsSimplicial`: Every 7-vertex Nopert has only triangular faces. This file
collects results found along the way that are of interest on their own. Each is a `def ... : Prop`
in the style of `MainTheorem.lean`, using only Mathlib, that file and the definition of
locally Rupert solids (`Rupert/LocallyRupert.lean`). The proofs are in
`MinimalityExtra/`, tied together in `ProofOfMinimalityExtra.lean`.

## Terms

A polytope is *Rupert* if one copy can pass through a straight hole in another: Some shadow of it
fits, after a rotation and a translation, into the interior of another of its shadows. A *Nopert* is
a polytope that is not Rupert.

A *view* is a direction `u`. Along it the polytope casts a *shadow* (or silhouette), a convex
polygon. The *rim* is the cycle of vertices over the corners of the shadow, and the *depth* of a
point is its coordinate along `u`. A view is *unimodal* if the depths, read around the rim, have one
local maximum. It is *two-peaked* if they have two.

A *first-order passage* starts from two coincident copies at a view and moves one of them by an
infinitesimal rotation and translation so that every rim corner goes strictly into the shadow. A
small finite motion then gives a real passage. A view with such a motion is *free*, and otherwise
*rigid*. The obstruction to freedom at an otherwise good view is a *horizontal double normal* (HDN):
a chord of constant depth between two points of the rim, perpendicular to parallel support lines of
the shadow at both ends.

A *metric* is a positive definite matrix `G`. The Rupert property is not invariant under linear
maps, and applying `A` to a shape amounts to keeping the shape and measuring with `G = AᵀA`. The
depth of `x` along `v` is then `⟪G v, x⟫`. A claim made "at every metric" covers all linear images
of a shape at once.

A *type* is one of the combinatorial types of 7-vertex polytopes, in the numbering of the proof.

## Contents

- *Criteria:* Conditions that make a polytope Rupert or a view free, from depth patterns on the rim
  or from the position of faces, explicit Rupert shapes, and a depth lemma for an edge of a
  quadrilateral seen end-on (the quad-edge lemma), and the Acute Edge Lemma (a polytope with an acute
  dihedral whose other vertices all project into the edge is Rupert).
- *Gram extension:* Which images of one or two views a positive definite symmetric matrix can
  take.
- *Limits of the method:* Examples showing that these criteria have no converse and that natural
  shortcuts fail. What a rim looks like does not decide freedom, the chirotope does not decide the
  silhouette, and limits of views can mislead.
- *Metrics:* What holds at every metric, what fails at some metric, how two views can cover all
  metrics between them, and how a metric splits into depth data and screen data.
- *Passages in general:* Stability, monotonicity, symmetry and obstructions, with no first-order
  assumption.
- *Tools:* Facts about cyclic sequences, arrangements of great circles and combinatorial
  silhouettes.

Results appear in short sections by topic, not in order of importance, and each definition comes
just before its first use. Tags in parentheses, such as (Theorem U), are mere labels for
cross-reference.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-- The cross product in `ℝ³`. -/
noncomputable def cross (a b : ℝ³) : ℝ³ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The determinant of `a`, `b`, `c` (the triple product `(a × b) · c`). All orientation tests in
this file have the form `0 < det3 (b - a) (c - a) w`, which says that `a`, `b`, `c` turn
counterclockwise in the shadow along `w`, with `w` pointing at the viewer. -/
noncomputable def det3 (a b c : ℝ³) : ℝ :=
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
    (a 0 * b 1 - a 1 * b 0) * c 2

/-- Distinct reals, read cyclically, with exactly one local maximum (hence exactly one local
minimum). -/
def IsCyclicUnimodal {k : ℕ} [NeZero k] (z : ZMod k → ℝ) : Prop :=
  Function.Injective z ∧
    (Finset.univ.filter (fun i : ZMod k => z (i - 1) < z i ∧ z (i + 1) < z i)).card = 1

/-- The cycle `lab` is the *strict rim* of the view `u`: In the shadow along `u`, the points
`x (lab i)` are the corners, in counterclockwise order, of a strictly convex polygon with every
other point strictly inside. -/
def StrictRim {k : ℕ} [NeZero k] (x : Fin 7 → ℝ³) (u : ℝ³) (lab : ZMod k → Fin 7) : Prop :=
  ∀ (m : Fin 7) (i : ZMod k), m ≠ lab i → m ≠ lab (i + 1) →
    0 < det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u

/-- The points `x` have a *unimodal view*: A direction with a strict rim of at least three distinct
points whose depths `⟪x i, u⟫` are cyclically unimodal. Such a `u` is nonzero, since `StrictRim`
fails at `0`. -/
def HasUnimodalView (x : Fin 7 → ℝ³) : Prop :=
  ∃ (u : ℝ³) (k : ℕ) (_ : NeZero k) (lab : ZMod k → Fin 7),
    3 ≤ k ∧ Function.Injective lab ∧ StrictRim x u lab ∧
      IsCyclicUnimodal (fun i => ⟪x (lab i), u⟫)

/-- The local condition at the point `x` for the view `w` and the infinitesimal motion `(ω, τ)`,
which gives each point `y` the velocity `ω × y + τ`. Either the velocity of `x` points strictly into
the angle `y₀ x y₁` for two points of `V` (the case of a shadow corner), or `x` lies strictly inside
a projected triangle of points of `V`, so that it stays hidden. -/
def TiltCert (V : Finset ℝ³) (w ω τ x : ℝ³) : Prop :=
  (∃ y₀ ∈ V, ∃ y₁ ∈ V, 0 < det3 (y₁ - x) (y₀ - x) w ∧
      0 < det3 (y₁ - x) (cross ω x + τ) w ∧ 0 < det3 (x - y₀) (cross ω x + τ) w) ∨
  (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, 0 < det3 (b - a) (c - a) w ∧ 0 < det3 (b - a) (x - a) w ∧
      0 < det3 (c - b) (x - b) w ∧ 0 < det3 (a - c) (x - c) w)

/-- `V` has a *first-order passage*: A nonzero view `w` and a motion `(ω, τ)` with a `TiltCert` at
every point. -/
def HasFirstOrderPassage (V : Finset ℝ³) : Prop :=
  ∃ w ω τ : ℝ³, w ≠ 0 ∧ ∀ y ∈ V, TiltCert V w ω τ y

/-- **Converse of the unimodal criterion fails.**  There are seven points in `ℝ³`, all
exposed vertices of their convex hull, four of them spanning a quadrilateral face (the other
three strictly below its plane), which have a first-order passage but no unimodal view. -/
def ExistsFirstOrderPassageWithoutUnimodalView : Prop :=
  ∃ x : Fin 7 → ℝ³,
    (∀ i, ∃ c : ℝ³, ∀ j, j ≠ i → ⟪c, x j⟫ < ⟪c, x i⟫) ∧
    (∃ (n : ℝ³) (h : ℝ), n ≠ 0 ∧ (∀ i : Fin 7, i.val < 4 → ⟪n, x i⟫ = h) ∧
      (∀ i : Fin 7, 4 ≤ i.val → ⟪n, x i⟫ < h)) ∧
    HasFirstOrderPassage (univ.image x) ∧
    ¬ HasUnimodalView x

/-!
## Depth at every metric

Results about metrics use coordinate vectors `Fin 3 → ℝ`, on which matrices act directly.
-/

section MetricUniform

open Matrix

/-- The depth of `x` along the view `v` in the metric `G`, written as the functional `G v` applied
to `x`. -/
def depth (G : Matrix (Fin 3) (Fin 3) ℝ) (v x : Fin 3 → ℝ) : ℝ := (G *ᵥ v) ⬝ᵥ x

/-- `det3` for coordinate vectors. -/
def tripleProduct (a b c : Fin 3 → ℝ) : ℝ :=
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
    (a 0 * b 1 - a 1 * b 0) * c 2

/-- Four reals, read cyclically, are *two-peaked*: Both entries of one diagonal are strictly above
both entries of the other. Unlike `IsCyclicTwoPeaked`, this allows a tie within a diagonal. -/
def TwoCyclicPeaks4 (z : ZMod 4 → ℝ) : Prop :=
  max (z 1) (z 3) < min (z 0) (z 2) ∨ max (z 0) (z 2) < min (z 1) (z 3)

/-- The cycle `x` is a strictly convex polygon in a plane with normal `n`, with its corners in
counterclockwise order as seen from the tip of `n`. -/
def IsStrictConvexPlanarCycle {k : ℕ} [NeZero k] (x : ZMod k → Fin 3 → ℝ) (n : Fin 3 → ℝ) :
    Prop :=
  (∀ i, n ⬝ᵥ x i = n ⬝ᵥ x 0) ∧
    ∀ i m : ZMod k, m ≠ i → m ≠ i + 1 → 0 < tripleProduct (x (i + 1) - x i) (x m - x i) n

/-- **Any depth functional occurs (Theorem F, easy half).** The only thing a metric forces on the
depths at a view `v` is that `v` itself has positive depth: Every linear functional positive on `v`
is the depth functional of some metric. -/
def ExistsMetricWithPrescribedDepth : Prop :=
  ∀ v l : Fin 3 → ℝ, 0 < l ⬝ᵥ v →
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ G *ᵥ v = l

/-- **Four non-coplanar points are two-peaked at some metric (Theorem U, four points).** This holds
at every view and in every cyclic order, so no view with such a rim is unimodal at every metric. Two
peaks, not rigidity, which is stronger. `TwoPeakedRimOpenSetOfMetrics` is the version for rims of
any length. -/
def TwoPeakedDepthsAtSomeMetric : Prop :=
  ∀ (x : ZMod 4 → Fin 3 → ℝ) (v : Fin 3 → ℝ),
    LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0, x 3 - x 0] → v ≠ 0 →
      ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧
        TwoCyclicPeaks4 (fun i => depth G v (x i)) ∧
        ¬ IsCyclicUnimodal (fun i => depth G v (x i))

/-- **Coplanar rims are unimodal at every metric (Theorem C, depth part).** A plane meets the
boundary of a convex polygon in at most two points, so any linear functional with distinct values on
the corners goes up once and down once. The depth functional at any metric is such a functional. -/
def CoplanarRimDepthUnimodal : Prop :=
  ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ (x : ZMod k → Fin 3 → ℝ) (n : Fin 3 → ℝ),
    IsStrictConvexPlanarCycle x n → ∀ l : Fin 3 → ℝ,
      Function.Injective (fun i => l ⬝ᵥ x i) → IsCyclicUnimodal (fun i => l ⬝ᵥ x i)

/-- **A planar convex quadrilateral is never two-peaked.** The contrast to
`TwoPeakedDepthsAtSomeMetric`. The two diagonals cross, so no linear functional puts one strictly
above the other, even if ties are allowed. -/
def CoplanarConvexQuadrilateralNeverTwoPeaked : Prop :=
  ∀ (x : ZMod 4 → Fin 3 → ℝ) (n : Fin 3 → ℝ),
    IsStrictConvexPlanarCycle x n → ∀ l : Fin 3 → ℝ, ¬ TwoCyclicPeaks4 (fun i => l ⬝ᵥ x i)

end MetricUniform

/-! ## Rim shape against first-order freedom -/

section TetrahedronViews

/-- `StrictRim` for a family indexed by any `Fin n`. -/
def StrictRimN {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (u : ℝ³) (lab : ZMod k → Fin n) : Prop :=
  ∀ (m : Fin n) (i : ZMod k), m ≠ lab i → m ≠ lab (i + 1) →
    0 < det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u

/-- Distinct reals, read cyclically, with exactly two local maxima (hence exactly two local minima).
For `k = 4` this is `TwoCyclicPeaks4` for distinct entries. -/
def IsCyclicTwoPeaked {k : ℕ} [NeZero k] (z : ZMod k → ℝ) : Prop :=
  Function.Injective z ∧
    (Finset.univ.filter (fun i : ZMod k => z (i - 1) < z i ∧ z (i + 1) < z i)).card = 2

/-- The view `w` of `V` is *free*: Some motion has a `TiltCert` at every point, as in
`HasFirstOrderPassage`. A view is *rigid* if it is not free. -/
def FreeAt (V : Finset ℝ³) (w : ℝ³) : Prop :=
  ∃ ω τ : ℝ³, ∀ y ∈ V, TiltCert V w ω τ y

/-- **Rim shape and first-order freedom are independent at a single view.** One tetrahedron has
three views with four-corner rims: unimodal and rigid, two-peaked and free, two-peaked and rigid. So
a unimodal rim alone does not make a view free (that also needs no horizontal double normal), and a
free view need not be unimodal. -/
def ExistsTetrahedronViewsIndependent : Prop :=
  ∃ x : Fin 4 → ℝ³, det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 ∧
    ∃ wa wb wc : ℝ³,
      (∃ lab : ZMod 4 → Fin 4, Function.Injective lab ∧ StrictRimN x wa lab ∧
          IsCyclicUnimodal (fun i => ⟪x (lab i), wa⟫)) ∧
        ¬ FreeAt (univ.image x) wa ∧
      (∃ lab : ZMod 4 → Fin 4, Function.Injective lab ∧ StrictRimN x wb lab ∧
          IsCyclicTwoPeaked (fun i => ⟪x (lab i), wb⟫)) ∧
        FreeAt (univ.image x) wb ∧
      (∃ lab : ZMod 4 → Fin 4, Function.Injective lab ∧ StrictRimN x wc lab ∧
          IsCyclicTwoPeaked (fun i => ⟪x (lab i), wc⟫)) ∧
        ¬ FreeAt (univ.image x) wc

/-- **First-order freedom depends on the metric; the combinatorics does not.** Same tetrahedron,
same affine view, same rim, same depth order, two metrics: free in one, rigid in the other. So
freedom at a two-peaked rim is not combinatorial. The statement moves the points rather than the
metric: `A` carries `x` and `v` to the same shape seen in the metric `G = AᵀA`. -/
def ExistsMetricChangingFreedom : Prop :=
  ∃ (x : Fin 4 → ℝ³) (v : ℝ³) (lab : ZMod 4 → Fin 4) (A : Matrix (Fin 3) (Fin 3) ℝ),
    det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 ∧ 0 < A.det ∧
    Function.Injective lab ∧
    StrictRimN x v lab ∧
    StrictRimN (fun i => Matrix.toEuclideanLin A (x i)) (Matrix.toEuclideanLin A v) lab ∧
    IsCyclicTwoPeaked (fun i => ⟪x (lab i), v⟫) ∧
    IsCyclicTwoPeaked
      (fun i => ⟪Matrix.toEuclideanLin A (x (lab i)), Matrix.toEuclideanLin A v⟫) ∧
    (∀ i j : ZMod 4, ⟪x (lab i), v⟫ < ⟪x (lab j), v⟫ ↔
      ⟪Matrix.toEuclideanLin A (x (lab i)), Matrix.toEuclideanLin A v⟫ <
        ⟪Matrix.toEuclideanLin A (x (lab j)), Matrix.toEuclideanLin A v⟫) ∧
    FreeAt (univ.image x) v ∧
    ¬ FreeAt (univ.image (fun i => Matrix.toEuclideanLin A (x i))) (Matrix.toEuclideanLin A v)

end TetrahedronViews

/-! ## The chirotope -/

section Chirotope

open Matrix

/-- Two labeled 5-point configurations have the same *chirotope*: Every 4-point determinant has the
same sign in both. -/
def SameChirotope (x y : Fin 5 → Fin 3 → ℝ) : Prop :=
  ∀ i j k l : Fin 5,
    SignType.sign (tripleProduct (x j - x i) (x k - x i) (x l - x i)) =
      SignType.sign (tripleProduct (y j - y i) (y k - y i) (y l - y i))

/-- No four of the five points are coplanar. -/
def ChirotopeGeneric (x : Fin 5 → Fin 3 → ℝ) : Prop :=
  ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    tripleProduct (x j - x i) (x k - x i) (x l - x i) ≠ 0

/-- The directed pair `(a, b)` is a side of the shadow of `p` along `u`: All other points lie
strictly to its left. Used with `u` the direction from point `3` to point `4`, so point `4` is
exempt, since it projects onto point `3`. -/
def IsShadowSide (p : Fin 5 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (a b : Fin 5) : Prop :=
  ∀ m : Fin 5, m ≠ a → m ≠ b → m ≠ 4 → 0 < tripleProduct (p b - p a) (p m - p a) u

/-- **The chirotope does not determine the silhouette.** Two generic 5-point configurations with the
same chirotope can have different shadows along the line through the same two of their points. That
direction depends on 5-point determinants such as `det(b - a, d - c, e - c)`, which the chirotope
does not record, so a certificate at such a view cannot depend on the chirotope alone. -/
def ChirotopeDoesNotDetermineSilhouette : Prop :=
  ∃ x y : Fin 5 → Fin 3 → ℝ, ChirotopeGeneric x ∧ ChirotopeGeneric y ∧ SameChirotope x y ∧
    ∃ a b : Fin 5, a ≠ 4 ∧ b ≠ 4 ∧ a ≠ b ∧
      IsShadowSide x (x 4 - x 3) a b ∧ ¬ IsShadowSide y (y 4 - y 3) a b

end Chirotope

/-! ## Arrangements of great circles -/

section ArrangementVertices

open Matrix

/-- **Arrangement vertices suffice.** Finitely many linear forms in the view cut the sphere of views
along great circles. If some view makes all the forms positive, then a vertex of this arrangement,
with a small tilt to break its ties, does too. So a search for a cell defined by the signs of linear
forms need only try arrangement vertices. Conditions of the opposite sign are handled by negating
the form. The two independent forms are what make a vertex exist, and a nonempty chamber does not supply them (see `ChamberNeedsRank`). -/
def ArrangementVerticesSuffice : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    (∃ i j, LinearIndependent ℝ ![l i, l j]) →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      ∀ k, 0 < l k ⬝ᵥ u₀ ∨ (l k ⬝ᵥ u₀ = 0 ∧ 0 < l k ⬝ᵥ d)

/-- **Arrangement vertices suffice (spanning forms).** `ArrangementVerticesSuffice` for forms that
span the dual of `ℝ³`. Spanning forms contain an independent pair, so this is a special case. -/
def ArrangementVerticesSufficeSpan : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    Submodule.span ℝ (Set.range l) = ⊤ →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      ∀ k, 0 < l k ⬝ᵥ u₀ ∨ (l k ⬝ᵥ u₀ = 0 ∧ 0 < l k ⬝ᵥ d)

/-- **Arrangement vertices suffice (explicit tilt).** `ArrangementVerticesSuffice` with its
lexicographic conclusion written out: `u₀ + ε • d` makes all the forms positive for every small
`ε > 0`. -/
def ArrangementVerticesSufficeLex : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    (∃ i j, LinearIndependent ℝ ![l i, l j]) →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ k, 0 < l k ⬝ᵥ (u₀ + ε • d))

/-- **The independent pair is not automatic.** A nonempty family of forms can have a nonempty
chamber without containing two independent forms (one form, for instance), so the rank hypothesis
of `ArrangementVerticesSuffice` is a real condition and not a consequence of the chamber being
nonempty. -/
def ChamberNeedsRank : Prop :=
  ∃ (n : ℕ) (l : Fin n → Fin 3 → ℝ), 0 < n ∧
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) ∧
    ¬ ∃ i j, LinearIndependent ℝ ![l i, l j]

end ArrangementVertices

/-! ## Boxes -/

section Box

/-- The sign of coordinate `j` at corner `i` of a box: `1` exactly when bit `j` of `i` is set. -/
noncomputable def boxSign (j : ℕ) (i : Fin 8) : ℝ := if i.val / 2 ^ j % 2 = 1 then 1 else -1

/-- The eight corners of the box with half-sides `a`, `b`, `c`. -/
noncomputable def boxPts (a b c : ℝ) : Fin 8 → ℝ³ :=
  fun i => !₂[boxSign 0 i * a, boxSign 1 i * b, boxSign 2 i * c]

/-- **Rectangular boxes have no unimodal view.** At a generic view the six rim corners alternate
high and low. The cube is Rupert, so the unimodal criterion misses even the classical example.
Written out in full because `HasUnimodalView` is for seven points. -/
def BoxesHaveNoUnimodalView : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∀ (u : ℝ³) (k : ℕ) (_ : NeZero k) (lab : ZMod k → Fin 8),
    3 ≤ k → Function.Injective lab → StrictRimN (boxPts a b c) u lab →
      ¬ IsCyclicUnimodal (fun i => ⟪boxPts a b c (lab i), u⟫)

end Box

/-!
## Free views that are not unimodal

Two criteria for freedom at a single view that allow any number of peaks.
-/

section DepthSeparated

/-- The point at the depth of the corner `c` on the line through the edge `a`. Its chord to `c` is
horizontal. -/
noncomputable def levelPoint {k : ℕ} (X : ZMod k → ℝ³) (w : ℝ³) (a c : ZMod k) : ℝ³ :=
  X a + (⟪X c - X a, w⟫ / ⟪X (a + 1) - X a, w⟫) • (X (a + 1) - X a)

/-- Every point off the rim `lab` lies strictly inside a projected triangle of points, as `TiltCert`
asks of a hidden point. Only a hidden point on the boundary of every such triangle fails this, a
special position. -/
def HiddenInTriangles {n k : ℕ} (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n) : Prop :=
  ∀ m, (∀ i, m ≠ lab i) → ∃ p ∈ Finset.univ.image x, ∃ q ∈ Finset.univ.image x, ∃ r ∈ Finset.univ.image x,
    0 < det3 (q - p) (r - p) w ∧ 0 < det3 (q - p) (x m - p) w ∧
    0 < det3 (r - q) (x m - q) w ∧ 0 < det3 (p - r) (x m - r) w

/-- (Edge `a`, corner `c`) is a *split antipodal level pair* of the cycle `X` at the view `w`: `c`
is the unique corner farthest across from the edge `a`, so the support lines at the two are
parallel, and the level of `c` splits the rim. The corners on the arc from `c` to `a` lie on one
side of that level, and those on the arc from `a + 1` back to `c` on the other. This is
`Minimality.IsDepthSeparatedPair`, without a frame and with a strict antipode. -/
def IsDepthSeparatedAt {k : ℕ} (X : ZMod k → ℝ³) (w : ℝ³) (a c : ZMod k) : Prop :=
  (∀ i, i ≠ c → det3 (X (a + 1) - X a) w (X c) < det3 (X (a + 1) - X a) w (X i)) ∧
    (((∀ s : ℕ, 0 < s → s ≤ (a - c).val → ⟪X c, w⟫ < ⟪X (c + s), w⟫) ∧
        ∀ s : ℕ, (a - c).val < s → s < k → ⟪X (c + s), w⟫ < ⟪X c, w⟫) ∨
      ((∀ s : ℕ, 0 < s → s ≤ (a - c).val → ⟪X (c + s), w⟫ < ⟪X c, w⟫) ∧
        ∀ s : ℕ, (a - c).val < s → s < k → ⟪X c, w⟫ < ⟪X (c + s), w⟫))

/-- **Depth-separated views are free (Theorem 8.10).** A rim can have any number of peaks: The view
is free as soon as an edge and its antipodal corner split the rim by depth and the horizontal chord
between them is not a double normal. On a unimodal rim every level splits the rim like this. The
version in a frame is `Minimality.exists_tiltCert_of_depthSeparated`. -/
def DepthSeparatedViewIsFree : Prop :=
  ∀ (n k : ℕ) [NeZero k] (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n) (a c : ZMod k),
    3 ≤ k → Function.Injective lab → StrictRimN x w lab → HiddenInTriangles x w lab →
    IsDepthSeparatedAt (fun i => x (lab i)) w a c →
    ⟪levelPoint (fun i => x (lab i)) w a c - x (lab c), x (lab (a + 1)) - x (lab a)⟫ ≠ 0 →
    FreeAt (Finset.univ.image x) w

/-- The spin part of a row of the Edge-Plane Lemma, for the end `X j` of the edge `i`: The rotation
about the vertical through `X a`, corrected so that the edge `a` keeps its line. -/
noncomputable def edgePlaneSpin {k : ℕ} (X : ZMod k → ℝ³) (w : ℝ³) (a i j : ZMod k) : ℝ :=
  det3 (X (i + 1) - X i) (cross w (X j - X a)) w +
    (⟪X j - X a, w⟫ / ⟪X (a + 1) - X a, w⟫) *
      det3 (X (i + 1) - X i) (cross (X (a + 1) - X a) w) w

/-- **Edge-Plane Lemma.** One way to show that a view is free is to turn about an axis in the plane
through a rim edge `a` normal to its support plane. Such motions have three parameters `(α, μ, s)`,
and the condition at each other edge asks the line `ρ = α + μ z` to separate two point sets in a
plane. If some choice of parameters meets all these conditions, the view is free. -/
def EdgePlaneFreedom : Prop :=
  ∀ (n k : ℕ) [NeZero k], 3 ≤ k → ∀ (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n),
    Function.Injective lab → StrictRimN x w lab → HiddenInTriangles x w lab →
    ∀ (a : ZMod k) (s α μ : ℝ), ⟪x (lab (a + 1)) - x (lab a), w⟫ ≠ 0 →
    (∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) →
      0 < (α + μ * ⟪x (lab j) - x (lab a), w⟫) *
          det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w +
        s * edgePlaneSpin (fun i => x (lab i)) w a i j) →
    FreeAt (Finset.univ.image x) w

end DepthSeparated

/-! ## Limit rows -/

section LimitRows

/-- The row of the corner `X i` of the cycle `X` at the view `w` toward `X (i + 1)`, as a linear
form in the motion `(ω, τ)`: The velocity inequality of `TiltCert` for that side. -/
noncomputable def cornerRowNext {k : ℕ} [NeZero k] (X : ZMod k → ℝ³) (w ω τ : ℝ³) (i : ZMod k) : ℝ :=
  det3 (X (i + 1) - X i) (cross ω (X i) + τ) w

/-- The row of the corner `X i` toward `X (i - 1)`: The velocity inequality of `TiltCert` for that
side. -/
noncomputable def cornerRowPrev {k : ℕ} [NeZero k] (X : ZMod k → ℝ³) (w ω τ : ℝ³) (i : ZMod k) : ℝ :=
  det3 (X i - X (i - 1)) (cross ω (X i) + τ) w

/-- The `2k` corner rows of the cycle `X` at `w` are *rigid*, by a Farkas certificate: Nonnegative
weights, not all zero, whose combination vanishes for every motion. No motion then makes all the
rows positive. -/
def LimitRowsRigid {k : ℕ} [NeZero k] (X : ZMod k → ℝ³) (w : ℝ³) : Prop :=
  ∃ p q : ZMod k → ℝ, (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧ (∃ i, 0 < p i ∨ 0 < q i) ∧
    ∀ ω τ : ℝ³, ∑ i, (p i * cornerRowNext X w ω τ i + q i * cornerRowPrev X w ω τ i) = 0

/-- **Limit rows can undercount.** Take a tetrahedron, a view `u` parallel to a face, and the rim of
the nearby tilted views `u + ε d`. Its corner rows evaluated at `u` itself, the *limit rows*, can be
rigid while every tilted view is free. So rigidity of the limiting first-order problem does not
imply rigidity of the nearby views. -/
def ExistsLimitRowsUndercount : Prop :=
  ∃ (x : Fin 4 → ℝ³) (lab : ZMod 3 → Fin 4) (u d : ℝ³) (ε₀ : ℝ),
    0 < ε₀ ∧ det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 ∧
    Function.Injective lab ∧
    (∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      det3 (x b - x a) (x c - x a) u = 0 ∧ det3 (x b - x a) (x c - x a) d ≠ 0) ∧
    LimitRowsRigid (fun i => x (lab i)) u ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      StrictRimN x (u + ε • d) lab ∧ HiddenInTriangles x (u + ε • d) lab ∧
        FreeAt (Finset.univ.image x) (u + ε • d)

end LimitRows

/-! ## Metric identities and a sequence lemma -/

section Identities

open Matrix in
/-- **HDN equation.** Take a rim side `a b` and a further point `c`, and let `y` be the point of the
line `a b` at the depth of `c`. The chord from `y` to `c` is horizontal, and it is `G`-perpendicular
to the side exactly when `(u × e)ᵀ adj(G) (w × e)` vanishes, where `e = b - a` and `w = c - a`. So
at a fixed view the HDN condition is linear in `adj(G)`. -/
def HdnEquation : Prop :=
  ∀ (G : Matrix (Fin 3) (Fin 3) ℝ), G.PosDef → ∀ (a b c u : Fin 3 → ℝ) (lam : ℝ),
    u ⬝ᵥ G *ᵥ a ≠ u ⬝ᵥ G *ᵥ b →
    lam * (u ⬝ᵥ G *ᵥ (b - a)) = u ⬝ᵥ G *ᵥ (c - a) →
      (u ⬝ᵥ G *ᵥ (b - a)) * ((a + lam • (b - a) - c) ⬝ᵥ G *ᵥ (b - a)) =
          (u ⬝ᵥ G *ᵥ (c - a)) * ((b - a) ⬝ᵥ G *ᵥ (b - a)) -
            (u ⬝ᵥ G *ᵥ (b - a)) * ((c - a) ⬝ᵥ G *ᵥ (b - a)) ∧
      (u ⬝ᵥ G *ᵥ (c - a)) * ((b - a) ⬝ᵥ G *ᵥ (b - a)) -
            (u ⬝ᵥ G *ᵥ (b - a)) * ((c - a) ⬝ᵥ G *ᵥ (b - a)) =
          crossProduct u (b - a) ⬝ᵥ G.adjugate *ᵥ crossProduct (c - a) (b - a)

open Matrix in
/-- **Single-view Farkas.** A pattern of depth inequalities `z h ≥ z l` is impossible at the view
`r`, at every metric, when `-r` is a nonnegative combination of the differences `P h - P l`: The
pattern would give `-r` nonnegative depth, while `r` has positive depth. Only this direction is
stated. -/
def SingleViewFarkas : Prop :=
  ∀ {ι : Type} (P : ι → Fin 3 → ℝ) (p : Finset (ι × ι)) (r : Fin 3 → ℝ), r ≠ 0 →
    (∃ c : ι × ι → ℝ, (∀ q ∈ p, 0 ≤ c q) ∧
        -r = ∑ q ∈ p, c q • (P q.1 - P q.2)) →
      ¬ ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧
          ∀ q ∈ p, P q.2 ⬝ᵥ G *ᵥ r ≤ P q.1 ⬝ᵥ G *ᵥ r

open Matrix in
/-- **Circle reduction, identity part.** At any view, the depths of vectors `r` in the plane `n^⊥`
see a metric `G` only through two things: its restriction to that plane, and one vector `g = d - m`
in the plane. Here `d` is the `G`-normal of the plane and `m` a fixed reference vector, both scaled
to pair to `1` with `n`. -/
def CircleReduction : Prop :=
  ∀ (G : Matrix (Fin 3) (Fin 3) ℝ) (n d m v r : Fin 3 → ℝ), G.PosDef → n ≠ 0 →
    G *ᵥ d = n → n ⬝ᵥ d = 1 → n ⬝ᵥ m = 1 → n ⬝ᵥ r = 0 →
      r ⬝ᵥ G *ᵥ v = r ⬝ᵥ G *ᵥ (v - (n ⬝ᵥ v) • m) - (n ⬝ᵥ v) * (r ⬝ᵥ G *ᵥ (d - m))

open Matrix in
/-- **Circle reduction, existence part.** The two pieces of `CircleReduction` are independent: Every
metric on the plane `n^⊥` and every vector `g` in the plane come from one positive definite `G`. -/
def CircleReductionExists : Prop :=
  ∀ (Y : Matrix (Fin 3) (Fin 3) ℝ) (n m g : Fin 3 → ℝ),
    Y.IsSymm → n ⬝ᵥ m = 1 → n ⬝ᵥ g = 0 →
    (∀ r, n ⬝ᵥ r = 0 → r ≠ 0 → 0 < r ⬝ᵥ Y *ᵥ r) →
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ G *ᵥ (m + g) = n ∧
      ∀ r s, n ⬝ᵥ r = 0 → n ⬝ᵥ s = 0 → r ⬝ᵥ G *ᵥ s = r ⬝ᵥ Y *ᵥ s

/-- **Merge lemma.** Move along a circle of views, so that rim depths are affine in the parameter
`λ`, until two adjacent corners cross in depth at `λ₀`. If the rim with those two corners merged
into one is unimodal at the crossing, then the rim is unimodal just before or just after it. The
adjacent pair is normalized to `0, 1`: Entry `j` merges to entry `j - 1` in natural subtraction, so
`0` and `1` both go to `0`. -/
def MergeLemma : Prop :=
  ∀ (n : ℕ) (α β : ZMod (n + 2) → ℝ) (lam0 : ℝ) (m : ZMod (n + 1) → ℝ),
    β 0 ≠ β 1 → (∀ j, α j + β j * lam0 = m ((j.val - 1 : ℕ) : ZMod (n + 1))) →
    IsCyclicUnimodal m →
    ∃ ε > 0,
      (∀ lam, lam0 < lam → lam < lam0 + ε → IsCyclicUnimodal (fun j => α j + β j * lam)) ∨
      (∀ lam, lam0 - ε < lam → lam < lam0 → IsCyclicUnimodal (fun j => α j + β j * lam))

end Identities

/-!
## Stability of the Rupert property

A passage survives small changes of the hull, at a rate given by its clearance.
-/

section Stable

/-- `W` has a passage with *clearance* `δ`: A closed `δ`-ball about each point of the inner shadow
lies in the outer shadow. -/
def HasClearance (W : Finset ℝ³) (δ : ℝ) : Prop :=
  ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ p ∈ convexHull ℝ (W : Set ℝ³),
    Metric.closedBall (inner_offset + proj_xy (inner_rotation.toEuclideanLin p)) δ ⊆
      { proj_xy (outer_rotation.toEuclideanLin q) | q ∈ convexHull ℝ (W : Set ℝ³) }

/-- **Clearance is stable.** A passage of `W` with clearance `δ` gives a passage of any `V` that
differs from `W` by less than `δ`, where the difference is the sum of the two one-sided distances
between the point sets and the hulls. -/
def ClearanceStable : Prop :=
  ∀ (V W : Finset ℝ³) (δ ε₁ ε₂ : ℝ), HasClearance W δ →
    (∀ v ∈ V, ∃ q ∈ convexHull ℝ (W : Set ℝ³), dist v q ≤ ε₁) →
    (∀ w ∈ W, ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist w q ≤ ε₂) →
    ε₁ + ε₂ < δ → IsRupert V

/-- **A Rupert passage has positive clearance.** The inner shadow is compact and lies in the open
interior of the outer shadow. -/
def RupertHasClearance : Prop :=
  ∀ W : Finset ℝ³, IsRupert W → ∃ δ > 0, HasClearance W δ

/-- **Rupert near few points.** Every finite set Hausdorff-close to a set of at most six points is
Rupert, whatever its size, unless those points are close to collinear. The distance `ε` depends only
on `r`, a lower bound on twice the area of a triangle of `W`, for `W` in the unit ball. -/
def RupertNearFewPoints : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ V W : Finset ℝ³, W.card ≤ 6 → (∀ w ∈ W, ‖w‖ ≤ 1) →
    (∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, r ≤ ‖cross (b - a) (c - a)‖) →
    (∀ v ∈ V, ∃ q ∈ convexHull ℝ (W : Set ℝ³), dist v q ≤ ε) →
    (∀ w ∈ W, ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist w q ≤ ε) → IsRupert V

/-- **Close vertices make a 7-vertex polytope Rupert.** Merging two nearly equal vertices leaves at
most six points, so `RupertNearFewPoints` applies. Hence a 7-vertex Nopert in the unit ball that
contains a triangle of area at least `r / 2` has all its vertices at least `ε(r)` apart. The bound
comes from compactness and is not explicit. -/
def CloseVerticesRupert : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ V : Finset ℝ³, V.card ≤ 7 → (∀ v ∈ V, ‖v‖ ≤ 1) →
    (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, r ≤ ‖cross (b - a) (c - a)‖) →
    (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ dist x y < ε) → IsRupert V

/-- `L` *passes through* `W`: Some pose puts the shadow of `conv L` inside the interior of a shadow
of `conv W`. `IsRupert` is the case `L = W`. -/
def PassesThrough (L W : Finset ℝ³) : Prop :=
  ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  let inner_shadow :=
    { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (L : Set ℝ³) }
  let outer_shadow :=
    { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³) }
  inner_shadow ⊆ interior outer_shadow

/-- **Sandwich.** If `conv W ⊆ conv K ⊆ conv L` and `L` passes through `W`, then `K` is Rupert. The
same pose works, since `K` has a smaller inner shadow than `L` and a larger outer shadow than `W`.
-/
def RupertSandwich : Prop :=
  ∀ W K L : Finset ℝ³,
    convexHull ℝ (W : Set ℝ³) ⊆ convexHull ℝ (K : Set ℝ³) →
    convexHull ℝ (K : Set ℝ³) ⊆ convexHull ℝ (L : Set ℝ³) →
    PassesThrough L W → IsRupert K

/-- **Cylinder extension.** A passage of `K₀` through itself survives adding any point `y` that, in
the inner pose, still projects into the interior of the outer shadow. The inner shadow grows only by
its hull with that point, and the outer shadow does not shrink. -/
def CylinderExtension : Prop :=
  ∀ (K₀ : Finset ℝ³) (Ri Ro : Matrix (Fin 3) (Fin 3) ℝ),
    Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ o : EuclideanSpace ℝ (Fin 2),
    { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ (K₀ : Set ℝ³) } ⊆
      interior { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K₀ : Set ℝ³) } →
    ∀ y : ℝ³,
      o + proj_xy (Ri.toEuclideanLin y) ∈
        interior { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K₀ : Set ℝ³) } →
      IsRupert (insert y K₀)

end Stable

/-!
## Pairs of tests at every metric

A *test* is a rim with its view, and it *fails* at a metric if its depths there are not unimodal. A
single non-coplanar test fails at some metric (Theorem U), but two tests can cover all metrics
between them. These results say when.
-/

section TestPairs

open Matrix

/-- The depth functionals at which a test with view `u` fails with the pattern `W`, where `W` is the
set of differences that the pattern makes positive. A depth functional is also positive on its own
view. -/
def FailCone (W : Set (Fin 3 → ℝ)) (u : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {φ | 0 < φ ⬝ᵥ u ∧ ∀ w ∈ W, 0 < φ ⬝ᵥ w}

/-- **Invisibility gives a sign (Lemma V (a)).** The pattern `W` is *invisible* along `v` if no
functional of its fail cone vanishes at `v`. Then `v` has one sign on the whole fail cone, which is
convex. -/
def InvisibilitySign : Prop :=
  ∀ (W : Set (Fin 3 → ℝ)) (u v : Fin 3 → ℝ), (∀ φ ∈ FailCone W u, φ ⬝ᵥ v ≠ 0) →
    ∀ φ₁ ∈ FailCone W u, ∀ φ₂ ∈ FailCone W u, 0 < (φ₁ ⬝ᵥ v) * (φ₂ ⬝ᵥ v)

/-- **Two invisible failures exclude each other (Lemma V (b)).** Suppose the pattern of each test
is invisible along the view of the other. If one functional of each fail cone is chosen and they
give opposite signs on the other test's view, then at no metric do both tests fail. By invisibility
the chosen functionals speak for their whole cones. For all views with a given outline, see
`TwoOutlinesWithOppositeTurnsAreLocallyRupert`. -/
def InvisibilitySignPair : Prop :=
  ∀ (W₁ W₂ : Set (Fin 3 → ℝ)) (u₁ u₂ : Fin 3 → ℝ),
    (∀ φ ∈ FailCone W₁ u₁, φ ⬝ᵥ u₂ ≠ 0) →
    (∀ φ ∈ FailCone W₂ u₂, φ ⬝ᵥ u₁ ≠ 0) →
    ∀ φ₁ ∈ FailCone W₁ u₁, ∀ φ₂ ∈ FailCone W₂ u₂,
      SignType.sign (φ₁ ⬝ᵥ u₂) ≠ SignType.sign (φ₂ ⬝ᵥ u₁) →
    ∀ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef →
      ¬ (G *ᵥ u₁ ∈ FailCone W₁ u₁ ∧ G *ᵥ u₂ ∈ FailCone W₂ u₂)

/-- **A rim edge parallel to the view (Corollary V1 (i)).** If the pattern contains an edge parallel
to `v`, it is invisible along `v`, and the sign of `v` on the fail cone is the sign of `c`, where
the edge is `c • v`. -/
def InvisibilityEdge : Prop :=
  ∀ (W : Set (Fin 3 → ℝ)) (u v e : Fin 3 → ℝ) (c : ℝ), e ∈ W → e = c • v →
    ∀ φ ∈ FailCone W u, 0 < c * (φ ⬝ᵥ v)

/-- **A middle corner on a flat triple (Corollary V1 (ii)).** Let the projection of `x` along `v`
lie between those of `y` and `z`, with `κ v` the offset of `x` from the segment. If `x` is a strict
local maximum of the pattern between `y` and `z`, then `v` has the sign of `κ` on the fail cone. If
it is a strict local minimum, the opposite sign. -/
def InvisibilityFlat : Prop :=
  ∀ (W : Set (Fin 3 → ℝ)) (u v x y z : Fin 3 → ℝ) (t κ : ℝ), 0 ≤ t → t ≤ 1 →
    x - ((1 - t) • y + t • z) = κ • v →
    ((x - y ∈ W ∧ x - z ∈ W → ∀ φ ∈ FailCone W u, 0 < κ * (φ ⬝ᵥ v)) ∧
     (y - x ∈ W ∧ z - x ∈ W → ∀ φ ∈ FailCone W u, κ * (φ ⬝ᵥ v) < 0))

/-- **Two interior far corners are never metric-free (Lemma E′).** Four consecutive non-coplanar
points of a cycle, with diagonals not parallel in the shadow, already let some metric put two peaks
on the whole cycle, however long. In the application the cycle is a *closing* of an edge view: the
apex followed by the far corners. So such a closing is not unimodal at every metric. Here
"metric-free" means unimodal at every metric, not `FreeAt`, and the conclusion is two peaks, not
rigidity. Only one closing is treated, not both at once. -/
def TwoInteriorCornersNeverMetricFree : Prop :=
  ∀ {k : ℕ} [NeZero k], 4 ≤ k → ∀ (p : ZMod k → Fin 3 → ℝ) (u : Fin 3 → ℝ) (i : ZMod k),
    Function.Injective p →
    tripleProduct (p (i + 1) - p i) (p (i + 2) - p i) (p (i + 3) - p i) ≠ 0 →
    tripleProduct (p (i + 2) - p i) (p (i + 3) - p (i + 1)) u ≠ 0 →
      ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧
        Function.Injective (fun j => (G *ᵥ u) ⬝ᵥ p j) ∧
        2 ≤ (Finset.univ.filter (fun j : ZMod k =>
          (G *ᵥ u) ⬝ᵥ p (j - 1) < (G *ᵥ u) ⬝ᵥ p j ∧
          (G *ᵥ u) ⬝ᵥ p (j + 1) < (G *ᵥ u) ⬝ᵥ p j)).card

end TestPairs

/-!
## Core criteria

The basic criteria in the vocabulary of this file, proved in `ProofOfMinimalityExtra.lean` from the
repository's theorems.
-/

section Core

/-- **Unimodal view criterion (Theorem 7.3).** Seven points with a unimodal view are Rupert. There
is no condition on horizontal double normals: One can make that view rigid, but the points are still
Rupert. `ExistsFirstOrderPassageWithoutUnimodalView` shows that the converse fails. -/
def UnimodalViewIsRupert : Prop :=
  ∀ x : Fin 7 → ℝ³, HasUnimodalView x → IsRupert (Finset.univ.image x)

/-- **Coplanar silhouette theorem (Theorem 5).** If a planar, non-collinear subset `W` of `V` has,
along some direction `u` out of its plane, all the other points projecting into the relative
interior of `conv W`, then `V` is Rupert. The hypotheses are affine, so this covers all linear
images of a shape at once. -/
def CoplanarSilhouetteIsRupert : Prop :=
  ∀ (V W : Finset ℝ³) (u : ℝ³), W ⊆ V → ¬ Collinear ℝ (W : Set ℝ³) →
    Coplanar ℝ (W : Set ℝ³) → u ∉ (affineSpan ℝ (W : Set ℝ³)).direction →
    (∀ v ∈ V, v ∉ W → ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ (W : Set ℝ³))) →
    IsRupert V

/-- **Triangle shadow.** Theorem 5 when `W` is a triangle: If some shadow is a triangle of three
points of `V`, with all the others strictly inside, then `V` is Rupert. -/
def TriangleShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (a b c u : ℝ³), a ∈ V → b ∈ V → c ∈ V →
    AffineIndependent ℝ ![a, b, c] →
    u ∉ (affineSpan ℝ ({a, b, c} : Set ℝ³)).direction →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c →
      ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ ({a, b, c} : Set ℝ³))) →
    IsRupert V

/-- The hypotheses of Theorem 5 (`CoplanarSilhouetteIsRupert`), bundled. -/
def CoplanarSilhouetteHyp (V W : Finset ℝ³) (u : ℝ³) : Prop :=
  W ⊆ V ∧ ¬ Collinear ℝ (W : Set ℝ³) ∧
    Coplanar ℝ (W : Set ℝ³) ∧ u ∉ (affineSpan ℝ (W : Set ℝ³)).direction ∧
    (∀ v ∈ V, v ∉ W → ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ (W : Set ℝ³)))

/-- The points of `V` over the corners of the shadow `π '' conv V`, where `π` is a linear map to the
plane whose kernel is the view direction. -/
def ShadowCorners (V : Finset ℝ³) (π : ℝ³ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Set ℝ³ :=
  {v | v ∈ V ∧ π v ∈ Set.extremePoints ℝ (π '' convexHull ℝ (V : Set ℝ³))}

/-- On a nonempty open set of views, the shadow is solid, the points over its corners are coplanar,
and every other point projects into the open shadow. For each view the projection `π` is any linear
map with kernel `ℝ u`. -/
def CoplanarShadowCorners (V : Finset ℝ³) : Prop :=
  ∃ U : Set ℝ³, IsOpen U ∧ U.Nonempty ∧ (0 : ℝ³) ∉ U ∧
    ∀ u ∈ U, ∀ π : ℝ³ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2), LinearMap.ker π = Submodule.span ℝ {u} →
      (interior (π '' convexHull ℝ (V : Set ℝ³))).Nonempty ∧
      Coplanar ℝ (ShadowCorners V π) ∧
      ∀ v ∈ V, π v ∉ Set.extremePoints ℝ (π '' convexHull ℝ (V : Set ℝ³)) →
        π v ∈ interior (π '' convexHull ℝ (V : Set ℝ³))

/-- **Theorem 5 is an open condition (Proposition 27.14, (i) ⇔ (ii)).** For points in convex
position, the hypotheses of Theorem 5 hold for some `W` and `u` exactly when `CoplanarShadowCorners`
holds. They look tied to one view, but they describe an open set of views. -/
def CoplanarSilhouetteIff : Prop :=
  ∀ V : Finset ℝ³, (∀ v ∈ V, v ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set ℝ³))) →
    ((∃ (W : Finset ℝ³) (u : ℝ³), CoplanarSilhouetteHyp V W u) ↔ CoplanarShadowCorners V)

end Core

/-! ## Robust unimodality -/

section RobustUnimodal

/-- A cyclic sequence, possibly with ties, is *robustly unimodal*: conditions (R1)–(R3), as in
`Minimality.IsRobustUnimodal`. Ties are allowed where they cannot create two peaks. -/
def IsRobustUnimodal {k : ℕ} (z : ZMod k → ℝ) : Prop :=
  (∀ (B : ZMod k) (a b c d : ℕ), a < b → b < c → c < d → d < k →
    ¬ (z (B + b) < z (B + a) ∧ z (B + b) < z (B + c) ∧ z (B + d) < z (B + a) ∧
      z (B + d) < z (B + c))) ∧
  (∀ i j l : ZMod k, i ≠ j → j ≠ l → i ≠ l → z i = z j → z j = z l → False) ∧
  (∀ (B : ZMod k) (a b c d : ℕ), a < b → b < c → c < d → d < k →
    z (B + b) = z (B + c) →
      ¬ (z (B + a) < z (B + b) ∧ z (B + c) < z (B + d)) ∧
      ¬ (z (B + b) < z (B + a) ∧ z (B + d) < z (B + c)))

/-- The cyclic sequence has no *weak alternation*: No four entries in cyclic order `a, b, c, d` have
`min (z a, z c) ≥ max (z b, z d)`. -/
def WeakAlternationFree {k : ℕ} (z : ZMod k → ℝ) : Prop :=
  ∀ (B : ZMod k) (b c d : ℕ), 0 < b → b < c → c < d → d < k →
    ¬ (z (B + b) ≤ z B ∧ z (B + b) ≤ z (B + c) ∧ z (B + d) ≤ z B ∧ z (B + d) ≤ z (B + c))

/-- **Robustly unimodal means no alternation (Lemma AQ).** For `k ≥ 4` the three conditions of
robust unimodality amount to one: no up-down-up-down quartet, even with ties. -/
def RobustUnimodalIffNoAlternation : Prop :=
  ∀ (k : ℕ) [NeZero k], 4 ≤ k → ∀ z : ZMod k → ℝ, IsRobustUnimodal z ↔ WeakAlternationFree z

end RobustUnimodal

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

/-- `(A, B, C)` is lexicographically positive: `A + s B + s² C > 0` for all small `s > 0`. -/
def LexPos3 (A B C : ℝ) : Prop := 0 < A ∨ (A = 0 ∧ (0 < B ∨ (B = 0 ∧ 0 < C)))

/-- `TiltCert` along the one-parameter family of views `u + s v₁ + s² v₂`, for small `s > 0`: Every
determinant of `TiltCert` is required to be lexicographically positive, as a polynomial in `s`
(`LexPos3` of its three coefficients), instead of positive. -/
def LexTiltCert (V : Finset ℝ³) (u v₁ v₂ ω τ x : ℝ³) : Prop :=
  (∃ y₀ ∈ V, ∃ y₁ ∈ V,
      LexPos3 (det3 (y₁ - x) (y₀ - x) u) (det3 (y₁ - x) (y₀ - x) v₁) (det3 (y₁ - x) (y₀ - x) v₂) ∧
      LexPos3 (det3 (y₁ - x) (cross ω x + τ) u) (det3 (y₁ - x) (cross ω x + τ) v₁)
        (det3 (y₁ - x) (cross ω x + τ) v₂) ∧
      LexPos3 (det3 (x - y₀) (cross ω x + τ) u) (det3 (x - y₀) (cross ω x + τ) v₁)
        (det3 (x - y₀) (cross ω x + τ) v₂)) ∨
  (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V,
      LexPos3 (det3 (b - a) (c - a) u) (det3 (b - a) (c - a) v₁) (det3 (b - a) (c - a) v₂) ∧
      LexPos3 (det3 (b - a) (x - a) u) (det3 (b - a) (x - a) v₁) (det3 (b - a) (x - a) v₂) ∧
      LexPos3 (det3 (c - b) (x - b) u) (det3 (c - b) (x - b) v₁) (det3 (c - b) (x - b) v₂) ∧
      LexPos3 (det3 (a - c) (x - c) u) (det3 (a - c) (x - c) v₁) (det3 (a - c) (x - c) v₂))

/-- **The Hidden-End Lemma.** Let the points `x 0, …, x (n-1)` be the vertices of a polytope, `c` one
of them, and `K`, `J`, `M` three more (the ends of three edges at `c` in the applications), oriented
so that `D = det3 (x J - x c) (x M - x c) (x K - x c) > 0`. Consider the views
`u s = (x K - x c) - s (α j + β m) - s² (γ j + δ m)` with `j = x J - x c`, `m = x M - x c`, where
`(α, γ)` and `(β, δ)` are lexicographically positive pairs (`0 < α` or `α = 0 < γ`, and the same for
`β`, `δ`). Suppose one motion `(ω, τ)` has a lexicographic `TiltCert` (`LexTiltCert`) at every vertex
other than `K`, for these views. Then the polytope is Rupert. The vertex `K` needs no certificate.

Why: Along the views the vertex `K` projects into the interior of the triangle `c J M` (it is hidden
behind `c`), so it is hidden for all small `s > 0`. At every other vertex each determinant of the
certificate is a quadratic in `s` that is positive for small `s` by lexicographic positivity of its
coefficients; hence some view is free, and a free view gives a Rupert passage. -/
def HiddenEndLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (c K J M : Fin n) (α β γ δ : ℝ) (ω τ : ℝ³),
    0 < det3 (x J - x c) (x M - x c) (x K - x c) →
    (0 < α ∨ (α = 0 ∧ 0 < γ)) → (0 < β ∨ (β = 0 ∧ 0 < δ)) →
    (∀ i, i ≠ K →
      LexTiltCert (Finset.univ.image x) (x K - x c)
        (-(α • (x J - x c) + β • (x M - x c))) (-(γ • (x J - x c) + δ • (x M - x c))) ω τ (x i)) →
    IsRupert (Finset.univ.image x)


/-- **The Hidden-Cap Lemma.** Let `O` be a finite set of points (the vertices of a polytope) and `v` a
vertex, with three more points `a, b, c ∈ O` whose edge vectors `a - v`, `b - v`, `c - v` from `v` are
linearly independent and pairwise non-acute. Let `n 0, n 1, n 2` be the (outer) normals of three
facets at `v` in the incidence form: every `n i` has non-positive inner product with each of the three
edge vectors, and each edge vector has a strictly negative inner product with some `n i`. Then every
positive combination `u = ∑ αᵢ nᵢ` hides `v`: Along the view `u`, the projection of `v` lies strictly
inside every supporting line of the shadow of `O`. A supporting line is given by two points `A`, `B`
of `O` such that every `z ∈ O` has `0 ≤ det3 (B - A) (z - A) u`, and some `z ∈ O` has strict
inequality; "`v` lies strictly inside" is then `0 < det3 (B - A) (v - A) u`. (For a polygonal shadow
this says that the image of `v` is in the interior of the shadow.)

Why: The inner products `⟪u, e_k⟫` are all negative. For pairwise non-acute independent edges, the
Gram system shows `-u` is a positive combination of the three edge vectors, so the view lies in the
open cone of the edges and the shadow of `v` is a positive combination of the shadows of `a, b, c`
seen from `v`; hence it cannot be on or outside a supporting line of the shadow of `O`. -/
def HiddenCapLemma : Prop :=
  ∀ (O : Finset ℝ³) (v a b c : ℝ³), a ∈ O → b ∈ O → c ∈ O →
    LinearIndependent ℝ ![a - v, b - v, c - v] →
    ⟪a - v, b - v⟫ ≤ 0 → ⟪a - v, c - v⟫ ≤ 0 → ⟪b - v, c - v⟫ ≤ 0 →
    ∀ (n : Fin 3 → ℝ³) (α : Fin 3 → ℝ), (∀ i, 0 < α i) →
    (∀ i k, ⟪n i, ![a - v, b - v, c - v] k⟫ ≤ 0) →
    (∀ k, ∃ i, ⟪n i, ![a - v, b - v, c - v] k⟫ < 0) →
    ∀ A ∈ O, ∀ B ∈ O,
      (∀ z ∈ O, 0 ≤ det3 (B - A) (z - A) (∑ i, α i • n i)) →
      (∃ z ∈ O, 0 < det3 (B - A) (z - A) (∑ i, α i • n i)) →
      0 < det3 (B - A) (v - A) (∑ i, α i • n i)

/-- **The Cluster Limit Lemma.** Let `x₀, x₁, x₂` be three points and `p` a point off their plane
(`det3 (x₁ - x₀) (x₂ - x₀) (p - x₀) ≠ 0`). Then there is a radius `ρ > 0` such that every finite set
`V` of points that contains `x₀, x₁, x₂` and whose other points all lie within distance `ρ` of `p` is
Rupert. The radius depends only on the four points, not on `V`.

Why: Look along `u = g - p`, with `g` the centroid of `x₀ x₁ x₂`. Then `p` and `g` have the same
shadow, which lies strictly inside the triangle of the shadows of `x₀, x₁, x₂`, at a positive
distance `ρ` from its edge lines. Projection is 1-Lipschitz, so all other points of `V` project
strictly inside that triangle, the shadow of `V` is a triangle, and a triangle shadow is always
unimodal; so `V` is Rupert by the open unimodal criterion. -/
def ClusterLimitLemma : Prop :=
  ∀ x₀ x₁ x₂ p : ℝ³, det3 (x₁ - x₀) (x₂ - x₀) (p - x₀) ≠ 0 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ V : Finset ℝ³, x₀ ∈ V → x₁ ∈ V → x₂ ∈ V →
      (∀ v ∈ V, v ≠ x₀ → v ≠ x₁ → v ≠ x₂ → dist v p < ρ) → IsRupert V

/-- **The Wall View Lemma.** Look along `n ≠ 0`. Let `x₀ … x_{k-1}` be the rim of the shadow of
`V`, listed counterclockwise (strictly convex shadow corners; every other point of `V` strictly
left of every edge), starting at the lowest run, with levels `⟪xᵢ, n⟫` constant on `0 … s`,
strictly increasing on `s … r`, constant on `r … r'`, and strictly decreasing on `r' … k`
(position `k` is position `0`). Then `V` is Rupert.

Why: Tilt the view slightly by a vector `w` normal to the chord of the floor run (or of the
ceiling run). Ordering the rim corners by level, then by `w`, is an open condition that makes the
depths cyclically unimodal; a linear function on a strictly convex polygon has no non-global local
maximum, so the floor and ceiling runs cause no extra peaks. -/
def WallViewLemma : Prop :=
  ∀ (V : Finset ℝ³) (n : ℝ³), n ≠ 0 → ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ x : ZMod k → ℝ³,
    (∀ i, x i ∈ V) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) n) →
    (∀ y ∈ V, (∀ j, y ≠ x j) → ∀ i, 0 < det3 (x (i + 1) - x i) (y - x i) n) →
    ∀ s r r' : ℕ, s < r → r ≤ r' → r' < k →
      (∀ t : ℕ, t < s → ⟪x t, n⟫ = ⟪x (t + 1), n⟫) →
      (∀ t : ℕ, s ≤ t → t < r → ⟪x t, n⟫ < ⟪x (t + 1), n⟫) →
      (∀ t : ℕ, r ≤ t → t < r' → ⟪x t, n⟫ = ⟪x (t + 1), n⟫) →
      (∀ t : ℕ, r' ≤ t → t < k → ⟪x (t + 1), n⟫ < ⟪x t, n⟫) →
      IsRupert V

/-! ## Rim cells (Lemma Q4) -/

section RimCell

open Matrix
open scoped Topology

/-- The four pairs `(i, j)` of opposite-diagonal corners on a 4-cycle: `i ∈ {0, 2}`, `j ∈ {1, 3}`. -/
def diagPairs4 : Finset (ZMod 4 × ZMod 4) :=
  ({0, 2} : Finset (ZMod 4)) ×ˢ ({1, 3} : Finset (ZMod 4))

/-- **Lemma Q4: The 4-gon rim-cell test.** Let `A` be an open convex set of views not containing `0`,
`Γ` an invertible `n × n` matrix, and `y 0, y 1, y 2, y 3` four distinct corners whose diagonal
differences `y i - y j` (`i ∈ {0, 2}`, `j ∈ {1, 3}`) span `ℝⁿ`. If the diagonal depth forms
`(Γ g) ⬝ᵥ (y i - y j)` take both a strictly negative value and a strictly positive value on
`closure A`, then some view `c ∈ A` has distinct, cyclically unimodal depths. -/
def RimCellUnimodal : Prop :=
  ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.det ≠ 0 →
    ∀ (y : ZMod 4 → Fin n → ℝ), Function.Injective y →
    (∀ w : Fin n → ℝ, (∀ p ∈ diagPairs4, w ⬝ᵥ (y p.1 - y p.2) = 0) → w = 0) →
    ∀ {A : Set (Fin n → ℝ)}, IsOpen A → Convex ℝ A → (0 : Fin n → ℝ) ∉ A →
    ∀ {g g' : Fin n → ℝ}, g ∈ closure A → g' ∈ closure A →
    (∃ p ∈ diagPairs4, (Γ *ᵥ g) ⬝ᵥ (y p.1 - y p.2) < 0) →
    (∃ p ∈ diagPairs4, 0 < (Γ *ᵥ g') ⬝ᵥ (y p.1 - y p.2)) →
    ∃ c ∈ A, IsCyclicUnimodal (fun i => (Γ *ᵥ c) ⬝ᵥ y i)

/-- **A rim cell in shape coordinates gives Rupert.** The points of `Y` are realised as `E u`
for an invertible matrix `E` with `0 < E.det` (metric Gram matrix `Γ = Eᵀ E`), and `y 0 … y 3 ∈ Y`
form the rim. `A` is an open convex set of views, `0 ∉ A`, on which every point `v ∈ Y` off the rim
edge `y i → y (i+1)` lies strictly left of it (`0 < det (y (i+1) - y i, v - y i, c)`). If the Q4
diagonal forms take both strict signs on `closure A`, then the polytope `E Y` is Rupert. -/
def RimCellRupert : Prop :=
  ∀ (E : Matrix (Fin 3) (Fin 3) ℝ), 0 < E.det →
    ∀ (y : ZMod 4 → Fin 3 → ℝ), Function.Injective y →
    ∀ (Y : Finset (Fin 3 → ℝ)), (∀ i, y i ∈ Y) →
    (∀ w : Fin 3 → ℝ, (∀ p ∈ diagPairs4, w ⬝ᵥ (y p.1 - y p.2) = 0) → w = 0) →
    ∀ {A : Set (Fin 3 → ℝ)}, IsOpen A → Convex ℝ A → (0 : Fin 3 → ℝ) ∉ A →
    (∀ c ∈ A, ∀ i : ZMod 4, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, c]).det) →
    ∀ {g g' : Fin 3 → ℝ}, g ∈ closure A → g' ∈ closure A →
    (∃ p ∈ diagPairs4, ((Eᵀ * E) *ᵥ g) ⬝ᵥ (y p.1 - y p.2) < 0) →
    (∃ p ∈ diagPairs4, 0 < ((Eᵀ * E) *ᵥ g') ⬝ᵥ (y p.1 - y p.2)) →
    IsRupert (Y.image fun u => WithLp.toLp 2 (E *ᵥ u))

end RimCell

/-! ## Closed-cell Q4 leaf -/

section ClosedCellQ4

/-- **Lemma Q4 on a closed cell.** A polytope with `n` vertices `x` and `m` facets `S`
(facet `t` supported by plane `⟪N t, ·⟫ = h t` with vertices `S t` on it and all other
vertices strictly beneath) has a nonempty open cell `A` of views `a` with strict facings
(`⟪N t, a⟫ > 0` on up facets `U` and `< 0` on down facets `Dn`) for which a 4-cycle `c` of
vertices is a silhouette (every edge `c i → c (i+1)` lies on an up facet `a` and a down
facet `b`, and every other vertex is off at least one of them). If the closed cell (weak
facings `⟪N t, ·⟫ ≥ 0` on `U` and `≤ 0` on `Dn`) contains views `g, g'` at which some diagonal
depth difference `⟪x (c i) - x (c j), ·⟫` (`(i, j) ∈ diagPairs4`) takes a strictly negative
resp. strictly positive value, then the polytope is Rupert.

Unlike `RimCellRupert`, this version requires no rim non-coplanarity hypothesis and uses the
facet planes directly. -/
def ClosedCellQ4 : Prop :=
  ∀ {n m : ℕ} (x : Fin n → ℝ³), Function.Injective x →
    ∀ (S : Fin m → Finset (Fin n)) (N : Fin m → ℝ³) (h : Fin m → ℝ),
    (∀ t, ∀ i ∈ S t, ⟪N t, x i⟫ = h t) →
    (∀ t, ∀ i ∉ S t, ⟪N t, x i⟫ < h t) →
    ∀ (c : ZMod 4 → Fin n), Function.Injective c →
      ∀ (U Dn : Finset (Fin m)),
      (∀ i, ∃ a ∈ U, ∃ b ∈ Dn, c i ∈ S a ∧ c i ∈ S b ∧ c (i + 1) ∈ S a ∧ c (i + 1) ∈ S b ∧
        ∀ q : Fin n, q ≠ c i → q ≠ c (i + 1) → q ∉ S a ∨ q ∉ S b) →
      ∀ (a : ℝ³), (∀ t ∈ U, 0 < ⟪N t, a⟫) → (∀ t ∈ Dn, ⟪N t, a⟫ < 0) →
      ∀ (g g' : ℝ³),
        (∀ t ∈ U, 0 ≤ ⟪N t, g⟫) → (∀ t ∈ Dn, ⟪N t, g⟫ ≤ 0) →
        (∀ t ∈ U, 0 ≤ ⟪N t, g'⟫) → (∀ t ∈ Dn, ⟪N t, g'⟫ ≤ 0) →
        (∃ p ∈ diagPairs4, ⟪x (c p.1) - x (c p.2), g⟫ < 0) →
        (∃ p ∈ diagPairs4, 0 < ⟪x (c p.1) - x (c p.2), g'⟫) →
        IsRupert (Finset.univ.image x)

end ClosedCellQ4

/-! ## Gram extension -/

section GramExtension

open Matrix

/-- **Which pairs of covectors a metric can take two views to.** Take two independent views `u₁`,
`u₂` and two vectors `w₁`, `w₂`. There is a positive definite symmetric matrix `G` with
`G u₁ = w₁` and `G u₂ = w₂` exactly when `w₁ ⬝ᵥ u₂ = w₂ ⬝ᵥ u₁` and the two-by-two matrix with rows
`(w₁·u₁, w₁·u₂)` and `(w₁·u₂, w₂·u₂)` is positive definite, that is `0 < w₁·u₁`, `0 < w₂·u₂`
and `(w₁·u₂)² < (w₁·u₁)(w₂·u₂)`. In words: The metric restricted to the plane spanned by `u₁` and
`u₂` is a positive definite form, and nothing else is required, since the third dimension is free to
be made as stiff as needed. -/
def GramExtensionTwoViews : Prop :=
  ∀ u₁ u₂ w₁ w₂ : Fin 3 → ℝ, LinearIndependent ℝ ![u₁, u₂] →
    ((∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ G *ᵥ u₁ = w₁ ∧ G *ᵥ u₂ = w₂) ↔
      (w₁ ⬝ᵥ u₂ = w₂ ⬝ᵥ u₁ ∧ 0 < w₁ ⬝ᵥ u₁ ∧ 0 < w₂ ⬝ᵥ u₂ ∧
        (w₁ ⬝ᵥ u₂) ^ 2 < (w₁ ⬝ᵥ u₁) * (w₂ ⬝ᵥ u₂)))

/-- **Which covectors a metric can take one view to.** For a nonzero view `u`, some positive
definite symmetric matrix `G` has `G u = w` exactly when `0 < w ⬝ᵥ u`. -/
def GramExtensionOneView : Prop :=
  ∀ u w : Fin 3 → ℝ, u ≠ 0 →
    ((∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ G *ᵥ u = w) ↔ 0 < w ⬝ᵥ u)

end GramExtension

/-! ## Metrics, spin, and the farthest vertex -/

section MetricSpin

open Matrix

/-- The covectors that vanish on `v`: the covectors of the screen of the view `v`, a plane when
`v ≠ 0`. -/
def annV (v : Fin 3 → ℝ) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {φ | φ ⬝ᵥ v = 0}
  add_mem' := by intro a b ha hb; simp_all [add_dotProduct]
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp_all [smul_dotProduct]

/-- Symmetric positive definite bilinear forms on `annV v`: the metrics of the screen, written on
covectors. -/
def PD2 (v : Fin 3 → ℝ) : Type :=
  {B : LinearMap.BilinForm ℝ (annV v) // (∀ a b, B a b = B b a) ∧ ∀ a, a ≠ 0 → 0 < B a a}

/-- The bilinear form `(a, b) ↦ a ⬝ᵥ (M *ᵥ b)` on `annV v`. -/
def restrictForm (v : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : LinearMap.BilinForm ℝ (annV v) :=
  LinearMap.mk₂ ℝ (fun a b => (a : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ (b : Fin 3 → ℝ)))
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add, mulVec_add])
    (by intros; simp [dotProduct_smul, mulVec_smul])

theorem pos_dot (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    0 < (G *ᵥ v) ⬝ᵥ v := by
  have := hG.dotProduct_mulVec_pos hv
  simpa [dotProduct_comm, star_trivial] using this

theorem pd_symm (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem sym_dot (M : Matrix (Fin 3) (Fin 3) ℝ) (h : Mᵀ = M) (a b : Fin 3 → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  have e : a ᵥ* M = M *ᵥ a := by
    conv_lhs => rw [← h]
    exact vecMul_transpose M a
  rw [dotProduct_mulVec, e, dotProduct_comm]

/-- The splitting of Theorem F at a view `v ≠ 0`: A metric `G` goes to its depth functional `G v`
and to the restriction of `G⁻¹` to `annV v`. -/
noncomputable def metricSplit (v : Fin 3 → ℝ) (hv : v ≠ 0) (G : {G : Matrix (Fin 3) (Fin 3) ℝ // G.PosDef}) :
    {l : Fin 3 → ℝ // 0 < l ⬝ᵥ v} × PD2 v :=
  (⟨G.1 *ᵥ v, pos_dot G.1 G.2 v hv⟩,
   ⟨restrictForm v G.1⁻¹, by
      intro a b
      exact sym_dot _ (pd_symm _ G.2.inv) _ _,
    by
      intro a ha
      have hs : (G.1⁻¹).PosDef := G.2.inv
      have := hs.dotProduct_mulVec_pos (x := (a : Fin 3 → ℝ)) (by simpa using ha)
      simpa [restrictForm, star_trivial] using this⟩)

/-- **A metric is a depth functional plus a screen metric (Theorem F).** At a fixed view `v`, every
pair of a functional positive on `v` and a metric on the screen comes from exactly one `G`. So the
depths at a view and the shape of its shadow can be chosen independently. -/
def ThmFBijection : Prop :=
  ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0), Function.Bijective (metricSplit v hv)

/-- **Anchor Lemma, core.** Let `v` be a vertex farthest behind a supporting plane with normal `ν`.
At every view `u` parallel to the plane, `v` and its foot on the plane have the same depth, and the
width of the shadow in the direction `ν` is attained by the plane and `v`, the same width for all
`u`. So `v` stays antipodal to the plane around the whole circle of views. The content is
elementary. The consequences of the Anchor Lemma for witness sets are not stated here. -/
def AnchorCore : Prop :=
  ∀ (V : Finset (Fin 3 → ℝ)) (ν : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ), ν ≠ 0 → v ∈ V →
    (∀ x ∈ V, ν ⬝ᵥ x ≤ c) → (∃ f ∈ V, ν ⬝ᵥ f = c) → (∀ x ∈ V, ν ⬝ᵥ v ≤ ν ⬝ᵥ x) →
    let l := (c - ν ⬝ᵥ v) / (ν ⬝ᵥ ν)
    let p := v + l • ν
    0 ≤ l ∧ ν ⬝ᵥ p = c ∧ (∀ y, ν ⬝ᵥ y = c → (p - v) ⬝ᵥ (y - p) = 0) ∧
    ∀ u : Fin 3 → ℝ, u ≠ 0 → u ⬝ᵥ ν = 0 →
      u ⬝ᵥ p = u ⬝ᵥ v ∧
      (∀ y, ν ⬝ᵥ (y - ((u ⬝ᵥ y) / (u ⬝ᵥ u)) • u) = ν ⬝ᵥ y) ∧
      (∀ x ∈ V, ν ⬝ᵥ (v - ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u) ≤ ν ⬝ᵥ (x - ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u)) ∧
      (∀ x ∈ V, ν ⬝ᵥ (x - ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u) ≤ c) ∧
      (∃ f ∈ V, ν ⬝ᵥ (f - ((u ⬝ᵥ f) / (u ⬝ᵥ u)) • u) = c)

/-- **Anchor Lemma, width form.** Near a supporting normal `ν` with a unique opposite vertex `v`,
the width of `V` in the unnormalized direction `ν + δ` is exactly the width at `ν` plus
`max_{x ∈ F} (x - v) ⬝ δ`, where `F` is the set of points on the supporting plane. There is no
second-order term, because width in an unnormalized direction is piecewise linear. -/
def AnchorWidth : Prop :=
  ∀ (V : Finset (Fin 3 → ℝ)) (hV : V.Nonempty) (ν : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ), v ∈ V →
    (∀ x ∈ V, ν ⬝ᵥ x ≤ c) → (∀ x ∈ V, x ≠ v → ν ⬝ᵥ v < ν ⬝ᵥ x) →
    ∀ hF : (V.filter (fun x => ν ⬝ᵥ x = c)).Nonempty,
      ∀ᶠ δ in nhds (0 : Fin 3 → ℝ),
        (V.sup' hV (fun x => (ν + δ) ⬝ᵥ x) - V.inf' hV (fun x => (ν + δ) ⬝ᵥ x)) =
          (c - ν ⬝ᵥ v) + (V.filter (fun x => ν ⬝ᵥ x = c)).sup' hF (fun x => (x - v) ⬝ᵥ δ)

/-- **Inward motions spin (Corollary 8.6).** A first-order motion of the inner copy is a tilt `g`, a
translation `t` and a spin `θ` about the view axis. It moves a corner at screen position `x i` and
depth `z i` with velocity `t + z i • g + θ • J (x i)`, where `J` is the quarter turn of the screen.
At any view, generic or not, no motion takes every corner into the open shadow without spin. Without
spin all corners have the same velocity in a direction `n` perpendicular to `g`, while the corners
extreme in the directions `n` and `-n` need opposite signs. -/
def InwardMotionHasSpin : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → Fin 2 → ℝ) (z : ι → ℝ) (t g : Fin 2 → ℝ) (θ : ℝ),
    (∀ i, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
      x i + ε • (t + z i • g + θ • ![-(x i 1), x i 0]) ∈ interior (convexHull ℝ (Set.range x))) →
    θ ≠ 0

end MetricSpin

/-- `i` is a strict cyclic local maximum of `z`. -/
def IsCyclicPeak {k : ℕ} [NeZero k] (z : ZMod k → ℝ) (i : ZMod k) : Prop :=
  z (i - 1) < z i ∧ z (i + 1) < z i

/-- The metrics at which the depths along `v` of the cycle `x` have two distinct strict peaks, as a
subset of the positive definite matrices with the subspace topology. -/
def twoPeakMetrics {k : ℕ} [NeZero k] (x : ZMod k → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    Set {G : Matrix (Fin 3) (Fin 3) ℝ // G.PosDef} :=
  {G | ∃ i j : ZMod k, i ≠ j ∧ IsCyclicPeak (fun m => depth G.1 v (x m)) i ∧
    IsCyclicPeak (fun m => depth G.1 v (x m)) j}

/-- **Non-coplanar rims are two-peaked on an open set of metrics (Theorem U).** Take distinct
points, not all coplanar, read in any cyclic order, and any view. The metrics that put at least two
peaks on the depths form a nonempty open set. With Theorem C: At a single view, only a coplanar rim
is unimodal at every metric. Two peaks, not exactly two, and not rigidity. -/
def TwoPeakedRimOpenSetOfMetrics : Prop :=
  ∀ (k : ℕ) [NeZero k] (x : ZMod k → Fin 3 → ℝ) (v : Fin 3 → ℝ),
    Function.Injective x → (¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, n ⬝ᵥ x i = n ⬝ᵥ x 0) → v ≠ 0 →
      IsOpen (twoPeakMetrics x v) ∧ (twoPeakMetrics x v).Nonempty ∧
        ∀ G ∈ twoPeakMetrics x v, ¬ IsCyclicUnimodal (fun i => depth G.1 v (x i))

/-! ## Opposite views -/

section OppositeView

/-- **No isometric copy in its own interior.** A nonempty compact set in the plane cannot be mapped
into its interior by a map that preserves distances on it. No convexity is needed: The diameter
could not be preserved. -/
def NoIsometricCopyInInterior : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin 2)), IsCompact B → B.Nonempty →
    ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ B, ∀ y ∈ B, dist (φ x) (φ y) = dist x y) → ¬ φ '' B ⊆ interior B

/-- **No passage has opposite views.** If the inner and outer copies are viewed along opposite
directions, the inner shadow is a congruent copy of the outer one, and a compact set has no
congruent copy in its interior. The views are opposite when the third coordinate of each inner
rotated point is the negative of the outer one. `vs` must be nonempty, since the empty set lies in
every interior. -/
def NoOppositeViewPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    (∀ p : ℝ³, inner_rotation.toEuclideanLin p 2 = - outer_rotation.toEuclideanLin p 2) →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

end OppositeView

/-! ## Two explicit shapes -/

section ExplicitShapes

/-- **All face-pair views of an explicit type 24 polytope are rigid.** A *face-pair view* looks
along the line where two facet planes meet, so that both facets are edge-on. There are seven points
(a rationalized shape, with an exactly planar quadrilateral and integer coordinates) with nine
listed facets, every face-pair view of which is first-order rigid. So are the 50 reduced tests `T`,
which keep only part of the points: They drop the middle vertices of the two edge-on faces and, for
a shared edge, one end of it, with one test per facet pair sharing at most a vertex and two per pair
sharing an edge.

This is rigidity at these exact views, in the Euclidean metric, and no more. It says nothing about
nearby tilted views, and it does not say that the shape fails to be Rupert: Numerically it has a
finite passage. The statement also does not say that the nine facets are all the facets, which is
what would make the polytope type 24. -/
def Type24FacePairViewsRigid : Prop :=
  ∃ (x : Fin 7 → ℝ³) (N : Fin 9 → ℝ³) (c : Fin 9 → ℝ) (T : Fin 50 → Fin 9 × Fin 9 × Finset (Fin 7)),
    (∀ j i, ⟪N j, x i⟫ ≤ c j) ∧
    (∀ j, ∃ a b d : Fin 7, ⟪N j, x a⟫ = c j ∧ ⟪N j, x b⟫ = c j ∧ ⟪N j, x d⟫ = c j ∧
      det3 (x b - x a) (x d - x a) (N j) ≠ 0) ∧
    (∀ j k, j < k → cross (N j) (N k) ≠ 0 ∧ ¬ FreeAt (Finset.univ.image x) (cross (N j) (N k))) ∧
    (∀ j k, j < k → ∃ t, (T t).1 = j ∧ (T t).2.1 = k) ∧
    (∀ t, (T t).1 < (T t).2.1 ∧
      ¬ FreeAt ((T t).2.2.image x) (cross (N (T t).1) (N (T t).2.1)))

/-- **A neighbor of Septopert Classic is Rupert, by an explicit pose.** Septopert Classic is a
simplicial polytope with no generic unimodal view. These seven points are the simplicial shape
near Septopert Classic but without its symmetry, rounded to three
decimals. The passage is tight, with clearance `0.0036`, about `0.4` percent of the diameter.
Nothing is claimed about first-order rigidity or about other views. -/
def Strict7SeptIsRupert : Prop :=
  IsRupert (Finset.univ.image (![!₂[(-112/125 : ℝ), (157/500 : ℝ), (311/1000 : ℝ)], !₂[(157/500 : ℝ), (-179/200 : ℝ), (39/125 : ℝ)], !₂[(63/200 : ℝ), (31/100 : ℝ), (-897/1000 : ℝ)], !₂[(331/500 : ℝ), (47/1000 : ℝ), (11/200 : ℝ)], !₂[(1/25 : ℝ), (329/500 : ℝ), (29/500 : ℝ)], !₂[(11/250 : ℝ), (53/1000 : ℝ), (327/500 : ℝ)], !₂[(-477/1000 : ℝ), (-487/1000 : ℝ), (-123/250 : ℝ)]] : Fin 7 → ℝ³))

end ExplicitShapes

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

section BoxRule

/-- **Box rule (Lemma R).** A thin body passes through a wide shadow of itself. If `V` fits in a
`μ × w` box in two perpendicular directions `e`, `n`, and some shadow of `V` contains the corners of
a rectangle at least that large in its interior, then `V` is Rupert. The inner view looks along
`e × n`, edge-on to both widths, and only the outer view needs a check. This rule is behind the
closed-form passages of thin shapes. `V` is assumed solid. -/
def BoxRule : Prop :=
  ∀ (V : Finset ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    ∀ (e n : ℝ³), ⟪e, e⟫ = 1 → ⟪n, n⟫ = 1 → ⟪e, n⟫ = 0 →
    ∀ (R₂ : Matrix (Fin 3) (Fin 3) ℝ), R₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (a b μ w c₀ c₁ L H : ℝ), 0 < L → 0 < H → μ ≤ L → w ≤ H →
    (∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + μ ∧ b ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b + w) →
    (∀ s t : ℝ, (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) →
      !₂[c₀ + s * L, c₁ + t * H] ∈
        interior { proj_xy (R₂.toEuclideanLin p) | p ∈ convexHull ℝ (V : Set ℝ³) }) →
    IsRupert V

end BoxRule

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

/-! ## Flat metrics and defeat sets -/

section FlatMetrics

open Matrix

/-- `StrictRim` in coordinates, for a family indexed by any `Fin n`. The condition is affine: It
does not depend on a metric. -/
def StrictRimF {n k : ℕ} [NeZero k] (x : Fin n → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (lab : ZMod k → Fin n) : Prop :=
  ∀ (m : Fin n) (i : ZMod k), m ≠ lab i → m ≠ lab (i + 1) →
    0 < tripleProduct (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u

/-- The points `x` have a unimodal view *at the metric `G`*: A strict rim, which does not depend on
`G`, whose depths in `G` are cyclically unimodal. For `G = 1` this is `HasUnimodalView` in
coordinates. There is no condition on horizontal double normals. -/
def HasUnimodalViewAt (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ (u : Fin 3 → ℝ) (k : ℕ) (_ : NeZero k) (lab : ZMod k → Fin 7),
    3 ≤ k ∧ Function.Injective lab ∧ StrictRimF x u lab ∧
      IsCyclicUnimodal (fun i => depth G u (x (lab i)))

/-- **Flat metrics are unimodal (Lemma FL).** Let `w` be a view with a strict rim, and let metrics
`G m` flatten, after scaling, onto a rank-2 limit that collapses `w`. Then `x` has a unimodal view
at all but finitely many of these metrics. Assuming a strict rim excludes three or more rim corners
on one line of the shadow, where the rim would be decided at second order. That case is not
formalized. -/
def FlatMetricsUnimodal : Prop :=
  ∀ (x : Fin 7 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (k : ℕ) [NeZero k] (lab : ZMod k → Fin 7),
    w ≠ 0 → 3 ≤ k → Function.Injective lab → StrictRimF x w lab →
    ∀ (G : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (Gs : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ m, (G m).PosDef) →
      Filter.Tendsto (fun m => (G m).trace⁻¹ • G m) Filter.atTop (nhds Gs) →
      Gs *ᵥ w = 0 → (∀ d, Gs *ᵥ d = 0 → ∃ t : ℝ, d = t • w) →
      ∀ᶠ m in Filter.atTop, HasUnimodalViewAt (G m) x

/-- **Defeat set of a view cell (Lemma DC).** A metric *defeats* a cell of views if no view of the
cell is unimodal at it. Take the open cone of views spanned by `u 0, u 1, u 2`, all with the strict
rim `lab`. The first part says that a unimodal view of the cell is a unimodal view of `x`. The
second turns defeat into separation: `G` defeats the cell exactly when, for each unimodal depth
order `l0`, a nonzero `w` separates the functionals with that order from the cone of depth
functionals `G (u i)`. These conditions are bilinear in `(w, G)`. `G` can be any matrix here. -/
def DefeatCellCriterion : Prop :=
  ∀ (x : Fin 7 → Fin 3 → ℝ) (k : ℕ) [NeZero k] (lab : ZMod k → Fin 7)
    (u : Fin 3 → Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ),
    3 ≤ k → Function.Injective lab →
    (∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) → StrictRimF x (∑ i, a i • u i) lab) →
    ((∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧
        IsCyclicUnimodal (fun j => depth G (∑ i, a i • u i) (x (lab j)))) →
      HasUnimodalViewAt G x) ∧
    ((¬ ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧
        IsCyclicUnimodal (fun j => depth G (∑ i, a i • u i) (x (lab j)))) ↔
      ∀ l0 : Fin 3 → ℝ, IsCyclicUnimodal (fun j => l0 ⬝ᵥ x (lab j)) →
        ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
          (∀ l : Fin 3 → ℝ, (∀ i j, l0 ⬝ᵥ x (lab i) < l0 ⬝ᵥ x (lab j) →
              l ⬝ᵥ x (lab i) < l ⬝ᵥ x (lab j)) → 0 ≤ l ⬝ᵥ w) ∧
          ∀ i, (G *ᵥ u i) ⬝ᵥ w ≤ 0)

end FlatMetrics

/-!
## Combinatorial silhouette codes of types 24 and 29

A view splits the faces into the front faces `S` and the back faces `Sᶜ`. Which `S` are possible can
be bounded from the combinatorics alone.
-/

section SilhouetteCodes

/-- The edges of a polygon given by its cyclic vertex list, each as an ordered pair `(min, max)`. -/
def polyEdges (L : List (Fin 7)) : Finset (Fin 7 × Fin 7) :=
  ((L.zip (L.rotate 1)).map fun p => (min p.1 p.2, max p.1 p.2)).toFinset

/-- Two faces, given by the cyclic vertex lists `F f`, share an edge. -/
def FacesAdjacent (F : Fin 9 → List (Fin 7)) (f g : Fin 9) : Bool :=
  decide (polyEdges (F f) ∩ polyEdges (F g)).Nonempty

/-- One step of exploring `S` through adjacent faces: `T` together with the faces of `S` adjacent to
a face of `T`. -/
def exploreFaces (adj : Fin 9 → Fin 9 → Bool) (S T : Finset (Fin 9)) :
    Finset (Fin 9) :=
  T ∪ S.filter (fun g => ∃ f ∈ T, adj f g = true)

/-- `S` is connected in the dual graph: Exploring from some face of `S` for 8 steps, enough for 9
faces, reaches all of `S`. The bounded search keeps this decidable. -/
def DualConnected (adj : Fin 9 → Fin 9 → Bool) (S : Finset (Fin 9)) : Prop :=
  ∃ f ∈ S, (exploreFaces adj S)^[8] {f} = S

/-- The edges lying on a face of `S` and on a face outside `S`. -/
def silhouetteEdges (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Finset (Fin 7 × Fin 7) :=
  (S.biUnion fun f => polyEdges (F f)) ∩ (Sᶜ.biUnion fun g => polyEdges (F g))

/-- One step of exploring the vertices touched by the edge set `B` along edges of `B`. -/
def exploreVertices (B : Finset (Fin 7 × Fin 7)) (T : Finset (Fin 7)) : Finset (Fin 7) :=
  T ∪ Finset.univ.filter (fun w => ∃ e ∈ B, (e.1 ∈ T ∧ w = e.2) ∨ (e.2 ∈ T ∧ w = e.1))

/-- The nonempty edge set `B` is one simple cycle: Every vertex lies on `0` or `2` edges of `B`, and
exploring along `B` from some touched vertex for 6 steps, enough for 7 vertices, reaches all touched
vertices. -/
def IsSingleCycle (B : Finset (Fin 7 × Fin 7)) : Prop :=
  B.Nonempty ∧ (∀ v : Fin 7, (B.filter (fun e => v = e.1 ∨ v = e.2)).card = 0 ∨
      (B.filter (fun e => v = e.1 ∨ v = e.2)).card = 2) ∧
    ∃ v : Fin 7, (∃ e ∈ B, v = e.1 ∨ v = e.2) ∧
      (exploreVertices B)^[6] {v} = Finset.univ.filter (fun w => ∃ e ∈ B, w = e.1 ∨ w = e.2)

/-- `S` is a combinatorial silhouette code of the polytope with faces `F`: `S` and its complement
are nonempty and connected in the dual graph, and the edges between them form one simple cycle. -/
def IsSilhouetteCode (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ IsSingleCycle (silhouetteEdges F S) ∧
    DualConnected (FacesAdjacent F) S ∧ DualConnected (FacesAdjacent F) Sᶜ

instance (adj : Fin 9 → Fin 9 → Bool) (S : Finset (Fin 9)) :
    Decidable (DualConnected adj S) := by
  unfold DualConnected; infer_instance

instance (B : Finset (Fin 7 × Fin 7)) : Decidable (IsSingleCycle B) := by
  unfold IsSingleCycle; infer_instance

instance (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Decidable (IsSilhouetteCode F S) := by
  unfold IsSilhouetteCode; infer_instance

/-- The 9 faces of type 24 as cyclic vertex lists (`sevenTypeFaces 23` of the proof). -/
def type24Faces : Fin 9 → List (Fin 7) :=
  ![[0,1,2],[0,1,6],[0,2,5],[0,4,3,5],[0,4,6],[1,2,6],[2,3,5],[2,3,6],[3,4,6]]

/-- The 9 faces of type 29 as cyclic vertex lists (`sevenTypeFaces 28` of the proof). -/
def type29Faces : Fin 9 → List (Fin 7) :=
  ![[0,1,2],[0,1,5],[0,2,3],[0,3,5],[1,2,4],[1,4,6,5],[2,3,4],[3,4,6],[3,5,6]]

/-- **Counts of silhouette codes.** Of the `2^9` sets of front faces, exactly 174 are
combinatorially possible for type 24 and 198 for type 29. Reversing the view swaps `S` and `Sᶜ`, so
exactly 87 and 99 of them contain face 0. These are combinatorial possibilities: The count does not
claim that a code is realized by a view of a given polytope. -/
def SilhouetteCodeCounts : Prop :=
  (Finset.univ.filter (IsSilhouetteCode type24Faces)).card = 174 ∧
  (Finset.univ.filter (IsSilhouetteCode type29Faces)).card = 198 ∧
  (Finset.univ.filter (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type24Faces S)).card = 87 ∧
  (Finset.univ.filter (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type29Faces S)).card = 99

end SilhouetteCodes

/-! ## Lemma WV on type 24 -/

section WallViewType24

/-- **Lemma WV on type 24, the parallel facets `E ∥ G`, acute at the floor edge `06`.** Take a
7-vertex polytope `x` of type 24, with facet `t` the supporting plane `⟪N t, ·⟫ = c t` (outward
normal `N t`) through the vertices of `type24Faces t` and strictly below it at the others. Facet `E`
(index 4, vertices `0 4 6`) is parallel to the segments `23` and `25`, so to `G` (index 6, vertices
`2 3 5`); the dihedral angle at the edge `06` between `B` (index 1) and `E` is acute (`⟪N 1, N 4⟫
< 0`); and none of the six lateral facets `A C D F H I` (indices `0 2 3 5 7 8`) is edge-on at the
view along `N 4`. Then the polytope is Rupert.

This is Lemma `WallViewLemma` applied to the view along the wall normal `N 4`: An acute dihedral at
`06` forces the floor vertices `0 4 6` to form one run on the rim, which makes the rim levels
wall-shaped. The statement does not claim the converse, nor anything when the dihedral is
obtuse or a lateral facet is edge-on. -/
def WallViewTypeEG : Prop :=
  ∀ (x : Fin 7 → ℝ³) (N : Fin 9 → ℝ³) (c : Fin 9 → ℝ),
    (∀ t, ∀ i, i ∈ type24Faces t → ⟪N t, x i⟫ = c t) →
    (∀ t, ∀ i, i ∉ type24Faces t → ⟪N t, x i⟫ < c t) →
    ⟪N 4, x 2 - x 3⟫ = 0 → ⟪N 4, x 2 - x 5⟫ = 0 →
    ⟪N 1, N 4⟫ < 0 →
    (∀ t ∈ ({0, 2, 3, 5, 7, 8} : Finset (Fin 9)), ⟪N t, N 4⟫ ≠ 0) →
    IsRupert (Finset.univ.image x)

end WallViewType24

/-! ## Torque forms -/

section TorqueForms

open Matrix

/-- The covector `ι_x ω = det (x, ·)` on the screen `ℝ²`, as a vector: `det (x, y) = tfJ x ⬝ᵥ y`. -/
def tfJ (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- The area form `det (a, b)` of the screen `ℝ²`. -/
def tfDet (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The symmetric product `f ⊙ ι_x ω` as a matrix: the form
`(y, y') ↦ (f(y) det (x, y') + f(y') det (x, y)) / 2`. -/
noncomputable def torqueTerm (x f : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f 0 * tfJ x 0, (f 0 * tfJ x 1 + f 1 * tfJ x 0) / 2;
     (f 0 * tfJ x 1 + f 1 * tfJ x 0) / 2, f 1 * tfJ x 1]

/-- The torque form `S_f = Σ_i f_i ⊙ ι_{x_i} ω` of covector loads `f i` at screen points `x i`. -/
noncomputable def torqueForm {n : ℕ} (x f : Fin n → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i, torqueTerm (x i) (f i)

/-- **Torque forms (Theorem T, algebraic content).** A *load* puts a force `f i` on each screen
point `x i` of depth `z i`. It is *balanced* if `Σ f i = 0` and `Σ z i • f i = 0`, so that
translations and tilts do no work on it, and only spin remains. One symmetric form `S_f` holds its
torque in every screen metric at once. In the order of the formula: `S_f` is symmetric; for a
balanced load it is unchanged by the shears `x i ↦ x i + z i • a + b`; the torque in the metric
`g = AᵀA` is `√(det g) · tr (g⁻¹ S_f)`; and two opposite parallel forces have indefinite `S_f`, with
zero torque at `g` exactly when they form a horizontal double normal in `g`.

This is the algebra only. The criterion it serves, that a view is free exactly when the torques of
the extreme balanced loads have one sign, is not stated here. -/
def TorqueForms : Prop :=
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ), (torqueForm x f)ᵀ = torqueForm x f) ∧
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ) (z : Fin n → ℝ),
    ∑ i, f i = 0 → ∑ i, z i • f i = 0 → ∀ a b : Fin 2 → ℝ,
      torqueForm (fun i => x i + z i • a + b) f = torqueForm x f) ∧
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), 0 < A.det →
    ∑ i, tfDet (A *ᵥ x i) ((Aᵀ)⁻¹ *ᵥ f i) =
      Real.sqrt (Aᵀ * A).det * ((Aᵀ * A)⁻¹ * torqueForm x f).trace) ∧
  (∀ (nn q c : Fin 2 → ℝ) (m : ℝ), m ≠ 0 → nn ⬝ᵥ (q - c) ≠ 0 →
    (torqueForm ![q, c] ![m • nn, (-m) • nn]).det < 0 ∧
    ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.PosDef →
      (((g⁻¹ * torqueForm ![q, c] ![m • nn, (-m) • nn]).trace = 0) ↔
        tfJ nn ⬝ᵥ (g *ᵥ (q - c)) = 0))

end TorqueForms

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

/-! ## Vertices over the boundary of a shadow -/

/-- **Vertices over the boundary (Lemma VF).** A vertex over the boundary of a shadow is a corner of
the shadow, and the only vertex over that corner, unless it lies on an edge or 2-face parallel to
the view. So at a view parallel to no edge or 2-face, the vertices over the boundary are exactly the
rim, with one vertex per corner. This holds for any polytope. -/
def VertexOverBoundaryOnFaceAlongView : Prop :=
  ∀ (V : Finset ℝ³) (u n y : ℝ³), n ≠ 0 → ⟪n, u⟫ = 0 →
    y ∈ (convexHull ℝ (V : Set ℝ³)).extremePoints ℝ →
    (∀ x ∈ convexHull ℝ (V : Set ℝ³), ⟪n, x⟫ ≤ ⟪n, y⟫) →
    ¬ ((y - (⟪y, u⟫ / ⟪u, u⟫) • u) ∈
          ((fun x : ℝ³ => x - (⟪x, u⟫ / ⟪u, u⟫) • u) '' convexHull ℝ (V : Set ℝ³)).extremePoints ℝ ∧
       ∀ y' ∈ (convexHull ℝ (V : Set ℝ³)).extremePoints ℝ,
          y' - (⟪y', u⟫ / ⟪u, u⟫) • u = y - (⟪y, u⟫ / ⟪u, u⟫) • u → y' = y) →
    u ∈ vectorSpan ℝ {x ∈ convexHull ℝ (V : Set ℝ³) | ⟪n, x⟫ = ⟪n, y⟫}

section Skeleton

/-- `IsCyclicUnimodal` for a nonempty list read as a cycle. -/
def ListCyclicUnimodal (L : List ℝ) : Prop :=
  ∃ h : L.length ≠ 0, @IsCyclicUnimodal L.length ⟨h⟩ (fun i => L.getD i.val 0)

/-- The skeleton of a chain from `a` to `c` with extreme entry `e`: the list `a, e, c`, with `e`
omitted when it equals an end. -/
noncomputable def chainSkeleton (a e c : ℝ) : List ℝ := if e = a ∨ e = c then [a, c] else [a, e, c]

/-- **Skeletons (Lemma SK).** A run of a cyclic sequence that goes down then up, or up then down,
can be shortened to its first, extreme and last entries without changing whether the cycle is
unimodal. -/
def SkeletonLemma : Prop :=
  ∀ (A B R : List ℝ) (a e c : ℝ), (A ++ B ++ R).Nodup → 2 ≤ (A ++ B).length →
    (A ++ B).head? = some a → (A ++ B).getLast? = some c → e ∈ A ++ B →
    ((A.Pairwise (· > ·) ∧ B.Pairwise (· < ·) ∧ ∀ x ∈ A ++ B, e ≤ x) ∨
     (A.Pairwise (· < ·) ∧ B.Pairwise (· > ·) ∧ ∀ x ∈ A ++ B, x ≤ e)) →
    (ListCyclicUnimodal (A ++ B ++ R) ↔ ListCyclicUnimodal (chainSkeleton a e c ++ R))

/-- **Face circle criterion (Corollary FC).** A view `u₀` parallel to a face sees it edge-on, and a
small tilt `v` opens a chain of its vertices on the rim. Those vertices share a line of the shadow
at `u₀`, so the rim is decided by the tilt, and the depths along the chain need not be checked one
by one: If they are V- or Λ-shaped and the rim with the chain replaced by its skeleton is unimodal,
then `V` is Rupert. The other rim edges pass the orientation test at `u₀` or, if edge-on there, at
the tilt. The sign `σ = ±1` is the orientation. -/
def FaceCircleSkeleton : Prop :=
  ∀ (V : Finset ℝ³) (n u₀ v : ℝ³) (h σ : ℝ), (σ = 1 ∨ σ = -1) → n ≠ 0 → u₀ ≠ 0 →
    ⟪n, u₀⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ h) →
    ∀ (N m : ℕ), 2 ≤ m → m ≤ N → ∀ (x : ZMod (N + 1) → ℝ³), (∀ i, x i ∈ V) →
    (∀ i : ZMod (N + 1), i.val < m → ⟪n, x i⟫ = h) →
    (∀ i : ZMod (N + 1), i.val + 1 < m → 0 < σ * det3 n (x (i + 1) - x i) u₀) →
    (∀ i : ZMod (N + 1), i.val + 1 < m → ∀ y ∈ V, ⟪n, y⟫ = h → y ≠ x i → y ≠ x (i + 1) →
      0 < σ * ⟪n, v⟫ * det3 (x (i + 1) - x i) (y - x i) n) →
    (∀ i : ZMod (N + 1), m ≤ i.val + 1 → ∀ y ∈ V, y ≠ x i → y ≠ x (i + 1) →
      (0 < σ * det3 (x (i + 1) - x i) (y - x i) u₀ ∨
       (det3 (x (i + 1) - x i) (y - x i) u₀ = 0 ∧ 0 < σ * det3 (x (i + 1) - x i) (y - x i) v))) →
    Function.Injective (fun i => ⟪x i, u₀⟫) →
    ∀ (A B R : List ℝ) (a e c : ℝ),
      List.ofFn (fun i : Fin (N + 1) => ⟪x ((i : ℕ) : ZMod (N + 1)), u₀⟫) = A ++ B ++ R →
      A.length + B.length = m → (A ++ B).head? = some a → (A ++ B).getLast? = some c →
      e ∈ A ++ B →
      ((A.Pairwise (· > ·) ∧ B.Pairwise (· < ·) ∧ ∀ y ∈ A ++ B, e ≤ y) ∨
       (A.Pairwise (· < ·) ∧ B.Pairwise (· > ·) ∧ ∀ y ∈ A ++ B, y ≤ e)) →
      ListCyclicUnimodal (chainSkeleton a e c ++ R) → IsRupert V

end Skeleton

/-- **Face-normal views (Lemma FN (iii), the half-plane case).** Look straight at a face, placed at
depth `0`: Its vertices form the polygon, and the remaining vertices have positive depth and project
into the closed polygon, some perhaps onto its boundary. If a single tilt `d` moves all of those
strictly inside, that is, it has `det(e_i, u, d) > 0` for every side `e_i` touched by a remaining
vertex, then `x` has a unimodal view. The tilted view has the planar face as its rim. With
`UnimodalViewIsRupert`, `x` is Rupert. -/
def FaceNormalHalfPlane : Prop :=
  ∀ (x : Fin 7 → ℝ³) (k : ℕ) [NeZero k] (lab : ZMod k → Fin 7) (u d : ℝ³),
    3 ≤ k → Function.Injective lab →
    (∀ i, ⟪x (lab i), u⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (x (lab (i + 1)) - x (lab i)) (x (lab j) - x (lab i)) u) →
    (∀ m, (∀ j, m ≠ lab j) → 0 < ⟪x m, u⟫ ∧
      ∀ i, 0 ≤ det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u) →
    d ≠ 0 → ⟪d, u⟫ = 0 →
    (∀ i, (∃ m, (∀ j, m ≠ lab j) ∧
        det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u = 0) →
      0 < det3 (x (lab (i + 1)) - x (lab i)) u d) →
    HasUnimodalView x

/-! ## Symmetry of passages -/

/-- The passage of `K` through itself with inner rotation `Ri`, offset `o` and outer rotation `Ro`
has *margin* `δ`: The closed `δ`-ball about each point of the inner shadow lies in the outer shadow.
`HasClearance K δ` says that some passage has this property. -/
def PassageMargin (K : Finset ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) : Prop :=
  ∀ p ∈ convexHull ℝ (K : Set ℝ³),
    Metric.closedBall (o + proj_xy (Ri.toEuclideanLin p)) δ ⊆
      { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) }

/-- **The symmetry group acts on passages, on both bodies separately.** Replacing the inner body by
its image under one symmetry of `K`, and the outer body by its image under another, gives a passage
with the same shadows, so the same margin. Symmetries can have determinant `-1`: The factor
`diag(1,1,det)` flips the axis perpendicular to the screen, which does not change the projection and
keeps the rotation proper. -/
def PassageSymmetry : Prop :=
  ∀ (K : Finset ℝ³) (g h : Matrix (Fin 3) (Fin 3) ℝ),
    g ∈ Matrix.orthogonalGroup (Fin 3) ℝ → h ∈ Matrix.orthogonalGroup (Fin 3) ℝ →
    (∀ v ∈ K, g.toEuclideanLin v ∈ K) → (∀ v ∈ K, h.toEuclideanLin v ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Ri' = Matrix.diagonal ![1, 1, h.det] * Ri * h.transpose ∧
        Ro' = Matrix.diagonal ![1, 1, g.det] * Ro * g.transpose ∧
        { o + proj_xy (Ri'.toEuclideanLin p) | p ∈ convexHull ℝ (K : Set ℝ³) } =
          { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ (K : Set ℝ³) } ∧
        { proj_xy (Ro'.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) } =
          { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) } ∧
        ∀ δ : ℝ, PassageMargin K Ri' o Ro' δ ↔ PassageMargin K Ri o Ro δ

/-- **Mirror case: four passages from one.** If `K` has a symmetry `S` of determinant `-1`, such as
a mirror, a passage of margin `δ` gives three more of margin `δ` with the same offset: the flip
(inner body mirrored), the tip (outer body mirrored), and both. This is `PassageSymmetry` with `g`
and `h` in `{1, S}`. -/
def MirrorFourPassages : Prop :=
  ∀ (K : Finset ℝ³) (S : Matrix (Fin 3) (Fin 3) ℝ),
    S ∈ Matrix.orthogonalGroup (Fin 3) ℝ → S.det = -1 → (∀ v ∈ K, S.toEuclideanLin v ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Ri' = Matrix.diagonal ![1, 1, -1] * Ri * S.transpose ∧
        Ro' = Matrix.diagonal ![1, 1, -1] * Ro * S.transpose ∧
        ∀ δ : ℝ, PassageMargin K Ri o Ro δ →
          PassageMargin K Ri' o Ro δ ∧ PassageMargin K Ri o Ro' δ ∧ PassageMargin K Ri' o Ro' δ

/-- The seven points have a quadrilateral face: `x 0, .., x 3` lie on a plane and
`x 4, x 5, x 6` strictly below it. -/
def HasQuadFace (x : Fin 7 → ℝ³) : Prop :=
  ∃ (n : ℝ³) (h : ℝ), n ≠ 0 ∧ (∀ i : Fin 7, i.val < 4 → ⟪n, x i⟫ = h) ∧
    (∀ i : Fin 7, 4 ≤ i.val → ⟪n, x i⟫ < h)

/-- **The failure of the converse is not confined to one shape.** There are seven points in `ℝ³`
with a quadrilateral face, and a tolerance, such that every nearby seven points that still have a
quadrilateral face (the same four kept coplanar, the other three strictly below) have all vertices
exposed, a first-order passage, and no unimodal view. Closeness is measured in each point
separately. So the failure of `ExistsFirstOrderPassageWithoutUnimodalView` holds on a whole
neighborhood inside the family of point sets with a planar quadrilateral. -/
def ExistsOpenFamilyWithoutUnimodalView : Prop :=
  ∃ (x₀ : Fin 7 → ℝ³) (ε : ℝ), 0 < ε ∧ HasQuadFace x₀ ∧
    ∀ x : Fin 7 → ℝ³, (∀ i, dist (x i) (x₀ i) < ε) → HasQuadFace x →
      (∀ i, ∃ c : ℝ³, ∀ j, j ≠ i → ⟪c, x j⟫ < ⟪c, x i⟫) ∧
      HasFirstOrderPassage (univ.image x) ∧ ¬ HasUnimodalView x

-- At the end of MinimalityExtra/NoUnimodalOpen.lean (namespace MinimalityExtra):
-- theorem existsOpenFamilyWithoutUnimodalView : ExistsOpenFamilyWithoutUnimodalView :=
--   NoUniO.open_family

/-- **Septopert Classic is a limit of Rupert shapes.** Take the seven points of Septopert Classic,
with the exact integer coordinates of `septopert-classic.md` (the scale is `2^20` times that of the
main development). Every neighborhood of them contains seven different points that are Rupert. So
Septopert Classic is not in the interior of the set of Noperts. The nearby shapes move the last
vertex in the first coordinate. See `SymmetricIsLimitOfRupert` for all symmetric solids and
`SeptopertClassicNeedsItsSymmetry` for all moves of one vertex. -/
def SeptopertClassicIsLimitOfRupert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : Fin 7 → ℝ³,
    (∀ i j, |x i j - (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i j| < ε) ∧
    x ≠ ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] ∧
    IsRupert (Finset.univ.image x)

/-- **A symmetric solid is a limit of Rupert solids.** Let the points `v 0, ..., v (n - 1)` span a
solid, and let `g` be an isometry of space that maps each of them to one of them. If `g` is neither
the identity nor a point reflection, then arbitrarily small moves of the points give a Rupert set.
So a Nopert with a rotation, mirror or rotary reflection symmetry is not in the interior of the set of
Noperts with its number of vertices. The method says nothing about point reflections. -/
def SymmetricIsLimitOfRupert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g ≠ AffineIsometry.id →
      (∀ c : ℝ³, ⇑g ≠ AffineEquiv.pointReflection ℝ c) →
      ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧ IsRupert (Finset.univ.image w)

/-- **A robust Nopert has at most a central symmetry.** If a solid stays a Nopert under all small moves
of its vertices, then every isometry that maps its vertex set to itself is the identity or a point
reflection. -/
def RobustNopertSymmetry : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)) →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) →
      g = AffineIsometry.id ∨ ∃ c : ℝ³, ⇑g = AffineEquiv.pointReflection ℝ c

/-- **A robust Nopert with an odd number of vertices has no symmetry.** A point reflection pairs the
vertices, so with an odd number of them (for example seven) one vertex would be the center, which is
impossible for points in convex position. -/
def RobustOddNopertHasNoSymmetry : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), Odd n → (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)) →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g = AffineIsometry.id

/-- **Rigid to first order at every view.** Start from two coincident copies seen along `u` and move one
of them with the velocity field `x ↦ ω × x + τ`, `ω ≠ 0`. Then in some screen direction `m` (a direction
orthogonal to `u`) every vertex that is extreme in the direction `m` moves strictly outward. At a
special view several vertices can be extreme over one corner of the shadow, and all of them have to move
outward. -/
def RigidToFirstOrder {n : ℕ} (v : Fin n → ℝ³) : Prop :=
  ∀ u ω τ : ℝ³, u ≠ 0 → ω ≠ 0 → ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧
    ∀ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) → 0 < ⟪m, cross ω (v i) + τ⟫

/-- The shadow of the copy turned by `Ri` and shifted by `o` lies in the closed shadow of the copy turned
by `Ro`. Unlike in a Rupert passage, the two outlines may touch. -/
def ShadowFits {n : ℕ} (v : Fin n → ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i, o + proj_xy (Ri.toEuclideanLin (v i)) ∈
    convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (v j)))

/-- **A criterion for robust Noperts.** Suppose that the points `v` are rigid to first order at every
view, and that no shadow fits into a shadow, even with contact, except when the two copies have the same
orientation. Then all point families close to `v` are Noperts. Both conditions are pointwise: compactness
gives the uniform bounds.

A solid with 8 vertices and integer coordinates satisfies the hypotheses (`CompactSmall8.small8IsRobustNopert`).
`RobustNopertsExist` has solids for every large number of vertices, but gives no explicit one. The hypotheses
exclude every symmetry (`MinimalityExtra.eq_id_of_rigid`). For solids with a central symmetry
see `CentralRigidNopertIsRobust`. -/
def RigidNopertIsRobust : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **The vertices of a robust Nopert can be split.** Let `v` satisfy the hypotheses of `RigidNopertIsRobust`,
and let every `v i` be a vertex of the convex hull. Replace each vertex by one or more points: `σ` says which
of the `N` new points belong to which vertex. Then there are positions `w` for the new points, arbitrarily
close to the old vertices, such that `w` and all families close to `w` are Noperts with interior points and
with exactly `N` vertices.

It is not assumed that `v` has interior points, since this follows from rigidity
(`MinimalityExtra.interior_nonempty_of_rigid`). It is not claimed that `w` satisfies the hypotheses again. A
solid with 8 vertices satisfies them (see `RigidNopertIsRobust`). -/
def RigidNopertVerticesCanBeSplit : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    ∀ (N : ℕ) (σ : Fin N → Fin n), Function.Surjective σ → ∀ δ : ℝ, 0 < δ →
      ∃ w : Fin N → ℝ³, (∀ k, ‖w k - v (σ k)‖ < δ) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
          (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧
          (interior (convexHull ℝ (Set.range x))).Nonempty ∧ ¬ IsRupert (Finset.univ.image x)

/-- **One robust Nopert gives robust Noperts with every larger number of vertices.** If `n` points in convex
position satisfy the hypotheses of `RigidNopertIsRobust`, then for every `N ≥ n` there is a solid with `N`
vertices such that all families close to it are Noperts with `N` vertices. Such points are known for `n = 8`,
so there are robust Noperts with every number of vertices from 8 on (`CompactSmall8.robustNopertsFrom_eight`). -/
def RigidNopertGivesAllLargerNumbers : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    ∀ N : ℕ, n ≤ N → ∃ w : Fin N → ℝ³,
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
        (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧
        (interior (convexHull ℝ (Set.range x))).Nonempty ∧ ¬ IsRupert (Finset.univ.image x)

/-- **The criterion for centrally symmetric solids.** If `v` is symmetric about the point `c`, each
shadow also fits onto itself after a half-turn about the viewing direction. If this and the same
orientation are the only ways to fit a shadow into a shadow, and `v` is rigid to first order at every
view, then all point families close to `v` are Noperts, whether they are symmetric or not. No solid is
known that satisfies the hypotheses. -/
def CentralRigidNopertIsRobust : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c : ℝ³), (∀ i, ∃ j, v j = (2 : ℝ) • c - v i) → RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro ∨ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **Noperts that stay Noperts while they keep their rotations.** A solid with a rotation symmetry is a
limit of Rupert solids (`SymmetricIsLimitOfRupert`), so it is not robust under all small moves. It can be
robust under the moves that keep its rotations. Let `H` be a set of rotations (for example all rotation
symmetries of `v`). Suppose that `v` is rigid to first order at every view, and that a shadow fits into a
shadow, even with contact, only if the inner copy is the outer copy turned by some `h` in `H` first, or,
for a centrally symmetric `v`, this followed by the half-turn about the viewing direction. Then every
point family `w` close to `v` that is symmetric under `H` is a Nopert. The axes of `w` may be shifted: each
`h` need only map the points of `w` to themselves after a translation. No central symmetry of `w` is
required.

`H` need not be finite or a group. If `v` itself is not symmetric under `H`, there is no such `w` close to
`v`. With `H = {1}` this contains `RigidNopertIsRobust` and `CentralRigidNopertIsRobust`. Rigidity excludes
mirror symmetries (`RigidHasNoMirror`). No solid has been proved to satisfy the hypotheses. -/
def RigidNopertIsRobustInClass : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (H : Set (Matrix (Fin 3) (Fin 3) ℝ)), 0 < n → RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → ∃ h ∈ H, Ri = Ro * h ∨
        (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro * h) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (∀ h ∈ H, ∃ b : ℝ³, Set.MapsTo (fun x => h.toEuclideanLin x + b) (Set.range w) (Set.range w)) →
      ¬ IsRupert (Finset.univ.image w)

/-- **A mirror symmetry excludes rigidity.** Look along the normal `m` of the mirror plane through `c`.
Each corner of the shadow then lies under two mirror images (or one point of the plane), and a rotation
about an axis in the mirror plane moves them in opposite directions. -/
def RigidHasNoMirror : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c m : ℝ³), 0 < n → ‖m‖ = 1 →
    (∀ i, ∃ j, v j = v i - (2 * ⟪m, v i - c⟫) • m) → ¬ RigidToFirstOrder v

/-- **Such a Nopert is not isolated.** Suppose that the solid `v` satisfies the hypotheses of
`RigidNopertIsRobustInClass` for a set `H` of rotation symmetries of `v` with a common axis direction `e`.
Then there are Noperts arbitrarily close to `v` that are not similar to `v`: stretch `v` along `e`. -/
def RigidNopertWithAxisIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (H : Set (Matrix (Fin 3) (Fin 3) ℝ)) (e : ℝ³), e ≠ 0 →
    (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∀ h ∈ H, h ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ h.toEuclideanLin e = e ∧
      ∃ b : ℝ³, Set.MapsTo (fun x => h.toEuclideanLin x + b) (Set.range v) (Set.range v)) →
    RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → ∃ h ∈ H, Ri = Ro * h ∨
        (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro * h) →
    ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧ ¬ IsRupert (Finset.univ.image w) ∧
      ¬ ∃ (r : ℝ) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³), Set.range w = (fun x => r • f x) '' Set.range v

section DifferenceBody

/-- **The difference body of a Rupert solid is Rupert.** The *difference body* of a solid is the set of all
differences `a - b` of two of its points, a classical notion of convex geometry. If the solid `V` is Rupert, so is
every solid `D` with the same hull as the differences of the points of `V`; and the same holds for locally Rupert.
So a solid is a nopert if its difference body is one. Many solids have the same difference body.

Why: `-V` has a passage with the same two rotations as `V`, and passages with the same rotations can be added. -/
def DifferenceBodyIsRupert : Prop :=
  ∀ V D : Finset ℝ³,
    convexHull ℝ (D : Set ℝ³) = convexHull ℝ {x | ∃ a ∈ V, ∃ b ∈ V, x = a - b} →
    (IsRupert V → IsRupert D) ∧ (IsLocallyRupert V → IsLocallyRupert D)

end DifferenceBody

section MinkowskiSum

open scoped Pointwise in
/-- **Sums of solids that fit at the same rotations are Rupert.** Let the solid `D` have the hull
`a • hull V + b • hull W`, a Minkowski sum, with `a ≠ 0`. Suppose that at the rotations `R` (inner) and `O` (outer)
the solid `V` has a passage, and that the shadow of `W` fits into its own shadow at the same two rotations,
possibly with contact. The two offsets may differ. Then `D` is Rupert. If there are such rotations, arbitrarily
close to each other, with offsets arbitrarily close to zero, then `D` is locally Rupert.

`W` need not be a solid: It can be a segment or a polygon. For `W = V`, `a = 1` and `b = -1` this is
`DifferenceBodyIsRupert`. -/
def MinkowskiSumIsRupert : Prop :=
  ∀ (V W D : Finset ℝ³) (a b : ℝ), a ≠ 0 →
    convexHull ℝ (D : Set ℝ³) = a • convexHull ℝ (V : Set ℝ³) + b • convexHull ℝ (W : Set ℝ³) →
    let Fits (R O : Matrix (Fin 3) (Fin 3) ℝ) (o o' : EuclideanSpace ℝ (Fin 2)) : Prop :=
      {o + proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (V : Set ℝ³)} ⊆
          interior {proj_xy (O.toEuclideanLin p) | p ∈ convexHull ℝ (V : Set ℝ³)} ∧
        {o' + proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³)} ⊆
          {proj_xy (O.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³)}
    ((∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ o o', Fits R O o o') → IsRupert D) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ o o', (∀ i j, |(R - O) i j| < ε) ∧
        ‖o‖ < ε ∧ ‖o'‖ < ε ∧ Fits R O o o') → IsLocallyRupert D)

end MinkowskiSum

/-- **A region of solids around Septopert Classic that are not locally Rupert.** The solid with the parameters `x`, `z`, `c` has the apex `0`, the vertices
`p₀ = (-1,c,c)`, `p₁ = (c,-1,c)`, `p₂ = (c,c,-1)` next to it, and the vertices `z pᵢ + x pⱼ + x pₖ` opposite to them. It has the symmetry of a triangular pyramid, and `g`
is the cosine of the angle of two edges at the apex. Four inequalities, linear in `x`, `z`, `g`, say that the parameters lie inside a small tetrahedron, and there are
two of them, which overlap. Two faces of the second one belong to special solids: For `g = 0` the angles at the apex are right angles, and for `x - z = 1 / 2` the triangle
of the three vertices opposite to `p₀, p₁, p₂` is half as large as the triangle `p₀ p₁ p₂`. The faces themselves are not included. No such solid has passages
arbitrarily close to the trivial position. Septopert Classic is one of them, up to a scaling by `426431` and a translation. It is not claimed that all of these solids are Noperts:
Nothing is said about passages far from the trivial position.

Why: All views except the normals of the three mirrors are rigid to first order, because there are forces in balance at the corners of the shadow. They come from matrices
of integers, which are the same for all solids in a tetrahedron, or linear in the parameters. At the normals of the mirrors a second argument applies. -/
def SolidsAroundSeptopertClassicAreNotLocallyRupert : Prop :=
  let solid (x z c : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1],
      !₂[2 * c * x - z, c * x + c * z - x, c * x + c * z - x], !₂[c * x + c * z - x, 2 * c * x - z, c * x + c * z - x],
      !₂[c * x + c * z - x, c * x + c * z - x, 2 * c * x - z]]
  let Inside (x z c : ℝ) : Prop :=
    let g := (c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)
    (84000 * x + 45000 * z + 59000 * g < 79003 ∧ 285181 < 243000 * x + 351000 * z + 506000 * g ∧
      127841 < 270000 * x - 297000 * z - 23000 * g ∧ g < -1 / 1000) ∨
    (206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧
      1 / 2 < x - z ∧ g < 0)
  (∀ x z c : ℝ, Inside x z c → ¬ IsLocallyRupert (Finset.univ.image (solid x z c))) ∧
    ∃ x z c : ℝ, Inside x z c ∧ ∀ i,
      (![!₂[-514207, -514207, -514207], !₂[-940638, 327651, 327651], !₂[327651, -940638, 327651], !₂[327651, 327651, -940638],
        !₂[703968, 47788, 47788], !₂[47788, 703968, 47788], !₂[47788, 47788, 703968]] : Fin 7 → EuclideanSpace ℝ (Fin 3)) i =
      !₂[-514207, -514207, -514207] + (426431 : ℝ) • solid x z c i

/-- **Solids around the SeptopertM18 with right angles at the apex are not locally Rupert.** The solid has the apex `0`,
the vertices `-eᵢ` next to it, and the vertices `-(z eᵢ + x eⱼ + x eₖ)` opposite to them, for the unit vectors `e₀, e₁, e₂`.
Three linear inequalities say that `(x, z)` lies inside a small triangle; for `x - z = 1 / 2`, one of its sides, the
triangle of the last three vertices is half as large as the triangle of the first three. The pair `(64 / 81, 22 / 81)`,
which gives the SeptopertM18, is inside. The solids of `SolidsAroundSeptopertClassicAreNotLocallyRupert` have obtuse angles at
the apex; these are their limits. Nothing is said about passages far from the trivial position. -/
def RightAngledSolidsAroundSeptopertM18AreNotLocallyRupert : Prop :=
  let Inside (x z : ℝ) : Prop :=
    206590000 * x + 107540000 * z < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z ∧ 1 / 2 < x - z
  (∀ x z : ℝ, Inside x z → ¬ IsLocallyRupert (Finset.univ.image
    (![0, !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[-z, -x, -x], !₂[-x, -z, -x], !₂[-x, -x, -z]] :
      Fin 7 → EuclideanSpace ℝ (Fin 3)))) ∧
    Inside (64 / 81) (22 / 81)

/-- **Solids with three faces parallel to the axis that are not locally Rupert.** The solids are those of `SolidsAroundSeptopertClassicAreNotLocallyRupert`: the apex `0`,
the vertices `p₀ = (-1,c,c)`, `p₁ = (c,-1,c)`, `p₂ = (c,c,-1)` next to it, and the vertices `z pᵢ + x pⱼ + x pₖ` opposite to them; `g` is the cosine of the angle of two edges
at the apex. Here `x - z = 1 / 2`: the triangle of the three vertices opposite to `p₀, p₁, p₂` is half as large as the triangle `p₀ p₁ p₂`, and three faces are parallel
to the axis of symmetry. Two linear inequalities and `g ≤ 0` bound a small triangle of such solids; the side with right angles at the apex (`g = 0`) is included.
The parameters `x = 11 / 14`, `z = 2 / 7`, `c = 0` belong to it; they give the Septopert. Nothing is said about passages far from the trivial position.

Why: Seen along the axis, the three vertices are the middles of the sides of the shadow, and they are not corners. There is no first-order condition at a corner for them.
But if one of them is hidden behind its side, then the outer pose is tilted, and the width of the triangle forces the inner pose to be tilted at least as much. This gives a
condition for each of them, and with these conditions the views in question are rigid to first order. -/
def SolidsWithFacesParallelToTheAxisAreNotLocallyRupert : Prop :=
  let solid (x z c : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1],
      !₂[2 * c * x - z, c * x + c * z - x, c * x + c * z - x], !₂[c * x + c * z - x, 2 * c * x - z, c * x + c * z - x],
      !₂[c * x + c * z - x, c * x + c * z - x, 2 * c * x - z]]
  let Inside (x z c : ℝ) : Prop :=
    let g := (c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)
    x - z = 1 / 2 ∧ 206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧
      24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧ g ≤ 0
  (∀ x z c : ℝ, Inside x z c → ¬ IsLocallyRupert (Finset.univ.image (solid x z c))) ∧ Inside (11 / 14) (2 / 7) 0

section TriakisTetrahedra

/-- **Which triakis tetrahedra are locally Rupert.** The points `p = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` span a regular tetrahedron, and
`-a p` are the tops of pyramids on its faces. For `1/3 < a < 1` this is a triakis tetrahedron, and `a = 1` would be the cube.

If `a < 1/2`, then the shadow along `(1,1,1)` is a triangle. If `a > 1/√3`, then there is a motion at a view next to `(1,1,0)`, the normal of a mirror,
that makes the shadow narrower and higher. For `1/2 < a ≤ 1/√3` the solid is not locally Rupert: all views are rigid to first order, except the normals of
the mirrors, and there a second argument applies. For `a = 1/2` the views `(5,3,1)` and `(1,1,1)` and their images are not rigid to first order either, and
terms of second order show that no passages converge to them. -/
def TriakisTetrahedronIsLocallyRupertIff : Prop :=
  ∀ a : ℝ, -1 < a → a < 1 →
    (IsLocallyRupert (Finset.univ.image (![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-a, -a, -a], !₂[-a, a, a], !₂[a, -a, a], !₂[a, a, -a]] : Fin 8 → EuclideanSpace ℝ (Fin 3))) ↔ a < 1 / 2 ∨ 1 / √3 < a)

/-- **Noperts that are close to each other and not similar.** The points `p = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` span a regular tetrahedron, and
`-a p` are the tops of pyramids on its faces. If `a` is close enough to `11/20`, then this triakis tetrahedron is not Rupert, and two of them are similar
only if `a` is the same. So these Noperts can be deformed, with their symmetries, and stay Noperts.

`CompactTriakis/Family.lean` proves this with the kernel only. -/
def TriakisTetrahedraAreNoperts : Prop :=
  let solid (a : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-a, -a, -a], !₂[-a, a, a], !₂[a, -a, a], !₂[a, a, -a]]
  ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → ¬ Coplanar ℝ (Set.range (solid a)) ∧ ¬ IsRupert (Finset.univ.image (solid a))) ∧
    ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b

end TriakisTetrahedra

section ConstantWidth

/-- **A body of constant width is not Rupert.** Let `K` be a nonempty compact set whose width is the same
in every direction (the width in the direction `u` is the length of the projection of `K` to a line along
`u`). Then no shadow of `K`, turned and shifted in any way, lies in the interior of a shadow of `K`. The
ball is an example, and there are many others. The condition on the shadows is the one of `IsRupert`, which
has the convex hull of a finite set in place of `K`. `K` need not be convex.

For convex bodies this is implied by Theorem 2 of I. F. D. de Oliveira, T. Khovanova and Y. Shpilman,
"Lonely Solids", arXiv:2606.26135 (2026). -/
def ConstantWidthIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ), K.Nonempty → IsCompact K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

/-- **Shadows of a convex body of constant width fit only if they are equal.** If a shifted shadow of `K`
lies in a shadow of `K`, where the outlines may touch, then the two sets are equal. So the two shadows are
translates of each other. -/
def ConstantWidthShadowsFitOnlyIfEqual : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ), IsCompact K → Convex ℝ K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆ { proj_xy (Ro.toEuclideanLin p) | p ∈ K } →
      { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } = { proj_xy (Ro.toEuclideanLin p) | p ∈ K }

end ConstantWidth

section Margin

/-- The solid `K` has the *margin* `c`: For any two rotations `Ri`, `Ro` and any shift `o` there is a
direction `m` in the screen in which the inner shadow (turned by `Ri`, shifted by `o`) reaches farther than
the outer shadow (turned by `Ro`), by at least `c` times the distance of the two rotations. This distance is
the largest `‖Ri x - Ro x‖` over the unit vectors `x`. The point `p` is one that reaches farthest. For
`c = 0` this says that no shadow is smaller than another in all directions. A margin `c > 0` is a uniform
way of not being Rupert. For a polytope it is enough to look at the vertices. -/
def HasMargin (K : Set ℝ³) (c : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ o : EuclideanSpace ℝ (Fin 2), ∃ m : EuclideanSpace ℝ (Fin 2), ‖m‖ = 1 ∧
    ∃ p ∈ K, ∀ q ∈ K, ∀ x : ℝ³, ‖x‖ = 1 →
      c * ‖Ri.toEuclideanLin x - Ro.toEuclideanLin x‖ ≤
        ⟪m, o + proj_xy (Ri.toEuclideanLin p) - proj_xy (Ro.toEuclideanLin q)⟫

/-- **The margin of a nearby solid.** Suppose that in every direction `u` the sets `K` and `P` have farthest
points `x` and `y` with distance at most `δ`. If `K` has the margin `c ≥ δ`, then `P` has the margin
`c - δ`. It is not enough that `K` and `P` are close as sets: `x` and `y` have to be close for the same
`u`. -/
def MarginOfNearbySolid : Prop :=
  ∀ (K P : Set ℝ³) (c δ : ℝ), HasMargin K c → δ ≤ c →
    (∀ u : ℝ³, u ≠ 0 → ∃ x ∈ K, ∃ y ∈ P, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) ∧ (∀ q ∈ P, ⟪u, q⟫ ≤ ⟪u, y⟫) ∧
      ‖x - y‖ ≤ δ) →
    HasMargin P (c - δ)

/-- **Inscribed polytopes keep the margin.** Let `K` be a strictly convex body with the margin `c`. For
every `c' < c`, `c' ≥ 0`, and every large number `n` there are `n` points on the boundary of `K`, all of
them vertices of their convex hull, with the margin `c'`. -/
def InscribedPolytopesHaveMargin : Prop :=
  ∀ (K : Set ℝ³) (c c' : ℝ), IsCompact K → StrictConvex ℝ K → HasMargin K c → 0 ≤ c' → c' < c →
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧ HasMargin (Set.range v) c'

/-- **A margin gives the hypotheses of `RigidNopertIsRobust`.** If finitely many points have a margin
`c > 0`, then they are rigid to first order at every view, and a shadow fits into a shadow, even with
contact, only if the two copies have the same orientation. -/
def MarginImpliesRigid : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c : ℝ), 0 < c → HasMargin (Set.range v) c →
    RigidToFirstOrder v ∧
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro

/-- **Robust Noperts from a body with a margin.** Suppose that some strictly convex body `K` has a margin
`c > 0`. Then for every large number `n` there is a robust Nopert with `n` vertices: a solid, inscribed in
`K`, that stays a Nopert under all small moves of its vertices. The existence of such a body `K` is a
hypothesis here; see `BodyWithMarginExists`. -/
def RobustNopertsFromMargin : Prop :=
  ∀ (K : Set ℝ³) (c : ℝ), IsCompact K → StrictConvex ℝ K → 0 < c → HasMargin K c →
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range v))).Nonempty ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **A body with a margin exists.** Some strictly convex body has a positive margin. The proof finds a body
of constant width near the ball. It gives no explicit body. -/
def BodyWithMarginExists : Prop :=
  ∃ (K : Set ℝ³) (c : ℝ), IsCompact K ∧ StrictConvex ℝ K ∧ 0 < c ∧ HasMargin K c

/-- **Robust Noperts exist.** For every large number `n` there is a solid with `n` vertices that is not
Rupert and stays so under all small moves of its vertices: Any points `w i` at distance less than `ε` from the
points `v i` are again the `n` vertices of a solid, and this solid is not Rupert. The proof gives no explicit
number `N` and no explicit solid. -/
def RobustNopertsExist : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, ∃ ε : ℝ, 0 < ε ∧
    ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range w))).Nonempty ∧ ¬ IsRupert (Finset.univ.image w)

end Margin

/-- **The Septopert is a limit of Rupert shapes.** The points are the vertices of the Septopert with
integer coordinates. The symmetry is the cyclic permutation of the coordinates. -/
def SeptopertIsLimitOfRupert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) ∧
    IsRupert (Finset.univ.image w)

/-- **Every small move of one vertex is Rupert, unless it keeps the symmetry.** The solid `v` has seven
vertices and vertex 6 lies on the axis `(1, 1, 1)`. There is one radius `r > 0` for all vertices and all
directions: Move one vertex to any other point at distance less than `r`, not along the axis if it is
vertex 6. Then the new solid is Rupert. -/
def OneVertexMovesAreRupert (v : Fin 7 → ℝ³) : Prop :=
  ∃ r > 0, ∀ (i : Fin 7) (p : ℝ³), dist p (v i) < r → p ≠ v i →
    (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) → IsRupert (Finset.univ.image (Function.update v i p))

/-- **The Septopert needs its symmetry.** The Septopert has the symmetry of a triangular pyramid (the
permutations of the three coordinates). A small move of one vertex keeps the symmetry only if it moves
the apex along the axis; every other small move of one vertex gives a Rupert solid. -/
def SeptopertNeedsItsSymmetry : Prop :=
  OneVertexMovesAreRupert ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
    !₂[-4, -4, 3], !₂[7, 7, 7]]

/-- **Septopert Classic needs its symmetry**, in the same sense. This strengthens
`SeptopertClassicIsLimitOfRupert`, which moves one vertex in one direction. -/
def SeptopertClassicNeedsItsSymmetry : Prop :=
  OneVertexMovesAreRupert ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
    !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
    !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]]

/-- **Near the Septopert, only solids with its symmetry can be Noperts.** Move the seven vertices of the
Septopert, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid: a copy of it (its image under an isometry `g` of space) is
mapped to itself by all six permutations `π` of the coordinates. Up to similarity these symmetric solids near
the Septopert form a family with three parameters: The points are the permutations of `(a, b, b)` and of
`(c, d, d)`, and `(h, h, h)`. Not every member of the family is claimed to be a Nopert, and no value of `ε`
is given. See `SeptopertNeedsItsSymmetry` for moves of one vertex. -/
def SeptopertIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- **Near Septopert Classic, only solids with its symmetry can be Noperts.** Move the seven vertices of
Septopert Classic, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert,
or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of
`ε` is given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of Septopert Classic,
in particular around the members of the symmetric family there. See `SeptopertClassicNeedsItsSymmetry` for
moves of one vertex. -/
def SeptopertClassicIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- The solids with the symmetry of the Septopert have, up to similarity, three parameters. This is a chart of
that family near Septopert Classic, which is `p = 0` (with its coordinates multiplied by 100): The points are the
permutations of `(a, b, b)` and of `(c, d, d)`, and `(h, h, h)`, where `a, b, c, d, h` are affine functions of `p`. -/
noncomputable def septopertFamilyMember (p : Fin 3 → ℝ) : Fin 7 → ℝ³ :=
  let a := -94063800 + 17512 * p 0
  let b := 32765100 + 1029 * p 0 + 15463 * p 1
  let c := 70396800 + 9724 * p 0 - 14470 * p 1 + 13044 * p 2
  let d := 4778800 - 5437 * p 0 - 7481 * p 1 - 14137 * p 2
  let h := -51420700 - 18421 * p 0 - 1495 * p 1 + 15230 * p 2
  ![!₂[a, b, b], !₂[b, a, b], !₂[b, b, a], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[h, h, h]]

/-- The centers of 49 cubes with side 32 in the space of the parameters `p` of `septopertFamilyMember`. -/
def septopertFamilyCubes : List (ℤ × ℤ × ℤ) := [
  (-80, -16, -48), (-80, -16, -16), (-80, 16, -48), (-80, 16, -16), (-48, -16, -48), (-48, -16, -16),
  (-48, -16, 16), (-48, 16, -48), (-48, 16, -16), (-48, 16, 16), (-48, 48, -48), (-48, 48, -16),
  (-16, -16, -80), (-16, -16, -48), (-16, -16, -16), (-16, -16, 16), (-16, -16, 48), (-16, 16, -80),
  (-16, 16, -48), (-16, 16, -16), (-16, 16, 16), (-16, 48, -48), (-16, 48, -16), (-16, 48, 16),
  (-16, 80, -48), (-16, 80, -16), (16, -48, 16), (16, -48, 48), (16, -48, 80), (16, -16, -48),
  (16, -16, -16), (16, -16, 16), (16, -16, 48), (16, -16, 80), (16, 16, -48), (16, 16, -16),
  (16, 16, 16), (16, 16, 48), (16, 48, -16), (16, 48, 16), (48, -48, 16), (48, -48, 48),
  (48, -48, 80), (48, -16, 16), (48, -16, 48), (48, -16, 80), (48, 16, 16), (48, 16, 48),
  (80, -48, 80)]

/-- **Near a whole region of the Septopert's family, only solids with this symmetry can be Noperts.** The region
is the union of 49 cubes of the family, with Septopert Classic at a corner of some of them. There is one `ε > 0` for
the whole region: Move the seven vertices of any solid of the region, all at once and in any directions, by less than
`ε`. Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`. No value of `ε` is given, and it is not claimed that the solids of the region are Noperts. -/
def SeptopertFamilyIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ septopertFamilyCubes, ∀ p : Fin 3 → ℝ,
    |p 0 - c.1| ≤ 16 ∧ |p 1 - c.2.1| ≤ 16 ∧ |p 2 - c.2.2| ≤ 16 →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - septopertFamilyMember p i‖ < ε) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
          g (w i) (π k) = g (w j) k

/-- **Near the SeptopertM18, only solids with its symmetry can be Noperts.** Move the seven vertices of the
SeptopertM18, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of `ε` is
given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of the SeptopertM18. The
coordinates are 32 times those of `septopertM18Pulled 0`. Not every symmetric solid nearby is a Nopert: pulling
out one vertex along the axis keeps the symmetry and makes the solid locally Rupert
(`PulledSeptopertM18IsLocallyRupert`). -/
def SeptopertM18IsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- **Views along an arc where a solid with a three-fold axis is only just rigid.** The solid has the apex `0`, the neighbors
`p 0`, `p 1`, `p 2` of the apex, at distance `1` and with the same product `g` for any two of them, and the three vertices
`x p i + x p j + z p k`. The SeptopertM18 is similar to the one with `x = 64/81`, `z = 22/81`, `g = 0`; `x₀` and `z₀` can be these
numbers, or others with the inequalities below.

Look along `p 2 - t p 0` with `0 ≤ t ≤ z / x`, or nearly so. For `g ≤ 0` the angles at the apex are at least right angles. Then no
shadow fits into this one after a small rotation, not even with contact, except in the trivial way. One number `δ` serves for all
these views and for all solids of this kind close to the first one. To first order there is a motion that keeps the shadow inside.
Along it one edge at the apex becomes more nearly perpendicular to the view, so its shadow gets longer, but it already spans the
outline there, because the angle at the apex is not acute. -/
def ThreefoldArcIsRigid : Prop :=
  ∀ x₀ z₀ : ℝ, 1 / 2 < x₀ → x₀ < 1 → 0 < z₀ → z₀ < x₀ ^ 2 → x₀ * (1 - x₀) < z₀ * (x₀ + z₀) →
    z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g t b : ℝ, |x - x₀| < δ → |z - z₀| < δ → -δ < g → g ≤ 0 →
      -δ < t → t < z₀ / x₀ + δ → |b| < δ →
      ∀ p : Fin 3 → ℝ³, (∀ i, ⟪p i, p i⟫ = 1) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = g) →
      ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        proj_xy (Ro.toEuclideanLin (p 2 - t • p 0 - b • p 1)) = 0 → (∀ i j, |(Ri - Ro) i j| < δ) →
        ∀ o, ShadowFits ![0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2,
          x • p 0 + x • p 1 + z • p 2] Ri o Ro → Ri = Ro ∧ o = 0

/-- **Views along a mirror normal of a solid with a three-fold axis.** The solid has the apex `0`, the neighbors `p 0`, `p 1`, `p 2` of the
apex, at distance `1` and with the same product `g` for any two of them, and the three vertices `x p i + x p j + z p k`. It has a mirror that
exchanges `p 0` and `p 2`. The SeptopertM18 is similar to the one with `x = 64/81`, `z = 22/81`, `g = 0`.

Look along `p 0 - p 2`, or nearly so. Suppose that a shadow fits into this one after a small rotation, perhaps with contact. Then it is
the same shadow, not shifted: Either the two rotations are equal, or the inner copy is the mirror image of the outer one. One number `δ`
serves for all these views and for all solids of this kind close to the first one. The angles at the apex can be a little smaller or
larger than right angles. -/
def ThreefoldMirrorNormalIsRigid : Prop :=
  ∀ x₀ z₀ : ℝ, 0 < z₀ → z₀ < x₀ → x₀ < 1 → 1 < 2 * x₀ + z₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g| < δ →
      ∀ p : Fin 3 → ℝ³, (∀ i, ⟪p i, p i⟫ = 1) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = g) →
      ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (∀ i, |proj_xy (Ro.toEuclideanLin (p 0 - p 2)) i| < δ) → (∀ i j, |(Ri - Ro) i j| < δ) →
        ∀ o, ShadowFits ![0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2,
          x • p 0 + x • p 1 + z • p 2] Ri o Ro →
          o = 0 ∧ (Ri = Ro ∨ (proj_xy (Ri.toEuclideanLin (p 0)) = proj_xy (Ro.toEuclideanLin (p 2)) ∧
            proj_xy (Ri.toEuclideanLin (p 1)) = proj_xy (Ro.toEuclideanLin (p 1)) ∧
            proj_xy (Ri.toEuclideanLin (p 2)) = proj_xy (Ro.toEuclideanLin (p 0))))

open scoped EuclideanGeometry in
/-- **Near the SeptopertM18, symmetric solids with acute angles at the apex are locally Rupert.** Here the solid `w` is close to the SeptopertM18
and has the symmetry of a triangular pyramid, as in `SeptopertM18IsLocallyUnique`. The three angles at the apex are then equal, and one of
them is named. `PulledSeptopertM18IsLocallyRupert` is about the solids in which only the apex moves. -/
def AcuteSolidsNearSeptopertM18AreLocallyRupert : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] : Fin 7 → ℝ³) i‖ < ε) →
    (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) →
    ∠ (w 0) (w 6) (w 1) < Real.pi / 2 → IsLocallyRupert (Finset.univ.image w)

open scoped EuclideanGeometry in
/-- **Near the Septopert, the symmetry and right angles at the apex are not enough.** Arbitrarily close to the Septopert there
are locally Rupert solids `w` that still have the symmetry of a triangular pyramid and three right angles at the apex. This is
different from the SeptopertM18, near which all such solids are Noperts. The reason is the shadow along the axis: That of
the Septopert is a triangle with three other vertices at the midpoints of its sides. When these three move inward by any
amount, only the corners of the triangle remain on the outline, and `TriangularShadowIsLocallyRupert` applies. -/
def SymmetricLocallyRupertSolidsNearSeptopert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7],
      !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, w i (π k) = w j k) ∧
    ∠ (w 0) (w 6) (w 1) = Real.pi / 2 ∧ ∠ (w 1) (w 6) (w 2) = Real.pi / 2 ∧
    ∠ (w 2) (w 6) (w 0) = Real.pi / 2 ∧ IsLocallyRupert (Finset.univ.image w)

open scoped EuclideanGeometry in
/-- **Necessary conditions for a Nopert near the Septopert.** Move the seven vertices of the Septopert, all at once and in any
directions, by less than some `ε > 0`. If the new solid is not Rupert, then three things hold. It still has the symmetry of a
triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. The three angles at the apex `w 6` are at least 90 degrees.
And the sides of the small triangle `w 3`, `w 4`, `w 5` are at least half as long as those of the large triangle `w 0`, `w 1`,
`w 2`. The Septopert itself has right angles and the ratio one half, so it is on the boundary of both conditions. No value
of `ε` is given. We do not know whether the three conditions are also sufficient. -/
def NopertsNearSeptopertSatisfy : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) →
    ¬ IsRupert (Finset.univ.image w) →
      (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) ∧
        (Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0)) ∧
        dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4)

open scoped RealInnerProductSpace EuclideanGeometry in
/-- **Necessary conditions for a symmetric Nopert.** The solid has an apex `a`, three vertices `p 0`, `p 1`, `p 2` next to it, and three
more vertices `q 0`, `q 1`, `q 2`, with `q k` opposite to `p k`. It has the symmetry of a triangular pyramid: Every permutation of the
indices comes from a motion or a reflection that fixes `a`. And its faces are those of the Septopert. By symmetry it is enough to name
one face of each kind, with an outer normal `n`: the triangle `a`, `p 0`, `p 1`, the triangle `p 0`, `p 1`, `q 2`, and the triangle
`q 0`, `q 1`, `q 2`. (The fourth kind `p 0`, `q 1`, `q 2` follows.)

If such a solid is not locally Rupert, in particular if it is a Nopert, then five things hold:
* The angles at the apex are at least 90 degrees.
* The sides of the triangle `q` are at least half as long as those of the triangle `p`.
* The edge from `p 2` to `q 1` and the edge from `p 0` to `q 2` do not form an acute angle, as vectors.
* `q 2` is closer than `p 0` to the plane of the face `a`, `p 1`, `p 2`, which is opposite to `p 0`.
* Go from `a` in the direction of the midpoint of the edge `p 0`, `p 1`. In this direction, `q 1` (and by symmetry `q 0`) is farther away than
  `p 0` and `p 1`.

The solid can be far from the Septopert, and the Septopert is on the boundary of the first two conditions. The five conditions are not
sufficient: `ThreefoldNear.isLocallyRupert_cap_face` gives more solids that are locally Rupert.

Why: If the third or fourth condition fails, there is a view next to the edge from `p 0` to `q 2` with one hill
(`OneHillNextToAViewIsLocallyRupert`). If the fifth fails, there is one next to the direction from `a` to the midpoint, or else two sides of
the shadow can slide along themselves (`FiveSidedShadowWithSlidingSidesIsFree`). If the second fails, the shadow along the axis is a triangle
(`TriangularShadowIsLocallyRupert`). If only the first fails, the apex is an acute corner (`AcuteCornerIsLocallyRupert`).
See `NopertsNearSeptopertSatisfy` for solids near the Septopert, where the symmetry
is a conclusion. -/
def SymmetricNopertsSatisfy : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³),
    (∀ π : Equiv.Perm (Fin 3), ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k)) →
    (∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0) →
    (∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, p 2 - p 0⟫ < 0 ∧
      ⟪n, q 0 - p 0⟫ < 0 ∧ ⟪n, q 1 - p 0⟫ < 0) →
    (∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ∀ k, ⟪n, p k - q 0⟫ < 0) →
    ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
      Real.pi / 2 ≤ ∠ (p 0) a (p 1) ∧
      dist (p 0) (p 1) ≤ 2 * dist (q 0) (q 1) ∧
      ⟪q 1 - p 2, q 2 - p 0⟫ ≤ 0 ∧
      (∀ n : ℝ³, ⟪n, p 1 - a⟫ = 0 → ⟪n, p 2 - a⟫ = 0 → 0 < ⟪n, p 0 - a⟫ → ⟪n, q 2 - a⟫ < ⟪n, p 0 - a⟫) ∧
      0 < ⟪q 1 - p 0, midpoint ℝ (p 0) (p 1) - a⟫

open scoped RealInnerProductSpace in
/-- **A symmetric solid with the faces of the Septopert.** The solid has an apex `a`, three vertices `p 0`, `p 1`, `p 2` next to it, and three
more vertices `q 0`, `q 1`, `q 2`, with `q k` opposite to `p k`. It has the symmetry of a triangular pyramid, and its faces are those of the
Septopert. These are the hypotheses of `SymmetricNopertsSatisfy`, which explains them. -/
structure IsSymmetricSeptopertType (a : ℝ³) (p q : Fin 3 → ℝ³) : Prop where
  symmetry : ∀ π : Equiv.Perm (Fin 3), ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k)
  face_app : ∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0
  face_ppq : ∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, p 2 - p 0⟫ < 0 ∧
    ⟪n, q 0 - p 0⟫ < 0 ∧ ⟪n, q 1 - p 0⟫ < 0
  face_qqq : ∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ∀ k, ⟪n, p k - q 0⟫ < 0

/-- **Every symmetric Nopert with the faces of the Septopert is similar to a solid of the 49 cubes.** These cubes are a small region in the
three-parameter family of all such solids (`septopertFamilyMember`), and Septopert Classic is a corner of some of them. So the search for
these Noperts can stop there. The theorem says more: Outside the cubes, every symmetric solid of this kind is locally Rupert. It is not claimed
that the solids in the cubes are Noperts.

Why: A solid of this kind that is not locally Rupert satisfies the five conditions of `SymmetricNopertsSatisfy`, and one more for every view in
the plane of a face at the apex (`ThreefoldNear.isLocallyRupert_cap_face`). A tree with 1144 leaves cuts the space of the three parameters into
boxes. In each box, one of these conditions fails everywhere, or the whole box is in the cubes. -/
def SymmetricNopertsLieInCubes : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertFamilyCubes, ∃ t : Fin 3 → ℝ, (|t 0 - c.1| ≤ 16 ∧ |t 1 - c.2.1| ≤ 16 ∧ |t 2 - c.2.2| ≤ 16) ∧
      ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
        ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • septopertFamilyMember t i)

section SeptopertRegion

/-- The cosine of the angles at the apex of `symmetricSeptopert (x, z, m)`. -/
noncomputable def septopertCos (m : ℝ) : ℝ := (1 - 2 * m) / (m ^ 2 + 2)

/-- **The symmetric solids with the faces of the Septopert, up to similarity.** The three numbers are `c = (x, z, m)`. The apex is `0` (the last
point). Its neighbors `p 0`, `p 1`, `p 2` are `(-m, 1, 1)` and its permutations. The other three vertices are
`q k = z • p k + x • (p i + p j)`, where `i`, `j`, `k` are different. The formulas define seven points for any three numbers. The solid has the faces of
the Septopert if `-1 < m < 2`, `0 < z < x` and `1 < 2 x + z` (`SymmetricSeptopertHasFaces`). -/
noncomputable def symmetricSeptopert (c : ℝ × ℝ × ℝ) : Fin 7 → ℝ³ :=
  let (x, z, m) := c
  ![!₂[-m, 1, 1], !₂[1, -m, 1], !₂[1, 1, -m],
    !₂[2 * x - m * z, z + x * (1 - m), z + x * (1 - m)], !₂[z + x * (1 - m), 2 * x - m * z, z + x * (1 - m)],
    !₂[z + x * (1 - m), z + x * (1 - m), 2 * x - m * z], 0]

/-- **Three walls.** Conditions for the solid with the numbers `x`, `z` and the cosine `g` at the apex.

* `half`: The triangle `q 0`, `q 1`, `q 2` is at least half as large as the triangle `p 0`, `p 1`, `p 2`.
* `edge`: The angle between `q 1 - p 2` and `q 2 - p 0` is at least 90 degrees.
* `face`: Look along `p 0 + r p 1`, and move the solid such that on the screen the edges `p 0 p 1` and `p 2 q 1` slide along their own lines. If the first
  expression is positive (`p 1` is above the least steep plane through `p 2` and `q 1`), then the second one is not negative (`q 0` does not move to the
  inner side of the line `q 0 p 2`). -/
structure SeptopertWalls (x z g : ℝ) : Prop where
  half : 1 / 2 ≤ x - z
  edge : (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2 ≤ 0
  face : ∀ r : ℝ,
    0 < (2 * x ^ 2 - 2 * x + 1 + x * z - z + g * (4 * x ^ 2 + 2 * x * z - 5 * x - z + 1)) * r -
      ((1 + g) * (x * (1 - x)) + x * z - g * (1 - x - z ^ 2)) →
    0 ≤ (g ^ 2 * (2 * x ^ 2 - 3 * x + z + 1) + g * (4 * x ^ 2 + 6 * x * z - 2 * x + z ^ 2 - 5 * z) +
        (2 * x ^ 2 + 2 * x * z - 3 * x + z ^ 2 + 1)) +
      (g ^ 2 * (14 * x ^ 2 + 12 * x * z - 13 * x + 2 * z ^ 2 - 7 * z + 2) + g * (4 * x ^ 2 + 4 * x * z - 6 * x + 2 * z ^ 2 + 4) +
        (-2 * x ^ 2 + 3 * x - z - 2)) * r +
      (g ^ 2 * (2 * x ^ 2 - 2 * x + 1) + g * (4 * x ^ 2 + 6 * x * z - 4 * x + z ^ 2 - 3 * z) +
        (2 * x ^ 2 + 2 * x * z - 2 * x + z ^ 2 - z + 1)) * r ^ 2

/-- **The region for the symmetric Noperts with the faces of the Septopert.** It is a closed and bounded set of triples `(x, z, m)`. The condition
`1 / 2 ≤ m` is one more wall: The angles at the apex are at least 90 degrees. The conditions `m ≤ 2`, `0 ≤ z` and `x ≤ 1` only cut off
parts far away. -/
def septopertRegion : Set (ℝ × ℝ × ℝ) :=
  {c | (1 / 2 ≤ c.2.2 ∧ c.2.2 ≤ 2) ∧ 0 ≤ c.2.1 ∧ c.1 ≤ 1 ∧ SeptopertWalls c.1 c.2.1 (septopertCos c.2.2)}

/-- The solids `symmetricSeptopert (x, z, m)` have the symmetry and the faces of the Septopert, if the three numbers satisfy simple inequalities. All
triples in the region satisfy them. -/
def SymmetricSeptopertHasFaces : Prop :=
  (∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z →
    let v := symmetricSeptopert (x, z, m)
    IsSymmetricSeptopertType (v 6) ![v 0, v 1, v 2] ![v 3, v 4, v 5]) ∧
  ∀ c ∈ septopertRegion, c.2.2 < 2 ∧ 0 < c.2.1 ∧ c.2.1 < c.1 ∧ 1 < 2 * c.1 + c.2.1

/-- **Outside the region, every symmetric solid with the faces of the Septopert is locally Rupert.** This is about all solids outside, also those
far away. It is not claimed that the solids in the region are Noperts. (By computation, the region also contains some Rupert solids, next to one of its
corners.)

Why: Each condition of the region comes from one kind of passage. See `SymmetricNopertsSatisfy` and `ThreefoldNear.isLocallyRupert_cap_face`. -/
def OutsideSeptopertRegionIsLocallyRupert : Prop :=
  ∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z → (x, z, m) ∉ septopertRegion →
    IsLocallyRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))

/-- **Every symmetric Nopert with the faces of the Septopert is similar to a solid of the region.** By `NopertWithThirdTurnHasMirrors`, this
includes all Noperts with at most seven vertices and a third of a turn. `SymmetricNopertsLieInCubes` uses the same conditions, and gives small cubes
instead of the exact inequalities. -/
def SymmetricNopertsLieInRegion : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertRegion, ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert c i)

/-- The numbers `(x, z, m)` of Septopert Classic. -/
noncomputable def septopertClassicNumbers : ℝ × ℝ × ℝ :=
  (253036491799 / 318920147073, 88035437539 / 318920147073, 426431 / 841858)

/-- Septopert Classic is in the region: Scale the solid with its numbers by `841858`, and move the apex to `(-514207, -514207, -514207)`. -/
def SeptopertClassicIsInRegion : Prop :=
  septopertClassicNumbers ∈ septopertRegion ∧
  ∀ i, (841858 : ℝ) • symmetricSeptopert septopertClassicNumbers i + !₂[-514207, -514207, -514207] =
    (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651], !₂[327651, 327651, -940638],
      !₂[703968, 47788, 47788], !₂[47788, 703968, 47788], !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i

/-- **The island of Septopert Classic is enclosed.** Change the three numbers continuously, from a triple in the region (for example that of Septopert
Classic) to a triple outside. Then there is a locally Rupert solid on the way, before the end. This holds for all paths: Solids on the way may
also be flat or have other faces.

The second part says the same for a connected set of triples: If it contains no locally Rupert solid and meets the region, it is in the region. So
all Noperts that can be reached from Septopert Classic through Noperts of the family are in the region.

Why: The region is closed. All its solids have the faces of the Septopert, and so do the solids next to it. Those next to it and outside are locally
Rupert (`OutsideSeptopertRegionIsLocallyRupert`). So a path that leaves the region meets one of them right after it leaves. -/
def SeptopertRegionIsEnclosed : Prop :=
  (∀ γ : unitInterval → ℝ × ℝ × ℝ, Continuous γ → γ 0 ∈ septopertRegion → γ 1 ∉ septopertRegion →
    ∃ t < 1, IsLocallyRupert (Finset.univ.image (symmetricSeptopert (γ t)))) ∧
  ∀ S : Set (ℝ × ℝ × ℝ), IsPreconnected S → (S ∩ septopertRegion).Nonempty →
    (∀ c ∈ S, ¬ IsLocallyRupert (Finset.univ.image (symmetricSeptopert c))) → S ⊆ septopertRegion

/-- **The region of Septopert Classic is a small bounded set.** It is compact (closed and bounded), and it lies in the box
`0.774 ≤ x ≤ 0.809`, `0.25 ≤ z ≤ 0.305`, `0.5 ≤ m ≤ 0.54`. The sides of the box are `0.035`, `0.055` and `0.04`. The last condition says that the
angles at the apex are at least 90 degrees and at most about 92 degrees: The cosine `septopertCos m` is between `0` and `-0.035`. The region is not
empty, since it contains Septopert Classic (`SeptopertClassicIsInRegion`).

The second part says what this means for all solids with the symmetry and the faces of the Septopert: Each of them that is not locally Rupert is
similar to a solid with its three numbers in this box. In particular, this holds for all Noperts among them.

Why: The walls `half` and `edge` and the condition `1 / 2 ≤ m` bound the region on three sides. For the last side, the wall `face` with the one value
`r = 17 / 25` is enough: Its first expression is always positive. Its second expression grows with `z`. So we can insert the largest `z` that
`half` or `edge` allows, and see that it is negative outside the box. The box is not the smallest one. (By computation, the smallest one is only
slightly smaller: `0.7747 < x < 0.8074`, `0.2530 < z < 0.3043`, `0.5 ≤ m < 0.5396`.) -/
def SeptopertRegionIsSmall : Prop :=
  IsCompact septopertRegion ∧
  (∀ c ∈ septopertRegion, (0.774 ≤ c.1 ∧ c.1 ≤ 0.809) ∧ (0.25 ≤ c.2.1 ∧ c.2.1 ≤ 0.305) ∧ (0.5 ≤ c.2.2 ∧ c.2.2 ≤ 0.54)) ∧
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ x z m : ℝ, (0.774 ≤ x ∧ x ≤ 0.809) ∧ (0.25 ≤ z ∧ z ≤ 0.305) ∧ (0.5 ≤ m ∧ m ≤ 0.54) ∧ ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert (x, z, m) i)

end SeptopertRegion

section ClosedFitBelow

/-- **Solids below a closed fit are Rupert.** Here `symmetricSeptopert (x, z, m)` is the symmetric solid with the faces of the Septopert, scaled such that the edges
at the apex have the length `√(m² + 2)`, and `g` is the cosine of the angles between them. The numbers `t`, `f` describe a direction for the outer copy, and
`r`, `L` are two square roots. Suppose that the last five inequalities hold for `x`, `z`, `g`, `t`, `f`. Then the solids with the same `x` and `g` and a smaller
`z'`, down to `6/25`, are Rupert. The equality signs are allowed, and so the solids with the numbers `(x, z, m)` can form a surface that separates these Rupert
solids from others. The motion is far from the trivial one.

Why: Look at the inner copy along `p 1 - p 2`, the normal of a mirror. Its shadow is a pentagon with the corners `(0,0)`, `(1-g,1)`, `(1-x-g(x+z), x+z)`,
`(1-z-2gx, 2x)`; also `(1,0)` is on its lower side or a corner. In the shadow of the outer copy, take only the quadrilateral of `p 0`, `p 1`, `p 2`, `q 1`. With the
same scale, it has the corners `(0,0)`, `(L,0)`, `(U,1/r)`, `(X,Y/r)`. The last three conditions say that three corners of the pentagon do not lie beyond three
sides. When `z` decreases, with both directions fixed, two of these distances become positive, and the other corners stay inside. Then a small increase of `t` and a
small shift make all distances positive. See `ClosedFitBelow.isRupert_below` for conditions without numbers. -/
def SolidsBelowAClosedFitAreRupert : Prop :=
  ∀ x z z' m g t f r L U X Y : ℝ, g = septopertCos m → 79 / 100 ≤ x → x ≤ 81 / 100 → -3 / 200 ≤ g → g ≤ 0 → z ≤ 7 / 25 →
    1 / 10 ≤ t → t ≤ 1 / 5 → 27 / 100 ≤ f → f ≤ 11 / 25 →
    0 < r → r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2 → 0 < L → L ^ 2 = 2 * (1 - g) * (1 - f ^ 2) →
    U = L / 2 + 3 * (1 - g) / 2 * t * f / r →
    X = (1 + z - x) / 2 * L + ((1 + x - z) * (1 - g) / 2 * t - (2 * x + z - 1) * (1 + 2 * g) / 3) * f / r →
    Y = (1 + x - z) / 3 + (2 * x + z - 1) * t →
    2 * x * r ≤ 1 → r * (x + z) ≤ Y →
    0 ≤ L - (1 - g) - r * (L - U) →
    0 ≤ Y * (1 - x - g * (x + z)) - r * X * (x + z) →
    0 ≤ U * Y - X + (1 - z - 2 * g * x) * (1 - Y) - r * (2 * x) * (U - X) →
    6 / 25 ≤ z' → z' < z → IsRupert (Finset.univ.image (symmetricSeptopert (x, z', m)))

/-- **The region of the symmetric Noperts also contains Rupert solids.** All solids in a small box are Rupert, by `SolidsBelowAClosedFitAreRupert` with
`t = 29/200` and `f = 707/2000`. The second part says that a solid of the box is in `septopertRegion`. So the conditions of this region are
necessary for a Nopert, but not sufficient. -/
def SeptopertRegionContainsRupertSolids : Prop :=
  (∀ x z m : ℝ, 161 / 200 ≤ x → x ≤ 8051 / 10000 → 6 / 25 ≤ z → z ≤ 51 / 200 → 1 / 2 ≤ m → m ≤ 10001 / 20000 →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  (161 / 200, 51 / 200, 10001 / 20000) ∈ septopertRegion

end ClosedFitBelow

section BelowFifthPlane

/-- **All solids of the region below a plane are Rupert.** So a symmetric Nopert with the faces of the Septopert satisfies one more linear inequality,
`4.2146 ≤ 3 x + 7 z + 8 g`, where `g` is the cosine of the angles at the apex. The plane cuts off one corner of `septopertRegion`. The second part says that the
corner is not empty. It is not claimed that the solids above the plane are Noperts.

Why: Below the plane, `(x, g)` lies in one of two small triangles. For each `(x, g)` there is a closed fit with a slightly larger `z`, and
`SolidsBelowAClosedFitAreRupert` applies. The direction of this fit is a rational function of `x` and `g`. -/
def SolidsBelowAPlaneAreRupert : Prop :=
  (∀ x z m : ℝ, (x, z, m) ∈ septopertRegion → 3 * x + 7 * z + 8 * septopertCos m < 21073 / 5000 →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  ∃ x z m : ℝ, (x, z, m) ∈ septopertRegion ∧ 3 * x + 7 * z + 8 * septopertCos m < 21073 / 5000

end BelowFifthPlane

section SeptopertIsland

/-- **The island of Septopert Classic**, bounded by five walls: the conditions of `septopertRegion`, and one linear inequality. As before, a triple
`(x, z, m)` stands for the solid `symmetricSeptopert (x, z, m)`, and `septopertCos m` is the cosine of the angles at its apex. -/
def septopertIsland : Set (ℝ × ℝ × ℝ) :=
  septopertRegion ∩ {c | 4.2146 ≤ 3 * c.1 + 7 * c.2.1 + 8 * septopertCos c.2.2}

/-- **Outside the island, every symmetric solid with the faces of the Septopert is Rupert.**

1. Septopert Classic is on the island.
2. All solids outside, near and far, are Rupert.
3. So each Nopert with the symmetry and the faces of the Septopert is similar to a solid of the island.
4. Each continuous path from the island to a point outside passes through a Rupert solid before its end.

By `SeptopertRegionIsSmall`, the island is small. It is not claimed that all solids of the island are Noperts. By computation, there are Rupert solids
between the plane and the true end of the Noperts, which is a slightly curved surface very close to the plane.

Why: For the first four walls, a small motion is enough (`OutsideSeptopertRegionIsLocallyRupert`). Beyond the plane, the passage is far from the
trivial one (`SolidsBelowAPlaneAreRupert`). -/
def OutsideSeptopertIslandIsRupert : Prop :=
  septopertClassicNumbers ∈ septopertIsland ∧
  (∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z → (x, z, m) ∉ septopertIsland →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  (∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertIsland, ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert c i)) ∧
  ∀ γ : unitInterval → ℝ × ℝ × ℝ, Continuous γ → γ 0 ∈ septopertIsland → γ 1 ∉ septopertIsland →
    ∃ t < 1, IsRupert (Finset.univ.image (symmetricSeptopert (γ t)))

end SeptopertIsland

/-- **Near every symmetric Nopert with the faces of the Septopert, only solids with the same kind of symmetry can be Noperts.** There is one
number `ε > 0` for all these Noperts: Take any of them, and move its seven vertices, all at once and in any directions, by less than `ε` times
the length of the edge from `p 0` to `p 1`. Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`. No value of `ε` is given. The solid at the start only has to be not locally Rupert, so this holds in particular
for every Nopert.

This is `SeptopertFamilyIsLocallyUnique`, for the region where all these Noperts are (`SymmetricNopertsLieInCubes`). -/
def SymmetricNopertsAreLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q →
    ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i‖ < ε * dist (p 0) (p 1)) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **The size of the neighborhood in `SeptopertFamilyIsLocallyUnique`.** Take any solid of the 49 cubes and move its seven vertices, all at
once and in any directions, by at most `120`. (The coordinates of these solids are about `10 ^ 8`, so this is about `7 / 10 ^ 7` of an edge.)
Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. -/
def SeptopertFamilyIsUniqueWithin120 : Prop :=
  ∀ c ∈ septopertFamilyCubes, ∀ p : Fin 3 → ℝ, |p 0 - c.1| ≤ 16 ∧ |p 1 - c.2.1| ≤ 16 ∧ |p 2 - c.2.2| ≤ 16 →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - septopertFamilyMember p i‖ ≤ 120) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **The size of the neighborhood in `SymmetricNopertsAreLocallyUnique`.** Take any symmetric Nopert with the faces of the Septopert, and move
its seven vertices, all at once and in any directions, by at most `1 / 2000000` of the length of the edge from `p 0` to `p 1`. Then the new
solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. The solid at the start only
has to be not locally Rupert. -/
def SymmetricNopertsAreUniqueWithin : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i‖ ≤ 1 / 2000000 * dist (p 0) (p 1)) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **Near the SeptopertM12, only solids with its symmetry can be Noperts.** Move the seven vertices of the
SeptopertM12, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of `ε` is
given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of the SeptopertM12. The
coordinates are 16 times those of the solid in `SeptopertM12.lean`. -/
def SeptopertM12IsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-11, 7, 7], !₂[7, -11, 7],
      !₂[7, 7, -11], !₂[12, 3, 3], !₂[3, 12, 3],
      !₂[3, 3, 12], !₂[-5, -5, -5]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

section EqualWidth

/-- **No passage with equal widths.** If the inner and outer shadows of a nonempty convex body have
the same width in some direction of the screen, then the inner shadow, however it is translated,
does not fit in the interior of the outer one. -/
def NoEqualWidthPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ m : EuclideanSpace ℝ (Fin 2), ‖m‖ = 1 →
    Metric.diam { inner ℝ m (proj_xy (inner_rotation.toEuclideanLin p)) | p ∈ convexHull ℝ (vs : Set ℝ³) } =
      Metric.diam { inner ℝ m (proj_xy (outer_rotation.toEuclideanLin p)) | p ∈ convexHull ℝ (vs : Set ℝ³) } →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

/-- **No picture-symmetric passage.** Call a pair of poses picture-symmetric about a unit vector
`n` of space if both rotations send `n` into the screen, to the same direction up to sign, or both
send `n` to the view axis, so that both views are along `n`. For any nonempty convex body, such a
pair is never a passage. The body need not have a mirror with normal `n`. -/
def PictureSymmetricPoseNoPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ n : ℝ³, ‖n‖ = 1 →
    ((outer_rotation.toEuclideanLin n 2 = 0 ∧ inner_rotation.toEuclideanLin n 2 = 0 ∧
        (proj_xy (inner_rotation.toEuclideanLin n) = proj_xy (outer_rotation.toEuclideanLin n) ∨
         proj_xy (inner_rotation.toEuclideanLin n) = - proj_xy (outer_rotation.toEuclideanLin n))) ∨
     ((outer_rotation.toEuclideanLin n 2) ^ 2 = 1 ∧ (inner_rotation.toEuclideanLin n 2) ^ 2 = 1)) →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

end EqualWidth

section LocallyRupert

/-! A solid is locally Rupert (`IsLocallyRupert`, `Rupert/LocallyRupert.lean`) if it has passages arbitrarily
close to the trivial position: For every `ε > 0` the entries of the inner and outer rotations may
be required to differ by less than `ε`, and the offset to be shorter than `ε`. -/

/-- A locally Rupert solid is Rupert. -/
def LocallyRupertIsRupert : Prop :=
  ∀ vs : Finset ℝ³, IsLocallyRupert vs → IsRupert vs

/-- **Solids with at most six vertices are locally Rupert.** Every solid spanned by at most six
points has passages arbitrarily close to the trivial position. This strengthens
`NotExistsNonRupertPolyhedronBelowSizeSeven`, which asks for one passage. -/
def AtMostSixVerticesLocallyRupert : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 6 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    IsLocallyRupert vs

/-- The points `vs` can be numbered by `0, …, 6` so that every set of numbers in `fs` belongs to a face:
Some affine function is zero at the points of the set and negative at the others. -/
def HasFaces (vs : Finset ℝ³) (fs : List (Finset (Fin 7))) : Prop :=
  ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = vs ∧
    ∀ f ∈ fs, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)

/-- **Non-simplicial solids with seven vertices are locally Rupert.** A solid spanned by at most seven
points that has a face with more than three corners has passages arbitrarily close to the trivial position.
An example is the pyramid over a hexagon. The faces are described as in
`AnySevenVertexNopertIsSimplicial`, which this strengthens. -/
def NonSimplicialSevenVerticesLocallyRupert : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ∀ face : Set ℝ³,
      IsExtreme ℝ (convexHull ℝ (vs : Set ℝ³)) face ∧ (affineSpan ℝ face).finDim = 2 ∧
        Convex ℝ face →
      (face.extremePoints ℝ).ncard ≠ 3 →
      IsLocallyRupert vs

/-- **Near a solid that is not a simplicial solid with seven vertices, every solid is locally Rupert.** Let seven points
span a solid. Suppose that one of the points lies in the hull of the others, or that the solid has a face that is not a
triangle. Then all solids spanned by seven points close to the given ones are locally Rupert. (Points may coincide, so
solids with fewer vertices are included.) -/
def NearNonSimplicialLocallyRupert : Prop :=
  ∀ v : Fin 7 → ℝ³, (interior (convexHull ℝ (Set.range v))).Nonempty →
    (¬ ConvexIndependent ℝ v ∨ ∃ face : Set ℝ³,
      (IsExtreme ℝ (convexHull ℝ (Set.range v)) face ∧ (affineSpan ℝ face).finDim = 2 ∧ Convex ℝ face) ∧
        (face.extremePoints ℝ).ncard ≠ 3) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → IsLocallyRupert (Finset.univ.image w)

/-- **Rigid solids have no local passages.** Let the points `v` be rigid to first order at every view. Then
`v` is not locally Rupert, and the same is true for all point families close to `v`. (With no points at all,
every pose counts as a passage.) -/
def RigidIsNotLocallyRupert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), 0 < n → RigidToFirstOrder v →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

/-- **Only global passages, from symmetry.** Let the solid `v` be rigid to first order at every view, with a
symmetry `g` that is neither the identity nor a point reflection. Then arbitrarily near `v` there are solids
that are Rupert, but not locally Rupert. -/
def SymmetricRigidHasOnlyGlobalNeighbors : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty → RigidToFirstOrder v →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g ≠ AffineIsometry.id →
      (∀ c : ℝ³, ⇑g ≠ AffineEquiv.pointReflection ℝ c) →
      ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧
        IsRupert (Finset.univ.image w) ∧ ¬ IsLocallyRupert (Finset.univ.image w)

/-- **A rigid solid with seven vertices.** The seven points of `Strict7SeptIsRupert`, a solid near
Septopert Classic without its symmetry, are rigid to first order at every view. -/
def Strict7SeptIsRigid : Prop :=
  RigidToFirstOrder (![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]] : Fin 7 → ℝ³)

/-- **A solid with only global passages.** The solid of `Strict7SeptIsRupert` and all solids near it are
Rupert, but not locally Rupert: They have passages, but none close to the trivial position, where both
copies are turned the same way. Seven is the least number of vertices of such a solid
(`AtMostSixVerticesLocallyRupert`). -/
def Strict7SeptHasOnlyGlobalPassages : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∧ ¬ IsLocallyRupert (Finset.univ.image w)

/-- Outer normals of the eight faces of the solid in `EightFacesIsRobustNopert`. -/
noncomputable def eightFaceNopertNormals : Fin 8 → ℝ³ :=
  ![!₂[1059, 1200, 795], !₂[-1234, 1826, -1082], !₂[-1323, -555, -1746], !₂[409, -1547, -585], !₂[-1675, -298, 610],
    !₂[1425, -528, 542], !₂[-534, -262, 1606], !₂[1047, 1438, -931]]

/-- **A robust Nopert with eight faces**, given by its planes. It has 12 vertices `v`, it is not Rupert, and neither is any solid with
vertices close to these (`CompactEightFaces.eightFacesIsRobustNopert`). -/
def EightFacesIsRobustNopert : Prop :=
  ∃ v : Fin 12 → ℝ³, convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪eightFaceNopertNormals f, x⟫ ≤ 1000} ∧
    ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **All solids with eight faces close to an explicit one are not Rupert.** Move the eight planes a little, each in any direction. The new
solid has eight faces again, and it is not Rupert (`CompactEightFaces.nopertsWithEightFaces`). -/
def NopertsWithEightFaces : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : Fin 8 → ℝ³, (∀ f, ‖n f - eightFaceNopertNormals f‖ < ε) →
    let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1000}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧
      ⟪n f, x⟫ = 1000 ∧ ⟪n f, y⟫ = 1000 ∧ ⟪n f, z⟫ = 1000) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ ¬ IsRupert vs

/-- Outer normals of the nine faces of the solid in `NineFacesNotLocallyRupert`. -/
noncomputable def nineFaceNormals : Fin 9 → ℝ³ :=
  ![!₂[124, 2009, 908], !₂[1943, 106, -6], !₂[-844, 879, 2019], !₂[1022, 1015, -1591],
    !₂[-704, 1031, -1119], !₂[1575, -1412, 109], !₂[-1479, -273, -1440], !₂[-15, -1543, 1175],
    !₂[-1397, -1431, 275]]

/-- **A solid with nine faces that is not locally Rupert.** The polytope is given by nine planes, with explicit integer
normals (`nineFaceNormals`). It has 14 vertices `v`, and each plane contains three of them that are linearly independent, so it carries a face. The
solid is rigid to first order at every view. So it is not locally Rupert, and neither is any solid whose vertices are close to
the points `v`. This statement is only about passages close to the trivial one. For all passages see
`ExistsNopertWithNineFaces`. -/
def NineFacesNotLocallyRupert : Prop :=
  ∃ v : Fin 14 → ℝ³,
    convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪nineFaceNormals f, x⟫ ≤ 1000} ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (∀ f, ∃ i j k, LinearIndependent ℝ ![v i, v j, v k] ∧
      ∀ l ∈ ({i, j, k} : Set (Fin 14)), ⟪nineFaceNormals f, v l⟫ = 1000) ∧
    RigidToFirstOrder v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 14 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

/-- **A solid with nine faces that is not Rupert**, given by half-spaces: The set where nine linear inequalities hold is the convex hull
of finitely many points, it has interior points, and it is not Rupert. No inequality is superfluous: the nine normals are different, and
each of the nine planes contains three linearly independent points of the solid, so it carries a face. So ten is not the least number of
faces of a solid that is not Rupert (`CompactNineFaces.existsNopertWithNineFaces`). -/
def ExistsNopertWithNineFaces : Prop :=
  ∃ n : Fin 9 → ℝ³, let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧ ⟪n f, x⟫ = 1 ∧ ⟪n f, y⟫ = 1 ∧ ⟪n f, z⟫ = 1) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ ¬ IsRupert vs

/-- **All solids with nine faces close to an explicit one are not Rupert.** Take the solid of `NineFacesNotLocallyRupert` and move its nine
planes a little, each in any direction. The new solid has nine faces again, and it is not Rupert
(`CompactNineFaces.nopertsWithNineFaces`). -/
def NopertsWithNineFaces : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : Fin 9 → ℝ³, (∀ f, ‖n f - nineFaceNormals f‖ < ε) →
    let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1000}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧
      ⟪n f, x⟫ = 1000 ∧ ⟪n f, y⟫ = 1000 ∧ ⟪n f, z⟫ = 1000) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ ¬ IsRupert vs

/-- Outer normals of the eight faces of the solid in `EightFacesNotLocallyRupert`. -/
noncomputable def eightFaceNormals : Fin 8 → ℝ³ :=
  ![!₂[32, -10, 26], !₂[-7, -39, 15], !₂[-26, -25, 30], !₂[45, 6, -5], !₂[-9, 10, 41],
    !₂[-17, -26, -27], !₂[-20, 31, 3], !₂[-1, 14, -32]]

/-- **A solid with eight faces that is not locally Rupert.** The polytope is given by eight planes, with explicit integer
normals (`eightFaceNormals`). It has 12 vertices `v`, and each plane contains three of them that are linearly independent, so it carries a face. The
solid is rigid to first order at every view. So it is not locally Rupert, and neither is any solid whose vertices are close to
the points `v`. It is not claimed that it has no passages: numerically it has some, far from the trivial one. -/
def EightFacesNotLocallyRupert : Prop :=
  ∃ v : Fin 12 → ℝ³,
    convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪eightFaceNormals f, x⟫ ≤ 20} ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (∀ f, ∃ i j k, LinearIndependent ℝ ![v i, v j, v k] ∧
      ∀ l ∈ ({i, j, k} : Set (Fin 12)), ⟪eightFaceNormals f, v l⟫ = 20) ∧
    RigidToFirstOrder v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

end LocallyRupert

section TetrahedronChain

/-- `V` *has a triangular shadow* if in some direction `u` its shadow is a triangle: The corners are the
images of three points `a`, `b`, `c` of `V`, and all the other points project strictly inside. These
are the hypotheses of `TriangleShadowIsRupert`. No angle or length occurs in them, so every linear
image of `V` has a triangular shadow too. -/
def HasTriangularShadow (V : Finset ℝ³) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ u : ℝ³, AffineIndependent ℝ ![a, b, c] ∧
    u ∉ (affineSpan ℝ ({a, b, c} : Set ℝ³)).direction ∧
    ∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c →
      ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ ({a, b, c} : Set ℝ³))

/-- A solid with a triangular shadow is locally Rupert. This strengthens `TriangleShadowIsRupert`. -/
def TriangularShadowIsLocallyRupert : Prop :=
  ∀ V : Finset ℝ³, HasTriangularShadow V → IsLocallyRupert V

/-- The points `x 0, …, x (n - 1)` are the vertices of a *chain of tetrahedra* `T 0, …, T (n - 4)`,
glued one after another along triangles. A tetrahedron is given by the numbers of its four corners.
The first is `0123`. The next one after `T k` keeps three corners of `T k`, among them the newest
one, `k + 3`, and its fourth corner is the new vertex `k + 4`. The faces of the solid are the
triangles that belong to exactly one tetrahedron of the chain: For each of them some affine function
is zero at its corners and negative at the other vertices. (The terms of `x` and `T` beyond these
ranges play no role.) -/
def IsTetrahedronChain (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ) : Prop :=
  4 ≤ n ∧ T 0 = {0, 1, 2, 3} ∧
    (∀ k, k + 4 < n → ∃ d ∈ T k, d ≠ k + 3 ∧ T (k + 1) = insert (k + 4) ((T k).erase d)) ∧
    ∀ t : Finset ℕ, t.card = 3 → (∃! k, k + 4 ≤ n ∧ t ⊆ T k) →
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i < n, (i ∈ t → φ (x i) = 0) ∧ (i ∉ t → φ (x i) < 0)

/-- **A chain of tetrahedra has a triangular shadow**, for any number of vertices and any position of
them. -/
def TetrahedronChainHasTriangularShadow : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ), IsTetrahedronChain n x T →
    HasTriangularShadow ((range n).image x)

/-- **A chain of tetrahedra is locally Rupert**, and so Rupert (`LocallyRupertIsRupert`). -/
def TetrahedronChainIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ), IsTetrahedronChain n x T →
    IsLocallyRupert ((range n).image x)

/-- Chains with any number `n ≥ 4` of vertices exist. An example has its vertices on the curve
`(s, s², s³)`, and its tetrahedra are `0 1 (k+2) (k+3)`: They all share the edge `01`. -/
def TetrahedronChainsExist : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ x : ℕ → ℝ³, IsTetrahedronChain n x fun k => {0, 1, k + 2, k + 3}

end TetrahedronChain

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
def AcuteCornerIsLocallyRupert : Prop :=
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
There is no condition on the angles. In `TriangularShadowIsLocallyRupert` all other vertices project into
the interior. -/
def TriangularCornerIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (c d p r : ℝ³), c ∈ V → p ∈ V → r ∈ V →
    AffineIndependent ℝ ![c, p, r, d] →
    (∀ v ∈ V, v ≠ c → v ≠ p → v ≠ r →
      (∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, r})) ∨
      (∃ t : ℝ, 0 < t ∧ v - t • (d - c) ∈ {c} ∪ openSegment ℝ c p ∪ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < t ∧ v + t • (d - c) ∈ openSegment ℝ p r)) →
    IsLocallyRupert V

end AcuteCorner

section OnlyLocalPassages

/-! ## Solids with only local passages

The aim is a Rupert solid all of whose passages are close to a trivial pose, where the inner copy lies in the hole
"as it was", up to a symmetry of the solid. Such solids are looked for next to a Nopert `v` with a mirror symmetry:
Change `v` a little, keeping its symmetries, so that it becomes locally Rupert. By compactness its passages
are close to the poses in which a shadow of `v` fits into a closed shadow of `v`. -/

/-- The inner rotation `Ri` differs in every entry by less than `ε` from a *trivial pose* over the outer rotation
`Ro`: First apply a symmetry of the solid `v`, with linear part `g`, then `Ro`. In a trivial pose the two shadows are
equal up to a shift.

Mirror symmetries have to be included. If `g` is a reflection, then `Ro * g` is not a rotation, but the
reflection `diag(1, 1, -1)` in the screen plane does not change the shadow, and `diag(1, 1, -1) * Ro * g` is a rotation.
So these are poses with equal shadows as well. They are in general far from `Ri = Ro`: If the view is at the angle `θ`
to the normal of the mirror, then the two copies differ by a rotation by `2 θ`. Passages next to them cannot be
avoided: If a solid has a mirror symmetry, then a passage near `Ri = Ro` gives another one near the mirror pose, with
the same outer rotation (`PassageSymmetry`). -/
def IsNearSymmetryPose {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) (Ri Ro : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
    (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) ∧
    ∀ i j, |(Ri - Matrix.diagonal ![1, 1, g.det] * Ro * g) i j| < ε

/-- Every passage of `v` is within `ε` of a trivial pose. (The passages are those of `IsRupert`. If there are none,
this is true.) -/
def HasOnlyPassagesNearSymmetry {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image v : Finset ℝ³) : Set ℝ³) } ⊆
      interior { proj_xy (Ro.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image v : Finset ℝ³) : Set ℝ³) } →
    IsNearSymmetryPose v ε Ri Ro

/-- Every pose in which a shadow of `v` fits into a closed shadow of `v` is within `ε` of a trivial pose. The
trivial poses are such fits themselves, and so are all passages. -/
def ShadowFitsOnlyNearSymmetry {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ o, ShadowFits v Ri o Ro → IsNearSymmetryPose v ε Ri Ro

/-- Passages are fits, so a bound for all fits is one for all passages. -/
def FitsNearSymmetryBoundPassages : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (ε : ℝ), ShadowFitsOnlyNearSymmetry v ε → HasOnlyPassagesNearSymmetry v ε

/-- **Compactness.** If the shadows of `v` fit into closed shadows of `v` only within `ε` of the trivial poses, then
the same is true, with the same `ε`, for all point families `w` close to `v` that keep the symmetries of `v`. The
symmetries of `w` may have shifted axes: only the linear parts have to be the same. -/
def FitsNearSymmetryIsStable : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (ε : ℝ), ShadowFitsOnlyNearSymmetry v ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < δ) →
      (∀ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) →
        ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w)) →
      ShadowFitsOnlyNearSymmetry w ε

/-- The Septopert with integer coordinates, with the vertex `(7, 7, 7)` moved to `(7 + h, 7 + h, 7 + h)`. -/
noncomputable def septopertPulled (h : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3],
    !₂[7 + h, 7 + h, 7 + h]]

/-- The solid SeptopertM18, with the vertex `(-9/32, -9/32, -9/32)` moved outward along the axis by `h` in each
coordinate. -/
noncomputable def septopertM18Pulled (h : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-9/16, 9/32, 9/32], !₂[9/32, -9/16, 9/32], !₂[9/32, 9/32, -9/16], !₂[17/32, 3/32, 3/32],
    !₂[3/32, 17/32, 3/32], !₂[3/32, 3/32, 17/32], !₂[-9/32 - h, -9/32 - h, -9/32 - h]]

/-- **Pulling out the right-angled corner of the Septopert.** The three edges at the vertex `(7, 7, 7)` of the
Septopert are perpendicular. If this vertex is pulled out along the axis, by any amount, the angles become
acute and the solid is locally Rupert (`AcuteCornerIsLocallyRupert`). -/
def PulledSeptopertIsLocallyRupert : Prop :=
  ∀ h : ℝ, 0 < h → IsLocallyRupert (Finset.univ.image (septopertPulled h))

/-- The same for the SeptopertM18. (The bound `6` is many times the size of the solid. For `h > 99/16` the
position conditions of the acute corner theorem fail.) -/
def PulledSeptopertM18IsLocallyRupert : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 6 → IsLocallyRupert (Finset.univ.image (septopertM18Pulled h))

/-- **Only local passages, conditional.** Suppose that the shadows of the Septopert fit into its closed shadows only
within `ε` of the trivial poses. Then for all small `h > 0` the pulled Septopert is locally Rupert, and all its passages
are within `ε` of its trivial poses.

The hypothesis is stronger than "the Septopert is a Nopert", which excludes only fits without contact. It holds for
every `ε > 0`: `CompactSeptopert.shadowFitsOnlyNearSymmetry`. See `PassagesOfPulledSeptopertShrink`. -/
def PulledSeptopertHasOnlyLocalPassages : Prop :=
  ∀ ε : ℝ, ShadowFitsOnlyNearSymmetry (septopertPulled 0) ε →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      IsLocallyRupert (Finset.univ.image (septopertPulled h)) ∧
      HasOnlyPassagesNearSymmetry (septopertPulled h) ε

/-- The same for the SeptopertM18. -/
def PulledSeptopertM18HasOnlyLocalPassages : Prop :=
  ∀ ε : ℝ, ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) ε →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      IsLocallyRupert (Finset.univ.image (septopertM18Pulled h)) ∧
      HasOnlyPassagesNearSymmetry (septopertM18Pulled h) ε

end OnlyLocalPassages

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

/-- **A quadrilateral shadow along an edge.** The conditions on the shadow are those of `AcuteCornerIsLocallyRupert`:
We look from the vertex `c` to `d`, and call this direction up. The shadow is the quadrilateral `c`, `p`, `q`, `r`, and
`cq` does not pass below `pr`. The other vertices project into the interior, or lie above the sides at `c` or below the
sides at `q`. If one of `c`, `q` is lower than one of `p`, `r`, then the solid is locally Rupert.

An acute angle `pcd` says that `c` is lower than `p`. So this contains the acute corner theorem, and it also
compares `q` with `p` and `r`. -/
def QuadrilateralCornerIsLocallyRupert : Prop :=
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
def QuadrilateralShadowWithLevelSideIsLocallyRupert : Prop :=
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
The Septopert has a face with a right angle and such a shadow, see `QuadrilateralShadowWithLevelSideIsLocallyRupert`.

Why: The side `ab` is perpendicular to the altitude, so it is level, and `QuadrilateralShadowWithLevelSideIsLocallyRupert` applies. -/
def AltitudeViewWithQuadrilateralShadowIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e f : ℝ³), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    f ∈ openSegment ℝ a b → ⟪e - f, b - a⟫ = 0 →
    AffineIndependent ℝ ![a, b, d, a + (e - f)] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, y - t • (e - f) ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d → v ≠ e →
      ∃ t : ℝ, v + t • (e - f) ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) →
    IsLocallyRupert V

end QuadrilateralShadow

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

See also `TriangularCornerIsLocallyRupert`, which has no condition on the heights but asks that no vertex lies below
the sides `pa` and `pb`. -/
def TriangularEdgeShadowIsLocallyRupert : Prop :=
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
def TwoFacesWithAllVerticesIsLocallyRupert : Prop :=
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
def TwoEdgesOfAFaceIsLocallyRupert : Prop :=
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
def TwoFacesWithAllVerticesButOneIsLocallyRupert : Prop :=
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
`TwoFacesWithAllVerticesIsLocallyRupert`. (If the faces have an edge in common, then there is no exception.) Here the line is
usually not an edge of the solid.

An example is every solid with 8 vertices and the faces 154, 516, 4523, 430, 3270, 14076, 5672 outside of the exception: Take the
faces 4523 and 14076 with the vertex 4. -/
def TwoFacesWithACommonVertexIsLocallyRupert : Prop :=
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
def ThreeFacesWithAllVerticesIsLocallyRupert : Prop :=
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
below it. So this is the case of `TriangularEdgeShadowIsLocallyRupert`. -/
def ThreeParallelFacesIsLocallyRupert : Prop :=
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
def ThreeFacesWithSidesIsLocallyRupert : Prop :=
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

If the faces have a common vertex, see `TwoFacesWithACommonVertexIsLocallyRupert`. -/
def TwoDisjointFacesIsLocallyRupert : Prop :=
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

This contains `TwoDisjointFacesIsLocallyRupert`. It also applies to two parallel faces that contain all vertices. Then `d` can be any
direction in their planes. -/
def TwoSidesOfAQuadrilateralShadowIsLocallyRupert : Prop :=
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

Why: A linear function on a convex polygon has one hill when we go around the boundary. So the depths have one hill. The condition
survives a small change of the view, and so ties do not matter.

There is nothing to check for vertices whose shadow is inside of the shadow of the solid. -/
def DepthsLikeALinearFunctionIsLocallyRupert : Prop :=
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
At a bridge they change in the same sense by assumption. So this is a case of `DepthsLikeALinearFunctionIsLocallyRupert`. -/
def TwoParallelFacesAtAnAngleIsLocallyRupert : Prop :=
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
def ChordsOnTwoSidesOfAPlaneIsLocallyRupert : Prop :=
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
than the left points of the other chord, then `ChordsOnTwoSidesOfAPlaneIsLocallyRupert` applies. If not, then one chord is as a whole at least as deep as the other. Move the two points that are
in the wrong order along their edges, until they are at almost the same depth but in the right order. If this is possible, then we have chords as in that
theorem again. If not, then after a small turn of `d` one face is deeper than the other at both ends, and `TwoSidesOfAQuadrilateralShadowIsLocallyRupert` applies.

Now suppose that all chords of `F` over the ends are perpendicular to `d`. Then the ends of `F` are two vertices at the same depth. The
line through them does not meet both ends of `G`. So again one face is deeper than the other at both ends, after a small turn of `d` to one of the two sides. -/
def TwoParallelFacesWithLargestRatioIsLocallyRupert : Prop :=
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

The other solids with all vertices in two parallel planes are pyramids, for which see `FaceThatHidesTheRestIsLocallyRupert`, and tetrahedra, for which
see `TetrahedronChainIsLocallyRupert`.

Why: Take the direction with the largest ratio of the widths (`TwoParallelFacesWithLargestRatioIsLocallyRupert`). Edges over two of the four ends would be parallel. So at least three of
the ends are vertices, and no line contains these three. -/
def TwoParallelFacesOutsideSpecialPositionsIsLocallyRupert : Prop :=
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
def EndsOnTwoSidesOfAPlaneIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (n u b f₁ f₂ g₁ g₂ p q : ℝ³) (o β : ℝ), ⟪n, u⟫ = 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) →
    (f₁ ∈ V ∧ ⟪n, f₁⟫ = 1) → (f₂ ∈ V ∧ ⟪n, f₂⟫ = 1) → (g₁ ∈ V ∧ ⟪n, g₁⟫ = 0) → (g₂ ∈ V ∧ ⟪n, g₂⟫ = 0) →
    (∀ v ∈ V, ⟪n, v⟫ = 1 → ⟪cross n u, f₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, f₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, f₂⟫ → o < ⟪u, v⟫)) →
    (∀ v ∈ V, ⟪n, v⟫ = 0 → ⟪cross n u, g₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, g₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, g₂⟫ → o < ⟪u, v⟫)) →
    ⟪b, n⟫ = 0 → ⟪b, u⟫ ≠ 0 → β ≤ ⟪b, f₁⟫ → β ≤ ⟪b, f₂⟫ → ⟪b, g₁⟫ ≤ β → ⟪b, g₂⟫ ≤ β →
    (p ∈ V ∧ ⟪n, p⟫ = 1) → β < ⟪b, p⟫ → (q ∈ V ∧ ⟪n, q⟫ = 0) → ⟪b, q⟫ < β → IsLocallyRupert V

/-- **Two parallel faces with their ends on one plane.** As in `EndsOnTwoSidesOfAPlaneIsLocallyRupert`, but the four end
points `f₁`, `f₂`, `g₁`, `g₂` are all on the plane `⟪b, x⟫ = β`. If the solid has vertices on both sides of this plane, and neither face lies in it, then
the solid is locally Rupert.

Why: One of the faces has a vertex on one side of the plane, and the other face has a vertex on the other side. -/
def EndsOnAPlaneIsLocallyRupert : Prop :=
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
line, use `EndsOnTwoSidesOfAPlaneIsLocallyRupert` instead, for the two other chains. -/
def ParallelTangentsAtACommonDepthIsLocallyRupert : Prop :=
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

Then the solid is locally Rupert. This contains `ChordsOnTwoSidesOfAPlaneIsLocallyRupert`, where none of the four points is on the plane. It also applies if all four points
are on one line, seen from above.

Why: Turn the view a little, so that the deepest vertices over the right ends and the shallowest vertices over the left ends are the only ones over the ends. Then tilt it
by a much smaller angle, so that the outline contains the near chain of `F` and the far chain of `G`, if `F` is on the near side of the plane.
The motion is a quick turn about an axis perpendicular to the faces, and a slow motion that moves each point up or down by its distance from the plane, times a large factor.
All conditions at the four ends hold because the axis is between the right and the left points of the plane. The chain that lies on the plane, if there is one,
is moved inward by a small vertical translation. -/
def TouchingChordsIsLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (n l m p q r s : ℝ³) (a b c t : ℝ), a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → ⟪l, q⟫ < ⟪l, p⟫ → ⟪l, s⟫ < ⟪l, r⟫ →
    p ∈ convexHull ℝ (F : Set ℝ³) → q ∈ convexHull ℝ (F : Set ℝ³) →
    r ∈ convexHull ℝ (G : Set ℝ³) → s ∈ convexHull ℝ (G : Set ℝ³) →
    (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) → (∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫) →
    t < ⟪cross n l, p⟫ → t < ⟪cross n l, r⟫ → ⟪cross n l, q⟫ < t → ⟪cross n l, s⟫ < t →
    ⟪m, n⟫ = 0 → c ≤ ⟪m, p⟫ → c ≤ ⟪m, q⟫ → ⟪m, r⟫ ≤ c → ⟪m, s⟫ ≤ c → (∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c) → IsLocallyRupert (F ∪ G)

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

This contains `TwoParallelFacesWithLargestRatioIsLocallyRupert`: In the level position, the line through the two ends of `F` also meets both ends of `G`.

Why: The ratio does not increase when we turn `l` a little. So each chord between the ends of `F` has a parallel chord between the ends of `G`. If the chords are not
perpendicular to the view, then a line separates them, or they are on one line, and `TouchingChordsIsLocallyRupert` applies, maybe after moving the end points along
their edges; or one face is deeper than the other at both ends, and `TwoSidesOfAQuadrilateralShadowIsLocallyRupert` applies.
If all chords of `F` are perpendicular to the view, look at the depths of the ends of `G`, after a small turn of the view to either side. Again one face is deeper at both ends, or all four
ends are vertices on one line, or we are in the level position. -/
def TwoParallelFacesAtALargestRatioIsLocallyRupert : Prop :=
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

Why: Tilt the view a little, from `n` toward `-l`. Each bridge of the new view is also a bridge of the view along `n`. So this is a case of `TwoParallelFacesAtAnAngleIsLocallyRupert`. -/
def TwoParallelFacesFromAboveIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (n l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → n ≠ 0 → (∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) → ⟪l, n⟫ = 0 →
    (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → ⟪l, f - g⟫ < 0) → IsLocallyRupert V

/-- **Two parallel faces with two bridges.** The vertices of a solid lie in the parallel planes `⟪n, x⟫ = 0` and `⟪n, x⟫ = 1`. We look at it from above, along `n`, and *bridges* are as in
`TwoParallelFacesFromAboveIsLocallyRupert`. Suppose that there are at most two bridges, from `g₁` to `f₁` and from `g₂` to `f₂`, that they are not on one line, and that `f` is not exactly above
`g` at a bridge. Then the solid is locally Rupert.

So the outline from above consists of one chain of vertices of the lower face and one of the upper face. For example, this is so if a corner of one face sticks out of the other face, and the rest is inside.

Why: The bridges are two different sides of a convex polygon. Go around it. One bridge leads from the lower face to the upper one, and the other one leads back. Two different sides do not have the same
direction, so the vectors `f - g` do not have opposite directions, and `TwoParallelFacesFromAboveIsLocallyRupert` applies. -/
def TwoBridgesFromAboveIsLocallyRupert : Prop :=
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
def EdgeWithParallelSupportLineIsLocallyRupert : Prop :=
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

Together with `TwoParallelFacesAtALargestRatioIsLocallyRupert`: If two parallel faces contain all vertices of a solid that is not locally Rupert, then they are in the position
`IsOpenLevelPosition` at each direction where the ratio of their widths has a local maximum or (after exchanging the faces) a local minimum.

Why: If the faces are side by side, use `TwoSidesOfAQuadrilateralShadowIsLocallyRupert` for a view close to `l`. If one end of `G` is a single vertex, use
`EdgeWithParallelSupportLineIsLocallyRupert`. If both are edges, they contain points on the same side of the plane through the two ends of `F`. Look at them from this side, almost along
`cross n l`, but so that an end of `G` appears on one line with an end of `F`. This view (without the hidden vertex) is free. -/
def TwoParallelFacesInLevelPositionIsLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (n l : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → a ≠ b →
    (∀ x ∈ F, ⟪n, x⟫ = a) → (∀ x ∈ G, ⟪n, x⟫ = b) → ⟪n, l⟫ = 0 → 3 ≤ F.card → 3 ≤ G.card → IsLevelPosition F G n l →
    ¬ IsOpenLevelPosition F G n l → IsLocallyRupert (F ∪ G)

/-- **What is left for two parallel faces.** The faces `F` and `G` contain all vertices of a solid that is not locally Rupert. Choose `n` such that `⟪n, x⟫` is `0` on one face and `1` on the other.
Suppose that at `m = l` the ratio of the widths of `F` and `G` in the direction `m` is at least as large as for all directions close to `l`. (Exchange `F` and `G` for a smallest ratio.) Then

- the faces are in the position `IsOpenLevelPosition F G n l`, and
- seen from above, along `n`, the vectors from one end of a bridge to the other one are not in an open half-plane: For each direction `k` there is a side of the shadow that contains vertices
  `f ∈ F` and `g ∈ G` with `⟪k, f - g⟫ ≥ 0`.

This follows from `TwoParallelFacesAtALargestRatioIsLocallyRupert`, `TwoParallelFacesInLevelPositionIsLocallyRupert` and `TwoParallelFacesFromAboveIsLocallyRupert`. -/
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
def FaceThatHidesTheRestIsLocallyRupert : Prop :=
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
def FaceAndFarthestVertexIsLocallyRupert : Prop :=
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

`TwoFacesWithACommonVertexIsLocallyRupert` is a case of this, up to the special positions: If two faces contain all vertices, then every vertex that is not on the first one
is on the second one, and every edge that is not on the second one has an end on the first one. -/
def OneFaceWithNeighborsIsLocallyRupert : Prop :=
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
def OneFaceAndDegreeThreeIsLocallyRupert : Prop :=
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
farthest vertex is not behind a neighbor. Then it is good, and this is the case of `OneFaceWithNeighborsIsLocallyRupert`. -/
def TreeOfFacesIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (ι : Type) (_ : Finite ι) (φ : ι → ℝ³ →ᵃ[ℝ] ℝ) (T : SimpleGraph ι), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    T.IsAcyclic → (∀ i, ∀ x ∈ V, φ i x ≤ 0) →
    (∀ i j, T.Adj i j → (∃ x ∈ V, φ i x = 0 ∧ φ j x = 0) ∧ ∃ x ∈ V, φ i x = 0 ∧ φ j x ≠ 0) →
    (∃ f g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') →
    (∀ f, (∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') → ∃ v ∈ V, (∀ x ∈ V, φ f v ≤ φ f x) ∧
      (IsGoodFor V (φ f) v ∨ ∃ g, T.Adj f g ∧ IsBehind V φ T f g v)) →
    IsLocallyRupert V

/-- **The edges of a solid are the sides of its faces.** If the faces of a solid are given by their cycles (`FaceCycles`, at least one face), then two vertices
are the ends of an edge (`IsEdge`) exactly if they are neighbors in one of the cycles. So the list has all edges. (This makes it possible to check
the hypotheses of `TreeOfFacesIsLocallyRupert` with the list of faces.) -/
def EdgesAreSidesOfFaces : Prop :=
  ∀ (V : Finset ℝ³) (m : ℕ) (φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ) (n : Fin m → ℕ) (c : ∀ i, ZMod (n i) → ℝ³) (v w : ℝ³),
    ConvexIndependent ℝ ((↑) : V → ℝ³) → FaceCycles V φ c → 0 < m →
    (IsEdge V v w ↔ ∃ i k, c i k = v ∧ c i (k + 1) = w)

/-- **Only the edges count.** This is `DepthsLikeALinearFunctionIsLocallyRupert` with a weaker assumption: The condition is needed only for the two ends
of an edge of the solid that lies over a side of the shadow. If a face is seen from the side, then other pairs of its vertices are free.

Why: After a small change of the view, each side of the shadow is the shadow of one edge. -/
def EdgeDepthsLikeALinearFunctionIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (u l : ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → u ≠ 0 → ⟪l, u⟫ = 0 →
    (∀ v w, IsEdge V v w → IsOverOneSide V u v w →
      ⟪u, w - v⟫ = ⟪l, w - v⟫ ∨ 0 < ⟪l, w - v⟫ * ⟪u, w - v⟫) →
    IsLocallyRupert V

/-- **All edges rise in two orthogonal directions together.** Let `u` and `l` be orthogonal. If each edge of a solid that rises in the direction `u` also
rises in the direction `l`, and the other way round, and no edge is orthogonal to `u` or `l`, then the solid is locally Rupert.

Why: Look along `u`. The depths change along the sides of the shadow like the linear function `l` on the screen. -/
def EdgesRiseTogetherIsLocallyRupert : Prop :=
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
direction `a` that is good for all edges; see `EdgesRiseTogetherIsLocallyRupert`. -/
def SmallAnglesWithAPlaneIsLocallyRupert : Prop :=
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
def FlatSolidIsLocallyRupert : Prop :=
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
view makes both chains descend from the side of the peak to the side of the valley. The tilted view has one
hill. -/
def PlaneViewIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (n : ℝ³) (c : ℝ) (k : ℕ) (_ : NeZero k) (r : ZMod k → ℝ³), 3 ≤ k →
    Function.Injective r → (∀ i, r i ∈ V) →
    (∀ i, ∀ v ∈ V, v ≠ r i → v ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (v - r i) n) →
    #{i | ⟪n, r i⟫ = c} ≤ 3 →
    (∃ p, c ≤ ⟪n, r p⟫ ∧ ∀ i, c < ⟪n, r i⟫ → i ≠ p → i ≠ p + 1 →
      ⟪n, r i⟫ < ⟪n, r (i - 1)⟫ ∨ ⟪n, r i⟫ < ⟪n, r (i + 1)⟫) →
    (∃ q, ∀ i, ⟪n, r i⟫ < c → i ≠ q → i ≠ q + 1 →
      ⟪n, r (i - 1)⟫ < ⟪n, r i⟫ ∨ ⟪n, r (i + 1)⟫ < ⟪n, r i⟫) →
    IsLocallyRupert V

/-- `m` is an outer normal of the points `x`, and the points that are extreme along `m` are those with
labels in `t`. For three labels this says that `t` is a triangular face, with outer normal `m`. -/
def IsOuterNormal (x : Fin 7 → ℝ³) (t : Finset (Fin 7)) (m : ℝ³) : Prop :=
  ∀ i ∈ t, ∀ j, (j ∈ t → ⟪m, x j⟫ = ⟪m, x i⟫) ∧ (j ∉ t → ⟪m, x j⟫ < ⟪m, x i⟫)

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
both on it. The same holds for `3` and `6`, so the view has one hill, up to the order of `0`, `1`, `5`, which a
small tilt can choose (as in `PlaneViewIsLocallyRupert`).

A tilt also changes the rim, if three vertices have collinear shadows or two have the same one. Some small
tilt still works, with one exception: `2` and `3` can have the same shadow, a corner of the shadow. Then the
edge `23` is perpendicular to `E`, and it can happen that no view near this one has one hill. In this case there
is another view, along a direction in `E`, with `0` as the lowest corner of the rim and `23` as a side of it. -/
def RightHubEdgeIsLocallyRupert : Prop :=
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
def HingeIsLocallyRupert : Prop :=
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
def ScreenAxisIsLocallyRupert : Prop :=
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

Why: This is the case of `ScreenAxisIsLocallyRupert` with one highest vertex. The axis is usually not a line through two
vertices, so this is not a hinge as in `HingeIsLocallyRupert`. -/
def FaceAxisIsLocallyRupert : Prop :=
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
def QuadrilateralEdgeShadowIsLocallyRupert : Prop :=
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
def TwoEdgesThatDisagreeAreLocallyRupert : Prop :=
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
passes below `qc`, it goes through the triangle `pqc`, and `QuadrilateralEdgeShadowIsLocallyRupert` applies. If it meets `qc` or passes
above it, `QuadrilateralCornerIsLocallyRupert` applies, seen from `q` to `p`. -/
def EdgeWithTwoRisingFacesIsLocallyRupert : Prop :=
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
triangle `pqc`, `QuadrilateralEdgeShadowIsLocallyRupert` applies. If it passes above `qc` or below `pc`,
`QuadrilateralCornerIsLocallyRupert` applies, seen from `q` to `p` or from `p` to `q`.

`EdgeWithTwoRisingFacesIsLocallyRupert` is the case where the falling faces are the triangles `pac` and `pcb`. Then `ab` passes above `pc`, and the second exception is
impossible. -/
def EdgeWithQuadrilateralShadowIsLocallyRupert : Prop :=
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

/-- **A view next to a given view, with one hill.** Take a closed path `r 0, r 1, …` of at least four edges of a solid. At each edge let `F i` and
`G i` be the outer normals of the two faces. Tilt the view `u` a little toward `v`, and suppose that `F i` is then visible and `G i` is hidden, for all `i`.
So the path is the outline of the tilted view. If no two vertices of the path that are not neighbors are both peaks (at the view `u`, not lower than
either neighbor), then the solid is locally Rupert.

Only the outline of the tilted view and the heights at `u` itself are needed, so everything can be read off from signs. The main case is a
view along an edge `pq`. The two faces at `pq` are edge-on, and there are tilts for all four choices of which of them are visible. So
the corner of the outline can be `p`, or `q`, or both of them. The shadow may have any number of corners.

Why: The outline and the strict inequalities between heights stay the same under small tilts, and a view whose outline has one peak has a small
passage. -/
def OneHillNextToAViewIsLocallyRupert : Prop :=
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

/-- **From a view with one hill to the plane of a face.** Take a view `u` of a solid whose outline `r 0, r 1, …` has at most five corners, and suppose that it has one hill: No two corners
that are not neighbors are both peaks (not lower than either neighbor). As in `OneHillNextToAViewIsLocallyRupert`, `F i` and `G i` are the outer normals of the visible and the hidden face at the
side from `r i` to `r (i + 1)`. Then there is a view `u₀` in the plane of one of these faces, and a segment that ends at `u₀`, such that all other views on the segment have the same outline
and one hill. So to find a view with one hill and at most five corners, it is enough to search arbitrarily close to the planes of the faces.

Why: The views with this outline form a convex cone that contains no line. There are two strict linear inequalities that hold at `u` (perhaps after a small change of `u`) and that imply
one hill at every view of the cone. Move `u` along a line on which both linear functions are constant. This line leaves the cone. For a quadrilateral, one inequality excludes that `r 0` and
`r 2` are both peaks, and the other one excludes this for `r 1` and `r 3`. For a pentagon, the inequalities say that some corner `r i` is between its two neighbors in height, in the direction such
that the other four corners cannot alternate. This direction depends only on the orientation of the tetrahedron of these four corners. The affine relation between the five corners shows that a view
with one hill has such a corner. -/
def OneHillReachesAFacePlane : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (k : ℕ) (r F G : ZMod k → ℝ³), 3 ≤ k → k ≤ 5 → Function.Injective r →
    (∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < det3 (F i) (G i) (r (i + 1) - r i)) →
    (∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1))) →
    let outline := fun w => ∀ i, 0 < ⟪F i, w⟫ ∧ ⟪G i, w⟫ < 0
    let oneHill := fun w => ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), w⟫ ≤ ⟪r i, w⟫ → ⟪r (i + 1), w⟫ ≤ ⟪r i, w⟫ →
      ⟪r (j - 1), w⟫ ≤ ⟪r j, w⟫ → ⟪r (j + 1), w⟫ ≤ ⟪r j, w⟫ → False
    outline u → oneHill u →
    ∃ u₀ u₁ : ℝ³, u₀ ≠ 0 ∧ (∃ i, ⟪F i, u₀⟫ = 0 ∨ ⟪G i, u₀⟫ = 0) ∧ (∀ i, 0 ≤ ⟪F i, u₀⟫ ∧ ⟪G i, u₀⟫ ≤ 0) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → outline (u₀ + t • (u₁ - u₀)) ∧ oneHill (u₀ + t • (u₁ - u₀))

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
So `pq` is a hinge as in `HingeIsLocallyRupert`. -/
def WidestPairIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (p q u : ℝ³) (σ : ℝ), p ∈ V → q ∈ V → u ≠ 0 → ⟪u, q - p⟫ = 0 →
    (∃ v ∈ V, cross (q - p) (v - p) ≠ 0) →
    (∀ v ∈ V, cross (q - p) (v - p) ≠ 0 → 0 < ⟪q - p, v - p⟫ ∧ ⟪q - p, v - q⟫ < 0) →
    (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      cross (q - p) (v - p) = 0 ∨ 0 < σ * (⟪cross u (q - p), v - p⟫ * ⟪u, v - p⟫)) →
    IsLocallyRupert V

/-- **A straight bipyramid is locally Rupert, with one kind of exception.** All vertices except `p` and `q` lie in a
plane perpendicular to `pq`, and this plane meets the segment `pq` in an inner point `A`. (`A` need not be the midpoint,
and it may be inside or outside the polygon of the other vertices, or on its boundary.) Let `B` be a vertex in the
plane such that the line through `B` perpendicular to `AB` has all other vertices of the plane strictly on the side of
`A`. For example, `B` is the only vertex farthest from `A`. Then the solid is locally Rupert, except possibly in this case: The line `BA` meets the opposite
side of the polygon at a right angle in an inner point. In the statement, the opposite side has the ends `c` and `e`.

So for a straight bipyramid that is not locally Rupert, the opposite side is perpendicular to `AB` for every such vertex
`B`. An example of the exception is an acute triangle with the orthocenter `A`; whether these solids are locally Rupert is not
said here. A regular polygon with center `A` is an exception if the number of its sides is odd, but not if it is even.

Why: Look along a direction in the plane, almost perpendicular to `AB`. In the shadow, `p` and `q` are the
left and the right end, `B` is at the top, and one vertex is lowest. If `B` is a little deeper than `A`, then we want the
lowest vertex to be less deep, and conversely (`WidestPairIsLocallyRupert`). This fails for both senses of the small angle only if two lowest vertices are on
different sides of the line `AB`. -/
def StraightBipyramidIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (p q A B : ℝ³), p ∈ V → q ∈ V → p ≠ q → A ∈ openSegment ℝ p q →
    (∀ v ∈ V, v ≠ p → v ≠ q → ⟪q - p, v - A⟫ = 0) →
    B ∈ V → B ≠ p → B ≠ q → B ≠ A → (∀ v ∈ V, v ≠ B → ⟪B - A, v - A⟫ < ⟪B - A, B - A⟫) →
    (∀ c ∈ V, ∀ e ∈ V, c ≠ p → c ≠ q → e ≠ p → e ≠ q → c ≠ e →
      (∀ w ∈ V, ⟪B - A, c⟫ ≤ ⟪B - A, w⟫) → ⟪B - A, e - c⟫ = 0 →
      ∀ t : ℝ, A + t • (B - A) ∉ openSegment ℝ c e) →
    IsLocallyRupert V

end WidestPair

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
over `T`. `LevelLineOfRimIsLocallyRupert` is the version for a list of the corners of the outline.

This contains the case of `FaceAxisIsLocallyRupert` where an edge `rs` of the face is in front of the other
vertices of the face, and where the depth of `T` is strictly between those of `r` and `s`. The exception there
is not needed here. -/
def LevelLineIsLocallyRupert : Prop :=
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

Why: This is `LevelLineIsLocallyRupert` with `T = y 0`, `s = y a` and `r = y (a + 1)`. Since the outline is
convex, a corner next to which nothing is farther from the line is a farthest corner. -/
def LevelLineOfRimIsLocallyRupert : Prop :=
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

The other corners may have any number of hills. The number `σ` is a sign: With `σ < 0` the block is less deep than the other corners.

Why: The outline turns by at least 180 degrees between the edge before the block and the edge after it. Take the corners of the block in the order of their depths, the
deepest first, until they turn the outline by at least 180 degrees. The level of the last corner taken meets the outline only
there and in one edge, and no corner is farther from this edge. So this is a case of `LevelLineOfRimIsLocallyRupert`. -/
def TurningBlockIsLocallyRupert : Prop :=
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
def LevelSlopesForTwoFacesIsLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (a c : ℝ), det3 e f z ≠ 0 → G.Nonempty →
    (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) →
    (∀ q ∈ G, (∃ p ∈ F, h q - c * r q < h p - a * r p) ∧ ∃ p ∈ F, h p - a * r p < h q - c * r q) →
    (∀ p ∈ F, ∀ q ∈ G, ⟪e + a • z, q⟫ < ⟪e + a • z, p⟫) → IsLocallyRupert (F ∪ G)

/-- **Two faces, a view with one hill.** All vertices are in two half-planes, as in `LevelSlopesForTwoFacesIsLocallyRupert`. Suppose that for some number `a` and some
vertex `i` in `F` all vertices `q` in `G` satisfy `⟪u, q - o⟫ < ⟪u, i - o⟫ - r i * ⟪u, u⟫`, with `u = e + a • z`. Then the solid is locally Rupert.

If `e`, `f`, `z` have length 1 and `z` is perpendicular to `e` and `f`, then this is the inequality
`a * (h i - h q) - a ^ 2 * r i > ⟪e, f⟫ * r q`.

Why: Look along `u`, tilted a little toward `f`. Continue the depth on the plane of `G` to a linear function on the screen. In `F` it is less than the
depth. So a peak of the outline in `G` is the maximum of this function. But its value at `i` is greater than in `G`. In the same way, a peak in `F` is
the maximum of one linear function, and so there is only one peak. -/
def OneHillForTwoFacesIsLocallyRupert : Prop :=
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
there is a view with one hill (`OneHillForTwoFacesIsLocallyRupert`). Otherwise the second condition of `LevelSlopesForTwoFacesIsLocallyRupert` holds for both faces. One of them is at least as long as
the other one at both ends, and ties do not matter if the slopes are changed a little such that the upper ends remain equal. -/
def TwoDisjointFacesThatContainAllVerticesIsLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (s : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card →
    F.Nonempty → G.Nonempty → ⟪e, e⟫ = 1 → ⟪f, f⟫ = 1 → ⟪z, z⟫ = 1 → ⟪e, z⟫ = 0 → ⟪f, z⟫ = 0 → e ≠ -f →
    (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) →
    0 ≤ s → ⟪e, f⟫ ≤ s ^ 2 →
    (∀ p ∈ F, ∀ q ∈ G, ⟪e, f⟫ * r q + s * |h p - h q| < r p ∧ ⟪e, f⟫ * r p + s * |h p - h q| < r q) →
    IsLocallyRupert (F ∪ G)

/-- **The same with three numbers.** In the situation of `TwoDisjointFacesThatContainAllVerticesIsLocallyRupert`, all distances from the common line are between `ρ > 0` and `L`,
and all heights differ by at most `W`. Let `k = ⟪e, f⟫`. If `k ≤ 0` or `k * L + √k * W < ρ`, then the solid is locally Rupert. -/
def TwoDisjointFacesFarFromTheirLineIsLocallyRupert : Prop :=
  ∀ (F G : Finset ℝ³) (o e f z : ℝ³) (r h : ℝ³ → ℝ) (ρ L W : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card →
    F.Nonempty → G.Nonempty → ⟪e, e⟫ = 1 → ⟪f, f⟫ = 1 → ⟪z, z⟫ = 1 → ⟪e, z⟫ = 0 → ⟪f, z⟫ = 0 → e ≠ -f →
    (∀ p ∈ F, p = o + r p • e + h p • z) → (∀ q ∈ G, q = o + r q • f + h q • z) →
    0 < ρ → (∀ v ∈ F ∪ G, ρ ≤ r v ∧ r v ≤ L ∧ ∀ w ∈ F ∪ G, h v - h w ≤ W) →
    (⟪e, f⟫ ≤ 0 ∨ ⟪e, f⟫ * L + √⟪e, f⟫ * W < ρ) → IsLocallyRupert (F ∪ G)

/-- **Two disjoint faces at a right angle.** Every vertex of a solid lies on exactly one of two faces, and these are perpendicular. Then the solid is locally
Rupert. (For an obtuse angle, see `TwoFacesAtAnObtuseAngleIsLocallyRupert`, where common vertices are allowed.) -/
def TwoDisjointFacesAtARightAngleIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (m n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → m ≠ 0 → n ≠ 0 → ⟪m, n⟫ = 0 →
    (∃ v ∈ V, ⟪m, v⟫ = a) → (∃ v ∈ V, ⟪n, v⟫ = b) →
    (∀ v ∈ V, ⟪m, v⟫ = a ∧ ⟪n, v⟫ < b ∨ ⟪m, v⟫ < a ∧ ⟪n, v⟫ = b) → IsLocallyRupert V

end TwoDisjointCoveringFaces

section SlidingSides

/-- The *side* `pq` of the shadow along `u`: All other points of `V` are strictly on the left of the line from `p`
to `q`, seen from the side of `u`. -/
def IsStrictSide (V : Finset ℝ³) (p q u : ℝ³) : Prop :=
  ∀ v ∈ V, v ≠ p → v ≠ q → 0 < det3 (q - p) (v - p) u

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
def SlidingSidesNextToAViewIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (a b c d e u w : ℝ³) (σ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V → e ∈ V →
    (∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ v ∈ V, v ≠ s.1 → v ≠ s.2 →
      0 < det3 (s.2 - s.1) (v - s.1) u ∨ det3 (s.2 - s.1) (v - s.1) u = 0 ∧ 0 < det3 (s.2 - s.1) (v - s.1) w) →
    HasSlidingSides a b c d e u σ → IsLocallyRupert V

/-- **A shadow with five sides, and vertices over a sliding side.** As `FiveSidedShadowWithSlidingSidesIsFree`, but now
other vertices may project into the side `ab`, if all of them are above the edge `ab`, or all of them are below it. (This is
the sign of `τ`.) Then the solid is locally Rupert.

Why: Tilt the view about the line `ab`, so that these vertices move to the inside. -/
def SlidingSideWithVerticesOverItIsLocallyRupert : Prop :=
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
see also `QuadrilateralShadowWithLevelSideIsLocallyRupert`, where the heights are arbitrary.

Why: Tilt the view such that the vertices over the side move inside, and such that the end of the side next to the higher neighbor gets above the
other end. Then neither end is a peak. -/
def LevelSideWithHigherNeighborIsLocallyRupert : Prop :=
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

section CoveringFaces

/-- **Two faces at an obtuse angle that contain all vertices.** Every vertex of a solid lies on one of two faces, and the angle between
these faces, measured inside the solid, is greater than 90 degrees. (So the product of the two outer normals `m` and `n` is positive.) Then the
solid is locally Rupert. The faces may have common vertices, and nothing is assumed on the other faces.

Why: Look at the two faces from the side, along the line where their planes meet. They are two rays, with an angle greater than a right angle. So there are two perpendicular
directions `u` and `l` that both go up along the first ray and down along the second one. Now look along `u`. Whenever we go from a vertex to
another one, `⟪u, x⟫` and `⟪l, x⟫` change in the same sense, and `DepthsLikeALinearFunctionIsLocallyRupert` applies. -/
def TwoFacesAtAnObtuseAngleIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (m n : ℝ³) (a b : ℝ), ConvexIndependent ℝ ((↑) : V → ℝ³) → 3 ≤ V.card → 0 < ⟪m, n⟫ →
    (∀ v ∈ V, ⟪m, v⟫ ≤ a ∧ ⟪n, v⟫ ≤ b ∧ (⟪m, v⟫ = a ∨ ⟪n, v⟫ = b)) → IsLocallyRupert V

/-- **Two parallel faces with common edge normals.** The vertices of a solid are in two parallel planes, `F` in one of them and `G` in the
other. Suppose that each outer normal of an edge of `G` is also the outer normal of an edge of `F`. Then the solid is locally Rupert, for every distance of the planes.

This is so if all other faces at the edges of `G` have an edge in common with `F`, too. Examples are prisms, and solids of the combinatorial type of a prism with two
parallel bases.

Why: Take the direction `l` in which the ratio of the widths of `F` and `G` is greatest. If the solid is not locally Rupert, then the faces are in the position
`IsLevelPosition F G n l`. So `G` has an edge at one of its two ends in the direction `l`, and `F` has a single vertex there. -/
def TwoParallelFacesWithCommonEdgeNormalsIsLocallyRupert : Prop :=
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
outline, then the outline has only a few hills.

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
function on a convex polygon has only one. So the outline has one hill, and one can find a small motion that opens the shadow. This is still so for the views next to `u` that are parallel
to the first face. For almost all of them the motion exists at exactly this view, and then the forgotten vertices do not matter. -/
def TwoFacesSeenAlongOneOfThemIsLocallyRupert : Prop :=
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
positions of `TwoFacesSeenAlongOneOfThemIsLocallyRupert`.

This also applies if the four ends of the two faces are crossed, that is, if seen along `z` the first face is higher at one end and the second face at the other one. Then the views next to `z` can be closed.
(If one face is higher at both ends, use `TwoDisjointFacesIsLocallyRupert`.)

Why: Look along `u = e + t z`, with `t` greater than `M` and `J / B`, and less than `D / A`. For `t > M` the four faces are visible or hidden as in the view along `z`. So `ab` and `bd` are still sides of the
shadow. The other two inequalities say that `d` is higher than `b`, and `b` is higher than `a`. -/
def WallForTwoFacesIsLocallyRupert : Prop :=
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
def AnySlidingSidesNextToAViewIsLocallyRupert : Prop :=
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

section Counterforces

/-- A motion `(ω, τ)` gives the point `v` the velocity `ω × v + τ`. At the outline `r 0, r 1, …` of the shadow along `u`,
it *opens weakly* if no end of a side moves to the outer side of the line of that side. The ends may move along the line, or stand still. -/
def OpensWeakly {k : ℕ} (r : ZMod k → ℝ³) (u ω τ : ℝ³) : Prop :=
  ∀ m, 0 ≤ det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∧ 0 ≤ det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u

/-- Put forces on the ends of the sides of the outline: At the side from `r m` to `r (m + 1)`, the force `c m` on `r m` and the force `d m`
on `r (m + 1)`, both perpendicular to the side on the screen, and to the inside (`c m ≥ 0`, `d m ≥ 0`). A force is allowed only where the
motion `(ω, τ)` does not move the end off the line of the side. The motion has *no counterforces* if such forces are in balance
(the sum of the forces is zero, and the sum of the torques is zero) only if all of them are zero. -/
def HasNoCounterforces {k : ℕ} [NeZero k] (r : ZMod k → ℝ³) (u ω τ : ℝ³) : Prop :=
  ∀ c d : ZMod k → ℝ, (∀ m, 0 ≤ c m ∧ 0 ≤ d m) →
    (∀ m, c m ≠ 0 → det3 (r (m + 1) - r m) (cross ω (r m) + τ) u = 0) →
    (∀ m, d m ≠ 0 → det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u = 0) →
    ∑ m, (c m + d m) • cross u (r (m + 1) - r m) = 0 →
    ∑ m, cross (c m • r m + d m • r (m + 1)) (cross u (r (m + 1) - r m)) = 0 → ∀ m, c m = 0 ∧ d m = 0

/-- **A motion that opens the shadow weakly is often enough.** Let the shadow along `u` be a polygon with the corners `r 0, r 1, …`,
counterclockwise, with all other vertices strictly inside. Suppose that in some motion no end of a side moves to the outer side of
the line of that side. Some ends may move along the line, and some corners may stand still. If no forces at these ends are in balance
(`HasNoCounterforces`), then the view is free, and so the solid is locally Rupert.

A simple case: The conditions that an end stays on the line of its side are linear equations for the motion. If those that hold
are linearly independent, then there are no counterforces. So one can look for a motion that keeps a few ends on their lines, and only has to
check signs at the others. In `ShadowWithSlidingSidesIsFree`, four ends stay on their lines. With a corner that stands still and one
neighbor that moves along the side between them, there are three equations, and one more can be chosen.

Why: If there are no counterforces, then a second motion moves all these ends to the inner side (this is Gordan's
theorem on linear inequalities). Add a small multiple of it to the first motion. -/
def MotionWithoutCounterforcesIsFree : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) [NeZero k] (r : ZMod k → ℝ³) (u ω τ : ℝ³), (∀ m, r m ∈ V) →
    (∀ m, IsStrictSide V (r m) (r (m + 1)) u) → OpensWeakly r u ω τ → HasNoCounterforces r u ω τ →
    FreeAt V u ∧ IsLocallyRupert V

/-- **A motion without counterforces next to a given view.** Tilt the view `u` a little toward `w`, and suppose that the shadow is then the polygon
`r 0, r 1, …`, with all other vertices strictly inside. At `u` itself some vertices may be on the sides. If a motion opens the outline weakly at `u`
and has no counterforces there, then the solid is locally Rupert. -/
def MotionWithoutCounterforcesNextToAViewIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (k : ℕ) [NeZero k] (r : ZMod k → ℝ³) (u w ω τ : ℝ³), (∀ m, r m ∈ V) →
    (∀ m, ∀ v ∈ V, v ≠ r m → v ≠ r (m + 1) →
      0 < det3 (r (m + 1) - r m) (v - r m) u ∨
        det3 (r (m + 1) - r m) (v - r m) u = 0 ∧ 0 < det3 (r (m + 1) - r m) (v - r m) w) →
    OpensWeakly r u ω τ → HasNoCounterforces r u ω τ → IsLocallyRupert V

end Counterforces

section TwoShears

/-- Seen along `u`, the velocity `f` moves every point of `V` *strictly inward*: A short step from `x` in the direction `f x` ends
over the interior of the shadow of `V`. This says nothing about the points that are already over the interior. It is a condition
on all points over the boundary of the shadow, at the corners and inside the sides. -/
def MovesInward (V : Finset ℝ³) (u : ℝ³) (f : ℝ³ → ℝ³) : Prop :=
  ∀ x ∈ V, ∃ ε : ℝ, 0 < ε ∧ x + ε • f x ∈ interior {y | ∃ r : ℝ, y + r • u ∈ convexHull ℝ (V : Set ℝ³)}

/-- The solid *opens with a shear* along the screen direction `b`: A tilt of the view, a translation and a shear together move every point
strictly inward. The tilt moves each point by its depth `h x` times a fixed vector `v`. The shear moves each point parallel to `b`, by `s` times its
distance from the line through the origin in the direction `b` (up to a constant factor). A rigid motion cannot shear the shadow. -/
def OpensWithShear (V : Finset ℝ³) (u : ℝ³) (h : ℝ³ → ℝ) (b : ℝ³) (s : ℝ) : Prop :=
  ∃ v t : ℝ³, MovesInward V u fun x => h x • v + t + (s * ⟪cross u b, x⟫) • b

/-- **A view is free if and only if some rigid motion moves all points strictly inward.** `FreeAt` asks for a corner or a triangle of points of `V`
around each point.

Why: Change the translation a little, so that no point moves exactly toward another one on the screen. Then a velocity that points
into the shadow is strictly between the directions to two other points. -/
def ViewIsFreeIffSomeMotionIsInward : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³), u ≠ 0 → (FreeAt V u ↔ ∃ ω τ : ℝ³, MovesInward V u fun x => cross ω x + τ)

/-- **Two perpendicular shears make a turn.** Suppose that the solid opens with a shear along `b` and also with a shear along `c`, where `b` and `c`
are perpendicular screen directions, and that the two shears have the same sign. Then the view is free, and so the solid is locally Rupert.
(It is enough that one of the two is perpendicular to `u`, since only the shadow of the other matters.)

Why: On the screen, with unit vectors, the shear along the first axis is `(x, y) ↦ (y, 0)`, and the shear along the second axis with the same sign is
`(x, y) ↦ (0, -x)`. The sum is `(y, -x)`, a turn by a right angle. So a sum of the two velocities, with positive weights, belongs to a rigid motion, and it is
still inward because the shadow is convex. -/
def TwoPerpendicularShearsMakeAFreeView : Prop :=
  ∀ (V : Finset ℝ³) (u b c : ℝ³) (s s' : ℝ), u ≠ 0 → ⟪b, u⟫ = 0 → ⟪b, c⟫ = 0 → 0 ≤ s * s' →
    OpensWithShear V u (fun x => ⟪u, x⟫) b s → OpensWithShear V u (fun x => ⟪u, x⟫) c s' → FreeAt V u ∧ IsLocallyRupert V

/-- **An arc of shears of at least 90 degrees.** Let `b₁` and `b₂` be screen directions with an angle of at least 90 degrees. If the solid opens with a shear along
each direction between them (including the two ends), then the view is free, and so the solid is locally Rupert. The size and the sign of the shear
may depend on the direction.

Why: If the solid opens with shears of both signs along the same direction, then a sum of the two motions has no shear and is a rigid motion. Otherwise
each direction has one sign. A small change of the direction does not change the sign, so it is the same on the whole arc. The arc
contains two perpendicular directions, and `TwoPerpendicularShearsMakeAFreeView` applies. -/
def RightAngleOfShearsMakesAFreeView : Prop :=
  ∀ (V : Finset ℝ³) (u b₁ b₂ : ℝ³), u ≠ 0 → ⟪b₁, u⟫ = 0 → ⟪b₁, b₂⟫ ≤ 0 →
    (∀ b ∈ segment ℝ b₁ b₂, ∃ s, OpensWithShear V u (fun x => ⟪u, x⟫) b s) → FreeAt V u ∧ IsLocallyRupert V

/-- **An arc of shears that depends only on the order of the depths.** Take a solid `V` with a view `d` and two directions `b₁`, `b₂`, and a list `R` of pairs of
points. Suppose that for all depths `h` with `h x < h y` for the pairs in the list, the solid opens with a shear along each direction between `b₁` and `b₂`.
Now let `A` be a linear map such that the true depths of the image satisfy the list. If the image is not locally Rupert, then the
angle between `A b₁` and `A b₂` on the screen of the view `A d` is acute.

The assumption on `V` does not use lengths or angles, so it is the same for all linear images. The conclusion is an inequality for the metric.

Why: Linear maps preserve shears, up to the constant factor. If the angle is not acute, `RightAngleOfShearsMakesAFreeView` applies. -/
def ShearsForAnOrderOfDepthsMakeAnAcuteAngle : Prop :=
  ∀ (V : Finset ℝ³) (d b₁ b₂ : ℝ³) (R : ℝ³ → ℝ³ → Prop), d ≠ 0 →
    (∀ h : ℝ³ → ℝ, (∀ x ∈ V, ∀ y ∈ V, R x y → h x < h y) → ∀ b ∈ segment ℝ b₁ b₂, ∃ s, OpensWithShear V d h b s) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, (∀ x ∈ V, ∀ y ∈ V, R x y → ⟪A d, A x⟫ < ⟪A d, A y⟫) → ¬ IsLocallyRupert (V.image A) →
      0 < ⟪A b₁, A b₂⟫ * ⟪A d, A d⟫ - ⟪A b₁, A d⟫ * ⟪A b₂, A d⟫

end TwoShears

section SevenVertexTypes

/-! There are five types of solids with seven vertices and only triangular faces. Two of them are
chains of tetrahedra, so these solids are locally Rupert. The other three are defined here. The ten
listed triangles are all the faces, since each of their edges belongs to two of them. -/

/-- `vs` is the set of vertices of a tetrahedron `0123` with a cap on three of its faces: `4` on
`012`, `5` on `023` and `6` on `013`. The degrees of the vertices are 6, 5, 5, 5, 3, 3, 3. -/
def IsTricappedTetrahedron (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3},
    {1, 2, 4}, {1, 3, 6}, {2, 3, 5}]

/-- `vs` is the set of vertices of a bipyramid over a pentagon `01234` with the apexes `5` and `6`.
The pentagon does not have to be flat. The degrees of the vertices are 4, 4, 4, 4, 4, 5, 5. -/
def IsPentagonalBipyramid (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6},
    {2, 3, 6}, {3, 4, 6}, {0, 4, 6}]

/-- `vs` is the set of vertices of an octahedron with a cap `6` on its face `012`. The opposite pairs
of the octahedron are `03`, `14` and `25`. The degrees of the vertices are 5, 5, 5, 4, 4, 4, 3. The
Septopert has this type. -/
def IsCappedOctahedron (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5},
    {1, 3, 5}, {2, 3, 4}, {3, 4, 5}]

/-- **A Nopert with seven vertices has one of three types.** A solid spanned by at most seven points
that is not Rupert is a tetrahedron with three caps, a bipyramid over a pentagon, or an octahedron
with one cap. This strengthens `AnySevenVertexNopertIsSimplicial`. The Septopert is an example of
the third type. We do not know if there are Noperts of the first two types. -/
def SevenVertexNopertTypes : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsRupert vs →
    IsTricappedTetrahedron vs ∨ IsPentagonalBipyramid vs ∨ IsCappedOctahedron vs

/-- **A solid with at most seven vertices that is not locally Rupert has one of three types**:
the types of `SevenVertexNopertTypes`, which this strengthens. -/
def SevenVertexLocalNopertTypes : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs →
    IsTricappedTetrahedron vs ∨ IsPentagonalBipyramid vs ∨ IsCappedOctahedron vs

end SevenVertexTypes

/-- **A mirror with three vertices in it.** Three vertices of a solid with 7 vertices lie in the plane
`⟪n, ·⟫ = h`, and the reflection in this plane swaps the other four in two pairs. If one of the pairs
is joined by a segment through the interior of the solid, then the solid is locally Rupert. This
applies to every mirror of a tetrahedron with three capped faces, and to the mirrors of a pentagonal
bipyramid through its two apexes. In an octahedron with a capped face both pairs are edges, and the
Septopert is an example, so the condition on the pair cannot be dropped. -/
def MirrorWithThreeVerticesIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ), ConvexIndependent ℝ x → ‖n‖ = 1 →
    ⟪n, x 0⟫ = h → ⟪n, x 1⟫ = h → ⟪n, x 2⟫ = h →
    x 4 = x 3 - (2 * (⟪n, x 3⟫ - h)) • n → x 6 = x 5 - (2 * (⟪n, x 5⟫ - h)) • n →
    midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A third-turn symmetry.** An isometry fixes one vertex of a solid with 7 vertices and permutes the
others in two cycles of three. If the segment between two points of one cycle runs through the interior of the
solid, then the solid is locally Rupert. In an octahedron with a capped face, the sides of both triangles are
edges, and the Septopert is an example, so the condition on the segment cannot be dropped.

Why: Look along the segment from `x 5` to `x 6`. It is perpendicular to the axis, so `x 0` and `x 4` have the same
depth, and `x 5` and `x 6` are hidden behind the middle of the segment. The shadow has a side of the other
triangle at the bottom, and after a small tilt both ends of this side are deeper than `x 0` and `x 4`. So the
view has one hill. -/
def ThirdTurnIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), ConvexIndependent ℝ x → g (x 0) = x 0 →
    g (x 1) = x 2 → g (x 2) = x 3 → g (x 3) = x 1 → g (x 4) = x 5 → g (x 5) = x 6 → g (x 6) = x 4 →
    midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A symmetric tetrahedron with three capped faces is locally Rupert.** The solid has a symmetry `g` that
moves some vertex. The combinatorial structure has six symmetries. Three of them can only be mirrors with
three vertices in them (`MirrorWithThreeVerticesIsLocallyRupert`), and two of them are third turns
(`ThirdTurnIsLocallyRupert`). So a nopert of this type has no symmetry at all. -/
def SymmetricTricappedTetrahedronIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), IsTricappedTetrahedron V → (∀ v ∈ V, g v ∈ V) →
    (∃ v ∈ V, g v ≠ v) → IsLocallyRupert V

/-- **A pentagonal bipyramid with a half-turn is locally Rupert.** The half-turn about the line through `c` in the
direction `n` maps the vertices to each other. The two apexes are not required to have a special position, and the pentagon need not be
flat. Reflections are a different case; see `MirrorWithThreeVerticesIsLocallyRupert`.

Why: The axis goes through one vertex `v` of the pentagon and the midpoint of the opposite edge. The other vertices form three
pairs. Project them along the axis. If one point of each pair can be chosen such that the three directions form acute angles, then a small turn
about the axis moves all pairs inward in some view perpendicular to the axis, and a much smaller tilt lowers `v`. Otherwise,
one of four views perpendicular to the axis has one hill, or the lengths and angles satisfy four inequalities. In that case one of
these views has one hill: the view in which `v` and a vertex of the upper pair are both over the axis, the view along an edge from the
lowest pair to the middle one, or the view perpendicular to a plane through this edge and a vertex of the upper pair. -/
def BipyramidWithHalfTurnIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (c n : ℝ³), IsPentagonalBipyramid V → ‖n‖ = 1 →
    (∀ v ∈ V, (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v ∈ V) → IsLocallyRupert V

/-- **A symmetric pentagonal bipyramid is locally Rupert.** The solid has a symmetry `g` that moves some vertex. The
combinatorial structure has 20 symmetries, and `g` can be a rotation or a reflection. So a nopert of this type has no symmetry at all.

Why: Suppose first that `g` turns the pentagon, or fixes all its vertices and exchanges the apexes `5` and `6`. Then the pentagon
is flat and perpendicular to the line `56`, and the shadow along this line is the pentagon with both apexes inside. This is
the case of `CoplanarSilhouetteIsRupert`. Otherwise `g` fixes one vertex of the pentagon and exchanges the others in pairs. If it fixes
the apexes, it is a mirror with three vertices in it (`MirrorWithThreeVerticesIsLocallyRupert`). If it exchanges the
apexes, it is a half-turn (`BipyramidWithHalfTurnIsLocallyRupert`): In a mirror, the edge of the pentagon opposite to
the fixed vertex and the segment `56` would be parallel, but no face contains four vertices. -/
def SymmetricBipyramidIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), IsPentagonalBipyramid V → (∀ v ∈ V, g v ∈ V) →
    (∃ v ∈ V, g v ≠ v) → IsLocallyRupert V

/-- **A symmetric nopert with seven vertices is an octahedron with one cap.** If a solid spanned by at most seven points is not
locally Rupert and has a symmetry that moves one of the points, then it has the type of the Septopert. This combines
`SevenVertexLocalNopertTypes` with `SymmetricTricappedTetrahedronIsLocallyRupert` and `SymmetricBipyramidIsLocallyRupert`. -/
def SymmetricSevenVertexNopertIsCappedOctahedron : Prop :=
  ∀ (vs : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs → (∀ v ∈ vs, g v ∈ vs) → (∃ v ∈ vs, g v ≠ v) → IsCappedOctahedron vs

/-- **A nopert with seven vertices has at most six symmetries.** Take a solid spanned by at most
seven points that is not Rupert, or, more generally, not locally Rupert. At most six isometries of space map
the set of these points to itself. They have a common fixed point among the points. Each of them is the identity, a
third of a turn (three times the same is the identity), or the reflection in a plane `⟪n, y⟫ = c`. The Septopert has six
symmetries (`SeptopertHasSixSymmetries`), so the bound is sharp.

Why: Suppose that some symmetry moves a vertex. Then the solid is an octahedron with one cap
(`SymmetricSevenVertexNopertIsCappedOctahedron`). The tip of the cap is the only vertex with three edges, so every symmetry
fixes it and permutes the three vertices around it. These four points do not lie in a plane, so the
permutation determines the symmetry. -/
def SevenVertexNopertSymmetries : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty → ¬ IsLocallyRupert vs →
    {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ vs, g v ∈ vs}.encard ≤ 6 ∧
    ∃ v ∈ vs, ∀ g : ℝ³ → ℝ³, Isometry g → (∀ w ∈ vs, g w ∈ vs) → g v = v ∧
      ((∀ y, g (g (g y)) = y) ∨ ∃ (n : ℝ³) (c : ℝ), ‖n‖ = 1 ∧ ∀ y, g y = y - (2 * (⟪n, y⟫ - c)) • n)

/-- **The Septopert has exactly six symmetries**, the permutations of the three coordinates. By
`SevenVertexNopertSymmetries`, no nopert with seven vertices has more. -/
def SeptopertHasSixSymmetries : Prop :=
  let x : Fin 7 → ℝ³ := ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3],
    !₂[7, 7, 7]]
  {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ Finset.univ.image x, g v ∈ Finset.univ.image x}.encard = 6

section TwistedSeptopert

/-- **Turning the base triangle of the Septopert.** The Septopert has the vertices `(7, 7, 7)`, the permutations of
`(-7, 7, 7)`, and the permutations of `(-4, -4, 3)`. The last three form its base triangle. Turn this triangle in its plane, about the
axis `(1, 1, 1)`, by any angle that is not a multiple of 60 degrees, and keep the other four vertices. The new solid is locally
Rupert.

The points with `x + y + z = -5` and `x ^ 2 + y ^ 2 + z ^ 2 = 41` are the circle through the base triangle, and a cyclic permutation of the
coordinates is a third of a turn about the axis. Two of the coordinates are equal exactly for the multiples of 60 degrees; there the
solid has mirrors. The solids here have only the third turns as symmetries, and the angle can be as small as we like.

Why: Look along a side of the triangle above the base. The shadow is a pentagon: one corner is the shadow of
this side, two corners come from the base triangle, one is the shadow of the apex `(7, 7, 7)`, and the last one is a vertex at the same
depth as the apex. In the
Septopert a third corner has this depth too. The turn moves this corner out of the mirror plane, to the same side as the other corner from
the base. Now three corners of the shadow can be moved inward by a rotation about an axis in the plane of the shadow, and the two
corners with equal depth are left. They can be moved inward by a smaller motion after a small tilt of the view that
makes the edge between them look shorter. -/
def TurnedSeptopertIsLocallyRupert : Prop :=
  ∀ x y z : ℝ, x + y + z = -5 → x ^ 2 + y ^ 2 + z ^ 2 = 41 → x ≠ y → y ≠ z → z ≠ x →
    IsLocallyRupert ({!₂[7, 7, 7], !₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[x, y, z], !₂[y, z, x],
      !₂[z, x, y]} : Finset ℝ³)

/-- **Two triangles and an apex, with a third turn and no mirror.** The solid has an apex `O = (0, 0, h)`, a regular triangle
`A₁ A₂ A₃` of circumradius `1` at height `0`, and a regular triangle `B₁ B₂ B₃` of circumradius `r` at height `-k`, all around the same axis. For
`ψ = 0` the triangles are opposite to each other (`B₁` is opposite to `A₁`), and the solid has mirrors, as the Septopert. The triangle
`B` is turned by an angle `ψ`, less than 60 degrees in either direction and not `0`. Suppose that `B₁` is below the plane `O A₂ A₃` (so
the triangles `O Aᵢ Aⱼ` are faces). Then the solid is locally Rupert.

All motions are in views close to the direction of `A₂ A₃`. The solids with `ψ = 0`, which include the Septopert, are not covered.

`TurnedSeptopertIsLocallyRupert` is the special case `r = 1 / 2` and `h ^ 2 = 1 / 2` (a right angle at `O` in the shadow along `A₂ A₃`). -/
def TwistedSeptopertIsLocallyRupert : Prop :=
  ∀ r h k ψ : ℝ, 0 < r → 0 < h → 0 < k → 0 < |ψ| → |ψ| < Real.pi / 3 →
    2 * h * (r * Real.cos ψ) < h + k →
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k]))

/-- **A Nopert with seven vertices and a third of a turn also has mirrors.** Let at most seven points span a solid that is not locally Rupert,
for example a Nopert. Suppose that a symmetry `g` of these points is not its own inverse: Applied twice, it still moves one of the points.
This is so if `g` is a third of a turn. Then the solid has the symmetry of a triangular pyramid and the faces of the Septopert. So
`SymmetricNopertsSatisfy`, `SymmetricNopertsLieInCubes` and `SymmetricNopertsAreLocallyUnique` apply to it.

Why: The solid is an octahedron with one cap (`SymmetricSevenVertexNopertIsCappedOctahedron`), and `g` or its square is a third of a turn that fixes the
tip of the cap. So the solid consists of the tip and two triangles around an axis. The faces imply that the lower triangle is turned by less than 60
degrees from the position opposite to the upper one. If this angle were not zero, the solid would be locally Rupert
(`TwistedSeptopertIsLocallyRupert`). If it is zero, there are three mirrors. -/
def NopertWithThirdTurnHasMirrors : Prop :=
  ∀ (vs : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs → (∀ v ∈ vs, g v ∈ vs) → (∃ v ∈ vs, g (g v) ≠ v) →
    ∃ (a : ℝ³) (p q : Fin 3 → ℝ³), vs = {a, p 0, p 1, p 2, q 0, q 1, q 2} ∧ IsSymmetricSeptopertType a p q

end TwistedSeptopert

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
and the other two ends are strictly inside the shadow. So the outline has at most five corners, and the two conditions say that it has one hill. -/
def ChordsPerpendicularToAPentagonIsLocallyRupert : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ d : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) →
    0 < b₁ → 0 < a₂ → -b₁ < b₂ → -a₂ < a₁ → 0 ≤ d → b₂ - a₂ ≤ d → a₁ - b₁ ≤ d →
    (b₁ * d < ⟪p 3 - p 0, p 1 - p 0⟫ ∨ b₁ * d < ⟪p 3 - p 0, p 4 - p 0⟫) →
    (⟪p 3 - p 0, p 2 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d ∨ ⟪p 3 - p 0, p 4 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d) →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n}

open scoped RealInnerProductSpace in
/-- **Two equal chords perpendicular to a pentagon.** The solid is as in `ChordsPerpendicularToAPentagonIsLocallyRupert`. Suppose that the chord over `p 0` reaches at least as
far down as the chord over `p 3`, and that the chord over `p 3` reaches at least as far up as the chord over `p 0`. For example, the two chords are equal and at the same height. Then
the solid is locally Rupert, without any further condition.

Why: Here `d = 0`, and the two conditions say that the lines `p 1 p 4` and `p 2 p 4` cross the diagonal `p 0 p 3` inside. -/
def EqualChordsPerpendicularToAPentagonIsLocallyRupert : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) →
    0 < b₁ → 0 < a₂ → -b₁ < b₂ → -a₂ < a₁ → b₂ ≤ a₂ → a₁ ≤ b₁ →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n}

open scoped RealInnerProductSpace in
/-- **A chord that is higher than all points of the plane.** The solid is the hull of finitely many points `F` of a plane with unit normal `n` and of two chords
perpendicular to the plane, over `B` and over `A`. Let `e` and `f` be perpendicular directions in the plane. The *height* of a point `q` is `⟪f, q - B⟫`. Suppose that
all points of `F` have positive heights, or height `0` and are ahead of `B` in the direction `e`. (For example, a face contains the chord over `B` and a point `X`, and `e = X - B`.)
If `A` is higher than all points of `F`, then the solid is locally Rupert.

Why: Look along `e`, tilted a little toward `-f`. The outline consists of the four ends of the chords, and it has one hill. -/
def HighChordIsLocallyRupert : Prop :=
  ∀ (F : Finset ℝ³) (B A n f e : ℝ³) (b₁ b₂ a₁ a₂ : ℝ), ‖n‖ = 1 → e ≠ 0 → f ≠ 0 → ⟪e, f⟫ = 0 → ⟪e, n⟫ = 0 → ⟪f, n⟫ = 0 →
    0 < b₁ → 0 < b₂ → 0 < a₁ → 0 < a₂ → ⟪n, A - B⟫ = 0 → (∀ q ∈ F, ⟪n, q - B⟫ = 0) →
    (∀ q ∈ F, 0 < ⟪f, q - B⟫ ∨ 0 = ⟪f, q - B⟫ ∧ 0 < ⟪e, q - B⟫) →
    0 < ⟪f, A - B⟫ → (∀ q ∈ F, ⟪f, q - B⟫ < ⟪f, A - B⟫) →
    IsLocallyRupert (F ∪ {B - b₁ • n, B + b₂ • n, A - a₁ • n, A + a₂ • n})

open scoped RealInnerProductSpace in
/-- **The altitude wall.** The solid is as in `HighChordIsLocallyRupert`, and the plane contains the middles `B` and `A` of the chords. Half their lengths are `b` and `a`. The *height* of `q`
is `h q = ⟪f, q - B⟫` and its *depth* is `d q = ⟪e, q - B⟫`. Let `Y` be the highest point of `F` (if there are several, the deepest of them). The solid is locally Rupert if
- `a (h Y) < b (h Y - h A)`, or
- `A` is lower than `Y`, `b (h Y - h A) < a (h Y)`, and the depth of `A` is between `0` and the depth of `Y`.

Why: Look along `e`, tilted a little toward `-f`. In the first case the outline is the triangle of the chord over `B` and the point `Y`. In the second case it is the pentagon of the two
chords and `Y`, and the depths increase, or decrease, from the chord over `B` through that over `A` to `Y`. -/
def AltitudeWallIsLocallyRupert : Prop :=
  ∀ (F : Finset ℝ³) (B A Y n f e : ℝ³) (b a : ℝ) (h d : ℝ³ → ℝ), (∀ q, h q = ⟪f, q - B⟫) → (∀ q, d q = ⟪e, q - B⟫) →
    ‖n‖ = 1 → e ≠ 0 → f ≠ 0 → ⟪e, f⟫ = 0 → ⟪e, n⟫ = 0 → ⟪f, n⟫ = 0 → 0 < b → 0 < a →
    ⟪n, A - B⟫ = 0 → (∀ q ∈ F, ⟪n, q - B⟫ = 0) → (∀ q ∈ F, 0 < h q ∨ 0 = h q ∧ 0 < d q) → 0 < h A →
    Y ∈ F → (∀ q ∈ F, h q ≤ h Y ∧ (h q = h Y → d q ≤ d Y)) →
    (a * h Y < b * (h Y - h A) ∨
      h A < h Y ∧ b * (h Y - h A) < a * h Y ∧ (0 < d A ∧ d A < d Y ∨ d Y ≤ d A ∧ d A ≤ 0)) →
    IsLocallyRupert (F ∪ {B - b • n, B + b • n, A - a • n, A + a • n})

end PerpendicularChordsAtPentagon

section MirrorPlaneView

open scoped RealInnerProductSpace in
/-- **A view in a mirror plane.** Finitely many points span a solid `V` with a mirror, the plane through `o` with unit normal `n`. Any number of vertices may lie in
this plane. Look along a direction `w` in the plane, and let `e` be the direction in the plane that is perpendicular to `w` ("up" on the screen). The shadow is symmetric to the
axis with direction `e`. Go up along one half of its outline, from the axis to the axis. If the depth `⟪w, ·⟫` always increases, then the solid is locally Rupert.

The condition is about the vertices `p` with `0 ≤ ⟪n, p - o⟫` whose image is on the outline. (No point of the line through `p` with the direction `w` is in the interior of the solid.)
For two such vertices, the one that is higher on the screen has to be deeper. Two different ones at the same height are not allowed, in particular not two with the same image. The image does not
have to be a corner of the shadow. If the depth always decreases, use `-e` in place of `e`.

Why: Two mirror images have the same depth. Tilt the view a little, in general position. Then these ties go away. A vertex inside a half of the outline is still not a peak, since its upper
neighbor on the new outline is deeper. So there is only one peak, at the upper end. -/
def ViewInAMirrorPlaneIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (o n e w : ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ‖n‖ = 1 → e ≠ 0 → w ≠ 0 →
    ⟪n, e⟫ = 0 → ⟪n, w⟫ = 0 → ⟪e, w⟫ = 0 → (∀ p ∈ V, p - (2 * ⟪p - o, n⟫) • n ∈ V) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q → 0 ≤ ⟪n, p - o⟫ → 0 ≤ ⟪n, q - o⟫ →
      (∀ t : ℝ, p + t • w ∉ interior (convexHull ℝ (V : Set ℝ³))) → (∀ t : ℝ, q + t • w ∉ interior (convexHull ℝ (V : Set ℝ³))) →
      ⟪e, p⟫ ≤ ⟪e, q⟫ → ⟪w, p⟫ < ⟪w, q⟫) →
    IsLocallyRupert V

end MirrorPlaneView

section CombinatorialCube

/-! ## Solids of the type of the cube -/

/-- Eight points `v i j k` and six affine functions `a i`, `b j`, `c k` form a *combinatorial cube*: Each function
is zero on the four points with its index and negative on the other four. So the solid has the vertices, edges and
faces of a cube, and `a 0`, `a 1` belong to opposite faces, as do `b 0`, `b 1` and `c 0`, `c 1`. -/
def IsCombinatorialCube (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j k s, (i = s → a s (v i j k) = 0) ∧ (i ≠ s → a s (v i j k) < 0) ∧
    (j = s → b s (v i j k) = 0) ∧ (j ≠ s → b s (v i j k) < 0) ∧
    (k = s → c s (v i j k) = 0) ∧ (k ≠ s → c s (v i j k) < 0)

/-- **Every combinatorial cube is locally Rupert.** The solid has the combinatorial type of the cube, and there is no other
condition: Faces may be parallel or perpendicular, and edges may have equal directions.

Why: Either some view shows exactly one face, which then is the whole shadow, or the planes of the faces lie as in
a slightly perturbed cube, up to a mirror image. Then take three edges that form a path and have different
directions. Close to one of these three directions there is a view with one hill. Only the prisms with one end
perpendicular to the side edges (such as the boxes) may have no view with one hill, and these are locally Rupert for
another reason: Look almost along the side edges, and combine a small tilt with a larger turn about the side edges and a shift. -/
def CombinatorialCubeIsLocallyRupert : Prop :=
  ∀ (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³ →ᵃ[ℝ] ℝ), IsCombinatorialCube v a b c →
    IsLocallyRupert (univ.image fun e : Fin 2 × Fin 2 × Fin 2 => v e.1 e.2.1 e.2.2)

end CombinatorialCube

section FewFaces

/-! ## Solids with few faces -/

/-- **Solids with at most six faces are locally Rupert.** Let six or fewer linear inequalities cut out a bounded set
with interior points. Then it is the convex hull of finitely many points, and it has passages arbitrarily close to the
trivial position.

Why: A solid with at most six vertices is locally Rupert (`AtMostSixVerticesLocallyRupert`). With seven vertices some
face has four corners (`NonSimplicialSevenVerticesLocallyRupert`). There are never more than eight vertices, and with
eight either two neighboring faces contain all of them (`TwoFacesWithAllVerticesIsLocallyRupert`) or the solid has the
type of the cube (`CombinatorialCubeIsLocallyRupert`). -/
def SolidsWithAtMostSixFacesAreLocallyRupert : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∀ (N : Fin n → ℝ³) (c : Fin n → ℝ),
    let K : Set ℝ³ := {x | ∀ f, ⟪N f, x⟫ ≤ c f}
    Bornology.IsBounded K → (interior K).Nonempty → ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ IsLocallyRupert vs

/-- **A Nopert has at least seven faces.** If a solid is given by `n` linear inequalities and is not Rupert, then
`n ≥ 7`. (See `SolidsWithAtMostSixFacesAreLocallyRupert`. There are Noperts with eight faces if the hypothesis of
`NopertsWithEightFaces` holds.) -/
def NopertsHaveAtLeastSevenFaces : Prop :=
  ∀ (n : ℕ) (N : Fin n → ℝ³) (c : Fin n → ℝ) (vs : Finset ℝ³),
    convexHull ℝ (vs : Set ℝ³) = {x | ∀ f, ⟪N f, x⟫ ≤ c f} → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsRupert vs → 7 ≤ n

end FewFaces

section SolidTypes

/-! ## Solids of a given combinatorial type -/

/-- The points `p v` are the vertices of a solid whose faces have the sets of vertices `I f`: The affine function `a f` is zero on
the vertices of the face `f` and negative on all others. -/
def IsSolid {F V : ℕ} (I : Fin F → Finset (Fin V)) (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ f v, (v ∈ I f → a f (p v) = 0) ∧ (v ∉ I f → a f (p v) < 0)

/-- Any three of the planes meet in one point, and two lines in which two of the planes meet are never perpendicular. -/
def InGeneralPosition {F : ℕ} (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![(a i).linear, (a j).linear, (a k).linear]) ∧
  ∀ i j k l, i ≠ j → k ≠ l → ({i, j} : Finset (Fin F)) ≠ {k, l} → ∀ x y : ℝ³, x ≠ 0 → y ≠ 0 →
    (a i).linear x = 0 → (a j).linear x = 0 → (a k).linear y = 0 → (a l).linear y = 0 → ⟪x, y⟫ ≠ 0

/-- Every solid with these faces, in general position, is locally Rupert. -/
def GenericSolidsAreLocallyRupert {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InGeneralPosition a → IsLocallyRupert (univ.image p)

/-- General position, and the directions of two lines, in each of which two of the planes meet, and the normal of one of the planes are never
parallel to a common plane. -/
def InVeryGeneralPosition {F : ℕ} (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  InGeneralPosition a ∧ ∀ i j k l m, i ≠ j → k ≠ l → ({i, j} : Finset (Fin F)) ≠ {k, l} → ∀ x y : ℝ³, x ≠ 0 → y ≠ 0 →
    (a i).linear x = 0 → (a j).linear x = 0 → (a k).linear y = 0 → (a l).linear y = 0 →
    LinearIndependent ℝ ![(innerₛₗ ℝ x : ℝ³ →ₗ[ℝ] ℝ), innerₛₗ ℝ y, (a m).linear]

/-- Every solid with these faces, in very general position, is locally Rupert. -/
def VeryGenericSolidsAreLocallyRupert {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InVeryGeneralPosition a → IsLocallyRupert (univ.image p)

/-- **Five combinatorial types.** For the first two of these lists of faces every solid in general position is locally Rupert, for the
other three every solid in very general position. The solids have at most eight vertices and eight faces.

Why: The signs of the determinants of three normals `n i` and of the products `⟪n i × n j, n k × n l⟫` determine, for every view close to
some `n i × n j`, which faces are visible and how the heights go up and down along the rim. If no such view has a rim with one hill, then
the signs contradict the relations that they satisfy in every solid. For the last three types also the views close to `n k × (n i × n j)` are
needed, where the faces `i` and `j` have an edge in common, and with them the signs of `det (n i × n j, n k × n l, n m)`. This is a finite
computation for each type, with 133 to 1439 cases of the relations. -/
def FiveTypesAreLocallyRupert : Prop :=
  GenericSolidsAreLocallyRupert (F := 8) (V := 8)
    ![{1, 7, 5, 4}, {7, 1, 6}, {4, 5, 2, 3}, {4, 3, 0}, {3, 2, 6, 0}, {4, 0, 6}, {5, 7, 6, 2}, {6, 1, 4}] ∧
  GenericSolidsAreLocallyRupert (F := 8) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6, 2}, {4, 5, 2}, {7, 4, 3, 0}, {2, 6, 0, 3}, {7, 0, 6}, {4, 2, 3}, {1, 7, 6}] ∧
  VeryGenericSolidsAreLocallyRupert (F := 7) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6}, {4, 5, 2, 3}, {7, 4, 3, 0}, {3, 2, 6, 0}, {1, 7, 0, 6}, {5, 6, 2}] ∧
  VeryGenericSolidsAreLocallyRupert (F := 8) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6}, {4, 5, 2, 3}, {7, 4, 3, 0}, {3, 2, 6, 0}, {7, 0, 6}, {5, 6, 2}, {1, 7, 6}] ∧
  VeryGenericSolidsAreLocallyRupert (F := 7) (V := 7)
    ![{3, 4, 0, 2}, {4, 3, 6}, {2, 0, 5, 1}, {0, 4, 5}, {4, 6, 5}, {3, 2, 1, 6}, {1, 5, 6}]

/-- No two vertices are at the same height along a line in which two of the planes meet. -/
def HasNoLevelVertices {F V : ℕ} (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ v w, v ≠ w → ∀ x : ℝ³, x ≠ 0 → (a i).linear x = 0 → (a j).linear x = 0 → ⟪x, p v - p w⟫ ≠ 0

/-- Every solid with these faces, in general position and without vertices at the same height, is locally Rupert. -/
def UnlevelSolidsAreLocallyRupert {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InGeneralPosition a → HasNoLevelVertices p a →
    IsLocallyRupert (univ.image p)

/-- **Two more combinatorial types.** For these two lists of faces every solid in general position is locally Rupert if no two of its
vertices are at the same height along a line in which two of the planes meet. The solids have eight and nine vertices, and seven faces.

Why: As for `FiveTypesAreLocallyRupert`, but a view close to some `n i × n j` is now also good if the level of a corner of the outline meets
the outline only in this corner and in the opposite edge (`LevelLineOfRimIsLocallyRupert`). If the edge between the faces `i` and `j`
is on the outline, it is very short in such a view, and all its directions between those of the two neighboring edges occur. If no view is good, then
the signs contradict each other, with 706 and 782 cases of the relations. Here the signs of the heights of the segments between
any two vertices are needed too. -/
def TwoUnlevelTypesAreLocallyRupert : Prop :=
  UnlevelSolidsAreLocallyRupert (F := 7) (V := 8)
    ![{1, 5, 4}, {5, 1, 6, 7}, {4, 5, 2, 3}, {4, 3, 0}, {7, 6, 0, 3, 2}, {1, 4, 0, 6}, {5, 7, 2}] ∧
  UnlevelSolidsAreLocallyRupert (F := 7) (V := 9)
    ![{1, 5, 7}, {5, 1, 6, 8}, {7, 5, 2, 3, 4}, {4, 3, 0}, {8, 6, 0, 3, 2}, {1, 7, 4, 0, 6}, {5, 8, 2}]

/-- **Bipyramids over a pentagon with an edge with two rising faces.** Take a solid with the faces of a bipyramid over a pentagon, with the
ring `0, 1, 2, 3, 4` and the poles `5` and `6`, in general position and without vertices at the same height. If the faces `236` and `046`
rise along the edge from `1` to `5`, then the solid is locally Rupert.

Why: These are the faces beyond the sides `26` and `06` of the triangles at `1`, so by `EdgeWithTwoRisingFacesIsLocallyRupert` only the
case is left where `0` and `2` are higher than `5` and `6`. For this case we have no short reason. As for
`TwoUnlevelTypesAreLocallyRupert`, if no view close to some `n i × n j` is good, then the signs contradict each other. -/
def BipyramidWithRisingFacesIsLocallyRupert : Prop :=
  ∀ (p : Fin 7 → ℝ³) (a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ),
    IsSolid ![{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {4, 0, 5}, {1, 0, 6}, {2, 1, 6}, {3, 2, 6}, {4, 3, 6}, {0, 4, 6}]
      p a → InGeneralPosition a → HasNoLevelVertices p a →
    a 7 (p 1) < a 7 (p 5) → a 9 (p 1) < a 9 (p 5) → IsLocallyRupert (univ.image p)

end SolidTypes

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

/-- **The caps of a nopert with seven vertices.** In an octahedron with a capped face that is not locally Rupert, the
three faces around the capped triangle open towards the solid, or have a common direction (`CapOpensInward`). In a
tetrahedron with three capped faces that is not locally Rupert this holds at all three caps. The vertices are
numbered as in `IsCappedOctahedron` and `IsTricappedTetrahedron`. -/
def CapsOfSevenVertexNoperts : Prop :=
  ∀ V : Finset ℝ³, ¬ IsLocallyRupert V →
    (IsCappedOctahedron V → ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ univ.image x = V ∧
      CapOpensInward x 6 0 1 2 3 4 5) ∧
    (IsTricappedTetrahedron V → ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ univ.image x = V ∧
      CapOpensInward x 4 0 1 2 3 5 6 ∧ CapOpensInward x 5 0 2 3 1 6 4 ∧ CapOpensInward x 6 0 1 3 2 5 4)

/-- The *free zone* of `P`: the points that are strictly inside the shadow of the solid `P` at some free view. -/
def freeZone (P : Finset ℝ³) : Set ℝ³ :=
  {v | ∃ u, FreeAt P u ∧ ∃ s : ℝ, v + s • u ∈ interior (convexHull ℝ (P : Set ℝ³))}

/-- A solid with a new vertex in its free zone is locally Rupert: The new vertex is hidden at a free view. -/
def NewVertexInFreeZoneIsLocallyRupert : Prop :=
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

/-- **Two conditions on a tetrahedron with three caps.** Let `x 0`, …, `x 6` be the vertices of a tetrahedron `0123` with the caps `4` on `012`, `5` on `023`
and `6` on `013`. Suppose that this solid is not locally Rupert, for example that it is a Nopert. (We do not know whether there is
such a solid.) Then:

* No cap is farther from the plane of the base `123` than the hub `0`.
* Put a lamp at the hub. A cap that is nearer to the base than the hub throws a shadow on the plane of the base: the point where the ray from the hub
  through the cap meets this plane. Together with the corners of the base, the shadows of the three caps are the corners of a hexagon, in the order `1`, `4`, `2`, `5`,
  `3`, `6`. Take any side of this hexagon. It joins a corner of the base to the shadow of a cap next to it. Of all corners of the base, none is farther from
  the line of this side than the shadow of the opposite cap. So the corner of the hexagon that is farthest from the side is the shadow of a cap (there may be a tie).

In the statement a side is given by a corner `a` of the base and a cap `c` next to it, and `d` is the cap opposite to `a`. The point `y` is the shadow of `c`, and `z` that of `d`.
The third cap does not need to have a shadow. No angles or lengths matter here: Both conditions are preserved by linear maps.

Why: If one of the conditions fails, the solid has a triangular shadow. If the cap `5` is farther than the hub, the corners are `2`, `3` and `5`
(`FartherCapHasTriangularShadow`). Otherwise look along the side of the hexagon. The planes of the base and of the
face with the hub and this side are seen from the side. If a corner `b` of the base is farther away than the shadow of `d`, then the face with the hub,
`b` and `d` leans outward there, and all vertices project into the triangle with the corners `0`, `a`, `b`, perhaps to its sides. Next to
this view all the others are strictly inside (`PlanesAtCapMeetHasTriangularShadow`). -/
def TricappedNopertsSatisfy : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ t → φ (x i) = 0) ∧ (i ∉ t → φ (x i) < 0)) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    let base := affineSpan ℝ {x 1, x 2, x 3}
    (∀ c ∈ ({4, 5, 6} : Finset (Fin 7)), Metric.infDist (x c) base ≤ Metric.infDist (x 0) base) ∧
    ∀ s ∈ ({(1, 4, 5), (1, 6, 5), (2, 4, 6), (2, 5, 6), (3, 5, 4), (3, 6, 4)} : Finset (Fin 7 × Fin 7 × Fin 7)),
      let (a, c, d) := s
      ∀ y ∈ base, ∀ z ∈ base, x c ∈ openSegment ℝ (x 0) y → x d ∈ openSegment ℝ (x 0) z →
        ∀ b ∈ ({1, 2, 3} : Finset (Fin 7)),
          Metric.infDist (x b) line[ℝ, x a, y] ≤ Metric.infDist z line[ℝ, x a, y]

open scoped EuclideanGeometry

/-- `HasOutline x u r` says that the shadow of the points `x` along `u` is a convex polygon with the corners `r 0, r 1, …, r k`, in this order, and that all
other points project strictly inside: For each side of the closed path `r` there is a direction `m` perpendicular to `u` in which the two ends of
the side are the farthest points, and all others are strictly less far. -/
def HasOutline {n : ℕ} (x : Fin n → ℝ³) (u : ℝ³) {k : ℕ} (r : Fin (k + 1) → Fin n) : Prop :=
  u ≠ 0 ∧ ∀ i, ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, x (r (i + 1)) - x (r i)⟫ = 0 ∧ ∀ j, j ≠ r i → j ≠ r (i + 1) → ⟪m, x j - x (r i)⟫ < 0

/-- **Outlines that a tetrahedron with three caps must have.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`.
Suppose that it is not locally Rupert.
* For each of the corners `1`, `2`, `3` of the base there is a view in which the five neighbors of this corner are the outline. (The corner itself
  is hidden, and the last cap is in front.)
* There is a view in which the six neighbors of the hub `0` are the outline, with one possible exception: The three faces `124`, `235`, `136` at the base are perpendicular
  to the base `123`, and no angle of the base is obtuse. (`AllOutlinesOfTricappedNoperts` removes this exception.)

Why: Suppose that a view of the first kind does not exist, for the corner `3`. Look along a direction that moves from `x 1 - x 3` to `x 2 - x 3`. Every face changes only once
between visible and hidden, and somewhere on the way the shadow is the triangle `012` or `124` (`TriangularShadowIsLocallyRupert`). For the second kind, look
from the base toward the hub. Each of the three faces `124`, `235`, `136` is visible from two corners of the base. If they are never visible together, then there is a view in which
all three are hidden, and the shadow is the triangle `123`, or there is a view in which all three are seen from the side. In this case tilt the view, so that only one of
the three caps comes out behind its side of the triangle. This view has one hill, unless the opposite corner of the base is not higher than the others. So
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

/-- **A pentagon with a level side.** The shadow of seven points along `u` is a pentagon `r 0, …, r 4`. The corners `r 0` and `r 1` have the same height, and no
corner is higher than they are, or no corner is lower. The feet of the corners on the line through `r 0` and `r 1` are in the order `r 1, r 2, r 3, r 4, r 0`.
Then the solid is locally Rupert. -/
def PentagonWithLevelSideIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 5 → Fin 7), HasOutline x u r → ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∨ ∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) →
    (∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0) → IsLocallyRupert (Finset.univ.image x)

/-- **A shadow with a level chord.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`. The two corners `a = r 0` and `b = r c` have the
same height. They divide the outline into two chains. The feet of the corners on the line `ab` are in order along both chains. No corner of one chain is lower than
`a` and `b`, and no corner of the other chain is higher. Then the solid is locally Rupert.

If `ab` is a side of the shadow, one chain has no other corners. For seven points and a pentagon this is `PentagonWithLevelSideIsLocallyRupert`. For a quadrilateral compare
`QuadrilateralShadowWithLevelSideIsLocallyRupert`: There the feet and the heights of the other two corners are arbitrary, but `ab` must be a side.

Why: Tilt the view a little about `ab`. Then the corners of the first chain are strictly higher than `a` and `b`, and those of the second chain strictly lower. Turn
the solid about the line `ab`. On the screen all these corners move perpendicular to `ab`, toward `ab`. Because the feet are in order, this direction points into the
shadow at each of them. -/
def ShadowWithLevelChordIsLocallyRupert : Prop :=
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
`r 0 r 3`. It is in the front plane, so at the crossing it is above the segment between the two peaks. But its ends are not higher than the peaks. This is a contradiction, so the outline has
one hill. -/
def PentagonWithATriangleInFrontIsLocallyRupert : Prop :=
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
(`FlatOutlineIsLocallyRupert`). The condition about the diagonals is necessary: The mirror image in a plane perpendicular to `u` has the same outline and the
same relation, but all differences of heights change their signs.

An example is the Septopert with `r = ![0, 6, 1, 3, 4]`, `u = (-1, -1, 1)`, `p = a = 1 / 2`, `q = 1`, `b = 0`.

Why: The outline does not have one hill, so two corners that are not neighbors are peaks. For any four of the corners, the relation tells which diagonal is in front, and the two ends of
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
they are neighbors: The outline has one hill. Otherwise tilt the view a little. -/
def FlatOutlineIsLocallyRupert : Prop :=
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
(It changes continuously, so it cannot wind around twice.) But the height `⟪u, x⟫` does not change in the direction `y`. So it is a linear function on the screen of `y`, and a linear function on a strictly convex polygon has one hill.
Therefore the view `u` has one hill. If `⟪u, z⟫ = 0`, move `u` a little.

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

So this is a test for the shape up to linear maps. The two conditions are independent of each other. They use only the signs of determinants. An example is `BipyramidOverAFoldedPentagonIsLocallyRupert`.

How this is related to `InvisibilitySignPair`: The last step is the same. Two views without one hill fix opposite signs of one inner product, and this is impossible, because the inner product is symmetric. In that
statement the order of the heights at each of the two views is given, and one has to show that this order fixes the sign. Here `ConsecutiveCornersOfAnOutline` does this for all orders without one hill together. So no
orders have to be listed, equal heights are allowed, `w` may be a limit of views, and there is one condition on the outline `r` and another one on `r'`.

Why: If the solid is not locally Rupert, then `ConsecutiveCornersOfAnOutline` for `r` gives `⟪v, w⟫ > 0`, and for `r'` it gives `⟪w, -v⟫ ≥ 0`. A linear bijection multiplies all the determinants by the same number, and outlines remain outlines. -/
def TwoOutlinesWithOppositeTurnsAreLocallyRupert : Prop :=
  ∀ (n k l : ℕ) (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (r' : Fin (l + 3) → Fin n) (v w : ℝ³), Function.Injective r → Function.Injective r' →
    let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    let b' := fun i => det3 (x (r' (i + 1)) - x (r' i)) (x (r' (i + 2)) - x (r' (i + 1)))
    HasOutline x v r → (∀ i, 0 ≤ b i v * b i w) →
    w ≠ 0 → w ∈ closure {w' | HasOutline x w' r' ∧ ∀ i, b' i v * b' i w' ≤ 0} →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- The apexes `(0, 0, 1)` and `(0, 0, -1)` (the last two points) and the pentagon `(-1, 1, 0)`, `(0, k, d)`, `(1, 1, 0)`, `(r, -b, 0)`, `(-l, -b, 0)`. The pentagon is flat only for `d = 0`. -/
noncomputable def foldedBipyramid (r l b k d : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-1, 1, 0], !₂[0, k, d], !₂[1, 1, 0], !₂[r, -b, 0], !₂[-l, -b, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- **Bipyramids over a pentagon that is not flat.** All linear images of the solids `foldedBipyramid` are locally Rupert, for `0 < r < 1`, `0 < l < 1`, `b ≥ 1`, `0 ≤ d < 1` and `k > 1 + d`.
No symmetry is assumed. For `d > 0` the five vertices of the pentagon are not in a plane.

Why: Use `TwoOutlinesWithOppositeTurnsAreLocallyRupert`. Along `v = (0, 1, 0)` the outline is the quadrilateral `0, 5, 2, 6`. Along `(0, 1, c)` with `c > 1` it is the pentagon, and `w = (0, 1, 1)` is the limit. -/
def BipyramidOverAFoldedPentagonIsLocallyRupert : Prop :=
  ∀ r l b k d : ℝ, 0 < r → r < 1 → 0 < l → l < 1 → 1 ≤ b → 0 ≤ d → d < 1 → 1 + d < k →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (foldedBipyramid r l b k d i))

end PairOfOutlines

section TripleOfOutlines

/-- **Three or more outlines, and no lengths or angles.** This extends `TwoOutlinesWithOppositeTurnsAreLocallyRupert`. There are `m` outlines `r j` of one solid, with any number of corners. For each of them there are two vectors:
* `u j` is a view with the outline `r j`, or a limit of such views.
* `z j` is any vector such that the turns of `r j` do not have the wrong sign. As in `ConsecutiveCornersOfAnOutline`, `b j i` is the signed area for three consecutive corners of `r j`, and `b j i (z j)` must not have the
  sign opposite to `b j i` on the views near `u j`.

Suppose that the pairs are balanced: The sum of the products `u j p * z j q + u j q * z j p` is zero for all coordinates `p` and `q`. (In other words, the sum of `B (u j) (z j)` is zero for every symmetric bilinear form `B`.)
Suppose also that one pair is strict: `u j` is a view with the outline `r j` and `z j ≠ 0`, or `u j ≠ 0` and no turn `b j i (z j)` is zero.

Then the solid is locally Rupert, and so is its image under every linear bijection `A`.

The simplest balanced pairs `(u, z)` are:
* Two outlines: `(v, w)` and `(w, -v)`. This is `TwoOutlinesWithOppositeTurnsAreLocallyRupert`.
* A middle outline: `(u, -(v + w))`, `(v, u)` and `(w, u)`. There are two separate conditions, one on `u` and one on `v + w`.
* A cycle: `(u, v - w)`, `(v, w - u)` and `(w, u - v)`. An example is `ABipyramidWithThreeOutlinesIsLocallyRupert`.

The two vectors of a pair have different roles, but the sum does not change if they are exchanged. So in each list any pair may be written in the other order. The signs are free, too: `-u` has the same outline as `u`.

Why: Suppose that the image of the solid under `A` is not locally Rupert. Then `ConsecutiveCornersOfAnOutline` gives `⟪A (u j), A (z j)⟫ ≥ 0` for each `j`, and `> 0` for the strict pair. But the sum of these inner products is zero, because
`⟪A u, A z⟫` is a symmetric bilinear form in `u` and `z`. -/
def SeveralOutlinesWithBalancedTurnsAreLocallyRupert : Prop :=
  ∀ (n m : ℕ) (x : Fin n → ℝ³) (k : Fin m → ℕ) (r : ∀ j, Fin (k j + 3) → Fin n) (u z : Fin m → ℝ³), (∀ j, Function.Injective (r j)) →
    let b := fun j i => det3 (x (r j (i + 1)) - x (r j i)) (x (r j (i + 2)) - x (r j (i + 1)))
    (∀ j, u j ∈ closure {u' | HasOutline x u' (r j) ∧ ∀ i, 0 ≤ b j i u' * b j i (z j)}) →
    (∀ p q, ∑ j, (u j p * z j q + u j q * z j p) = 0) →
    (∃ j, (HasOutline x (u j) (r j) ∧ z j ≠ 0) ∨ (u j ≠ 0 ∧ ∀ i, b j i (z j) ≠ 0)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- A bipyramid over a pentagon that is not flat. The apexes are the last two points. -/
noncomputable def bipyramidWithThreeOutlines : Fin 7 → ℝ³ :=
  ![!₂[21, 0, 2], !₂[1, -19, -1], !₂[-21, 0, 2], !₂[-13, 3, 20], !₂[13, -3, 22], !₂[0, 21, 0], !₂[0, -21, 0]]

/-- **A bipyramid that needs three outlines.** All linear images of the solid `bipyramidWithThreeOutlines` are locally Rupert.

Why: Use the cycle in `SeveralOutlinesWithBalancedTurnsAreLocallyRupert`. The views are `u = (21, 26, -2)` with the pentagon `0, 1, 2, 3, 4` as the outline, `v = (18, -1, -2)` with the quadrilateral `1, 5, 4, 6`, and
`w = (26, -6, 3)` with the quadrilateral `1, 5, 3, 6`. All turns of the first outline are positive at `u` and at `v - w`, and so on.

Two outlines are not enough for this solid: For any two of its outlines there is a symmetric bilinear form that is positive on all pairs that are allowed for them, so such pairs are never balanced. (This was computed with exact integers.
It is not part of the Lean proof.) -/
def ABipyramidWithThreeOutlinesIsLocallyRupert : Prop :=
  ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (bipyramidWithThreeOutlines i))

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
Rupert, then `ConsecutiveCornersOfAnOutline` says that `b` is higher than `c` at this view. Now `p, e, q` go up and `b, c` go down. Whatever the other two sides do, the outline has one hill. -/
def CornerThatPassesBetweenTwoOthersIsLocallyRupert : Prop :=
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

Why: This is true for each row, by `ConsecutiveCornersOfAnOutline`. The inner product `⟪A w, A d⟫` is linear in the symmetric matrix `w * dᵀ + d * wᵀ`. Compare `SeveralOutlinesWithBalancedTurnsAreLocallyRupert`: There the sum of the rows is
zero, which is a contradiction. -/
def SumsOfRowsAreNonnegative : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (w d : ℝ³) (A : ℝ³ ≃ₗ[ℝ] ℝ³), ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
    (IsSumOfRows x w d → 0 ≤ ⟪A w, A d⟫) ∧ (IsStrictSumOfRows x w d → 0 < ⟪A w, A d⟫)

/-- **A crossing on a segment, and no lengths or angles.** The outline and the segment are as in `CornerThatPassesBetweenTwoOthersIsLocallyRupert`. Each of the four comparisons of heights (`p < q` at both ends, `q ≤ e` at `w₀` and
`e < q` at `w₁`) is a sum of rows. Then the solid is locally Rupert, and so is its image under every linear bijection `A`.

Why: Suppose that the image under `A` is not locally Rupert. By `SumsOfRowsAreNonnegative` the four comparisons are true for the image. The other conditions are the same for the solid and for its image. So
`CornerThatPassesBetweenTwoOthersIsLocallyRupert` applies to the image.

The view with one hill is somewhere on the segment, but its place depends on `A`. This is the difference from `SeveralOutlinesWithBalancedTurnsAreLocallyRupert`. -/
def CrossingFromRowsIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (b c p e q : Fin n) (w₀ w₁ : ℝ³), let r := ![b, c, p, e, q]
    let a := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    Function.Injective r → segment ℝ w₀ w₁ ⊆ closure {w | HasOutline x w r ∧ ∀ i, 0 ≤ a i w * a i (x b - x c)} →
    IsStrictSumOfRows x w₀ (x q - x p) → IsSumOfRows x w₀ (x e - x q) →
    IsStrictSumOfRows x w₁ (x q - x p) → IsStrictSumOfRows x w₁ (x q - x e) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- A bipyramid over a pentagon that is not flat. The apexes are the last two points. -/
noncomputable def bipyramidWithACrossing : Fin 7 → ℝ³ :=
  ![!₂[19, -2, 2], !₂[0, -21, -1], !₂[-20, -3, 1], !₂[-16, -2, 17], !₂[15, -3, 21], !₂[2, 19, 1], !₂[-1, -22, 0]]

/-- **A bipyramid that needs a crossing.** All linear images of the solid `bipyramidWithACrossing` are locally Rupert.

Why: Use `CrossingFromRowsIsLocallyRupert` for the outline `1, 2, 5, 4, 6` and the segment from `w₀ = (293, -68, -19)` to `w₁ = (8, -1, -1)`. The corner `4` passes between `5` and `6`. The rows are from three other outlines: the pentagon
`0, 1, 2, 3, 4` and the quadrilaterals `0, 5, 2, 6` and `1, 5, 4, 6`. Three of the comparisons are sums of six rows. The comparison of `4` and `6` at `w₀` is a row itself.

Rows alone are not enough for this solid. Take the symmetric matrix `G` with the diagonal `90, 110, 497` and the other entries `G₁₂ = -23`, `G₁₃ = -3`, `G₂₃ = -23`. It is positive definite, and `uᵀ G z > 0` for all rows `(u, z)` with
`u ≠ 0` and `z ≠ 0`, for all outlines of the solid. So the sum of such rows is never zero, and `SeveralOutlinesWithBalancedTurnsAreLocallyRupert` cannot be used. (This was computed with exact integers. It is not part of the Lean proof.) -/
def ABipyramidWithACrossingIsLocallyRupert : Prop :=
  ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (bipyramidWithACrossing i))

end CrossingOnASegment

section PentagonalCones

open Matrix

/-- **Every pentagonal cone is self-polar for exactly one inner product.** (Gauss's pentagramma mirificum.) Let `v 0, …, v 4` span a cone in space with five
extreme rays, in this cyclic order: For each `i` the other three vectors are strictly on the positive side of the plane through `v i` and `v (i + 1)`. Then there is an inner
product, given by a positive definite matrix `G`, for which `v i` and `v (i + 2)` are perpendicular for all `i` (modulo 5). Every symmetric matrix that satisfies these five
equations is a multiple of `G`. For this inner product the cone is its own dual: A vector `y` has nonnegative products with all `v i` if and only if it is a
combination of the `v i` with nonnegative coefficients.

So the corner of a solid at a vertex of degree 5 has one distinguished shape up to linear maps. For a corner of degree 3 the same property would only say that the
three edges are perpendicular.

Why: A symmetric matrix has six entries, and there are five equations. In the basis `v 0`, `v 2`, `v 3` they can be solved explicitly, and the
signs of the determinants show that the solution is positive definite. The vector `v (i + 3)` is perpendicular to `v i` and `v (i + 1)`, so it is the inner normal of the face of the cone
between them. -/
def PentagonalConeIsSelfPolar : Prop :=
  ∀ v : Fin 5 → Fin 3 → ℝ, (∀ i j, j ≠ i → j ≠ i + 1 → 0 < (Matrix.of ![v i, v (i + 1), v j]).det) →
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ (∀ i, v i ⬝ᵥ G *ᵥ v (i + 2) = 0) ∧
      (∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → (∀ i, v i ⬝ᵥ H *ᵥ v (i + 2) = 0) → ∃ c : ℝ, H = c • G) ∧
      ∀ y, (∀ i, 0 ≤ v i ⬝ᵥ G *ᵥ y) ↔ ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • v i

/-- **Every pentagonal cone has a self-polar linear image.** This is `PentagonalConeIsSelfPolar` in terms of linear maps. The cone is as there. There is a linear bijection `A` such that `A (v i)`
and `A (v (i + 2))` are perpendicular for all `i` (modulo 5), and any other linear map with this property is `A` followed by a similarity (or zero): It multiplies all lengths by the same factor.

Why: Write the matrix `G` as `Aᵀ A`. -/
def PentagonalConeHasSelfPolarImage : Prop :=
  ∀ v : Fin 5 → ℝ³, (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (v i) (v (i + 1)) (v j)) →
    ∃ A : ℝ³ ≃ₗ[ℝ] ℝ³, (∀ i, ⟪A (v i), A (v (i + 2))⟫ = 0) ∧
      ∀ A' : ℝ³ →ₗ[ℝ] ℝ³, (∀ i, ⟪A' (v i), A' (v (i + 2))⟫ = 0) → ∃ c : ℝ, 0 ≤ c ∧ ∀ y, ‖A' y‖ = c * ‖A y‖

end PentagonalCones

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
def SelfPolarApexIsLocallyRupert : Prop :=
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
`5, m + 2, m + 3` is visible, because `6` is behind `c`. So `PentagonWithATriangleInFrontIsLocallyRupert` applies to a view next to `e`. -/
def LeverAtAVertexIsLocallyRupert : Prop :=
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

/-- **Quadrilateral shadows of a bipyramid over a pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be
flat. Then for at least two vertices `k` of the pentagon there is a view in which the four neighbors of `k` are the outline, and the other three vertices are strictly inside. If
the solid is not locally Rupert, then in all these views the two apexes are both at least as high as the two neighbors of `k` in the pentagon, or both at most as high.

Why: Among five points there is an affine relation. The faces show that it has the form `p x₁ + q x₃ = a x₂ + b x₄ + c x₀`, up to a rotation of the labels, with
`p, q, a > 0`, `b, c ≥ 0` and `p + q = a + b + c`. If `a < q`, look along `(b + c) x₁ - b x₄ - c x₀`. This is a view for `k = 1`. If `a > q`, look along `c x₀ + (p - c) x₄ - p x₁`. This is
a view for `k = 4`. (If `a = q` or `b = 0`, turn the first view a little toward `x₁ - x₂`.) The mirror image of this argument gives `k = 3` or `k = 0`. -/
def BipyramidHasQuadrilateralShadows : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    (∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k ∈ ({i, j} : Finset (Fin 5)),
      let l := Fin.castAdd 2 (k - 1)
      let r := Fin.castAdd 2 (k + 1)
      (∃ u, HasOutline x u ![l, 5, r, 6]) ∧
      (¬ IsLocallyRupert (Finset.univ.image x) → ∀ u, HasOutline x u ![l, 5, r, 6] →
        max ⟪x l, u⟫ ⟪x r, u⟫ ≤ min ⟪x 5, u⟫ ⟪x 6, u⟫ ∨ max ⟪x 5, u⟫ ⟪x 6, u⟫ ≤ min ⟪x l, u⟫ ⟪x r, u⟫)

/-- **Five radii of a bipyramid over a pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have
to be flat. The *radius* `r i` is the part of `x i - x 6` that is perpendicular to the axis `a` from `6` to `5`. Suppose that the line through `r 0` has `r 1` and `r 2` on one side, and
`r 3` and `r 4` on the other. Suppose also that the angles from `r 0` to `r 1` and to `r 2` are both acute or both obtuse, and the same for `r 3` and `r 4`. Then the solid is locally
Rupert, with one possible exception: The edge `23` is perpendicular to the plane through `5`, `6` and `0`. Every vertex of the pentagon can have the name `0`.

These are conditions on the angles between the radii only, except for the exception. Faces may be perpendicular to the plane `560`, and the solid may have parallel edges and other
coincidences. An example is given by the apexes `(0, 0, ±10)` and the pentagon `(10, 0, 0)`, `(-1, 15, 0)`, `(-10, 10, 0)`, `(-12, -10, 0)`, `(-1, -15, 0)`.

Why: Look perpendicular to the plane `560`. Then `1` and `2` are higher than `0`, `5`, `6`, and `3` and `4` are lower. If `1` and `2` are corners of the shadow, they are neighbors: Both are
on the same side of the line `56` on the screen, so otherwise one of them is in the triangle of the other one, `5` and `6`. The same holds for `3` and `4`. A small tilt gives
`0`, `5` and `6` different heights in any order that we want. If `0` is on the same side of the line `56` as `1` and `2`, we put it above `5` and `6`. If it is alone on its side, we put it
between `5` and `6`. One of these two orders fits the outline. Then the outline has one hill at every view near this tilt. (In the exception the edge `23` is a point on the
screen, and it can happen that no order fits.) -/
def BipyramidWithSplitRadiiIsLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    (∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    let a := x 5 - x 6
    let r := fun i => x i - x 6 - (⟪x i - x 6, a⟫ / ⟪a, a⟫) • a
    0 < det3 a (r 0) (r 1) * det3 a (r 0) (r 2) → 0 < det3 a (r 0) (r 3) * det3 a (r 0) (r 4) →
    0 < ⟪r 0, r 1⟫ * ⟪r 0, r 2⟫ → 0 < ⟪r 0, r 3⟫ * ⟪r 0, r 4⟫ →
    ¬ (⟪x 2 - x 3, a⟫ = 0 ∧ ⟪x 2 - x 3, x 0 - x 6⟫ = 0) →
    IsLocallyRupert (univ.image x)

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

/-- **Two perpendicular planes through a diagonal.** Let `a` and `b` be vertices of a solid, and let `u` and `w` be two directions such that `u`, `w` and `ab` are perpendicular
to each other. So the planes through `ab` perpendicular to `u` and to `w` divide space into four quadrants. Look along `u`. Suppose that each other vertex is hidden
strictly inside the shadow, or else its foot on the line `ab` is strictly between `a` and `b`, and it is strictly inside one of two opposite quadrants (the same two
for all vertices). Then the solid is locally Rupert. At least one vertex must be off the plane perpendicular to `w`.

If no vertex is hidden and all are in one quadrant, then `ab` is an edge with an acute angle.

Why: Turn the solid about the line `ab`. On the screen each vertex moves perpendicular to `ab`. In one of the two quadrants it moves to one side, and in the other to the other
side, always toward the line `ab`. An outline corner whose foot is between `a` and `b` moves into the shadow in this way, since it moves toward a point of the
segment `ab`. -/
def OppositeQuadrantsAtDiagonalIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (a b u w : ℝ³), a ∈ V → b ∈ V → u ≠ 0 → ⟪b - a, u⟫ = 0 → ⟪b - a, w⟫ = 0 → ⟪w, u⟫ = 0 → (∃ v ∈ V, ⟪w, v - a⟫ ≠ 0) →
    (∀ v ∈ V, v ≠ a → v ≠ b → (∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      0 < ⟪b - a, v - a⟫ ∧ ⟪b - a, v - b⟫ < 0 ∧ 0 < ⟪u, v - a⟫ * ⟪w, v - a⟫) → IsLocallyRupert V

/-- **A pentagon with a level side and two acute angles.** The same as `PentagonWithLevelSideIsLocallyRupert`, but only two conditions on the feet: The angles
between the level side `r 0`, `r 1` and the segments from its ends to the next corners are acute.

Why: The outline is convex, and the feet of the two neighbors are on the inner side of the ends. So the feet of all corners are in order. -/
def PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (r : Fin 5 → Fin 7), Function.Injective r → HasOutline x u r → ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∨ ∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) →
    ⟪x (r 1) - x (r 0), x (r 2) - x (r 1)⟫ < 0 → 0 < ⟪x (r 1) - x (r 0), x (r 4) - x (r 0)⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **A level side with a wide angle.** The shadow of a solid along `u` is a polygon with the corners `r 0, …, r (k + 2)`, and all other vertices are strictly inside. The
side `r 0`, `r 1` is level, and all other corners are lower than this side, or all are higher. (Up is the direction `u`.) Suppose:
* The two sides next to the level side come closer to each other away from it: On the screen, the ray from `r 0` through its other neighbor `r (-1)` meets the
  line through `r 1` and `r 2`. In other words, the angles of the shadow at `r 0` and `r 1` add up to less than 180 degrees.
* One of these two angles is more than 90 degrees. (The side is perpendicular to `u`, so this can be seen from the angle in space.)

Then the view `u` is free, and so the solid is locally Rupert. If both angles are acute, compare `ShadowWithLevelChordIsLocallyRupert`: There the feet of the corners must be in order.
An example is given by the points `(0, 0, 0)`, `(4, 0, 0)`, `(5, 3, -2)`, `(4, 5, -1)`, `(2, 5, -3)`, `(3, 2, -6)`, with `u = (0, 0, 1)` and the first five as the outline.

What is new here is that the view `u` itself is free. That the solid is locally Rupert needs no wide angle: See `LevelSideWithConvergingNeighborsIsLocallyRupert`, which uses a view next to `u`.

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

The last inequality is needed only for the freedom of the view `u` itself. `LevelSideWithConvergingNeighborsIsLocallyRupert` shows without it that the solid is locally Rupert.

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

If both angles are acute, the feet of the corners on the line `r 0 r 1` are in order, and this is the case of `ShadowWithLevelChordIsLocallyRupert` where the chord is a side. It contains
`PentagonWithLevelSideIsLocallyRupert` and `PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert`. If one angle is wide, compare `LevelSideWithWideAngleIsFree`, where the view `u` itself is free.
Here only a view next to `u` is used. So a right angle is allowed, other corners may be level with the side, and for parallel sides the last inequality of
`LevelSideBetweenParallelSidesIsFree` is not needed. An example with two right angles is given by the points `(0, 0, 0)`, `(4, 0, 0)`, `(4, 3, -2)`, `(2, 5, -1)`, `(0, 3, -2)`,
`(2, 2, -6)`, with `u = (0, 0, 1)` and the first five as the outline.

Why: Say that no corner is higher than the side. Tilt the view a little about the side, such that all other corners become lower than it. Tilt again, such that one end of the side
gets lower than the other end, but not as low as the other corners. If this end is `r 1`, then only `r 0` is above it. The condition on the angles says that `r 2` is not farther than `r 1`
from the line through `r (-1)` and `r 0`. So `LevelLineOfRimIsLocallyRupert` applies at the corner `r 1`. If the sides are parallel, the tilt can change this, but not for the worse at
both ends: Choose the end to be lowered.

If the angles add up to more than 180 degrees, this argument fails. An example is the outline `(0, 0, 0)`, `(4, 0, 0)`, `(5, 3, -2)`, `(2, 5, -1)`, `(-1, 3, -2)`, with
`u = (0, 0, 1)`. The fourth corner is higher than its two neighbors. So in all views near `u`, only at an end of the level side are the higher and the lower corners not mixed, and
there a neighbor is too far away. -/
def LevelSideWithConvergingNeighborsIsLocallyRupert : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (r : Fin (k + 3) → Fin n), Function.Injective r → HasOutline x u r →
    ⟪u, x (r 1) - x (r 0)⟫ = 0 →
    ((∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) →
    ((∃ s t c : ℝ, 0 < s ∧ x (r 0) + s • (x (r (-1)) - x (r 0)) = x (r 1) + t • (x (r 2) - x (r 1)) + c • u) ∨
      det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0 ∧ ∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ ≠ 0) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A wide angle in a pentagon, for a tetrahedron with three caps.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, and it is
not locally Rupert. Let `ab` be a side of the base `123`. Look perpendicular to the plane through `a`, `b` and the hub `0`. Suppose that the outline is
the pentagon `a b p 0 q` around the third corner of the base, where `p` and `q` are the caps on the other two faces at the hub. Then one of the angles `baq` and `abp` is not acute.

This is `TricappedNopertsHaveAWideAngleAtASide` without the conditions on the heights and on the foot of `0`, and for all three sides.

Why: The faces at the edges `0a` and `0b` show that `p` and `q` are both on the other side of the plane `0ab` than the third cap. Use
`PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert`. -/
def TricappedNopertsHaveAWideAngleInAPentagon : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ s ∈ ({(1, 2, 5, 6), (2, 3, 6, 4), (1, 3, 5, 4)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (a, b, p, q) := s
      ∀ u, ⟪u, x a - x 0⟫ = 0 → ⟪u, x b - x 0⟫ = 0 → HasOutline x u ![a, b, p, 0, q] →
        Real.pi / 2 ≤ ∠ (x b) (x a) (x q) ∨ Real.pi / 2 ≤ ∠ (x a) (x b) (x p)

/-- **A wide angle at a side of the base, without an outline.** The solid is the same as in `TricappedNopertsHaveAWideAngleInAPentagon`. Let `ab` be a side of the base `123`, and `k`
the cap on `0ab`. Look perpendicular to the plane `0ab`, from the side of `k`. Suppose that the base is hidden. In other words, the tetrahedron `0123` has an acute
angle at the edge `ab`, and the foot of the hub on the plane of the base is on the inner side of `ab`. Suppose also that the face `abk` is hidden (then `k` projects
beyond `ab`), or that the other two faces at `k` are visible (then `k` does not project beyond `0a` or `0b`). Then there is a vertex `j` such that one of the angles `baj` and `abj` is not acute.

The foot of the hub cannot be beyond all three sides of the base. So the first condition is true for at least one side.

Why: Otherwise the feet of all vertices on the line `ab` are between `a` and `b`. In the shadow, all vertices except `k` are on one side of `ab`, and in space all of them except
the hub are below the plane `0ab`. Tilt the view a little, so that the hub gets lower too. The cap is above, and it is hidden or on the other side of `ab`.
Then turn the solid about `ab` (`OppositeQuadrantsAtDiagonalIsLocallyRupert`). -/
def TricappedNopertsHaveAWideAngleIfBaseIsHidden : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ s ∈ ({(1, 2, 4), (2, 3, 5), (1, 3, 6)} : Finset (Fin 7 × Fin 7 × Fin 7)),
      let (a, b, k) := s
      ∀ u m l n n', ⟪u, x a - x 0⟫ = 0 → ⟪u, x b - x 0⟫ = 0 → 0 < ⟪u, x k - x 0⟫ →
        IsOuterNormal x {1, 2, 3} m → IsOuterNormal x {a, b, k} l → IsOuterNormal x {0, a, k} n → IsOuterNormal x {0, b, k} n' →
        ⟪m, u⟫ < 0 → ⟪l, u⟫ < 0 ∨ 0 < ⟪n, u⟫ ∧ 0 < ⟪n', u⟫ →
        ∃ j, j ≠ a ∧ j ≠ b ∧ (Real.pi / 2 ≤ ∠ (x b) (x a) (x j) ∨ Real.pi / 2 ≤ ∠ (x a) (x b) (x j))

/-- **The corner opposite to a level side of the base.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Along a direction `u`, let
the corners `1` and `2` of the base have the same height, and let the corner `3` be lower than they are and not higher than the hub `0`. Then one of its two caps `5`, `6` is
higher than `3`. So `3` is not a peak of the outline between these caps.

Why: Write `x 5 = A x 0 - D x 1 + B x 2 + C x 3` and `x 6 = A' x 0 + B' x 1 - D' x 2 + C' x 3`, where the coefficients in each row have the sum 1. The faces show that `A, B, D, A', B', D'` are
positive and that `B B' > D D'`. So `B > D` or `B' > D'`. In the first case `5` is higher than `3`, in the second case `6` is. -/
def OneOfTwoCapsIsHigher : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ∀ u, ⟪x 1, u⟫ = ⟪x 2, u⟫ → ⟪x 3, u⟫ < ⟪x 1, u⟫ → ⟪x 3, u⟫ ≤ ⟪x 0, u⟫ → ⟪x 3, u⟫ < ⟪x 5, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫

/-- **A turn about a side of the base.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Let `ab` be a side of the base `123`, and `c` the
third corner. Let `k` be the cap on `0ab`, `p` the cap on `0bc` and `q` the cap on `0ac`. Let `f` be the foot of the hub on the line `ab`. Suppose that
* the angle `0fc` is acute (so the foot of the hub on the plane of the base is on the inner side of `ab`);
* the angles `bac`, `abc`, `baq`, `abp` are acute;
* the angle `0fk` is at most 90 degrees, or the angles `bak` and `abk` are acute.

Then the solid is locally Rupert. Nothing is assumed about the outline of a view.

Why: Look perpendicular to the plane `0ab`, from the side of `k`, and tilt the view a little about `ab` so that the hub gets lower than `ab`. The line `ab` is level, `k` is above it, and all others
are below. If the hub or `k` follows after `a` or `b` on the outline, then this view, or one next to it, has one hill or is a triangle. For this one needs that
`c` is not a peak between its two caps (`OneOfTwoCapsIsHigher`). Otherwise the next corners after `a` and `b` are among `c`, `p`, `q`, and the outline is convex. So the
feet of all its corners are between `a` and `b`, and the solid can turn about `ab` (`OppositeQuadrantsAtDiagonalIsLocallyRupert`). -/
def TricappedWithAcuteAnglesAtASideIsLocallyRupert : Prop :=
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
sides. So `TricappedWithAcuteAnglesAtASideIsLocallyRupert` can be used. -/
def TricappedWithPerpendicularFacesIsLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal x {1, 2, 3} m → IsOuterNormal x t m' → ⟪m, m'⟫ = 0) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Four outlines that a tetrahedron with three caps must have.** `OutlinesOfTricappedNoperts` without the exception: If the solid is not locally Rupert, then for each vertex of the
tetrahedron `0123` there is a view in which the neighbors of this vertex are the outline. For a corner of the base these are five vertices, and for the hub six.

Why: `TricappedWithPerpendicularFacesIsLocallyRupert` excludes the exception. -/
def AllOutlinesOfTricappedNoperts : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    (∃ u, HasOutline x u ![2, 3, 6, 0, 4]) ∧ (∃ u, HasOutline x u ![1, 3, 5, 0, 4]) ∧ (∃ u, HasOutline x u ![1, 2, 5, 0, 6]) ∧
      ∃ u, HasOutline x u ![1, 4, 2, 5, 3, 6]

/-- **A vertex of degree 3 with a quadrilateral shadow.** Let `c` be a vertex of a solid with exactly three neighbors `d`, `p`, `r`. Look along the edge from `c` to `d`.
Suppose that the shadow has at most four corners: `c`, `p`, `r` and perhaps one more vertex `q`, and that all other vertices except `d` project
into its interior. If one of the angles `pcd` and `rcd` is acute, then the solid is locally Rupert.

In the statement `l`, `m` and `n` are zero on the faces `cdp`, `cdr` and `cpr`. There is no condition on the position of `q`: It may project into the triangle
`cpr`, or onto its side `pr`.

Why: If `q` projects outside the triangle `cpr`, this is `AcuteCornerIsLocallyRupert`: The segment `cq` passes above `pr`, since `cpr` is a face. If `q` projects
into the triangle, the shadow is a triangle (`TriangularCornerIsLocallyRupert`). If `q` is over the side `pr`, turn the view a little, so that `q` moves
out of the triangle and `d` moves into it. The angle is still acute. -/
def DegreeThreeVertexWithQuadrilateralShadowIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (c d p q r : ℝ³) (l m n : ℝ³ →ᵃ[ℝ] ℝ), c ∈ V → d ∈ V → p ∈ V → q ∈ V → r ∈ V →
    (l c = 0 ∧ l d = 0 ∧ l p = 0 ∧ l q < 0 ∧ l r < 0) →
    (m c = 0 ∧ m d = 0 ∧ m r = 0 ∧ m p < 0 ∧ m q < 0) →
    (n c = 0 ∧ n p = 0 ∧ n r = 0 ∧ n d < 0 ∧ n q < 0) →
    (∀ v ∈ V, v ≠ c → v ≠ d → v ≠ p → v ≠ q → v ≠ r →
      ∃ t : ℝ, v + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) →
    0 < ⟪p - c, d - c⟫ ∨ 0 < ⟪r - c, d - c⟫ → IsLocallyRupert V

/-- **The nine angles at the caps.** Let `x 0`, …, `x 6` be the vertices of a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, and suppose that this
solid is not locally Rupert. Look along the six edges from a cap to a corner of the base `123`. If each of these six shadows has at most four corners, and the vertices that are
not corners are strictly inside (except for the other end of the edge), then none of the nine angles of the faces at the caps is acute.

In the statement `c` is the cap, `d` the corner of the base, and `p`, `r` are the two other neighbors of `c`. For one cap, the two edges at this cap are enough.

Why: `DegreeThreeVertexWithQuadrilateralShadowIsLocallyRupert`. Each edge gives the two angles at the cap next to it. -/
def AnglesAtCapsOfTricappedNoperts : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ t → φ (x i) = 0) ∧ (i ∉ t → φ (x i) < 0)) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ s ∈ ({(4, 1, 0, 2), (4, 2, 0, 1), (5, 2, 0, 3), (5, 3, 0, 2), (6, 1, 0, 3), (6, 3, 0, 1)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (c, d, p, r) := s
      ∃ q ∉ ({c, d, p, r} : Finset (Fin 7)), ∀ i ∉ ({c, d, p, q, r} : Finset (Fin 7)),
        ∃ t : ℝ, x i + t • (x d - x c) ∈ intrinsicInterior ℝ (convexHull ℝ {x c, x p, x q, x r})) →
    ∀ s ∈ ({(0, 4, 1), (0, 4, 2), (1, 4, 2), (0, 5, 2), (0, 5, 3), (2, 5, 3), (0, 6, 1), (0, 6, 3), (1, 6, 3)} : Finset (Fin 7 × Fin 7 × Fin 7)),
      Real.pi / 2 ≤ ∠ (x s.1) (x s.2.1) (x s.2.2)

end TricappedNoperts

section Stieltjes

/-- **Stieltjes decomposition of symmetric positive definite matrices with nonpositive off-diagonals.**
Every `n × n` Stieltjes matrix `G` has `G⁻¹ ≥ 0` entrywise, `d := G⁻¹ 1 > 0`, and decomposes as
`∑ k, μ k e_k e_kᵀ + ∑ i < j, lam i j (ξ i e_i - ξ j e_j)(ξ i e_i - ξ j e_j)ᵀ` with
`ξ k = μ k = 1 / d k > 0` and `lam i j = -G i j / (ξ i ξ j) ≥ 0`; conversely, any such sum
with `μ > 0`, `ξ > 0`, `lam ≥ 0` is symmetric positive definite with nonpositive off-diagonals. -/
def StieltjesDecomposition : Prop :=
  (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
    G.PosDef → (∀ i j : Fin n, i ≠ j → G i j ≤ 0) →
    let d : Fin n → ℝ := Matrix.mulVec G⁻¹ fun _ => 1
    let ξ : Fin n → ℝ := fun k => 1 / d k
    let μ : Fin n → ℝ := ξ
    let lam : Fin n → Fin n → ℝ := fun i j => -G i j / (ξ i * ξ j)
    (∀ i j : Fin n, 0 ≤ G⁻¹ i j) ∧
    (∀ k, 0 < d k) ∧ (∀ k, 0 < μ k) ∧ (∀ i j, i < j → 0 ≤ lam i j) ∧
    G = (∑ k : Fin n, μ k • Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          lam i j • Matrix.vecMulVec (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
                                     (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)) ∧
  (∀ (n : ℕ) (μ ξ : Fin n → ℝ) (lam : Fin n → Fin n → ℝ),
    (∀ k, 0 < μ k) → (∀ k, 0 < ξ k) → (∀ i j, i < j → 0 ≤ lam i j) →
    let M : Matrix (Fin n) (Fin n) ℝ :=
      (∑ k : Fin n, μ k • Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        lam i j • Matrix.vecMulVec (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
                                   (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
    M.PosDef ∧ ∀ i j : Fin n, i ≠ j → M i j ≤ 0)

end Stieltjes

section FlatSolids

/-- **Flat solids are Rupert.** For each number of vertices there is a number `c > 0` such that every solid whose width
is less than `c` times its diameter is Rupert. Here `c = 1 / (132 (n³ + 1)² (n² + 1)²)` for `n` vertices: The solid is
between two planes with the distance `w`, orthogonal to the unit vector `u`, and two of its vertices, `x` and `y`,
have a distance greater than `w / c`. Needles are included. The number `c` is far from the best one.

Compare `FlatSolidIsLocallyRupert`: That theorem has a much larger number, and gives a passage close to the trivial
one, but does not allow short steep edges. The number has to depend on `n`, see `NoFlatnessConstant`. -/
def FlatSolidIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (b w : ℝ) (x y : ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ‖u‖ = 1 →
    (∀ v ∈ V, b ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ b + w) → x ∈ V → y ∈ V →
    132 * ((V.card : ℝ) ^ 3 + 1) ^ 2 * ((V.card : ℝ) ^ 2 + 1) ^ 2 * w < ‖x - y‖ → IsRupert V

/-- **One vertex close to the others.** For each width `w > 0` there is a distance `c > 0` such that every solid with
seven vertices, diameter at most 1 and width at least `w` is locally Rupert, if one of its vertices is closer than `c`
to the convex hull of the other six.

Why: Solids with six vertices have a small motion that moves the shadow strictly inward, and a point of the hull changes
nothing. Such a motion survives small changes, and by compactness one distance serves all these solids. So a seven-vertex
Nopert needs each of its vertices, by a margin that depends only on its width. No value of `c` is given. -/
def VertexCloseToTheOthersIsLocallyRupert : Prop :=
  ∀ w : ℝ, 0 < w → ∃ c > 0, ∀ v : Fin 7 → ℝ³, (∀ i j, ‖v i - v j‖ ≤ 1) →
    (∀ n : ℝ³, ‖n‖ = 1 → ∃ i j, w ≤ ⟪n, v i - v j⟫) →
    ∀ i, ∀ P ∈ convexHull ℝ (Set.range fun k => v (i.succAbove k)), ‖v i - P‖ < c →
      IsLocallyRupert (Finset.univ.image v)

/-- **Points close to the midpoint of a chord.** Let `O` be six points: `S` and `R` in a plane orthogonal to `e`, and the
ends of two chords orthogonal to the plane, with midpoints `A`, `B` in the plane and half lengths `a`, `b`. The segments
`AB` and `SR` cross. If `O` has diameter at most 1, and width at least `w` in each direction of the plane, then we can add
any number of points closer to `B` than `min a b ^ 4 * w ^ 2 / 600`, and the solid is still locally Rupert.

Why: Look almost along the chords. We can tilt the view such that only one corner of the rim is higher than its neighbors, and
such that `B` is well inside the shadow. For this, tilt along `AB`, but if `S` or `R` is very close to the line `AB`, tilt also
toward the other one of the two. Then a small motion moves the rim inward, and points close to `B` do not change the rim. -/
def PointsCloseToAChordMidpointAreLocallyRupert : Prop :=
  ∀ (K : Finset ℝ³) (A B S R e : ℝ³) (a b w : ℝ), ‖e‖ = 1 → 0 < a → 0 < b → 0 < w →
    ⟪e, A - B⟫ = 0 → ⟪e, S - B⟫ = 0 → ⟪e, R - B⟫ = 0 → (openSegment ℝ A B ∩ openSegment ℝ S R).Nonempty →
    let O : Set ℝ³ := {S, R, A + a • e, A - a • e, B + b • e, B - b • e}
    (∀ p ∈ O, ∀ q ∈ O, dist p q ≤ 1) →
    (∀ n : ℝ³, ‖n‖ = 1 → ⟪e, n⟫ = 0 → ∃ p ∈ O, ∃ q ∈ O, w ≤ ⟪n, p - q⟫) →
    O ⊆ K → (∀ p ∈ K, p ∈ O ∨ dist p B < min a b ^ 4 * w ^ 2 / 600) → IsLocallyRupert K

/-- **Two perpendicular chords.** If a solid has two perpendicular chords, of lengths `L` and `H`,
and one of its shadows is in a box `E × W` with `E / L + W / H < 1`, then it is Rupert.
The chords need not cross, and their ends may be any points of the solid. -/
def PerpendicularChordsAreRupert : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
  ∀ p ∈ convexHull ℝ (V : Set ℝ³), ∀ q ∈ convexHull ℝ (V : Set ℝ³),
  ∀ y ∈ convexHull ℝ (V : Set ℝ³), ∀ z ∈ convexHull ℝ (V : Set ℝ³),
  ⟪q - p, z - y⟫ = 0 →
  ∀ e e' : ℝ³, ‖e‖ = 1 → ‖e'‖ = 1 → ⟪e, e'⟫ = 0 →
  ∀ a b E W : ℝ,
  (∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + E ∧ b ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ b + W) →
  E * ‖z - y‖ + W * ‖q - p‖ < ‖q - p‖ * ‖z - y‖ →
  IsRupert V

/-- **A nopert is not thin.** A solid with `n` vertices is not Rupert. Let `N = n (n - 1) (n - 2) / 6`, the number of the triples of vertices. Then the width of the solid in every
direction is at least `1 / (2 N ^ 2)` of its diameter.

Why: Let `e` be the direction of the diameter `d`. If the height of a vertex `c` (along `e`) is between the heights of `a` and `b`, there is a chord perpendicular to `e` from `c` to the
segment `ab`. Let `h` be the length of the longest one of these chords. The distance of each vertex from the diameter is one of the lengths, so all widths perpendicular to `e` are at most `2 h`.
If the solid has the width `w` in some direction, then it has a shadow in a box `2 h × w`. The diameter and the longest chord are perpendicular, so `2 h / d + w / h ≥ 1`
(`PerpendicularChordsAreRupert`). It follows that `w` is not small, unless `h` is very small or almost `d / 2`. First, `h` is not very small: There are only `N` chords, so some direction `g`
perpendicular to `e` has an angle of almost `π / (2 N)` or more to all planes perpendicular to one of the chords. Tilt `g` toward `e` until the width is least. Then this width is the length of the
shadow of one of the chords, so it is at most about `h cos (π / (2 N))`. The inequality for this direction gives `2 h / d ≥ 1 - cos (π / (2 N))`, almost. Second, if `h` is almost `d / 2` or
larger, a thin solid is a plate and not a needle: The widths along the plate are at least `3 d / 10`. Such a plate goes through itself. -/
def NopertIsNotThin : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ¬ IsRupert V →
    ∀ x ∈ V, ∀ y ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ∃ p ∈ V, ∃ q ∈ V, ‖x - y‖ / (2 * (V.card.choose 3 : ℝ) ^ 2) ≤ ⟪n, p - q⟫

/-- **A nopert with seven vertices is not thin.** If a solid with at most seven vertices is not Rupert, then its width in every direction is at least `1 / 2000` of its diameter.

Why: This is the proof of `NopertIsNotThin` with better numbers. There are at most 35 triples of vertices. -/
def SevenVertexNopertIsNotThin : Prop :=
  ∀ V : Finset ℝ³, V.card ≤ 7 → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ¬ IsRupert V →
    ∀ x ∈ V, ∀ y ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ∃ p ∈ V, ∃ q ∈ V, ‖x - y‖ / 2000 ≤ ⟪n, p - q⟫

/-- **A limit of noperts is solid or a point.** Let `v k` be solids with at most `n` vertices that are not Rupert, and
suppose that the vertices converge to the points `w i`. If these are not all the same point, their convex hull has an
interior. So the noperts with `n` vertices and the diameter `1` stay away from the flat solids. -/
def LimitOfNopertsIsSolid : Prop :=
  ∀ (n : ℕ) (v : ℕ → Fin n → ℝ³) (w : Fin n → ℝ³),
    (∀ k, (interior (convexHull ℝ (Set.range (v k)))).Nonempty ∧ ¬ IsRupert (Finset.univ.image (v k))) →
    Filter.Tendsto v Filter.atTop (nhds w) → ∀ i j, w i ≠ w j → (interior (convexHull ℝ (Set.range w))).Nonempty

/-- **Solids of revolution that are not Rupert.** Let `K` be a nonempty compact set whose width in the direction `u`
depends only on `|u 2|`, as for a solid of revolution about the third axis: It is `F |u 2|`. Suppose that `F` is
largest at `s₀`, and is not less than `F 0` between `0` and `s₀`. Then no shadow of `K`, turned and shifted in any
way, lies in the interior of a shadow of `K`. -/
def RevolutionIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (F : ℝ → ℝ) (s₀ : ℝ), K.Nonempty → IsCompact K → 0 ≤ s₀ →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = F |u 2|) →
    (∀ s, 0 ≤ s → s ≤ 1 → F s ≤ F s₀) → (∀ s, 0 ≤ s → s ≤ s₀ → F 0 ≤ F s) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

/-- The round cylinder about the third axis with the radius `1` and the height `2 a`. For a small `a` it is a coin. -/
def roundCylinder (a : ℝ) : Set ℝ³ := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ a}

/-- **A coin is not Rupert.** No round cylinder is Rupert. The height `2 a` may be as small as one likes. So `FlatSolidIsRupert` with a number that does not depend on `n` is false for convex bodies. -/
def CoinIsNotRupert : Prop :=
  ∀ a : ℝ, 0 ≤ a →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ roundCylinder a } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ roundCylinder a })

/-- The noperts spanned by `n` points, up to position and size: The first point is the origin, the diameter is `1`, the
hull of the points has an interior, and it is not Rupert. Points may coincide or lie in the hull of the others, so
noperts with fewer than `n` vertices are included. -/
def nopertsOfDiameterOne (n : ℕ) [NeZero n] : Set (Fin n → ℝ³) :=
  {v | v 0 = 0 ∧ Metric.diam (Set.range v) = 1 ∧ (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    ¬ IsRupert (Finset.univ.image v)}

/-- **The noperts with at most `n` vertices form a compact family.** Each sequence of noperts spanned by `n` points,
scaled to the diameter `1`, has a subsequence that converges to a nopert. The limit is a solid, since flat solids are
Rupert (`LimitOfNopertsIsSolid`), and it is not Rupert, since being Rupert is an open condition. For `n ≤ 6` the family
is empty. The limit can have fewer vertices than the members of the sequence, if several points converge to one point
or a point converges to a point in the hull of the others; `RigidNopertVerticesCanBeSplit` gives such sequences, if a
nopert with its hypotheses exists. For `n = 7` this is impossible (`SevenVertexNopertVerticesStayApart`). -/
def NopertsAreCompact : Prop :=
  ∀ (n : ℕ) [NeZero n], IsCompact (nopertsOfDiameterOne n)

/-- **The vertices of a nopert with seven vertices stay apart.** There is a number `d > 0` such that in every nopert
spanned by seven points, each of the points has at least the distance `d` times the diameter from the hull of the
other six. So the seven points are the vertices of the nopert, and a limit of such noperts (of the diameter `1`) again
has seven vertices. -/
def SevenVertexNopertVerticesStayApart : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ v : Fin 7 → ℝ³, (interior (convexHull ℝ (Set.range v))).Nonempty →
    ¬ IsRupert (Finset.univ.image v) →
    ∀ i, ∀ p ∈ convexHull ℝ (v '' {i}ᶜ), d * Metric.diam (Set.range v) ≤ dist (v i) p

/-- **The faces of a nopert with seven vertices stay apart.** There is a number `d > 0` such that in every nopert
spanned by seven points, at most three of the points are closer to a supporting plane `⟪n, x⟫ = b` than `d` times the
diameter. So the nopert has only triangular faces (`AnySevenVertexNopertIsSimplicial`), and two faces with a common
edge stay away from a common plane: A limit of such noperts (of the diameter `1`) again has only triangular faces. -/
def SevenVertexNopertFacesStayApart : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ v : Fin 7 → ℝ³, (interior (convexHull ℝ (Set.range v))).Nonempty →
    ¬ IsRupert (Finset.univ.image v) →
    ∀ (n : ℝ³) (b : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, v i⟫ ≤ b) →
      (Finset.univ.filter fun i => b - d * Metric.diam (Set.range v) < ⟪n, v i⟫).card ≤ 3

/-- **Flat noperts exist.** For every `ε > 0` and every large number `n` there is a solid with `n` vertices, two of
them with a distance of at least `1`, that lies between the planes `z = -ε` and `z = ε` and is not Rupert. It stays
so under all small moves of its vertices. The number of vertices has to grow when `ε` goes to `0`, see
`FlatSolidIsRupert`. The proof gives no explicit number `N` and no explicit solid. -/
def FlatNopertsExist : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³,
    (∀ i, |v i 2| ≤ ε) ∧ (∃ i j, 1 ≤ ‖v i - v j‖) ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < δ) → ¬ IsRupert (Finset.univ.image w)

/-- **No flatness is enough for all solids.** For every `c > 0` there is a solid that is not Rupert and lies between
two planes whose distance `w` is less than `c` times the distance of two of its vertices. So the number in
`FlatSolidIsRupert` has to depend on the number of vertices. -/
def NoFlatnessConstant : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (V : Finset ℝ³) (u : ℝ³) (b w : ℝ) (x y : ℝ³),
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty ∧ ‖u‖ = 1 ∧
    (∀ v ∈ V, b ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ b + w) ∧ x ∈ V ∧ y ∈ V ∧ w < c * ‖x - y‖ ∧ ¬ IsRupert V

/-- **A body that is widest in all directions of a plane is not Rupert.** Let `K` be a nonempty compact set whose
width is at most `d` in every direction, and equal to `d` in the directions orthogonal to `ν`. Then no shadow of `K`,
turned and shifted in any way, lies in the interior of a shadow of `K`. `K` need not be convex. For `ν = 0` this is
`ConstantWidthIsNotRupert`. An example is a body of constant width from which parts are cut off, such that the
farthest points in the directions orthogonal to `ν` remain. -/
def WidestInPlaneIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ) (ν : ℝ³), K.Nonempty → IsCompact K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) ≤ d) →
    (∀ u : ℝ³, ‖u‖ = 1 → ⟪u, ν⟫ = 0 → d ≤ Metric.diam ((fun p => ⟪u, p⟫) '' K)) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

/-- **A cut ball with a great circle is not Rupert.** Let `K` be a compact set in the ball with the center `z` and the
radius `r` that contains a great circle of the sphere, the one in the plane orthogonal to `ν`. Then no shadow of `K`,
turned and shifted in any way, lies in the interior of a shadow of `K`. Examples are the ball, a round disc, a flat
double cone, and the part of the ball between two parallel planes on different sides of the center. -/
def GreatCircleIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (z ν : ℝ³) (r : ℝ), 0 ≤ r → IsCompact K → K ⊆ Metric.closedBall z r →
    (∀ p : ℝ³, ‖p - z‖ = r → ⟪ν, p - z⟫ = 0 → p ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

end FlatSolids

section IsolatedNoperts

/-! ## Isolated noperts -/

/-- The points `p` span a nopert: their hull has an interior and is not Rupert. -/
def SpansNopert {n : ℕ} (p : Fin n → ℝ³) : Prop :=
  (interior (convexHull ℝ (Set.range p))).Nonempty ∧ ¬ IsRupert (Finset.univ.image p)

/-- The nopert spanned by the points `p` is *isolated* (totally singular): each nopert spanned by `n` points that are
close enough to the points `p` is similar to it, possibly with the points in another order. -/
def IsIsolatedNopert {n : ℕ} (p : Fin n → ℝ³) : Prop :=
  SpansNopert p ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin n → ℝ³, SpansNopert q →
    (∀ i, dist (q i) (p i) < ε) → ∃ σ : Equiv.Perm (Fin n), Similar q (p ∘ σ)

/-- **There are at most countably many isolated noperts with `n` vertices, up to similarity.** -/
def CountablyManyIsolatedNoperts : Prop :=
  ∀ n : ℕ, ∃ C : Set (Fin n → ℝ³), C.Countable ∧ (∀ c ∈ C, IsIsolatedNopert c) ∧
    ∀ p, IsIsolatedNopert p → ∃ c ∈ C, Similar p c

/-- **There are only finitely many isolated noperts with `n` vertices, up to similarity.** It is not known whether there
are any.

Why: "`p` is an isolated nopert" can be written with polynomial inequalities and quantifiers over real numbers. By the
theorem of Tarski and Seidenberg, the values of each ratio of distances of such noperts are a finite union of points and
intervals. There are only countably many, so they are finitely many, and the ratios determine `p` up to similarity. -/
def FinitelyManyIsolatedNoperts : Prop :=
  ∀ n : ℕ, ∃ C : Set (Fin n → ℝ³), C.Finite ∧ (∀ c ∈ C, IsIsolatedNopert c) ∧
    ∀ p, IsIsolatedNopert p → ∃ c ∈ C, Similar p c

/-- **From a nopert that is not isolated, a path of noperts leads away.** All its points after the start are noperts that
are not similar to `p`, in any order of the points. (And conversely.) -/
def NonIsolatedNopertsCanBeDeformed : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ³), SpansNopert p → (¬ IsIsolatedNopert p ↔
    ∃ γ : ℝ → Fin n → ℝ³, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = p ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, SpansNopert (γ t) ∧ ∀ σ : Equiv.Perm (Fin n), ¬ Similar (γ t) (p ∘ σ))

/-- **The two definitions of a totally singular nopert agree.** `p` is isolated (each nopert close to it is similar to it)
if and only if every continuous path of noperts that begins at `p` ends at a nopert similar to `p`. -/
def IsolatedIffNoDeformation : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ³), SpansNopert p → (IsIsolatedNopert p ↔
    ∀ γ : ℝ → Fin n → ℝ³, ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → (∀ t ∈ Set.Icc (0 : ℝ) 1, SpansNopert (γ t)) →
      Similar (γ 1) p)

end IsolatedNoperts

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
def InwardAffineFieldIsLocallyRupert : Prop :=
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

/-- **Seven points near an oblique box without a corner have a view with one hill if the errors are small compared with the angles.** The hub is `p`, and the other
corners next to it are `p + l i e i`, with unit vectors `e i` and `l i ≥ a`. The other three points are near the sums of two of the three edges, with the errors `x`, `y`, `z` in the
coordinates of the three directions, at most `ε a`, where `ε ≤ 1/150`. If the cosine of one of the angles between the edges is more than `(5/2) ε` (up to sign), then the solid is locally Rupert.
The edges may have any lengths and any angles, and nothing is supposed about the faces of the solid. (The three faces of the
box at the hub are parallelograms. The solid may have either diagonal of each of them as an edge.)

Why: Let the axes 1 and 3 have the largest cosine, and look nearly along the third one, in a direction `± τ e 1 + s e 2 + e 3` with small positive `τ` and `s`. The faces of the solid are visible or hidden as for
the exact box, because `τ` and `s` are larger than the errors. If the caps 1 and 2 are both higher than the hub, take the sign `-`. The outline then goes from the hub to cap 3, over two or three
points near the base, to cap 2, and back to the hub. It rises, and then falls. If one of the two caps is lower than the hub, take the sign `+`. The outline is the
hexagon of the points without the hub, and it has one hill. -/
def ObliqueBoxWithoutCornerHasOneHill : Prop :=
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

Why: If one of the angles is not nearly a right angle, there is a view with one hill, by `ObliqueBoxWithoutCornerHasOneHill`. Otherwise a section
contains an enlarged shadow, up to a small distortion, by `SolidNearObliqueBoxWithoutCornerIsRupert`. -/
def SevenPointsNearObliqueBoxAreRupert : Prop :=
  ∀ (p : ℝ³) (e : Fin 3 → ℝ³) (l x y z : Fin 3 → ℝ) (a : ℝ), LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) → 0 < a →
    (∀ i, a ≤ l i) → (∀ i, |x i| ≤ a / 150 ∧ |y i| ≤ a / 150 ∧ |z i| ≤ a / 150) →
    IsRupert {p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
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

For a prism with all corners it is known that there is a view with one hill, so it is even locally Rupert. The passage here is a different one. It has room (`SolidNearWideRectangleInSlabIsRupert`).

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

section ChordsAtACorner

open scoped RealInnerProductSpace in
/-- **Two chords perpendicular to a pentagon, over the ends of two sides that do not meet.** The points `p 0, …, p 4` are the corners of a strictly convex pentagon, in this order.
Its plane has the unit normal `n`. The solid is the hull of the three corners `p 1`, `p 2`, `p 4` and of two chords perpendicular to the plane, with their middles at `p 0` and `p 3`.
Extend the sides `p 1 p 0` and `p 2 p 3` beyond `p 0` and `p 3`. If they are parallel or move apart, then the solid is locally Rupert, for all lengths of the chords.
(The vector `m` only fixes the orientation of the pentagon. It can be `n` or `-n`.)

Why: If they move apart, then there is a direction in the plane such that `p 0` is the lowest and `p 3` the highest corner (`HighChordIsLocallyRupert`). If they are parallel, look nearly along
them. The outline consists of the four ends of the chords and of `p 1` or `p 2`, whatever we want. If `p 3` is ahead of `p 0`, take `p 1`: The depths increase from `p 1` over the
ends of the first chord to those of the second. If `p 0` is ahead, take `p 2`. If they are level, the lengths of the chords decide, and equal chords are
`EqualChordsPerpendicularToAPentagonIsLocallyRupert`. -/
def ChordsAtOpenSidesIsLocallyRupert : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) → 0 < b → 0 < a →
    det3 (p 0 - p 1) (p 3 - p 2) m ≤ 0 →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n}

open scoped RealInnerProductSpace in
/-- **Two chords perpendicular to a pentagon, and an obtuse corner.** The solid is as in `ChordsAtOpenSidesIsLocallyRupert`. Suppose that `p 4` and the upper end `p 3 + a • n` of the second chord
are strictly on the same side of the plane through `p 1`, `p 2` and the upper end `p 0 + b • n` of the first chord. (For example, these three points span a face.) If
- the angle of the pentagon at `p 1` is at least 90 degrees, and
- the two ends of the first chord are seen from `p 1` under an angle of less than 90 degrees, that is, `b < ‖p 0 - p 1‖`,

then the solid is locally Rupert. The seven points can be the vertices of an octahedron with a capped face that has a mirror. (The Septopert has
these faces, but its three angles at the tip are equal, so the conditions are not satisfied.) Then `p 1` is the tip of the cap.

Why: By `ChordsAtOpenSidesIsLocallyRupert`, the sides `p 1 p 0` and `p 2 p 3` meet if we extend them. Look along the edge from `p 1` to `p 0 + b • n`, and tilt the view such that `p 1` is
a corner of the outline. The upper end of the second chord is hidden. The outline is `p 1`, `p 0 - b • n`, `p 4`, `p 3 - a • n`, `p 2`, or a part of it. The first angle says that `p 2` is not
deeper than `p 1`, and the second one says that `p 0 - b • n` is deeper. So if there are two hills, then `p 4` is a valley between its neighbors. But then the two sides would not meet. -/
def ChordsAtAnObtuseCornerIsLocallyRupert : Prop :=
  ∀ (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, p i - p 0⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) m) → 0 < b → 0 < a →
    0 < det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 4 - p 1) * det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 3 + a • n - p 1) →
    ⟪p 2 - p 1, p 0 - p 1⟫ ≤ 0 → b < ‖p 0 - p 1‖ →
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n}

end ChordsAtACorner

section TypeWithMirror

open scoped RealInnerProductSpace

/-- **A capped octahedron with a mirror, with the longer chord away from the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in
`IsCappedOctahedron`. (This is the type of the Septopert.) The plane `⟪n, y⟫ = h` is a mirror. It contains the tip `x 6` of the cap and the vertices `x 0` and `x 3`, and it
exchanges `x 1` with `x 2`, and `x 4` with `x 5`. The edge `x 1 x 2` is next to the tip. If the edge `x 4 x 5` is at least as long, then the solid is locally Rupert.

Up to the numbers of the vertices, each mirror of a capped octahedron is of this form. There is no condition on the angles. In the Septopert, the edge next to the tip is twice as long as
the other one.

Why: If the lengths are equal, look along a direction in the plane of the two edges, so that only one end of each of them is on the outline. If `x 4 x 5` is longer, look along the edge
`x 1 x 4`, and tilt the view a little so that `x 1` is inside the shadow. The images of `x 1`, `x 2`, `x 4`, `x 5` are on a line, and `x 6` is inside. So the outline has at most the four
corners `x 4`, `x 3`, `x 5`, `x 0`, and the solid opens unless `x 0` and `x 3` are both higher, or both lower, than the other two. Both higher is impossible, since the section by the mirror
plane is convex. If both are lower, then a view in the mirror plane perpendicular to the line from the middle of `x 1 x 2` to the middle of `x 4 x 5`, with a small tilt, opens the
solid (`ViewInAMirrorPlaneIsLocallyRupert`). -/
def LongerChordAwayFromTheTipIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    dist (x 1) (x 2) ≤ dist (x 4) (x 5) → IsLocallyRupert (Finset.univ.image x)

end TypeWithMirror

section EdgeSlab

open scoped RealInnerProductSpace in
/-- **A turn about an axis parallel to the screen, with at most two lowest and at most two highest vertices.** This is
`ScreenAxisIsLocallyRupert` without its last hypothesis. Look at a solid along `u`, call the direction `n` up, and turn the solid a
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
`ScreenAxisIsLocallyRupert` applies.

If `n` is not orthogonal to `u`, then the axis is a hinge as in `HingeIsLocallyRupert`. -/
def EdgeSlabIsLocallyRupert : Prop :=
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

Why: If `p` and `q` are vertices, this is a case of `WidestPairIsLocallyRupert`. Otherwise, look along `u`, with `pq`
vertical. The vertices on the right side of `pq` are deeper than `pq`, and those on the left side are less deep. An edge through `p` or `q` has one end on
each side. So the turn about the line `pq` is as in `EdgeSlabIsLocallyRupert`. -/
def DoubleNormalIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (a b c d p q u : ℝ³), ⟪u, q - p⟫ = 0 → (∃ v ∈ V, cross (q - p) (v - p) ≠ 0) →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪q - p, v⟫ ≤ ⟪q - p, w⟫} = {c, d} →
    {v | v ∈ V ∧ ∀ w ∈ V, ⟪q - p, w⟫ ≤ ⟪q - p, v⟫} = {a, b} →
    p ∈ openSegment ℝ c d → q ∈ openSegment ℝ a b →
    (∀ v ∈ V, cross (q - p) (v - p) ≠ 0 → 0 < ⟪cross u (q - p), v - p⟫ * ⟪u, v - p⟫) →
    IsLocallyRupert V

end EdgeSlab

section AcuteTip

open scoped RealInnerProductSpace

/-- **A capped octahedron with a mirror, and an acute angle at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, and the plane `⟪n, y⟫ = h` is a
mirror, as in `LongerChordAwayFromTheTipIsLocallyRupert`. The mirror contains the tip `x 6` and its neighbor `x 0`, and it exchanges the other two neighbors `x 1` and `x 2`. If the angle at the
tip between `x 0` and `x 1` is less than 90 degrees, then the solid is locally Rupert.

Why: By `LongerChordAwayFromTheTipIsLocallyRupert`, the edge `x 1 x 2` is longer than `x 4 x 5`. If no view in the mirror plane opens the solid, then `x 1`, `x 4`, `x 3` are further and further
away from the line through `x 6` and `x 0`. Now look along the edges `x 6 x 1`, `x 1 x 4`, `x 3 x 1` and `x 3 x 4`, one after the other, and tilt each view a little toward the tip. The outline has at
most five corners. If the solid does not open, then the heights of four of them alternate, and each time this gives one or two inequalities. The inequalities from the first three views say that
there is only one hill in the last view. -/
def AcuteAngleAtTheTipIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    0 < ⟪x 0 - x 6, x 1 - x 6⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **A capped octahedron with a mirror that is not locally Rupert.** The solid is as in `AcuteAngleAtTheTipIsLocallyRupert`. If it is not locally Rupert, then all three angles at the tip are at
least 90 degrees, and of the two edges that are perpendicular to the mirror, the one next to the tip is longer. (In the Noperts of the Septopert's family, the three angles are
equal, and they are between 90 and about 92 degrees.)

Why: This is `AcuteAngleAtTheTipIsLocallyRupert`, `ChordsAtAnObtuseCornerIsLocallyRupert` and `LongerChordAwayFromTheTipIsLocallyRupert` together. -/
def ObtuseTipOfMirrorSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 ∧ dist (x 4) (x 5) < dist (x 1) (x 2)

end AcuteTip

section ViewsNextToTheTip

open scoped RealInnerProductSpace

/-- **A view in the plane of a face at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in `IsCappedOctahedron`. (This is the type of the
Septopert.) Take the face `x 0`, `x 1`, `x 6` at the tip, and look along the direction `u` in its plane that is perpendicular to the edge `x 3 x 4`. If the two vertices `x 2` and `x 5` are
strictly inside the shadow, then the solid is locally Rupert. By symmetry, this holds for each of the three faces at the tip. There is no condition on the angles.

Strictly inside means that the line through the vertex parallel to `u` meets the interior of the solid. In inequalities: For each `m ≠ 0` with `⟪m, u⟫ = 0`, some vertex `x i` has
`⟪m, x 2⟫ < ⟪m, x i⟫`. If the edge `x 3 x 4` is perpendicular to the face, then `u = 0`, and the condition is false.

Why: The three vertices of the face are seen on a line. If this view is along a side of the face, then both faces at this side are seen as segments, so `x 2` or `x 5` is on the boundary of
the shadow. So one vertex of the face is seen strictly between the two others, `q` and `q'`. Tilt the view such that it goes inside. The outline then has corners only at `q`, `q'`, `x 3`
and `x 4`. The last two have the same height at `u`, and a second tilt that does not depend on the first one makes either of them the higher one. If there are two hills for both choices, then
all four have the same height. Then they are in a plane, and there is one hill after every tilt. -/
def HiddenPairAtATipFaceIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    u = cross (cross (x 0 - x 6) (x 1 - x 6)) (x 3 - x 4) →
    (∃ t : ℝ, x 2 + t • u ∈ interior (convexHull ℝ (Set.range x))) →
    (∃ t : ℝ, x 5 + t • u ∈ interior (convexHull ℝ (Set.range x))) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A view along an edge next to the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in `IsCappedOctahedron`. The vertex `x 1` is next to the tip, and
`x 1`, `x 3`, `x 5` is the face opposite to the tip at this vertex. Suppose that `x 3` is behind `x 1` in the direction from the tip to `x 0` and ahead of it in the direction from the tip to
`x 2`, and that the angle of the face `x 1`, `x 3`, `x 5` at `x 3` is acute. For the vertex `x 4`, suppose the following about the view along the edge `x 3 x 1`, up from `x 3` to `x 1`:
- `x 4` is strictly inside the shadow (the line through `x 4` parallel to the edge meets the interior of the solid), or
- `x 4` and `x 5` are strictly on the same side of the plane through `x 0`, `x 1`, `x 3`, and `x 4` is higher than `x 0` or higher than `x 5`.

Then the solid is locally Rupert. There is no condition on the angles at the tip.

By symmetry the same holds with `x 0` and `x 2` exchanged, and `x 3` and `x 5`. A triangle does not have two angles of at least 90 degrees, so the condition on the angle is true for at least
one of the edges `x 1 x 3` and `x 1 x 5`. It is true for the longer one, and for both if they have the same length.

Why: Look along `x 3 x 1`, and tilt the view such that `x 1` is inside the shadow. The outline is `x 3`, `x 2`, `x 6`, `x 0`, `x 4`, `x 5`, or a part of it. The heights increase from `x 2` to
`x 6` to `x 0`, and `x 4` is not a valley. The acute angle says that `x 5` is higher than `x 3`. So there is one hill. -/
def EdgeNextToTheTipIsLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ⟪x 3 - x 1, x 0 - x 6⟫ < 0 → 0 < ⟪x 3 - x 1, x 2 - x 6⟫ → 0 < ⟪x 1 - x 3, x 5 - x 3⟫ →
    ((∃ t : ℝ, x 4 + t • (x 1 - x 3) ∈ interior (convexHull ℝ (Set.range x))) ∨
      (∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 0) = 0 ∧ φ (x 1) = 0 ∧ φ (x 3) = 0 ∧ 0 < φ (x 4) ∧ 0 < φ (x 5)) ∧
        min ⟪x 0, x 1 - x 3⟫ ⟪x 5, x 1 - x 3⟫ < ⟪x 4, x 1 - x 3⟫) →
    IsLocallyRupert (Finset.univ.image x)

end ViewsNextToTheTip

section OuterFaces

open scoped RealInnerProductSpace in
/-- **A face is hidden along a line.** Look along the line in which the planes of the faces `t` and `s` meet, from the side from which the face `t'` is visible. Then the face `o` is hidden.
(For a face, all outer normals are multiples of each other, so it does not matter which ones we take.) -/
def IsHiddenAlong (x : Fin 7 → ℝ³) (t s t' o : Finset (Fin 7)) : Prop :=
  ∀ m n m' k : ℝ³, IsOuterNormal x t m → IsOuterNormal x s n → IsOuterNormal x t' m' → IsOuterNormal x o k →
    ∀ u : ℝ³, ⟪m, u⟫ = 0 → ⟪n, u⟫ = 0 → 0 < ⟪m', u⟫ → ⟪k, u⟫ < 0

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
caps that are beyond the sides at the hub. Suppose that there is only one such cap. If the outline does not have one hill, then its four corners alternate in height, and only one of the two
orders is possible. If there are two such caps, then both must be higher than the hub, where the hidden corner is in front. Otherwise there is one hill. In the limit this gives inequalities that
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

section ThreeRightAngledCaps

open scoped RealInnerProductSpace

/-- **A tetrahedron with three right-angled caps is locally Rupert.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`: The ten triangles are its
faces. Suppose that the three edges at each of the caps `4`, `5`, `6` are perpendicular to each other, so that each cap is the corner of a box. Then the solid is locally Rupert.

Up to scale, these solids have five parameters, for example the ratios of the six edges of the tetrahedron. No other condition on them is needed. An example has the hub `0` at the origin, the
base `(9,6,6)`, `(6,9,6)`, `(6,6,9)`, and the caps `(8,8,4)`, `(4,8,8)`, `(8,4,8)`. The proof does not work if only two of the caps are right-angled: Then the solid may have no view with one hill.

Why: Write `B i` for the edges from the hub to the base and `m i j` for the scalar product of `B i` and `B j`. If two of the three products `m i j` are equal, or if the ranking of
`OuterFacesOfTricappedNoperts` fails, then we are done. So let `m i k < m i j < m j k`, and let `C` be the cap on `0jk`. Look along `u = (B k - C) - r (B j - C)`, where `0 < r < 1`. This is
perpendicular to the edge from the hub to `C`, and in the plane of the face `jkC`. Tilt the view so that `C` is a little higher than the hub. The outline is `0 i j C`, with the only peak `C`, if
`i` is lower than the hub, if the cap on `0ik` is higher than its three neighbors, and if the cap on `0ij` is lower than its three neighbors. The first condition says that `r` is larger than some
`r₀ < 1`. At `r₀` the hub, `i` and `C` have the same height, and the second condition holds there: Otherwise Parseval's identity in the box at the cap on `0ik` and the ranking give two
inequalities that contradict each other. The second condition fails at `r = 1`. Take `r` just before it fails. There the third condition holds, because the solid is convex at the edge `0i`. -/
def TetrahedraWithThreeRightAngledCapsAreLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (∀ s ∈ ({(4, 0, 1, 2), (5, 0, 2, 3), (6, 0, 1, 3)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (p, a, b, c) := s
      ⟪x a - x p, x b - x p⟫ = 0 ∧ ⟪x a - x p, x c - x p⟫ = 0 ∧ ⟪x b - x p, x c - x p⟫ = 0) →
    IsLocallyRupert (Finset.univ.image x)

end ThreeRightAngledCaps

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

Why: By `HeightsNextToALowCap`, `1` is lower than `6`. The outline does not have one hill, so there are two separate peaks. If `4` is not a peak, then `2` is one, and `5` is lower than its neighbors `2` and `3`. But then `1` is higher
than `5`. So `4` is a peak. For the second part, the level of `6` meets the outline only in `6` and in the opposite side (`LevelLineOfRimIsLocallyRupert`). -/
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

Why: If `1` is lower than `3`, the heights rise from `1` to `3` to `5`. The outline has five corners and does not have one hill, so `4` is a peak. So `1` is not between `4` and `3`: It is lower than `4`, or not lower than `3`. On a segment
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

Why: Tilt the view a little so that the face `025` is visible. By `TwoCornersKeepTheirOrder` the corners `1`, `4`, `2` are lower than `3`, and `5` is higher (or there is one hill). Before the tilt, the distances of `1` and `3` from the
side with `2`, `0` and `5` have the ratio `b₃ / d`. So `3` is the farthest corner from this side, also after a small tilt, and `LevelLineOfRimIsLocallyRupert` applies. -/
def ViewAlongAHubFaceIsLocallyRupert : Prop :=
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
side of the level of `i`, and this level leaves the shadow through `i` and the side `kp`. By `LevelLineOfRimIsLocallyRupert`, the solid is locally Rupert if `r` is not farther than `i` from this side. In the limit this is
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
def TricappedWithHubNearOuterFacesIsLocallyRupert : Prop :=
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
and by `LevelLineOfRimIsLocallyRupert` it is enough that `4` is not closer to this side than `1` and `2`. If `1` is lower than `4`, tilt to the other side. The outline is the pentagon, and the level of `1` leaves the shadow through `1` and the side
`42`. Here it is enough that `3` is not farther from this side than `1`. If the solid is not locally Rupert, then these comparisons of distances follow from the inequalities of `TricappedNopertsHaveTwoLargeCaps`. -/
def ViewAlongAnOuterFaceIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    ShowsFaces x u {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} →
    (∃ m, IsOuterNormal x {1, 3, 6} m ∧ ⟪m, u⟫ = 0) →
    ⟪x 1 - x 0, x 2 - x 0⟫ ≤ ⟪x 2 - x 0, x 3 - x 0⟫ → ⟪x 1 - x 0, x 3 - x 0⟫ ≤ ⟪x 2 - x 0, x 3 - x 0⟫ →
    (∀ a ∈ ({2, 3, 5} : Finset (Fin 7)), ⟪u, x a⟫ < ⟪u, x 1⟫ ∧ ⟪u, x a⟫ < ⟪u, x 4⟫) →
    ⟪u, x 1⟫ ≠ ⟪u, x 4⟫ → (⟪u, x 4⟫ < ⟪u, x 1⟫ → ⟪u, x 4⟫ < ⟪u, x 6⟫) →
    IsLocallyRupert (Finset.univ.image x)

end HubInFront

section MirrorViews

open scoped RealInnerProductSpace

/-- **Four views of a capped octahedron with a mirror.** The solid is as in `AcuteAngleAtTheTipIsLocallyRupert`. The mirror contains the tip `x 6`, its neighbor `x 0`, and `x 3`. Let `P` be the
midpoint of the edge `x 1 x 2` next to the tip, and `Q` the midpoint of the edge `x 4 x 5`. If the solid is not locally Rupert, then

* The angle between `Q - P` and `P - x 6` is at most 90 degrees. Look along the line through the tip and `P`. There, both edges are perpendicular to the mirror, and the edge `x 4 x 5` is not inside
  the triangle of `x 0` and the edge `x 1 x 2`.
* The angles between `x 3 - P` and `Q - P`, and between `x 3 - P` and `Q - x 0`, are at most 90 degrees. The edge `x 4 x 5` is not inside this triangle in the view along the line through `P`
  and `x 3`, either.
* If `⟪x 3 - x 2, x 4 - x 0⟫ < 0`, then the ratio of the distances of `x 3 - P` and `P - x 6` across the line through `x 6` and `x 0` is not too large.
* If the plane through `x 2` and `x 4` that is parallel to the edge `x 0 x 5` does not separate `x 3` from this edge, then along the direction from `x 0` to `x 5`, `x 2` is not behind `x 6`, and
  `x 4` is not ahead of `x 2`.

(The solids of the Septopert's family satisfy these conditions, and some of them are almost equalities.)

Why: If a condition fails, there is a view with only one hill. For the first two, this is a view in the mirror plane, tilted a little so that the edge `x 1 x 2` is the lowest side of the outline and
`x 0` is the highest point. The depths increase or decrease from `x 1 x 2` to `x 0` on both sides. For the third, look almost along the line through `P` and `x 3`, so that `x 3` is just inside the
side `x 1 x 2`. Then the tip is inside, too, `x 1` is higher than all other corners, and from there the heights go down to `x 5`, `x 0`, `x 4`. For the last, look along the edge `x 0 x 5`, and tilt
the view so that `x 0` and `x 3` are inside. The corners are `x 5`, `x 1`, `x 6`, `x 2`, `x 4`. The heights of `x 6`, `x 2` and `x 4` decide if there is a second hill. -/
def ViewsOfMirrorSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    ¬ IsLocallyRupert (Finset.univ.image x) → ∀ P Q : ℝ³, P = midpoint ℝ (x 1) (x 2) → Q = midpoint ℝ (x 4) (x 5) →
    (0 ≤ ⟪Q - P, P - x 6⟫ ∧ ∀ v, ⟪v, n⟫ = 0 → ⟪v, P - x 6⟫ = 0 → 0 < ⟪v, x 0 - x 6⟫ →
      dist (x 1) (x 2) * ⟪v, x 0 - Q⟫ ≤ dist (x 4) (x 5) * ⟪v, x 0 - x 6⟫) ∧
    (0 ≤ ⟪x 3 - P, Q - P⟫ ∧ 0 ≤ ⟪x 3 - P, Q - x 0⟫ ∧ ∀ v, ⟪v, n⟫ = 0 → ⟪v, x 3 - P⟫ = 0 → 0 < ⟪v, x 0 - P⟫ →
      dist (x 1) (x 2) * ⟪v, x 0 - Q⟫ ≤ dist (x 4) (x 5) * ⟪v, x 0 - P⟫) ∧
    (⟪x 3 - x 2, x 4 - x 0⟫ < 0 → ∀ v, ⟪v, n⟫ = 0 → ⟪v, x 0 - x 6⟫ = 0 → 0 < ⟪v, P - x 6⟫ →
      dist (x 1) (x 2) * dist (x 4) (x 5) * ⟪v, x 3 - P⟫ ≤ 4 * ⟪x 3 - P, Q - x 0⟫ * ⟪v, P - x 6⟫) ∧
    ((∀ v, ⟪v, x 5 - x 0⟫ = 0 → ⟪v, x 4 - x 2⟫ = 0 → 0 < ⟪v, x 0 - x 2⟫ → 0 ≤ ⟪v, x 3 - x 2⟫) →
      0 ≤ ⟪x 5 - x 0, x 2 - x 6⟫ ∧ ⟪x 5 - x 0, x 4 - x 2⟫ ≤ 0)

end MirrorViews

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

section LeverAlongAnEdge

open scoped RealInnerProductSpace in
/-- **A lever along an edge.** Look at a solid with seven vertices along `e = x 5 - x 1`, so that `5` is seen exactly in front of `1`. Let `Q` be the set of views in which the outline is
a quadrilateral with the side `15`, and in which the diagonal from `5` is in front of the diagonal from `1`. Call a linear function `n` on the space admissible if it is positive at `e` and not
negative on `Q`. Suppose that for each admissible `n` there is a polygon `c` such that
* next to `e` there are views with the outline `c`, and
* the values of `n` have one hill along `c`: Outside one side of `c`, each corner has a neighbor with a larger value.

Then the solid is locally Rupert. The polygon may depend on `n`. Next to `e`, one of the corners `1` and `5` is on the outline and hides the other one, and we can choose which one. The
hypothesis is about the shape only: It does not change under linear maps. So the conclusion is true for all lengths and angles. Examples are all folded roofs (`FoldedRoofIsLocallyRupert`), where
one polygon is enough, and many tilted roofs (`TiltedRoofIsLocallyRupert`), where both are needed.

Why: Suppose that it is not locally Rupert. In a quadrilateral outline, one pair of opposite corners is then above the other pair (`QuadrilateralOutlineAlternates`), and it is the pair in
front. So `5` is not below `1`, which says `⟪e, u⟫ ≥ 0`, for all `u` in `Q`. Therefore the height at the view `e` itself, `n = e`, is admissible. So the heights have one hill along a polygon `c`.
The inequalities are strict, so they are still true for a view next to `e` with the outline `c`. But an outline with one hill makes the solid locally Rupert. (Compare
`LeverAtAVertexIsLocallyRupert`.) -/
def LeverAlongAnEdgeIsLocallyRupert : Prop :=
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

Why: We may assume `a = 0`: Replace `g` by `g - a p`. Look along the edge from the last vertex `1` to `f` (`LeverAlongAnEdgeIsLocallyRupert`). The outline is the ring `1, 0, 4, 3, 2`. The
views in `Q` are close to the ridge, in both directions: `p + ε (g - k f)` and `-p + ε (g - k f)`, where `|s| < k < 1` and `ε` is small. One end of the ridge is just inside the outline,
and the other one is a corner. The outline is a quadrilateral, and its diagonal from `f` to `-f` is in front. So an admissible function `n` is zero at `p`: The ridge is level. Also
`n(g) ≥ k n(f)`. It follows that the ridge is higher than `0` and `2`, and that `1` is lower than one of them. So only the ends of the ridge can be peaks. -/
def FoldedRoofIsLocallyRupert : Prop :=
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

Why: Look along the edge from the last vertex `1` to `5` (`LeverAlongAnEdgeIsLocallyRupert`). In a shadow close to this view, the outline is `1, 0, 4, 3, 2` or `5, 0, 4, 3, 2`. Both occur. Let
`k = (h + t) / r`. The views in `Q` that we need are `e - κ f`, where `κ` is a little less than `k`: The outline is `1, 5, 3, 6`, and `4` is just inside, next to the side `53`. So an admissible
function has `n(e) ≥ k n(f)`. The rest is linear. If `n` is larger at `0` than at `4`, then it is larger at `4` than at `3`, and at `5` than at `2`: Take the outline with `5`. Only `5` and `0` can be
peaks. If `n` is larger at `4` than at `0`, then it is larger at `3` than at `2`, and at `0` than at `1`: Take the outline with `1`. Only `4` and `3` can be peaks. If the values at `0` and `4` are
equal, all these inequalities are true, and in the outline with `1` only `0` and `4` can be peaks. (To check the inequalities, write `n` as a combination of the three functions that are zero at two
of the vectors `x 5 - x 1`, `e - k f`, `x 0 - x 4`. The condition `t ≤ 4 h` is used for `n(x 3) > n(x 2)`.) -/
def TiltedRoofIsLocallyRupert : Prop :=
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
So only the two corners `p` and `p + 1` can be peaks, and they are neighbors. This is a view with one hill. Where it is depends on the angles of the solid. So this can work where no fixed finite list of views does. -/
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
* The tilt `t` can be zero: `|t| ≤ 3/20`. The fold `h` is on the other side, and so `t ≤ 0 ≤ h` or `h ≤ 0 ≤ t`. (In `TiltedRoofIsLocallyRupert`, both are positive.)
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
def RoofWithSmallTiltIsLocallyRupert : Prop :=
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
def NearlyFlatTiltedRoofIsLocallyRupert : Prop :=
  ∀ K : Set (Fin 5 → ℝ), IsCompact K →
    (∀ c ∈ K, let r := c 0; let h := c 1; let t := c 2; let a := c 3; let b := c 4
      t ≠ 0 ∧ r + |h| < 1 ∧ |t| + |h| < r ∧ |a| < b ∧ t * (a * (1 + |t|)) < |t| * r) →
    ∃ ε > 0, ∀ c ∈ K, ∀ p q m d : ℝ, |p| < ε → |q| < ε → 0 < m → m < ε → 0 < d → d < ε → ∀ e f g : ℝ³, LinearIndependent ℝ ![e, f, g] →
      IsLocallyRupert (Finset.univ.image (tiltedRoof e f g (c 0) (c 1) (c 2) p q m (c 3) (c 4) d))

open scoped RealInnerProductSpace in
/-- **Two slopes of a pentagon give a third one.** In a view of a solid with a pentagonal outline `c 0`, ..., `c 4`, suppose that `c 2` is lower than its neighbor `c 1`, and that `c 3` is lower than its
other neighbor `c 4`. If the solid is not locally Rupert, then `c 0` is not higher than `c 1`, and not higher than `c 4`.

Why: The vertices `c 2` and `c 3` are not peaks. If `c 0` were higher than `c 1`, then `c 1` would not be a peak either. Only the neighbors `c 0` and `c 4` could be peaks. This is a view with one hill. -/
def TwoSlopesOfAPentagonGiveAThird : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (c : Fin 5 → Fin n), Function.Injective c → HasOutline x u c → ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪x (c 2), u⟫ < ⟪x (c 1), u⟫ → ⟪x (c 3), u⟫ < ⟪x (c 4), u⟫ → ⟪x (c 0), u⟫ ≤ ⟪x (c 1), u⟫ ∧ ⟪x (c 0), u⟫ ≤ ⟪x (c 4), u⟫

/-- **Roofs that are tilted against the fold are locally Rupert.** Let `e`, `f`, `g` be any three independent vectors, with any lengths and angles. The solid is `tiltedRoof` with the tilt `t = -s < 0`.
(In `TiltedRoofIsLocallyRupert`, the tilt and the fold are positive. Here the fold `h` can have both signs.) The conditions are:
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
def TiltedBackRoofIsLocallyRupert : Prop :=
  ∀ (e f g : ℝ³) (r h s p q m a b d : ℝ), LinearIndependent ℝ ![e, f, g] →
    1 / 2 ≤ r → |h| ≤ 1 / 4 → r + |h| ≤ 9 / 10 → 1 / 25 ≤ s → s ≤ 1 / 5 →
    |p| ≤ 1 / 200 → |q| ≤ 1 / 200 → 0 < m → m ≤ 1 / 1000 → 0 < d → d ≤ 1 / 200 →
    0 ≤ a → a + 3 / 5 ≤ b → 1 ≤ b → b ≤ 5 / 2 → r * (a * (1 + s) + r + |h| - 47 / 50) ≤ 3 / 2 * (b * s) →
    IsLocallyRupert (Finset.univ.image (tiltedRoof e f g r h (-s) p q m a b d))

end LeverAlongAnEdge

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

section AffineImagesOfTheFamily

open scoped RealInnerProductSpace

/-- **A passage with contacts on any segment.** Let `g V` be a congruent copy of the solid `V`; `g` can be a rotation or a reflection, with any translation. Look along `w`. If each vertex of the copy is strictly inside the shadow of `V`
or on the segment from `p` to `q`, where `p` and `q` are points of `V`, then `V` is Rupert. The solid must have interior points.

For example, reflect `V` in a plane through two vertices `p`, `q`. Then only the other vertices of the copy have to be checked. The segment can be a diagonal or a side of the outline.

Why: Apply `CopyWithContactsInATriangleIsRupert` to the triangle of `p`, `q` and any third point of the solid that is not on their line. The third point need not be a contact. -/
def CopyWithContactsOnAnySegmentIsRupert : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ∀ g : ℝ³ → ℝ³, Isometry g → ∀ w p q : ℝ³,
    p ∈ convexHull ℝ (V : Set ℝ³) → q ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ x ∈ V, g x ∈ segment ℝ p q ∨ ∃ t : ℝ, g x + t • w ∈ interior (convexHull ℝ (V : Set ℝ³))) → IsRupert V

/-- **Affine images of the Septopert's family: Rupert or symmetric.** The solid has the vertices `0`, `p 0`, `p 1`, `p 2`, and three more vertices with the coordinates `(z, x, x)`, `(x, z, x)`, `(x, x, z)`
in the basis `p 0`, `p 1`, `p 2`. The basis can have any lengths and angles, so in general the solid has no symmetry. Suppose that `0 < z < x` and `1 < x + z`, and that the squares of the three
lengths do not differ too much: For all `i ≠ j`, `(2 x + z - 1) |‖p i‖² - ‖p j‖²| < (1 - x) ‖p i - p j‖²`. (So `x < 1`.) If the solid is not Rupert, then the three vectors have the same length and
the same angles. Then every permutation of the three indices comes from a motion or a reflection that fixes `0`, and the solid is in the family of the Septopert.

The Septopert has `x = 11 / 14`, `z = 2 / 7`, and three vectors of the same length at right angles. There the hypothesis is `|‖p i‖² - ‖p j‖²| < ‖p i - p j‖² / 4`. It is a Nopert, so the exception is necessary.
The hypotheses do not depend on the scale. For `77/100 ≤ x ≤ 81/100` and `1/4 ≤ z ≤ 31/100` it is enough that all `‖p i‖²` are between `91/100` and `109/100` and all `|⟪p i, p j⟫|` are at most
`1/10`.

Why: First look nearly along `p 0 - p 1`. The edge from `p 0` to `p 1` and the one between the two opposite vertices are parallel, so both are seen from the end. If `p 0 - p 1` is not perpendicular to
`p 2`, tilt the view toward `p 2` such that the outline has one hill, with the peak at `p 0` (or exchange `p 0` and `p 1`). So the solid is locally Rupert (`OneHillNextToAViewIsLocallyRupert`). It remains the
case that the three products `⟪p i, p j⟫` are equal. Suppose that `p 1` is longer than `p 0`. The reflection that exchanges the directions of `p 0` and `p 1` fixes `0` and `p 2`. It moves `p 0` to a
point of the edge from `p 0` to `p 1`, and `p 1` to a point beyond `p 0` on the same line. Look nearly along `p 0 - u p 1`, for a suitable `u` between `0` and `1`. The outline is `0`, `p 1`,
`z p 0 + x p 1 + x p 2`, `p 2`, and all vertices of the copy except `0` and `p 2` are strictly inside. So `CopyWithContactsOnAnySegmentIsRupert` applies. -/
def AffineImageOfSeptopertFamilyIsRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (x z : ℝ), LinearIndependent ℝ p → 0 < z → z < x → 1 < x + z →
    (∀ i j, i ≠ j → (2 * x + z - 1) * |‖p i‖ ^ 2 - ‖p j‖ ^ 2| < (1 - x) * ‖p i - p j‖ ^ 2) →
    ¬ IsRupert {0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2, x • p 0 + x • p 1 + z • p 2} →
    (‖p 0‖ = ‖p 1‖ ∧ ‖p 1‖ = ‖p 2‖) ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- **An affine map close to the identity cannot give a new Nopert.** Take a member of the Septopert's family: the apex `0`, its neighbors `e 0`, `e 1`, `e 2` at distance `1`, with angles of at least 90
degrees at the apex (they need not be equal), and the three vertices with the coordinates `(z, x, x)`, `(x, z, x)`, `(x, x, z)`. The parameters satisfy `0 < z ≤ 31/100`, `x ≤ 81/100` and `1 < x + z`. Apply an affine map that moves each
of the four points `0`, `e 0`, `e 1`, `e 2` by at most `1/25`. If the image is not Rupert, then the images of `e 0`, `e 1`, `e 2` have the same distance from the image of the apex, and the same distance from each
other. So the image has the symmetry of a triangular pyramid, too, and is similar to a member of the family.

The Septopert belongs to this family, with `x = 11 / 14`, `z = 2 / 7` and right angles.

Why: The bound `1/25` implies the hypotheses of `AffineImageOfSeptopertFamilyIsRupertOrSymmetric`. -/
def AffineImageNearSeptopertFamilyIsRupertOrSymmetric : Prop :=
  ∀ (e : Fin 3 → ℝ³) (x z : ℝ) (f : ℝ³ ≃ᵃ[ℝ] ℝ³), LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) → (∀ i j, i ≠ j → ⟪e i, e j⟫ ≤ 0) →
    0 < z → z ≤ 31 / 100 → x ≤ 81 / 100 → 1 < x + z → dist (f 0) 0 ≤ 1 / 25 → (∀ i, dist (f (e i)) (e i) ≤ 1 / 25) →
    ¬ IsRupert (Finset.image f {0, e 0, e 1, e 2, z • e 0 + x • e 1 + x • e 2, x • e 0 + z • e 1 + x • e 2, x • e 0 + x • e 1 + z • e 2}) →
    (dist (f (e 0)) (f 0) = dist (f (e 1)) (f 0) ∧ dist (f (e 1)) (f 0) = dist (f (e 2)) (f 0)) ∧
      dist (f (e 0)) (f (e 1)) = dist (f (e 1)) (f (e 2)) ∧ dist (f (e 1)) (f (e 2)) = dist (f (e 0)) (f (e 2))

end AffineImagesOfTheFamily

section ReciprocalViews

open scoped RealInnerProductSpace

/-- `RisesInView x u d`: The shadow of the points `x` along `u` is a convex quadrilateral `r 0, r 1, r 2, r 3`, and all other points project strictly inside. The diagonal from `r 0` to `r 2`
is the one that passes in front of the other, or meets it (`u` points to the viewer). And `d` is the direction from a point `q` of the diagonal behind to a point `p` of the diagonal in front.
The points `p` and `q` are any points of the two diagonals, not only corners.

This is a statement about the shape only: It does not change if a linear map is applied to `x`, `u` and `d`. If the solid is not locally Rupert, then such a direction rises toward the viewer:
`0 < ⟪d, u⟫`, unless `d = 0`. -/
def RisesInView {n : ℕ} (x : Fin n → ℝ³) (u d : ℝ³) : Prop :=
  ∃ r : Fin 4 → Fin n, Function.Injective r ∧ HasOutline x u r ∧
    (∃ y ∈ openSegment ℝ (x (r 0)) (x (r 2)), ∃ z ∈ openSegment ℝ (x (r 1)) (x (r 3)), ∃ t : ℝ, 0 ≤ t ∧ y - z = t • u) ∧
    ∃ p ∈ segment ℝ (x (r 0)) (x (r 2)), ∃ q ∈ segment ℝ (x (r 1)) (x (r 3)), ∃ s : ℝ, 0 < s ∧ p - q = s • d

/-- **Two views that talk back to each other.** In the view `u` the direction `v` rises, and in the view `v` the direction `-u` rises. (Each view is the difference of two points of the solid: `v` points from
one diagonal of the outline at `u` to the other one, and `u` from one diagonal of the outline at `v` to the other one.) Then the solid is locally Rupert, for all lengths and angles. The number of
vertices is arbitrary.

Why: The height of `v` in the view `u` is `⟪v, u⟫`. This is also the height of `u` in the view `v`: The product is symmetric. Suppose that the solid is not locally Rupert. In a quadrilateral outline the
diagonal in front is then higher than the other one, with all its points. So the first view says that `⟪v, u⟫` is positive, and the second view says that it is negative. No length or angle is needed for this
contradiction. -/
def ReciprocalViewsAreLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u v : ℝ³), RisesInView x u v → RisesInView x v (-u) → IsLocallyRupert (Finset.univ.image x)

/-- **Views that no metric allows.** In each view `u i` the direction `w i` rises. If the quadratic form `∑ i, ⟪w i, y⟫ * ⟪u i, y⟫` is nowhere positive, then the solid is locally Rupert. (One of the `w i` must
not be zero.) This condition is about the shape only: As `y` varies, `⟪·, y⟫` is an arbitrary linear function.

For two views with `w 0 = u 1` and `w 1 = -u 0` the form is zero. This is `ReciprocalViewsAreLocallyRupert`.

Why: If the solid is not locally Rupert, then `0 < ⟪w i, u i⟫` for all `i` with `w i ≠ 0`. The sum of these numbers is the trace of the form, that is, the sum of its values at three perpendicular unit
vectors `y`. So it is not positive. -/
def ViewsWithoutMetricAreLocallyRupert : Prop :=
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
is impossible for a solid that is not locally Rupert (`ReciprocalViewsAreLocallyRupert`). In the other case both signs change. -/
def MiddlePairIsLocallyRupert : Prop :=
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

end ReciprocalViews

section LeverInAnyDirection

open scoped RealInnerProductSpace

/-- **A lever in any direction.** Let `d` be a direction. Look at the views `u` in which `d` rises (`RisesInView x u d`): The outline is a quadrilateral, and `d` points from the diagonal behind to the
diagonal in front. Call a linear function `m` on the space admissible if it is positive at `d` and at all these views `u`. Suppose that for each admissible `m` there is a polygon `c` such that
* next to `d` there are views with the outline `c`, and
* the values of `m` have one hill along `c`: Outside one side of `c`, each corner has a neighbor with a larger value.

Then the solid is locally Rupert. The hypothesis is about the shape only, so this is true for all lengths and angles. The number of vertices is arbitrary, and `d` need not be an edge.

How to use it: If `d` falls in the view `u` (that is, `-d` rises), then `d` rises in the view `-u`. So an admissible `m` is positive where `d` rises, and negative where `d` falls. Now let `u` be a view between
the two sets: `d` rises in the views `u + ε X` and falls in the views `u - ε X`. Then `m` is positive at `(u + ε X) - (u - ε X)`, so `m X > 0`. If this is true for all `X` in an open cone, then we know the
signs of `m` at many differences of vertices. In `EdgeToTheCapIsLocallyRupert` this is enough.

For the edge `d = x 5 - x 1` of a solid with seven vertices this contains `LeverAlongAnEdgeIsLocallyRupert`. For `d = v` it contains `ReciprocalViewsAreLocallyRupert`. (Both implications are proved in
`MinimalityExtra/LeverInAnyDirection.lean`.)

Why: Suppose that it is not locally Rupert. Then `⟪d, u⟫ > 0` for each view `u` in which `d` rises. The product is symmetric, so the height in the view `d`, `m = d`, is admissible. So the heights have one hill
along a polygon `c`. The inequalities are strict, so they are still true for a view next to `d` with the outline `c`. But an outline with one hill makes the solid locally Rupert. -/
def LeverInAnyDirectionIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (d : ℝ³), d ≠ 0 →
    (∀ m : ℝ³, 0 < ⟪m, d⟫ → (∀ u, RisesInView x u d → 0 < ⟪m, u⟫) →
      ∃ (k : ℕ) (c : Fin (k + 3) → Fin n), Function.Injective c ∧ d ∈ closure {w | HasOutline x w c} ∧
        ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → ⟪m, x (c i)⟫ < ⟪m, x (c (i - 1))⟫ ∨ ⟪m, x (c i)⟫ < ⟪m, x (c (i + 1))⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Along an edge from a neighbor of the tip to the cap.** The solid is the octahedron with a cap of `MiddlePairIsLocallyRupert`, with the same normals `f i`, `g i`, `h` and the same coordinates `a i j`: The tip is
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
`q 1`. Next to the view `d = q 0 - q 1`, or `-d = q 1 - e 0`, the outline is the pentagon `0, e 1, q 2, q 1, e 2`. The three comparisons say that it has one hill (`LeverInAnyDirectionIsLocallyRupert`). -/
def EdgeToTheCapIsLocallyRupert : Prop :=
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

Why: This is a case of `TwoFacesAtAPoleWithAnIntervalIsLocallyRupert`, where the interval is empty. Suppose that the solid is not locally Rupert. Look along the edge, with `P` in front of `A`. The
height of `P` is 0, and we choose the unit such that the height of `A` is `-1`. Next to this view the outline has the corners `B, C, D, E` and one of `P` and `A`, and we can choose which one. In the
view along `W`, the diagonal `P Q` is higher than `A D`, so the direction from `A` to `P` rises. The product is symmetric, so `W` has a height `X ≥ 0` in the view along the edge. If neither of the two
pentagons has one hill, then it follows that `E` is not lower than `A`, and not lower than `D`. But `1 - t` times the first difference of heights plus `t` times the second one is `1 - t - l - k X`,
which is negative. -/
def TwoFacesAtAPoleIsLocallyRupert : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 0 < m → m < 1 → 0 < r → r < 1 → 1 < n + r → 0 < l → 0 < t → 0 < k → 0 < v → 0 ≤ h → 1 < u + v →
    v * l + (1 - u) * t < v → (1 - v) * l + u * t < u → r * h + (1 - n) * v < r → (1 - r) * h + n * v < n → 1 < l + t →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

/-- **Two shadows, a quadrilateral and a pentagon, with an interval.** This is `TwoFacesAtAPoleIsLocallyRupert` without the condition that `E` is beyond the line `A D`. Instead, a function `F` is
positive on an interval: `F X = r (l + k X) + (1 - t) ((1 - n) X - m)`, for all `X` with `0 ≤ X ≤ m` and `l + t + k X ≤ 1`. If `1 < l + t`, there is no such `X`. Otherwise it is the interval from `0`
to the smaller one of `m` and `(1 - t - l) / k`. The function is affine, so it is enough that it is positive at the two ends (`TwoFaces.locallyRupert_of_ends` in
`MinimalityExtra/TwoFacesAtAPole.lean`).

Why: Take the heights in the view along the edge from `A` to `P`, as in `TwoFacesAtAPoleIsLocallyRupert`: `A` has the height `-1`, `P` has the height 0, and `W` has a height `X ≥ 0`. Let `y` be the
height of `D`. If `y ≥ 0`, then the pentagon with `A` has one hill: only `B, C` or only `C, D` can be peaks. If `y < 0`, then `C` is higher than `D`, and `E` is lower than `P`. One of the two
pentagons has one hill, except if `B` is not higher than `P` and `C`, and `E` is not lower than `A` and `D`. Then `X ≤ m`. The sum `(1 - t) (E - A) + t (E - D)` of differences of heights is `1 - t - l
- k X`, so this is not negative. And `r (D - E) + (1 - t) (B - C)` is `F X`, since `y` cancels. The first expression is not positive, but `F X` is. -/
def TwoFacesAtAPoleWithAnIntervalIsLocallyRupert : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 0 < m → m < 1 → 0 < r → r < 1 → 1 < n + r → 0 < l → 0 < t → 0 < k → 0 < v → 0 ≤ h → 1 < u + v →
    v * l + (1 - u) * t < v → (1 - v) * l + u * t < u → r * h + (1 - n) * v < r → (1 - r) * h + n * v < n →
    (∀ X, 0 ≤ X → X ≤ m → l + t + k * X ≤ 1 → 0 < r * (l + k * X) + (1 - t) * ((1 - n) * X - m)) →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

/-- **A large box of pentagonal bipyramids that are locally Rupert.** The nine numbers of `twoFacesAtAPole` vary independently in wide intervals, `k` is any positive number, and the lengths and angles
of `A`, `D`, `W` are arbitrary. If `0 < h`, the solids are pentagonal bipyramids with the poles `P`, `Q` and the ring `A, B, C, D, E`: The faces are the ten triangles of a pole and two neighbors in
the ring. (This explains what the solids are. It is not used, and it is not a part of the statement.)

Why: `E` is closer to `P` than `Q` in both coordinates of the shadow along `W`: `l < u` and `t < v`. So it is inside the quadrilateral. Also `1 < l + t`. The other conditions of
`TwoFacesAtAPoleIsLocallyRupert` follow from the bounds. -/
def BoxOfPentagonalBipyramidsIsLocallyRupert : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 13 / 20 ≤ m → m < 1 → 13 / 20 ≤ r → r < 1 → 3 / 4 ≤ n → n ≤ 3 / 2 →
    7 / 10 ≤ u → u ≤ 9 / 10 → 7 / 10 ≤ v → v ≤ 9 / 10 → 0 ≤ h → h < 1 / 5 → 1 / 2 < l → l < 7 / 10 → 1 / 2 < t → t < 7 / 10 → 0 < k →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

end TwoFacesAtAPole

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
def QuadrilateralAtAnEdgeWithARowIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a r : ℝ³) (c : Fin 4 → Fin n), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (segment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 3)}).Nonempty →
    r ∈ closure {u | RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0))} →
    det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 0)) * det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) r < 0 →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

/-- The heights of two pentagons `p, b, c, d, e` and `q, b, c, d, e` that differ in one corner, `p < q`. In each of these four cases, and only then, neither pentagon has one hill (`EdgeRow.twoHills_iff` in
`MinimalityExtra/AnEdgeAndOneMoreView.lean`):
* `b` and `e` are not above `p`, and `c` or `d` is a highest one of `b, c, d, e`, with the chain falling to both sides,
* `b` and `e` are not below `q`, and `c` or `d` is a lowest one of `b, c, d, e`, with the chain rising to both sides,
* `c` is not above `b` and `d`, `e` is not above `d`, and `b` is not below `q`, or `e` is not above `p`, or `b` is not below `p` and `e` is not above `q`,
* the mirror image of the third case. -/
def TwoHillsAtAnEdge (p q b c d e : ℝ) : Prop :=
  (b ≤ p ∧ e ≤ p ∧ (b ≤ c ∧ d ≤ c ∧ e ≤ d ∨ e ≤ d ∧ c ≤ d ∧ b ≤ c)) ∨ (q ≤ b ∧ q ≤ e ∧ (c ≤ b ∧ c ≤ d ∧ d ≤ e ∨ d ≤ e ∧ d ≤ c ∧ c ≤ b)) ∨
  (c ≤ b ∧ c ≤ d ∧ e ≤ d ∧ (q ≤ b ∨ e ≤ p ∨ p ≤ b ∧ e ≤ q)) ∨ (d ≤ e ∧ d ≤ c ∧ b ≤ c ∧ (q ≤ e ∨ b ≤ p ∨ p ≤ e ∧ b ≤ q))

/-- **A pentagon shadow along an edge.** Look along the edge from `p = x (c 0)` to `a`, such that `a` hides `p`. The shadow is a convex pentagon `p, B, C, D, E` (the corners `x (c i)`), and all other points are
strictly inside. Call a linear function `m` admissible if it is positive at the direction from `p` to `a`, and at all views in which this direction rises. If no admissible `m` has values as in `TwoHillsAtAnEdge`, then
the solid is locally Rupert, for all lengths and angles. The number of points is arbitrary. This contains `TwoFacesAtAPoleWithAnIntervalIsLocallyRupert` (`EdgeRow.twoFaces_of_pentagon`).

Why: Next to this view the outline is one of two pentagons, with the corner `p` or the corner `a`. If neither has one hill, the heights are in one of the four cases. The rest is `LeverInAnyDirectionIsLocallyRupert`. -/
def PentagonAtAnEdgeIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a : ℝ³) (c : Fin 5 → Fin n), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (∀ m : ℝ³, 0 < ⟪m, a - x (c 0)⟫ → (∀ u, RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0)) → 0 < ⟪m, u⟫) →
      ¬ TwoHillsAtAnEdge ⟪m, x (c 0)⟫ ⟪m, a⟫ ⟪m, x (c 1)⟫ ⟪m, x (c 2)⟫ ⟪m, x (c 3)⟫ ⟪m, x (c 4)⟫) →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

/-- **A pentagon shadow along an edge, and one more view.** The edge from `p` to `a` and the shadow `p, B, C, D, E` are as in `PentagonAtAnEdgeIsLocallyRupert`. Suppose:
* The planes `B C E` and `B D E` separate `p` and `a`.
* The lines `B C` and `E D`, prolonged beyond `C` and `D`, cross in the shadow, and there `E D` is in front of `B C`. (This is the equation with `f`, `g`, `h`. If `0 < g`, divide by `g`.)
* There is a view `r` in which the direction from `p` to `a` rises, or a limit `r` of such views. Going from `C` in the direction `r`, we stay in the shadow between the prolonged sides `B C` and `D C`, and the edge
  and `r` cross the plane `B C D` in opposite directions. (This is the equation with `s`, `k`, `l`.)

Then the solid is locally Rupert, for all lengths and angles.

Why: We exclude the four cases of `TwoHillsAtAnEdge`. If `B` and `E` are not above `p`, then they are below the point where the plane `B C E` meets the edge. The segment from this point to `C` meets the segment
`B E`, so `C` is lower than `B` or `E`. It is the same for `D`, and also if `B` and `E` are not below `a`. So the first two cases are impossible. In the last case all terms on the right side of the equation with `f`, `g`,
`h` have heights `≥ 0`, but `p - a` has a negative height. In the third case it is the same for the equation with `s`, `k`, `l`: The direction from `p` to `a` rises in the view `r`, so `r` has a height `≥ 0`. -/
def PentagonAtAnEdgeWithARowIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a r : ℝ³) (c : Fin 5 → Fin n) (f g h s k l : ℝ), Function.Injective c → HasOutline x (a - x (c 0)) c →
    (openSegment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 4)}).Nonempty → (openSegment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 3), x (c 4)}).Nonempty →
    0 ≤ f → 0 ≤ g → 0 ≤ h → x (c 0) - a = f • (x (c 2) - x (c 1)) + g • (x (c 2) - x (c 3)) + h • (x (c 4) - x (c 3)) →
    r ∈ closure {u | RisesInView (Fin.cons a x : Fin (n + 1) → ℝ³) u (a - x (c 0))} →
    0 ≤ s → 0 ≤ k → 0 ≤ l → x (c 0) - a = s • r + k • (x (c 1) - x (c 2)) + l • (x (c 3) - x (c 2)) →
    IsLocallyRupert (Finset.univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))

end AnEdgeAndOneMoreView

-- At the end of the section `AffineImagesOfTheFamily`, or in a new section:

section FreePentagon

open scoped RealInnerProductSpace

/-- **A free view whose shadow is a pentagon.** In the direction `u` the shadow of the solid is a pentagon with the corners `r 0`, …, `r 4`, in counterclockwise order, and all other points are strictly inside. The solid can have any number of points. Suppose that
* the corners `r 2`, `r 3`, `r 4` have increasing distances from the line through `r 0` and `r 1`,
* the lowest corner is `r 0`, and the second lowest one is `r 4`,
* the angle at `r 0` between the directions to `r 1` and `r 4` is at least 90 degrees (in space, not on the screen).
Then the solid is locally Rupert. The three other corners can have their heights in any order, so there can be two hills.

Why: Tilt the solid so that all points move along the side from `r 1` to `r 0`, in proportion to their height, and add a translation back that stops `r 4`. Then `r 1`, `r 2`, `r 3` move to the inside and `r 0` moves along its side. Now turn the picture
slowly, and correct the translation so that `r 4` stays on its side to `r 0`. On the screen the angle at `r 0` is larger than 90 degrees, also if it is 90 degrees in space, because `r 1` and `r 4` are both higher than `r 0`. So `r 4` moves to the inner side of
the line to `r 3`. A much smaller translation moves `r 0` and `r 4` away from the last two sides. -/
def FreePentagonIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (r : ZMod 5 → ℝ³), (∀ i, r i ∈ V) →
    (∀ i, ∀ x ∈ V, x ≠ r i → x ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (x - r i) u) →
    0 < det3 (r 1 - r 0) (r 2 - r 0) u → det3 (r 1 - r 0) (r 2 - r 0) u < det3 (r 1 - r 0) (r 3 - r 0) u → det3 (r 1 - r 0) (r 3 - r 0) u < det3 (r 1 - r 0) (r 4 - r 0) u →
    ⟪r 0, u⟫ < ⟪r 4, u⟫ → ⟪r 4, u⟫ < ⟪r 1, u⟫ → ⟪r 4, u⟫ < ⟪r 2, u⟫ → ⟪r 4, u⟫ < ⟪r 3, u⟫ → ⟪r 1 - r 0, r 4 - r 0⟫ ≤ 0 → IsLocallyRupert V

end FreePentagon

section TwoParallelTriangles

open scoped RealInnerProductSpace

/-- A tip `0`, a triangle `p 0`, `p 1`, `p 2`, and a second triangle that is parallel to the first one, reversed, and smaller by the factor `m`: its vertices are `H - m p i` with `H = h 0 p 0 + h 1 p 1 + h 2 p 2`.
The solids `0`, `p i`, `(z, x, x)`, `(x, z, x)`, `(x, x, z)` of `AffineImageOfSeptopertFamilyIsRupertOrSymmetric` are the case `h 0 = h 1 = h 2 = x`, `m = x - z`. -/
noncomputable def twoParallelTriangles (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ) : Finset ℝ³ :=
  {0, p 0, p 1, p 2, (h 0 - m) • p 0 + h 1 • p 1 + h 2 • p 2, h 0 • p 0 + (h 1 - m) • p 1 + h 2 • p 2, h 0 • p 0 + h 1 • p 1 + (h 2 - m) • p 2}

/-- **Two parallel triangles and a tip: a reflection.** Suppose that `p 0 - p 1` is perpendicular to `p 2`, and that `p 1` is not shorter than `p 0`. If the coefficient `h 0` is not much larger than `h 1`, precisely
if `(h 0 - h 1) ‖p 1 - p 0‖² ≤ (h 0 + h 1 - m) (‖p 1‖² - ‖p 0‖²)`, then the solid is Rupert. The only exception is `‖p 0‖ = ‖p 1‖`, `h 0 = h 1`: Then the solid may have a mirror that exchanges `p 0` and `p 1`.

The lengths can be very different, and the angles at the tip can be acute or obtuse.

Why: If `m < 1 / 2`, there is a view between `p 0`, `p 1`, `p 2` with a triangular shadow. Otherwise reflect the solid in the plane through `0` and `p 2` that is perpendicular to `p 1 - p 0`. The images of `p 0` and `p 1` are on
the line through `p 0` and `p 1`. Look nearly along the direction where the image of `p 1` is seen at the tip. Then the copy fits. The contacts are `0`, `p 2`, and in the two cases of equality one more vertex
(`CopyWithContactsInATriangleIsRupert`). -/
def TwoParallelTrianglesReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i) → h 0 < 1 → h 2 < 1 →
    ⟪p 0, p 2⟫ = ⟪p 1, p 2⟫ → ‖p 0‖ ≤ ‖p 1‖ → (‖p 0‖ ≠ ‖p 1‖ ∨ h 0 ≠ h 1) →
    (h 0 - h 1) * ‖p 1 - p 0‖ ^ 2 ≤ (h 0 + h 1 - m) * (‖p 1‖ ^ 2 - ‖p 0‖ ^ 2) → IsRupert (twoParallelTriangles p h m)

/-- **Two parallel triangles and a tip: necessary conditions.** If such a solid is not Rupert, then the second triangle is at least half as large as the first one, and the three products `⟪p i, p j⟫` are equal and not positive.
The lengths of the `p i` can be different.

Why: If one of these conditions fails, then there is a view with a triangular shadow, or a view with one hill: along an edge at the tip, or along the parallel edges of the two triangles. -/
def TwoParallelTrianglesNopertHasEqualProducts : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) →
    ¬ IsRupert (twoParallelTriangles p h m) → 1 / 2 ≤ m ∧ ⟪p 0, p 1⟫ ≤ 0 ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- **Two parallel triangles and a tip: the tip is straight above the center.** If such a solid is not Rupert, then the vector `H = h 0 p 0 + h 1 p 1 + h 2 p 2` from the tip toward the center of the similarity of the two triangles is perpendicular to their planes.
By `TwoParallelTrianglesNopertHasEqualProducts` it goes through the orthocenter of the first triangle. So the lengths of the `p i` are determined by the coefficients, up to one number.

Why: Look next to the direction from `p i` to `p j`, so that the outline is `0`, `p j`, `H - m p k`, `H - m p i`, `p k`. If `⟪H, p i⟫ < ⟪H, p j⟫`, then `FreePentagonIsLocallyRupert` applies. -/
def TwoParallelTrianglesNopertHasTipAboveCenter : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 →
    ¬ IsRupert (twoParallelTriangles p h m) → ∀ i j : Fin 3, ⟪h 0 • p 0 + h 1 • p 1 + h 2 • p 2, p i - p j⟫ = 0

/-- **Two parallel triangles and a tip: three families of inequalities.** Suppose that such a solid is not Rupert. By `TwoParallelTrianglesNopertHasEqualProducts` the products `⟪p i, p j⟫` have one value `-t`.
Write `W i = ‖p i‖² + t` and `R = h 0 + h 1 + h 2 - m - 1`. Then the three inequalities hold for all orders `i`, `j`, `k` of the three indices. The coefficients and the lengths are arbitrary.

Why: Each inequality comes from one direction. If the inequality fails, then there is a view with one hill close to this direction.
The first one: along `(h i + m - 1) p i + (h j - m) p j + (h k - m) p k`. The outline has the four vertices `p i`, `p j`, `H - m p i`, `p k`, and the diagonal from `p i` is in front of the other one.
The second one: along `W j p i + W i p j`, where `p i` and `p j` have the same depth. The first inequality gives the outline with five vertices.
The third one: from `p k` to `H - m p j`. These two vertices are at the same place in the picture, and a small tilt hides `p k`. -/
def TwoParallelTrianglesNopertInequalities : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m t : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 → t = -⟪p 0, p 1⟫ →
    ¬ IsRupert (twoParallelTriangles p h m) → ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    (h j - m) * (‖p j‖ ^ 2 + t) ≤ (h i + m - 1) * (‖p i‖ ^ 2 + t) ∧
    t * (h 0 + h 1 + h 2 - m - 1) * ((‖p i‖ ^ 2 + t) + (‖p j‖ ^ 2 + t)) ≤ (h i + h j - m - 1) * ((‖p i‖ ^ 2 + t) * (‖p j‖ ^ 2 + t)) ∧
    h i * (h i - m) * (‖p i‖ ^ 2 + t) ≤ (1 - h j) * (h j - m) * (‖p j‖ ^ 2 + t) + h k * (1 - h k) * (‖p k‖ ^ 2 + t) + t * (h 0 + h 1 + h 2 - m - 1) ^ 2

/-- **Uniqueness of the family of the Septopert among all solids with two parallel triangles and a tip.** There is no bound for the coefficients, the lengths, or the angles. If the solid is not Rupert, then it is in the
family of the Septopert: the three `h i` are equal, and the three vectors have the same length and the same angles.

Why: By `TwoParallelTrianglesNopertHasEqualProducts` and `TwoParallelTrianglesNopertInequalities` there are many inequalities between the coefficients and the lengths. By `TwoParallelTrianglesReflectionIsRupert` the longer
of two vectors has the smaller coefficient. Suppose that the `h i` are not all equal. If one of the `h i - m` is small, then two sides of a copy slide along two sides of the solid. Otherwise take the shortest vector `p i`
and the longest vector `p j`. By `TwoParallelTrianglesNopertHasTipAboveCenter` the lengths are determined by the coefficients, up to one number, and `ChordAndTwoVerticesIsRupert` applies to the chord from `p i` to `p j`. -/
def TwoParallelTrianglesAreRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 →
    ¬ IsRupert (twoParallelTriangles p h m) →
    (h 0 = h 1 ∧ h 1 = h 2) ∧ (‖p 0‖ = ‖p 1‖ ∧ ‖p 1‖ = ‖p 2‖) ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- A tip `0`, a triangle `p 0`, `p 1`, `p 2`, and three more points `∑ j, q i j • p j`. -/
noncomputable def tipAndTwoTriangles (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Finset ℝ³ := {0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j

/-- Conditions for the coefficients of the second triangle in `tipAndTwoTriangles`. Write `A i = ∑ j, q i j • p j`. The coefficients are positive, and in each column the diagonal one is the smallest:
Among the three `A l`, the point `A i` is the closest one to the face `0`, `p j`, `p k`. This gives the face `p j`, `p k`, `A i`. The row sums are equal and larger than `1`: The planes of the two triangles are parallel, and the second one is farther from the tip.
By the last inequality, the plane through `p i`, `A j`, `A k` meets the rays from `0` through `p j` and `p k`.

The solids `twoParallelTriangles p h m` with `0 < m < h i < 1` and `1 + m < h 0 + h 1 + h 2` satisfy these conditions. The second triangle can be distorted: No side has to be parallel to a side of the first triangle. -/
def TwoTrianglesInParallelPlanes (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < q i i) ∧ (∀ i j, i ≠ j → q j j < q i j) ∧ 1 < ∑ j, q 0 j ∧ (∀ i j, ∑ l, q i l = ∑ l, q j l) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i)

/-- **A tip and two triangles in parallel planes: three inequalities.** The side from `A j` to `A i` of the second triangle is parallel to `p i - p j` exactly if `q i k = q j k`. Suppose that `q j k ≤ q i k`. Let `N = ∑ m, n m • p m` be the vector
that has the inner product `1` with all three `p l`. It is perpendicular to the planes of the two triangles. If the solid is not locally Rupert, then the three inequalities hold. The lengths and the angles are arbitrary.
The two inequalities `q i i * q k j < q i j * q k i` and `q j j * q k i < q j i * q k j` say that along `p k` the points `A i`, `A k`, `A j` are seen from the tip in this order. If `q i k = q j k`, then `p i - p j` is perpendicular to `p k`.

Why: The first two inequalities come from the views along `p i - p j` and along the side from `A i` to `A j`: If `p k` is lower than the tip there, then a small tilt gives one hill (`OneHillNextToAViewIsLocallyRupert`). So
there is a direction between these two in which `p k` is as high as the tip. Tilt this view a little, so that `p k` is higher than the tip. The outline is `0`, `p j`, `A k`, `A i`, `p k`. If `A k` is higher than `p k`, then `A i` is higher, too,
and `FreePentagonIsLocallyRupert` applies. The third inequality says that `A k` is not higher. -/
def TipAndTwoParallelPlanesInequalities : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q k i < q j i * q k j → q j k ≤ q i k → (∀ l, ⟪∑ m, n m • p m, p l⟫ = 1) → ¬ IsLocallyRupert (tipAndTwoTriangles p q) →
    0 ≤ ⟪p i, p k⟫ - ⟪p j, p k⟫ ∧ (⟪p i, p k⟫ - ⟪p j, p k⟫) * (q j i - q i i) ≤ (q i k - q j k) * (‖p k‖ ^ 2 - ⟪p j, p k⟫) ∧ q k j * n i ≤ q k i * n j

/-- **A tip and two triangles in parallel planes: the second triangle is turned in one sense.** Take the indices in the cyclic order `i`, `j`, `k`, and suppose that the three differences `q i k - q j k`, `q j i - q k i`, `q k j - q i j` are not negative.
They can have any size, and the lengths and the angles are arbitrary. If the solid is not locally Rupert, then the three differences are zero, so the solid is one of the `twoParallelTriangles`.

Why: By the first inequality of `TipAndTwoParallelPlanesInequalities` the products satisfy `⟪p j, p k⟫ ≤ ⟪p i, p k⟫`, `⟪p k, p i⟫ ≤ ⟪p j, p i⟫`, and `⟪p i, p j⟫ ≤ ⟪p k, p j⟫`, so they are equal. Now multiply the third inequality for the three pairs.
The lengths cancel, and `q k j * q i k * q j i ≤ q k i * q i j * q j k` remains. But each factor on the left is at least as large as one on the right. -/
def TipAndTurnedTriangleIsLocallyRupertOrParallel : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q i k < q j k * q i j → q k k * q j i < q k i * q j k → q j k ≤ q i k → q k i ≤ q j i → q i j ≤ q k j →
    ¬ IsLocallyRupert (tipAndTwoTriangles p q) → q j k = q i k ∧ q k i = q j i ∧ q i j = q k j

/-- **A tip and two triangles in parallel planes: uniqueness of the family of the Septopert, if the second triangle is turned in one sense.** The hypotheses are those of `TipAndTurnedTriangleIsLocallyRupertOrParallel`. If the solid is not Rupert,
then it is in the family of the Septopert.

Why: By `TipAndTurnedTriangleIsLocallyRupertOrParallel` the sides of the two triangles are parallel, and `TwoParallelTrianglesAreRupertOrSymmetric` applies. -/
def TipAndTurnedTriangleIsRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q i k < q j k * q i j → q k k * q j i < q k i * q j k → q j k ≤ q i k → q k i ≤ q j i → q i j ≤ q k j →
    ¬ IsRupert (tipAndTwoTriangles p q) →
    (∃ x z, ∀ l m, q l m = if l = m then z else x) ∧ (‖p i‖ = ‖p j‖ ∧ ‖p j‖ = ‖p k‖) ∧ ⟪p i, p j⟫ = ⟪p j, p k⟫ ∧ ⟪p j, p k⟫ = ⟪p i, p k⟫

/-- **A tip and two parallel triangles of any shape: a reflection with the contacts `p 0`, `p 1`, `p 2`.** Write `A i = ∑ j, q i j • p j`. The second triangle `A 0`, `A 1`, `A 2` can be distorted, but its plane is parallel to the plane of the `p i`: The row sums of `q`
have one value `1 + R`. In each column the diagonal coefficient is the smallest one. Suppose that `p i` and `p j` have the same distance from `p k`. The lengths of `p i` and `p j` can be different. If the last two
inequalities hold, then the solid is Rupert.

For `0 ≤ X` the two inequalities imply `X < Y`, that is `q i i < q j j + R ν`. So `A j` is farther from the side opposite `p j` than `A i` from the side opposite `p i`, with a correction for the place of the tip. The smaller `X` is, the weaker are the two inequalities.

Why: If `X < 0`, then the diagonal coefficients are large, and there is a view between the three `p i` whose shadow is the triangle `p 0`, `p 1`, `p 2`. Otherwise reflect the solid in the plane through `p k` and the middle of `p i` and `p j`
that is perpendicular to `p j - p i`. This exchanges `p i` and `p j`, and moves the tip by `ν (p j - p i)`. Take the view where the images of `A i` and `A k` are just inside the triangle of the `p i`, next to the side opposite `p j`
and to the side opposite `p k`. Then the tip is hidden, `A i` sticks out over the side from `p j` to `p k` by `Y`, and the image of `A j` sticks out by `X`. The two inequalities say that it is in the triangle `p j`, `p k`, `A i`.
The contacts are the three `p i` (`CopyWithContactsInATriangleIsRupert`). -/
def TipAndTwoTrianglesFaceReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R ν X Y : ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p →
    (∀ l, ∑ m, q l m = 1 + R) → (∀ l, 0 < q l l) → (∀ l m, l ≠ m → q m m < q l m) → q i k < 1 + q k k → q k i < 1 + q i i →
    ‖p i - p k‖ = ‖p j - p k‖ → ν * ‖p j - p i‖ ^ 2 = ‖p j‖ ^ 2 - ‖p i‖ ^ 2 →
    X = R - (q 0 0 + q 1 1 + q 2 2) → Y = X + q j j - q i i + R * ν →
    X * (q i j - q i i + R * ν) < Y * (q j i - q i i) → X * (q i k - q k k) < Y * (q j k - q k k) → IsRupert (tipAndTwoTriangles p q)

/-- **A tip and two triangles: a reflection with the contacts `0`, `p j`, `p k`.** Suppose that `p i` and `p j` have the same length and the same product with `p k`. Write `A l = ∑ m, q l m • p m`. Seen along `p i`, the solid has the corners
`0`, `p j`, `A i`, `p k`. In the coordinates `p j`, `p k` of the screen, `A i` is at `(q i j, q i k)`. Reflect the solid so that `p i` and `p j` are exchanged. The image of `A l` is at `(q l i, q l k)`. If these three points are strictly inside the
quadrilateral, then the solid is Rupert. The two triangles can be in any planes. For `l = i` the condition only says `q i i < q i j` and `q i k < 1`.

Why: Tilt the view a little, so that the image of `p j`, which is hidden behind the tip, moves into the interior. The contacts are `0`, `p j`, `p k` (`CopyWithContactsInATriangleIsRupert`). -/
def TipAndTwoTrianglesEdgeReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → ‖p i‖ = ‖p j‖ → ⟪p i, p k⟫ = ⟪p j, p k⟫ → 0 < q i j →
    (∀ l, 0 < q l i ∧ 0 < q l k ∧ q l k * (1 - q i j) < q i k * (1 - q l i) ∧ q l i * (1 - q i k) < q i j * (1 - q l k)) → IsRupert (tipAndTwoTriangles p q)

/-- **A symmetric tip and two parallel triangles, with equal column sums.** The three `p i` have the same length and the same angles. The row sums of `q` are equal, so that the two triangles are parallel, and the column sums are equal too.
The other conditions hold for the solids of the family of the Septopert, and for all solids close to them: `0 < q i i < q i j < 1`, and seen along `p j`, the vertex `∑ m, q k m • p m` is strictly inside the quadrilateral `0`, `p i`, `∑ m, q j m • p m`, `p k`.
If such a solid is not Rupert, then it is in the family of the Septopert, or the second triangle is turned in one sense: the three differences `q i (i + 1) - q (i + 1) i` have one sign and the three differences
`q i (i + 2) - q (i + 1) (i + 2)` have the other one. The second case is not excluded here.

Why: Since the row sums and the column sums are equal, the three differences `q i (i + 1) - q (i + 1) i` are equal. If one of the differences `q i (i + 2) - q (i + 1) (i + 2)` has the same sign, or if one of the two numbers is zero and the other one is not, then
`TipAndTwoTrianglesEdgeReflectionIsRupert` applies to `i`, `i + 1` or to `i + 1`, `i`: One of the two quadrilaterals contains the other one. If all differences are zero, then the solid is symmetric. -/
def TipAndTwoTrianglesWithEqualSumsAreRupertOrSymmetricOrTurned : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ p → (∀ i j, ‖p i‖ = ‖p j‖) → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪p i, p k⟫ = ⟪p j, p k⟫) →
    (∀ i, 0 < q i i) → (∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q k i * (1 - q j k) < q j i * (1 - q k k)) →
    (∀ i j, ∑ l, q i l = ∑ l, q j l) → (∀ i j, ∑ l, q l i = ∑ l, q l j) → ¬ IsRupert (tipAndTwoTriangles p q) →
    (∃ x z, ∀ i j, q i j = if i = j then z else x) ∨ (∀ i, q (i + 1) i < q i (i + 1) ∧ q i (i + 2) < q (i + 1) (i + 2)) ∨
      ∀ i, q i (i + 1) < q (i + 1) i ∧ q (i + 1) (i + 2) < q i (i + 2)

/-- **A symmetric tip and two parallel triangles, with equal column sums: uniqueness.** The hypotheses are those of `TipAndTwoTrianglesWithEqualSumsAreRupertOrSymmetricOrTurned`, and two more: The row sums are larger than `1`, and
`q i i * q k j < q i j * q k i`, that is, along `p k` the points `∑ m, q i m • p m` and `∑ m, q k m • p m` are seen from the tip in the same order as for the solids of the family. If the solid is not Rupert, then it is in the family of the Septopert.

Why: `TipAndTwoTrianglesWithEqualSumsAreRupertOrSymmetricOrTurned` leaves the case that the second triangle is turned in one sense. This case is `TipAndTurnedTriangleIsLocallyRupertOrParallel`. -/
def TipAndTwoTrianglesWithEqualSumsAreRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ p → (∀ i j, ‖p i‖ = ‖p j‖) → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪p i, p k⟫ = ⟪p j, p k⟫) →
    (∀ i, 0 < q i i) → (∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1) → 1 < ∑ j, q 0 j →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q k i * (1 - q j k) < q j i * (1 - q k k) ∧ q i i * q k j < q i j * q k i) →
    (∀ i j, ∑ l, q i l = ∑ l, q j l) → (∀ i j, ∑ l, q l i = ∑ l, q l j) → ¬ IsRupert (tipAndTwoTriangles p q) → ∃ x z, ∀ i j, q i j = if i = j then z else x

/-- **A tip and two triangles: a passage with the contacts `p k` and `A k`.** The solid has the vertices `0`, `p l` and `A l = ∑ m, q l m • p m`. The planes of the two triangles can be tilted, and the lengths, the angles and the coefficients are arbitrary.
Let `F` be the vector from the middle of the chord `p i p j` to `p k`, and `H` the vector from `p k` to `A k`. Suppose that `p i - p j` is not perpendicular to both `F` and `H`. Take the direction `u = (1 + r) F + H` whose products with `F` and `H` are
proportional to those of `p i - p j`. This is a linear equation for `r`. If `0 < r`, and if `0`, `A i` and `A j` satisfy the last two inequalities, then the solid is Rupert. For `0` take `X = 0`, for `A i` take `X = q i`, for `A j` take `X = q j`.

Why: Look along `u`. The four vertices `p i`, `p k`, `p j`, `A k` are the corners of a quadrilateral, and its diagonals meet in the middle of the chord. The inequalities say that the other three vertices are strictly inside. Reflect the solid in the
plane through this middle, `p k` and `A k`, and tilt the view a little: This is `ChordAndTwoVerticesIsRupert`, written in the coordinates of the basis `p i`, `p j`, `p k`. -/
def TipAndTwoTrianglesChordIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ) (F H u : ℝ³), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → ∑ m, q k m ≠ 1 →
    F = p k - (1 / 2 : ℝ) • (p i + p j) → H = ∑ m, q k m • p m - p k → u = (1 + r) • F + H → (⟪p i - p j, F⟫ ≠ 0 ∨ ⟪p i - p j, H⟫ ≠ 0) → ⟪u, F⟫ * ⟪p i - p j, H⟫ = ⟪u, H⟫ * ⟪p i - p j, F⟫ → 0 < r →
    (∀ (X : Fin 3 → ℝ) (m : ℝ), X = 0 ∨ X = q i ∨ X = q j → m * (∑ l, q k l - 1) = ∑ l, X l - 1 →
      -r * (1 - |X i - X j - m * (q k i - q k j)|) < X k - m * (q k k + r) ∧ X k - m * (q k k + r) < 1 - |X i - X j - m * (q k i - q k j)|) → IsRupert (tipAndTwoTriangles p q)

/-- **A tip and two triangles with weighted coefficients.** Suppose that the three products `⟪p i, p j⟫` have one value `-t`, and write `W l = ‖p l‖² + t`. Suppose that the two coefficients of `A l = ∑ m, q l m • p m` outside the diagonal are inversely
proportional to the weights `W`. Then each `A l` is in the plane of `p l` and the normal vector of the plane of the `p i`. The second triangle can be distorted and tilted, and the lengths can be different.
Let `σ` and `τ` be any two numbers for which the inequalities hold. For the Septopert one can take `σ = 3 / 7` and `τ = 4 / 5`.

If the solid is not Rupert, then the three `p i` have the same length and the six coefficients outside the diagonal are equal. This alone is not the full symmetry of the Septopert: The three coefficients `q l l` can still be different, and then
the plane of the second triangle is tilted. The theorem does not say whether such a tilted solid is Rupert. If the planes of the two triangles are parallel, then the `q l l` are equal, too, and the solid is in the family of the Septopert.

Why: If `W i ≠ W j`, take the chord from `p i` to `p j` in `TipAndTwoTrianglesChordIsRupert`. This chord is perpendicular to `p k`, and by the weights also to `A k`. So the view is perpendicular to `A k - p k`, and there is a simple formula for `r`. The
inequalities with `σ` and `τ` say that this view is not too high and not too low. If all `W` are equal, then the exchange of `p i` and `p j` is a reflection of the first triangle and the tip. If the coefficients of `A i` are larger than those of `A j` and
not smaller than those of `A k`, then `TipAndTwoTrianglesEdgeReflectionIsRupert` applies. -/
def TipAndTwoWeightedTrianglesAreRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W R : Fin 3 → ℝ) (t σ τ : ℝ), LinearIndependent ℝ p → (∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) → (∀ l, R l = ∑ m, q l m - 1) → (∀ l, 0 < R l) → (∀ l, 0 < q l l) → (∀ l m, l ≠ m → q l l < q l m ∧ q m m < q l m ∧ q l m < 1) →
    τ ≤ 1 → (∀ l m, l ≠ m → τ * R l ≤ q l m) → (∀ l, (1 - σ) * R l ≤ 2 * q l l ∧ q l l ≤ σ * R l) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i ≠ W j → (σ * R k + |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k) < R k * (q k i * W i - t * R k) ∧
      R k * (q k i * W i - t * R k) < (τ * R k - |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k)) → ¬ IsRupert (tipAndTwoTriangles p q) →
    (∀ i j, ‖p i‖ = ‖p j‖) ∧ (∃ x, ∀ i j, i ≠ j → q i j = x) ∧ ((∀ i j, ∑ l, q i l = ∑ l, q j l) → ∃ x z, ∀ i j, q i j = if i = j then z else x)

/-- **A tip and two triangles with weighted coefficients, near the Septopert.** The products and the coefficients are as in `TipAndTwoWeightedTrianglesAreRupertOrSymmetric`. Let the coefficients be close to those of the Septopert, which has `2 / 7` on the
diagonal and `11 / 14` outside. The angles at the tip can be a little acute or obtuse. If the solid is not Rupert, then the three `p i` have the same length and the six coefficients outside the diagonal are equal. If the planes of the two triangles are parallel,
then the solid is in the family of the Septopert. If they are not parallel, then the three coefficients on the diagonal can be different, and the theorem does not say whether the solid is Rupert.

Why: The inequalities of `TipAndTwoWeightedTrianglesAreRupertOrSymmetric` hold with `σ = 3 / 7` and `τ = 4 / 5`. -/
def TipAndTwoWeightedTrianglesNearSeptopertAreRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (t : ℝ), LinearIndependent ℝ p → (∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) → (∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100) → (∀ l m, l ≠ m → 77 / 100 ≤ q l m ∧ q l m ≤ 81 / 100) → (∀ l, |t| ≤ W l / 20) →
    ¬ IsRupert (tipAndTwoTriangles p q) →
    (∀ i j, ‖p i‖ = ‖p j‖) ∧ (∃ x, ∀ i j, i ≠ j → q i j = x) ∧ ((∀ i j, ∑ l, q i l = ∑ l, q j l) → ∃ x z, ∀ i j, q i j = if i = j then z else x)

/-- **A tip and two triangles near the Septopert, with different lengths and small errors.** The products `⟪p l, p m⟫` are only nearly equal to `-t`, and the coefficients of one vertex `A k = ∑ m, q k m • p m` are only nearly weighted. The errors are at most
`e / 10000`. The other two vertices have any coefficients in the given bounds, and the planes of the two triangles can be tilted. If the weights `W i` and `W j` differ by at least `e / 125`, then the solid is Rupert.

Why: `TipAndTwoTrianglesChordIsRupert` applies to the chord from `p i` to `p j`. The product of `p i - p j` with `A k - p k` is less than a tenth of the product with the vector from the middle of the chord to `p k`. So the view changes only a little. -/
def TipAndTwoTrianglesOfDifferentLengthsAreRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (t e : ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ l, 99 / 100 ≤ W l ∧ W l ≤ 101 / 100) → 0 ≤ t → t ≤ 7 / 200 → (∀ l, 53 / 200 ≤ q l l ∧ q l l ≤ 3 / 10) → (∀ l m, l ≠ m → 31 / 40 ≤ q l m ∧ q l m ≤ 4 / 5) →
    0 < e → e ≤ 1 → (∀ l m, l ≠ m → |⟪p l, p m⟫ + t| ≤ e / 10000) → |q k i * W i - q k j * W j| ≤ e / 10000 → e / 125 ≤ |W i - W j| → IsRupert (tipAndTwoTriangles p q)

end TwoParallelTriangles

section PiercingPoints

open scoped RealInnerProductSpace

/-- **Three planes at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, the type of the Septopert. The vertices `x 3`, `x 4`, `x 5` are opposite to `x 0`, `x 1`, `x 2`. Only the six faces around the tip are needed.
Take the tip as the origin and the three edges at the tip as the basis: `q i j` are the coordinates of the three vertices away from the tip. `R i` is the height of such a vertex over the plane of `x 0`, `x 1`, `x 2`, if the height of the tip is `-1`.
If the sum of the three numbers `q i i / R i` is larger than `1`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

The meaning: Through the tip, take the plane parallel to the face `x 1`, `x 2`, `x 3`. It cuts the triangle `x 0`, `x 1`, `x 2` in a line parallel to the side `x 1`, `x 2`, and the distance of this line from the side is `q 0 0 / R 0` times the height of
the triangle. The sum is larger than `1` exactly if the three strips between these lines and the sides have a common interior point.

Why: Look from the tip through this common point. The shadow is the triangle `x 0`, `x 1`, `x 2` (`TriangularShadowIsLocallyRupert`). -/
def ThreeStripsAtTheTipIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → 1 < ∑ i, q i i / R i → IsLocallyRupert (Finset.univ.image x)

/-- **Obtuse angles at the tip, and the altitudes of the three faces there.** The solid is as in `ThreeStripsAtTheTipIsLocallyRupert`. The faces `x 0`, `x 4`, `x 5` and `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` each have one vertex next to the tip. Suppose that
the outer normal of each of them has positive products with all three edges from the tip. That is, the plane of the face meets the three rays from the tip through `x 0`, `x 1`, `x 2`. If the solid is not locally Rupert, then
- the three angles at the tip are at least 90 degrees, and
- in the direction of the altitude from the tip in a face at the tip, the two vertices opposite to the ends of its base are not lower than the base. For the face `x 0`, `x 1`, `x 6` the direction `u` is in the plane of the face and perpendicular to
  `x 0 - x 1`, and `x 3` and `x 4` are not lower than `x 0` and `x 1`.

The lengths, the angles and the distance from the family of the Septopert are arbitrary. The tenth face `x 3`, `x 4`, `x 5` is not needed.

Why: For the first part look along an edge at the tip, and tilt the view a little away from the other two. The outline is the tip, `x 1`, `x 3`, `x 2`. If an angle is acute, there is one hill. For the second part, look along `u`: The vertices `x 0` and
`x 1` have the same height. The outline has the corners `x 0`, `x 1`, `x 3`, `x 2`, `x 4`, or `x 3` or `x 4` is hidden. If `x 3` is lower than `x 0`, then a small turn of `u` toward `x 0` makes `x 0` the only peak. If `x 3` or `x 4` is hidden, then
the view at one of the two ends of the range of views with five corners has one hill (`OneHillNextToAViewIsLocallyRupert`). -/
def AltitudesAtTheTipOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) ∧
    ∀ i j, i ≠ j → ∀ (s t : ℝ) (u : ℝ³), u = s • (![x 0, x 1, x 2] i - x 6) + t • (![x 0, x 1, x 2] j - x 6) → ⟪u, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ = 0 →
      0 < ⟪u, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪u, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i⟫

/-- **The piercing points: inequalities without lengths and angles.** The solid is as in `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`, and `q` and `R` are as in `ThreeStripsAtTheTipIsLocallyRupert`. If the solid is not locally Rupert, then the inequalities hold.
So if one of the six sums `q i i + q i j` is less than `1`, then the solid is locally Rupert for all lengths and angles.

The meaning: From the vertex `x 3` go parallel to the edge from `x 2` to the tip, until you are in the plane of `x 0`, `x 1`, `x 2`. The inequality `1 ≤ q 0 0 + q 0 1`, or `q 0 2 / R 0 ≤ 1`, says that you are not on the side of `x 2` of the line through `x 0`
and `x 1`. The six quotients `q i k / R i` are in short intervals up to `1`: The lengths are at most `q i i / R i`, and the sum of these three numbers is at most `1`. The height `R i` over the plane is bounded, too.

Why: By `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`, `x 3` is not lower than `x 0` and `x 1` in the direction of the altitude, and since the angles are not acute, `x 2` is not higher than the tip. The other inequalities say that the faces around the
tip are faces, that the three normals have positive products, and that there is no triangular shadow. -/
def PiercingPointsOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∑ i, q i i / R i ≤ 1 ∧ (∀ i j, i ≠ j → 1 ≤ q i i + q i j) ∧ (∀ i k, i ≠ k → q k k / R k < q i k / R i ∧ 1 - q i i / R i < q i k / R i ∧ q i k / R i ≤ 1) ∧
      ∀ i, 1 / (1 + q i i / R i) ≤ R i ∧ R i < 1 / (1 - q i i / R i)

/-- **The tilt of the plane away from the tip.** The solid is as in `PiercingPointsOfSolidThatIsNotLocallyRupert`. Let `m` be the outer normal of the face `x 3`, `x 4`, `x 5`, with the value `1` on this face if the tip is the origin. The numbers `H i` are the products
of `m` with the edges at the tip. The plane of the face is parallel to the plane of `x 0`, `x 1`, `x 2` exactly if they are equal. If the solid is not locally Rupert, then the sum of two of them is between two bounds. They depend only on the third one and on
`c i = q i i / R i`. The lengths, the angles and the distance from the family of the Septopert are arbitrary.

Why: Take the product of `m` with the coordinates of `x 3`. This gives `1 = c 0 (1 - H 0) + (q 0 1 / R 0) (1 - H 1) + (q 0 2 / R 0) (1 - H 2)`, and by `PiercingPointsOfSolidThatIsNotLocallyRupert` the two quotients are between `1 - c 0` and `1`. -/
def TiltOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c H : Fin 3 → ℝ) (m : ℝ³),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    IsOuterNormal x {3, 4, 5} m → ⟪m, x 3 - x 6⟫ = 1 → (∀ i, H i = ⟪m, ![x 0, x 1, x 2] i - x 6⟫) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 1 - c i * H i / (1 - c i) < H j + H k ∧ H j + H k ≤ 1 + c i * (1 - H i)

/-- **One altitude at the tip, with weaker conditions.** The solid is as in `PiercingPointsOfSolidThatIsNotLocallyRupert`, but the outer normals need not have positive products with the three edges. Take the face `x 0`, `x 1`, `x 6` at the tip. In its plane, let `v` be the
direction parallel to the face `x 1`, `x 2`, `x 3`, and `w` the direction parallel to the face `x 0`, `x 2`, `x 4`, both from the tip into the triangle. Suppose that the products of the outer normals of `x 0`, `x 4`, `x 5` with `v`, of `x 1`, `x 3`, `x 5` with `w`,
and of `x 2`, `x 3`, `x 4` with both are positive. Suppose also that the angles at the tip are at least 90 degrees and that `q 0 2 ≤ 1`. If the solid is not locally Rupert, then `1 ≤ q 0 0 + q 0 1`.

Why: The views between `v` and `w` are those where the outline has the five corners `x 0`, `x 1`, `x 3`, `x 2`, `x 4`. Only the faces at the edges of this outline and of the two outlines at the ends occur in the proof. -/
def OneAltitudeAtTheTipOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (v w : ℝ³),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    v = q 0 0 • (x 0 - x 6) + (R 0 - q 0 0) • (x 1 - x 6) → w = (R 1 - q 1 1) • (x 0 - x 6) + q 1 1 • (x 1 - x 6) →
    (∀ m, IsOuterNormal x {0, 4, 5} m → 0 < ⟪m, v⟫) → (∀ m, IsOuterNormal x {1, 3, 5} m → 0 < ⟪m, w⟫) → (∀ m, IsOuterNormal x {2, 3, 4} m → 0 < ⟪m, v⟫ ∧ 0 < ⟪m, w⟫) →
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 → ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 → ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 → q 0 2 ≤ 1 → ¬ IsLocallyRupert (Finset.univ.image x) → 1 ≤ q 0 0 + q 0 1

/-- **The angles at the tip are at most 120 degrees.** The solid is as in `PiercingPointsOfSolidThatIsNotLocallyRupert`, and `c i = q i i / R i`. If the solid is not locally Rupert, then the products of the edges at the tip are bounded by the lengths and the `c i`, and
the three angles at the tip are at most 120 degrees. By `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert` they are at least 90 degrees.

Why: Take the direction of the altitude from the tip in a face at the tip. By `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert` the third vertex next to the tip is at most `c m / (1 - c m)` times as far below the tip as the base is above it. This bounds its
products with the two edges of the face. The sum of the `c i` is at most `1`, so for two of them the product of the numbers `c m / (1 - c m)` is at most `1 / 4`. -/
def TipAnglesOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j m, i ≠ j → m ≠ i → -⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ c m / (1 - c m) * ‖![x 0, x 1, x 2] j - x 6‖ ^ 2) ∧
    ∀ i j, i ≠ j → -(1 / 2 * (‖![x 0, x 1, x 2] i - x 6‖ * ‖![x 0, x 1, x 2] j - x 6‖)) ≤ ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫

/-- **A view in which a vertex next to the tip is behind a vertex away from it.** The solid is as in `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`, and `x 3`, `x 4`, `x 5` is a face, too. Take for example the direction `u` from `x 2` to `x 4`. If the solid is not
locally Rupert, `x 0` is higher than the tip, and `x 4` is higher than `x 3`, then `x 3` is not higher than `x 1`. The same holds for all six orders of the indices.

Why: The vertices `x 2` and `x 4` are at the same place in the picture. A small tilt hides `x 2`, and the outline is the tip, `x 1`, `x 3`, `x 4`, `x 0`. If `x 3` is higher than `x 1`, then only the neighbors `x 0` and `x 4` can be peaks, so there is one hill
(`OneHillNextToAViewIsLocallyRupert`). -/
def ViewFromTheTipTriangleOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k → 0 < ⟪![x 0, x 1, x 2] i - x 6, u⟫ → 0 < ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i, u⟫ →
      ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, u⟫ ≤ 0

end PiercingPoints

section RightAngledTip

open scoped RealInnerProductSpace

/-- **A corner of a box, its three neighbors, and a point on each of three diagonals.** Take a box with the corner `a` and the edges `p 0`, `p 1`, `p 2` there. The solid has the corner `a` and its three neighbors `a + p i`, and one point in
the interior of each of the three space diagonals that start at the neighbors. The number `d i` says where: The point is `a + p i` for `d i = 1`, and it is the other end of the diagonal for `d i = 0`. Then the solid is locally Rupert, for
all lengths of the edges and all `d i` between 0 and 1.

If the three `d i` are small, then the solid is close to the box without the corner opposite to `a`, and if they are less than `1 / 2`, then it has the type of the Septopert, with right angles at the tip `a`. No condition says so, and no
condition about faces is needed.

Why: Write `c i = d i / (1 - d i)`. If the sum of the three `c i` is larger than 1, then in some direction from `a` the shadow is the triangle of the three neighbors (`TriangularShadowIsLocallyRupert`). Otherwise look along `p i + t p j`,
in the plane of a face at `a`, and tilt the view a little toward `p k`. The shadow is a pentagon, and the sides from `a + p i` to `a + p j` and from `a + p k` to the point for `j` can slide along themselves
(`TwoSidesSlideNextToARightAngledTip`). This works if `c j` and `c i` are small enough for the lengths. For one of the six orders of the edges they are: If one `c` is at least `1 / 2`, then the other two are small, and if two orders failed,
the sum of the two inequalities would say that the sum of the `c` is larger than 1. -/
def PointsOnThreeDiagonalsOfABoxAreLocallyRupert : Prop :=
  ∀ (a : ℝ³) (p : Fin 3 → ℝ³) (d : Fin 3 → ℝ), (∀ i, p i ≠ 0) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) → (∀ i, 0 < d i ∧ d i < 1) →
    IsLocallyRupert ({a} ∪ Finset.univ.image (fun i => a + p i) ∪ Finset.univ.image fun i => a + (d i • p i + (1 - d i) • (∑ j, p j - p i)))

/-- **Two sides slide next to a right-angled tip.** Seven points: the tip `x 6`, three points `x 0`, `x 1`, `x 2` such that the edges to them from the tip are perpendicular to each other, and three more points `x 3`, `x 4`, `x 5`. The
numbers `q i j` are their coordinates in the basis of the three edges. Look along `(x 0 - x 6) + t (x 1 - x 6)`, in the plane of a face at the tip, and tilt the view a little toward `x 2`. On the screen use the coordinates `v 1 - t v 0` and
`v 2`. Then `x 3` is at `(C, q 0 2)`, `x 4` is at `(-E, q 1 2)`, and the shadow is the pentagon `x 0`, `x 1`, `x 3`, `x 2`, `x 4`. The number `r` is the height of `x 1` divided by the height of `x 0`. The solid is locally Rupert if these
inequalities hold:
- The first group says that the pentagon is convex and that `x 5` is strictly inside. No condition about the faces of the solid is needed.
- The second group says that `x 3` is not lower than `x 0` and `x 1` in the direction of the altitude from the tip, the same for `x 4`, and a similar condition for the face `x 0`, `x 2`, `x 6`. They hold for the solids of
  `SixTestsForRightAnglesAtTheTip` if they are not locally Rupert (`PiercingPointsOfSolidThatIsNotLocallyRupert`).
- The last two inequalities are the test. The first of them is linear in `r` if `t` is replaced by its value, and the second one is quadratic.

The lengths of the three edges are arbitrary. The SeptopertM7 with right angles (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths) violates the last inequality for all `t`, as it must.

Why: Move the solid such that the sides from `x 0` to `x 1` and from `x 2` to `x 4` slide along their lines on the screen. By the first of the two inequalities `x 1` moves to the inner side, and by the second one `x 3` moves to the inner
side of the line from `x 3` to `x 2`. The other conditions of `FiveSidedShadowWithSlidingSidesIsFree` follow. -/
def TwoSidesSlideNextToARightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t r C E : ℝ), (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ⟪x 0 - x 6, x 1 - x 6⟫ = 0 → ⟪x 0 - x 6, x 2 - x 6⟫ = 0 → ⟪x 1 - x 6, x 2 - x 6⟫ = 0 → x 2 ≠ x 6 →
    0 < r → r < 1 → 0 < t → x 1 ≠ x 6 → t * ‖x 1 - x 6‖ ^ 2 = r * ‖x 0 - x 6‖ ^ 2 → C = q 0 1 - t * q 0 0 → E = t * q 1 0 - q 1 1 →
    (0 < q 0 2 ∧ q 0 2 < 1 ∧ 0 < q 1 2 ∧ q 1 2 < 1 ∧ 1 - q 0 2 < C ∧ t * (1 - q 1 2) < E ∧ 0 < q 2 2 ∧ q 0 2 * (q 2 1 - t * q 2 0 - 1) < (C - 1) * q 2 2 ∧ (1 - q 0 2) * (q 2 1 - t * q 2 0) < C * (1 - q 2 2) ∧
      -(1 - q 1 2) * (q 2 1 - t * q 2 0) < E * (1 - q 2 2) ∧ 0 < (E - t) * q 2 2 + q 1 2 * (q 2 1 - t * q 2 0 + t)) →
    (0 < q 0 0 ∧ 0 < q 1 1 ∧ 1 ≤ q 0 0 + q 0 1 ∧ 1 ≤ q 1 1 + q 1 0 ∧ 1 ≤ q 1 0 + q 1 2) →
    ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < ‖x 1 - x 6‖ ^ 2 * E * q 1 0 →
    ‖x 1 - x 6‖ ^ 2 * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * (C * (1 - q 1 2) + E * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (‖x 1 - x 6‖ ^ 2 * E * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
        ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1))) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Six tests for right angles at the tip.** The solid is as in `PiercingPointsOfSolidThatIsNotLocallyRupert`: It has the type of the Septopert, and the outer normals of the three faces that have one vertex next to the tip have positive
products with the edges at the tip. Suppose that the three angles at the tip are right angles. For each of the six orders `i`, `j`, `k` of the edges at the tip there is one test. If one of the tests succeeds for one number `r`, then the
solid is locally Rupert. The lengths of the edges are arbitrary.

Why: This is `TwoSidesSlideNextToARightAngledTip`. The faces say that the last vertex is inside the pentagon, and the second group of its conditions follows from `PiercingPointsOfSolidThatIsNotLocallyRupert`. -/
def SixTestsForRightAnglesAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      IsLocallyRupert (Finset.univ.image x)

end RightAngledTip

section RightAngledTipBounds

open scoped RealInnerProductSpace

/-- **Two sides with a common corner slide next to a right-angled tip.** The solid is as in `SixTestsForRightAnglesAtTheTip`: It has the type of the Septopert, the outer normals of the three faces that have one vertex next to the tip have positive
products with the edges at the tip, and the three angles at the tip are right angles. The lengths of the edges are arbitrary. As before, `R l` is the height of the vertex `x (3 + l)` over the plane of `x 0`, `x 1`, `x 2`, in units of the height of
this plane over the tip, and `q l l / R l` is the piercing number of this vertex. For each of the six orders `i`, `j`, `k` of the edges at the tip there is one test. If it succeeds for one number `u`, then the solid is locally Rupert. The test:
- `u` is larger than `W j * W k / S`, and smaller than `W j / (W i + W j)` and the piercing number for `i`, and `1 - u` is larger than the piercing number for `j`.
- One inequality that is quadratic in `u`. If `q j i + q j j = 1`, then it follows from the others.

For equal lengths `W j * W k / S = 1 / 3`, so the test can only succeed if a piercing number is larger than `1 / 3`. In the SeptopertM7 (right angles, equal lengths, `q l l = 2 / 7`, `q l m = 11 / 14`) all three are equal to `1 / 3`. So there is no such `u`, as it must be.

Why: Look along the point with the coordinates `u` for `i` and `1 - u` for `j`, in the plane of a face at the tip, and tilt the view a little toward the third edge. The shadow is a quadrilateral. Its corners are the ends of the three edges and the vertex
opposite to the end of the edge `j`. The two sides at the end of the edge `j` slide along themselves (`AnySlidingSidesNextToAViewIsLocallyRupert`). The end of the edge `i` moves inward because `u` is larger than `W j * W k / S`: At the view with the coordinates
`W j * W k / S`, `W i * W k / S`, `W i * W j / S` the three ends have the same height. The last inequality says that the fourth corner moves inward, too. In `SixTestsForRightAnglesAtTheTip` the shadow is a pentagon, and the sliding sides have no common corner. -/
def TwoSidesWithACommonCornerSlideNextToARightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W R : Fin 3 → ℝ) (S u : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ l, R l = ∑ m, q l m - 1) → S = W i * W j + W j * W k + W k * W i →
      W j * W k < S * u → (W i + W j) * u < W j → u * R i < q i i → q j j < (1 - u) * R j →
      W i * W j ^ 2 * (q j i + q j j - 1) * (q j i - u * R j) * (1 - u) < (1 - q j k) * (W j - (W i + W j) * u) * (R j * W j * W k * (1 - u) + (S * u - W j * W k) * q j i) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Six products for right angles and equal lengths at the tip.** The solid is as in `ViewFromTheTipTriangleOfSolidThatIsNotLocallyRupert`: It has the type of the Septopert with ten triangular faces, and the outer normals of the three faces that have one
vertex next to the tip have positive products with the edges at the tip. The three angles at the tip are right angles, and the three edges there have the same length. If the solid is not locally Rupert, then for all six orders `i`, `j`, `k` the
vertex opposite to `i` is higher than the one opposite to `j`, in the view from the end of the edge `k` to the vertex opposite to `i`. For the SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`) all six products are `1 / 4`, if the edges have the length 1.

This is a condition of `ViewFromTheTipTriangleOfSolidThatIsNotLocallyRupert`. So for right angles and equal lengths, the conclusion there is true without the condition.

Why: The products for `i`, `j`, `k` and for `j`, `i`, `k` have a positive sum, so one of them is positive. Suppose that the product for `i`, `j`, `k` is not positive. Together with the theorem for `j`, `i`, `k`, this says that the coordinate `i` of the vertex opposite to
`j` is very close to `1`. Now take the product for `k`, `j`, `i`. If it is positive, use the theorem for this order, and that the face with the end of the edge `i` has a normal with positive products. If it is not positive, use the theorem for `j`, `k`, `i`, and that
another coordinate of the same vertex is very close to `1`, too. In both cases, this is a contradiction. (Besides this, we need `2 c i + c j ≤ 1`, see `PiercingNumbersOfRightAngledSolidThatIsNotLocallyRupert`.) -/
def SixProductsOfRightAngledSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫

/-- **For right angles and equal lengths at the tip, the piercing numbers are between .22 and .367.** The solid is as in `SixProductsOfRightAngledSolidThatIsNotLocallyRupert`, and `q` and `R` are as in `ThreeStripsAtTheTipIsLocallyRupert`. The line from
the tip to the vertex opposite to `i` pierces the plane of `x 0`, `x 1`, `x 2`, and `c i = q i i / R i` says where. If the solid is not locally Rupert, then each of the three numbers is in this interval, and they are not very different from each other. In the
SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`) all three are `1 / 3`. So for right angles and equal lengths, a solid of this type is locally Rupert if one of these inequalities is false.

Why: For `2 c i + c j ≤ 1` look along the point of the plane with the coordinates `c i`, `c j`, `1 - c i - c j`. After a small tilt, the shadow is a quadrilateral. The diagonal from the end of the edge `k` is in front, so its ends must be higher than
those of the other one. The second inequality follows from `ViewFromTheTipTriangleOfSolidThatIsNotLocallyRupert`, because its condition is always true (`SixProductsOfRightAngledSolidThatIsNotLocallyRupert`). Both together give the upper bound. If the smallest
number is at most `.22`, then the test of `SixTestsForRightAnglesAtTheTip` for the numbers in increasing order succeeds with `r = 3 / 5`. -/
def PiercingNumbersOfRightAngledSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i, 11 / 50 < c i ∧ c i ≤ (√3 - 1) / 2) ∧ ∀ i j, i ≠ j → 2 * c i + c j ≤ 1 ∧ c j ≤ c i / (1 - c i)

end RightAngledTipBounds

section RightAnglesAtTheTip

open scoped RealInnerProductSpace

/-- **The products of the edges at the tip are comparable.** The solid is as in `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. Let `m₁` and `m₂` be outer normals of the faces `x 1`, `x 3`, `x 5`
and `x 2`, `x 3`, `x 4`, and suppose that both have a positive product with the edge from the tip to `x 0`. Start with this edge and subtract `r` times the edge from the tip to `x 2`, as long as the products with `m₁` and `m₂` are not negative. If the solid is not
locally Rupert, then in this direction `x 1` is not higher than the tip.

The meaning: If all products of the outer normals of the three faces next to the tip with the edges are positive, then the angles at the tip are not acute (`AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`). So the theorem says that the size of the product of the edges to `x 0` and `x 1` is at least `r` times the size of the product of the edges to `x 1` and `x 2`.
The largest `r` is positive. It depends only on the coordinates of `x 3`, `x 4`, `x 5` in the basis of the three edges, not on the lengths and the angles at the tip. One angle at the tip cannot be nearly right if another one is far from it. For another order of the vertices, change their names. The
tenth face `x 3`, `x 4`, `x 5` is not needed.

Why: Suppose that `x 1` is higher than the tip in the direction `u = (x 0 - x 6) - r (x 2 - x 6)`. Make `r` a little smaller and tilt `u` a little away from `x 1`. The outline is the tip, `x 1`, `x 3`, `x 2`. Now `x 1` is higher than the tip and `x 2` is lower. So the
outline has only one hill, and the solid is locally Rupert (`OneHillNextToAViewIsLocallyRupert`). -/
def ProductsAtTheTipOfSolidThatIsNotLocallyRupertAreComparable : Prop :=
  ∀ (x : Fin 7 → ℝ³) (m₁ m₂ : ℝ³) (r : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    IsOuterNormal x {1, 3, 5} m₁ → IsOuterNormal x {2, 3, 4} m₂ → 0 < ⟪m₁, x 0 - x 6⟫ → 0 < ⟪m₂, x 0 - x 6⟫ → ¬ IsLocallyRupert (Finset.univ.image x) →
    0 ≤ r → r * ⟪m₁, x 2 - x 6⟫ ≤ ⟪m₁, x 0 - x 6⟫ → r * ⟪m₂, x 2 - x 6⟫ ≤ ⟪m₂, x 0 - x 6⟫ → ⟪x 0 - x 6, x 1 - x 6⟫ ≤ r * ⟪x 1 - x 6, x 2 - x 6⟫

/-- **One right angle at the tip forces three.** The solid is as in `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`. Suppose that the angle at the tip between the edges to `x 0` and `x 1` is not obtuse. Four products of outer normals with these two edges have
to be positive: the normal of `x 0`, `x 4`, `x 5` with the edge to `x 1`, the normal of `x 1`, `x 3`, `x 5` with the edge to `x 0`, and the normal of `x 2`, `x 3`, `x 4` with both edges. If the solid is not locally Rupert, then all three angles at the tip are
right angles. So if these products are positive for all three pairs of edges, then a solid with exactly one or exactly two right angles at the tip is locally Rupert.

Why: This is `ProductsAtTheTipOfSolidThatIsNotLocallyRupertAreComparable` with a small positive `r`. If the product of the edges to `x 0` and `x 1` is zero, then the product of the edges to `x 1` and `x 2` is not negative. The same is true if `x 0` and `x 1`
change places. The angles are not acute, so the products are zero. -/
def OneRightAngleAtTheTipForcesThree : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ m, IsOuterNormal x {0, 4, 5} m → 0 < ⟪m, x 1 - x 6⟫) → (∀ m, IsOuterNormal x {1, 3, 5} m → 0 < ⟪m, x 0 - x 6⟫) →
    (∀ m, IsOuterNormal x {2, 3, 4} m → 0 < ⟪m, x 0 - x 6⟫ ∧ 0 < ⟪m, x 1 - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    0 ≤ ⟪x 0 - x 6, x 1 - x 6⟫ → ⟪x 0 - x 6, x 1 - x 6⟫ = 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ = 0

/-- **The angles at the tip are all right or all obtuse.** The solid is as in `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`, with all nine products positive. If it is not locally Rupert, then the three angles at the tip are three right angles or three obtuse
angles. The first case occurs: an example is the SeptopertM18.

Why: The angles are not acute, and `OneRightAngleAtTheTipForcesThree` applies to each of them. -/
def AnglesAtTheTipAreAllRightOrAllObtuse : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) ∨ ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ < 0

end RightAnglesAtTheTip

section OtherTips

/-!
## A hidden vertex can be replaced

A motion that opens a solid is found by looking at the outline of one shadow. A vertex that is not needed for this shadow has no influence. So it can be replaced by other points of the solid.
Two tests for a tip with three right angles use only such views. So they are also tests for solids with a tip that is not right-angled: Compare with the right-angled tip over the same three points.
-/

open scoped RealInnerProductSpace

/-- **A hidden vertex can be replaced.** Let `S` be a finite set of points and `O` one more point. Look at the solid with the vertices `S` and `O` along `u`, and suppose that `O` does not stick out of the shadow of `S`. If a rigid motion moves all
points of `S` and `O` strictly inward at this view, then the same motion also moves all points of `V` strictly inward at the same view, for every finite set `V` that contains `S` and is contained in the hull of `S` and `O`. So all these solids are
locally Rupert. The main case is `V = S ∪ {T}`: The vertex `O` is replaced by a point `T` in the hull of `S` and `O`.

Why: All these solids have the same shadow. The velocity of a rigid motion is an affine function, and the points of this shadow that move strictly inward are a convex set. -/
def HiddenVertexCanBeReplaced : Prop :=
  ∀ (S V : Finset ℝ³) (O u ω τ : ℝ³), u ≠ 0 → (∃ r : ℝ, O + r • u ∈ convexHull ℝ (S : Set ℝ³)) → MovesInward (insert O S) u (fun x => cross ω x + τ) →
    S ⊆ V → (V : Set ℝ³) ⊆ convexHull ℝ (insert O (S : Set ℝ³)) → MovesInward V u (fun x => cross ω x + τ) ∧ IsLocallyRupert V

/-- **Six tests with another tip.** The seven points `x` satisfy the conditions of `SixTestsForRightAnglesAtTheTip`. In particular the three angles at `x 6` are right angles. If one of the six tests succeeds, then not only this solid is locally
Rupert, but every solid whose vertices are `x 0`, ..., `x 5` and any points of the solid `x`. For example, `x 6` can be replaced by any point `T` of the solid, and then the angles at the tip `T` are usually not right angles. Nothing is assumed about the
type of the new solid.

So this is a test for a solid with a tip `T` over the triangle `x 0`, `x 1`, `x 2`, if this triangle is acute: Let `x 6` be the point on the side of `T` from which the three sides of the triangle are seen under right angles (there is exactly one).
If `T` is in the hull of `x 0`, ..., `x 6`, compute the six tests for `x 6`.

The SeptopertM7 is not a counterexample: The three angles at its tip are right angles, so the point `x 6` for this solid is its tip itself. And there (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths) the last inequality is false for all `r`.

Why: In the views of `SixTestsForRightAnglesAtTheTip`, and in the views with one hill that are used for its conditions, the tip is hidden behind the triangle `x 0`, `x 1`, `x 2`. So all these solids have the same outline there. -/
def SixTestsWithAnotherTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      ∀ V : Finset ℝ³, (∀ i, i ≠ 6 → x i ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (Set.range x) → IsLocallyRupert V

/-- **Two sides with a common corner slide, with another tip.** The seven points `x` satisfy the conditions of `TwoSidesWithACommonCornerSlideNextToARightAngledTip`. In particular the three angles at `x 6` are right angles. If the test succeeds for one
number `u`, then every solid whose vertices are `x 0`, ..., `x 5` and any points of the solid `x` is locally Rupert. This is the same extension as `SixTestsWithAnotherTip`, for the seventh test.

Why: The corners of the quadrilateral shadow are `x 0`, `x 1`, `x 2` and one of the opposite vertices (for the first order), and the tip is inside. -/
def TwoSidesWithACommonCornerSlideWithAnotherTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W R : Fin 3 → ℝ) (S u : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ l, R l = ∑ m, q l m - 1) → S = W i * W j + W j * W k + W k * W i →
      W j * W k < S * u → (W i + W j) * u < W j → u * R i < q i i → q j j < (1 - u) * R j →
      W i * W j ^ 2 * (q j i + q j j - 1) * (q j i - u * R j) * (1 - u) < (1 - q j k) * (W j - (W i + W j) * u) * (R j * W j * W k * (1 - u) + (S * u - W j * W k) * q j i) →
      ∀ V : Finset ℝ³, (∀ i, i ≠ 6 → x i ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (Set.range x) → IsLocallyRupert V

end OtherTips

section EdgeWall

open scoped RealInnerProductSpace

/-- **Two opposite edges at an acute angle.** The solid has the type of the Septopert: ten triangular faces, the tip `x 6` with the neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5`, where `x (k + 3)` is opposite to `x k`. No symmetry is assumed, and the lengths and the
angles are arbitrary. Suppose that the edge from `x 0` to `x 4` and the edge from `x 1` to `x 5` form an acute angle, as vectors. Then the solid is locally Rupert, under four conditions on the direction `e = x 4 - x 0`:

* `x 5` is lower than `x 4`.
* The outer normal `m₁` of the face `x 1`, `x 3`, `x 5` does not point down. In other words, `x 4` is not farther than `x 0` from the plane of this face.
* If the outer normal `m₂` of the face `x 1`, `x 2`, `x 6` does not point down, then the tip is lower than `x 2`.
* If `m₂` points down, then the outer normal `m₃` of the face `x 1`, `x 2`, `x 3` points up.

Here "lower", "up" and "down" refer to the direction `e`. For another order of the vertices, change their names.

For a solid with the symmetry of a triangular pyramid, the acute angle is the case in which the third condition of `SymmetricNopertsSatisfy` fails. For the Septopert the angle is slightly larger than 90 degrees.

Why: Look along the edge from `x 0` to `x 4`, and tilt the view a little, such that `x 0` is hidden behind `x 4`. The outline is `x 4`, `x 5`, `x 1`, `x 6`, `x 2`, or `x 4`, `x 5`, `x 1`, `x 2` if the tip is hidden, too. The heights fall from `x 4` to `x 5` to `x 1`: The second step is
the acute angle. The tip is lower than `x 2`. So only the neighbors `x 2` and `x 4` can be peaks. The outline has one hill, and the solid is locally Rupert (`OneHillNextToAViewIsLocallyRupert`). -/
def OppositeEdgesAtAnAcuteAngleAreLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (m₁ m₂ m₃ : ℝ³),
    (∀ t ∈ ({{0, 2, 6}, {0, 1, 6}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    IsOuterNormal x {1, 3, 5} m₁ → IsOuterNormal x {1, 2, 6} m₂ → IsOuterNormal x {1, 2, 3} m₃ →
    0 < ⟪x 5 - x 1, x 4 - x 0⟫ → 0 < ⟪x 4 - x 5, x 4 - x 0⟫ → 0 ≤ ⟪m₁, x 4 - x 0⟫ →
    (0 ≤ ⟪m₂, x 4 - x 0⟫ → 0 < ⟪x 2 - x 6, x 4 - x 0⟫) → (⟪m₂, x 4 - x 0⟫ < 0 → 0 < ⟪m₃, x 4 - x 0⟫) → IsLocallyRupert (Finset.univ.image x)

/-- **Beyond the edge wall, every tip gives a locally Rupert solid.** Take the six vertices of a symmetric solid with right angles at the apex `0`: the three unit vectors, and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)` with `0 < d < x`. Replace the apex by any point `T` of the
tetrahedron with the corners `0`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, but not of its last face, where the coordinates have the sum 1. In general the new solid has no symmetry. If `x + d < x ^ 2 + 2 d x`, then it is locally Rupert.

The inequality says that the edge from `(1, 0, 0)` to `(x, d, x)` and the edge from `(0, 1, 0)` to `(x, x, d)` form an acute angle. It is the opposite of the condition `edge` of `SeptopertWalls` for right angles at the apex, where `d` is called `z`. The tip does not occur in it. The
SeptopertM7 has `x = 11 / 14` and `d = 2 / 7`, and there `x + d` is larger than `x ^ 2 + 2 d x` by `1 / 196`.

Why: If `x` is not much larger than 1, all conditions of `OppositeEdgesAtAnAcuteAngleAreLocallyRupert` hold. The view is next to the edge from `(1, 0, 0)` to `(x, d, x)`, for all `T`. If `x` is so large that this fails, tilt this view the other way. Then the outline is a quadrilateral without the tip, and it also has one hill. -/
def EveryTipBeyondTheEdgeWallIsLocallyRupert : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → x + d < x ^ 2 + 2 * d * x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 →
    IsLocallyRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

end EdgeWall

section OffAxisTip

open scoped RealInnerProductSpace

/-- **A tip off the axis gives a Rupert solid.** Take the six vertices of `EveryTipBeyondTheEdgeWallIsLocallyRupert`: the three unit vectors, and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)` with `0 < d < x`. The seventh vertex is a point `T` of the
tetrahedron with the corners `0`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, but not of its last face, where the coordinates have the sum 1. If the three coordinates of `T` are not all equal, then the solid is Rupert.

The six vertices have a third turn and three mirrors, and the axis of the turn is the line of the points with three equal coordinates. So a solid of this kind that is not Rupert has the same symmetries. The passage is usually not a small motion: The inner copy is
close to a mirror image of the solid. For example, the SeptopertM7 has `d = 2 / 7`, `x = 11 / 14`, and `T = 0`. It is not Rupert, but if its tip moves into the solid and leaves the axis, then the solid is Rupert, no matter how small the step is.

Why: Let `T 0 < T 1`. Look along `(2 b, -1, -1)` with a suitable `b < 1 / 2`. The shadow of the six vertices is a trapezoid with the corners `(0, 1, 0)`, `(0, 0, 1)`, `(x, x, d)`, `(x, d, x)`, or this trapezoid and the corner `(1, 0, 0)`. After a small tilt there is
a motion that moves all six vertices strictly inside. The inner copy is the mirror image that exchanges the first two coordinates. It has the same six vertices, and its tip is strictly inside the shadow of the solid, since the step from `T` to its mirror image points into
the angle between `(0, 1, 0)` and `(0, 0, 1)` on the screen. So the same small motion opens the mirror image. If `x` or `d` is so large that this view fails, then `EveryTipBeyondTheEdgeWallIsLocallyRupert` applies. -/
def TipOffTheAxisIsRupert : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 → ¬ (T 0 = T 1 ∧ T 1 = T 2) →
    IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

/-- **A tip away from the apex gives a locally Rupert solid.** The six vertices and `T` are as in `TipOffTheAxisIsRupert`, but now `T` can be on the axis, too. If one coordinate `T i` is positive and larger than `(d + x - 1) / (1 + x - d)` times the number
`1 - T 0 - T 1 - T 2`, then the solid is locally Rupert. (This is the bound for `x < 1 + d`. For other `x` the solid is always locally Rupert.)

For `d = 2 / 7` and `x = 11 / 14`, as in the SeptopertM7, the factor is `1 / 21`. So the tip `(t, t, t)` with `t > 1 / 24` gives a locally Rupert solid. The SeptopertM7 has `t = 0`.

Why: Look along `(2 b, -1, -1)` as for `TipOffTheAxisIsRupert`, where `i = 0` and `b` is slightly larger than `(d + x - 1) / (2 x)` (and positive). The tip is strictly inside the triangle of the three unit vectors on the screen. So the motion that opens the other six
vertices is enough. -/
def TipAwayFromTheApexIsLocallyRupert : Prop :=
  ∀ (d x : ℝ) (T : ℝ³) (i : Fin 3), 0 < d → d < x → (∀ j, 0 ≤ T j) → T 0 + T 1 + T 2 < 1 → 0 < T i → (d + x - 1) * (1 - T 0 - T 1 - T 2) < (1 + x - d) * T i →
    IsLocallyRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

/-- **A Nopert over six symmetric vertices is symmetric.** The six vertices and `T` are as in `TipOffTheAxisIsRupert`. If the solid is not Rupert, then `T = (t, t, t)`. So every permutation of the coordinates is a symmetry of the solid. Also `x ^ 2 + 2 d x ≤ x + d`, and
`t = 0` or `t (4 x + 2 d - 2) ≤ d + x - 1`. For `d = 2 / 7` and `x = 11 / 14` this is `t ≤ 1 / 24`.

Why: This combines `TipOffTheAxisIsRupert`, `EveryTipBeyondTheEdgeWallIsLocallyRupert` and `TipAwayFromTheApexIsLocallyRupert`. -/
def NopertOverSixSymmetricVerticesIsSymmetric : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 →
    ¬ IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T} →
      T 0 = T 1 ∧ T 1 = T 2 ∧ x ^ 2 + 2 * d * x ≤ x + d ∧ (0 < T 0 → T 0 * (4 * x + 2 * d - 2) ≤ d + x - 1)

end OffAxisTip

section EdgeViewWithALevelLine

open scoped RealInnerProductSpace

/-- **A view along an edge at the tip triangle.** The solid has nine faces of the type of the Septopert: The tip `x 6` has the three neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5` are opposite to them. The numbers `q i` are the
coordinates of `x (3 + i)` in the basis of the three edges at the tip. The angles at the tip are arbitrary. Let `B l = x l` and `A l = x (3 + l)`. Look from `B k` to `B j`, for one of the six orders `i`, `j`, `k`. Suppose:
- The first four inequalities say what the shadow is: On the screen, `A j` is closer than `B i` to the line through the tip and `B k`. If the view is tilted a little, such that `B j` moves away from `B k` on the screen, in the direction of the edge from the tip to `B i`, then `B j` is
  behind the solid. The vertex `A k` is on the inner side of the lines through `B i`, `A j` and through `A j`, `A i`. So the outline is the pentagon tip, `B i`, `A j`, `A i`, `B k`.
- The other four compare the heights, where the direction from `B j` to `B k` is up: The tip is not higher than `B i`, and `B k`, `A i`, `A j` are higher than `B i`.

Then the solid is locally Rupert. The test has no free number: One only has to try the six orders.

Why: Tilt the view as described, and turn the solid such that each point moves on the screen parallel to the side between the tip and `B k`, with a speed proportional to its height over `B i`. The tip moves inward along this side, and `B k`, `A i`, `A j` move in
the other direction, also inward. `B i` stands still. So the level of `B i` separates the tip from the other corners, and `LevelLineOfRimIsLocallyRupert` applies at the corner `B i`. -/
def EdgeViewWithALevelLineIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      q j i < 1 → 1 < q i j + q i k → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) →
      (let B := ![x 0, x 1, x 2]
       let A := ![x 3, x 4, x 5]
       ⟪B k - B j, x 6 - B i⟫ ≤ 0 ∧ 0 < ⟪B k - B j, B k - B i⟫ ∧ 0 < ⟪B k - B j, A i - B i⟫ ∧ 0 < ⟪B k - B j, A j - B i⟫) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A view along an edge, for right angles at the tip.** The solid is as in `EdgeViewWithALevelLineIsLocallyRupert`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from the tip to `x l`. Then only two conditions on the
heights are left: `W j * q i j < W k * q i k` and `W j * q j j < W k * q j k`. If they and the four conditions on the shadow hold for one of the six orders, then the solid is locally Rupert.

An example has the tip at the origin, the ends `(47, 0, 0)`, `(0, 46, 0)`, `(0, 0, 47)` of the three edges, and the opposite vertices `(13, 36, 37)`, `(37, 13, 37)`, `(37, 36, 13)`, with the order `2`, `1`, `0`. The six tests of
`SixTestsForRightAnglesAtTheTip` and the test of `TwoSidesWithACommonCornerSlideNextToARightAngledTip` fail for this solid.

The test does not apply to the SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths), as it must be. If a solid has a mirror that exchanges the edges `j` and `k`, then the third and the fourth inequality for the shadow and the first one for the heights
are equalities: `x (3 + j)` and `x (3 + k)` have the same image on the screen, and `x (3 + i)` has the same height as the end of the edge `i`. So the test needs a solid without this mirror, but a small change of the solid can be enough.

Why: At the view from `x k` to `x j` the tip and the end of the edge `i` have the same height. The small tilt makes the end of the edge higher. -/
def EdgeViewOfRightAngledTipIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ W : Fin 3 → ℝ, (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
      q j i < 1 → 1 < q i j + q i k → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) →
      W j * q i j < W k * q i k → W j * q j j < W k * q j k →
      IsLocallyRupert (Finset.univ.image x)

end EdgeViewWithALevelLine

section EdgeViewWithAFarCorner

open scoped RealInnerProductSpace

/-- **A view along an edge, when a corner sticks out.** The solid is as in `EdgeViewOfRightAngledTipIsLocallyRupert`: It has nine faces of the type of the Septopert, and the three angles at the tip are right angles. Let `B l = x l` and `A l = x (3 + l)`. The number `W l` is
the squared length of the edge from the tip to `B l`, and `q i` are the coordinates of `A i` in the basis of these edges. Look from `B k` to `B j`, for one of the six orders `i`, `j`, `k`. On the screen, the edge from the tip to `B i` is perpendicular to the edge from the tip to `B k`.
`EdgeViewOfRightAngledTipIsLocallyRupert` needs `q j i < 1`: The corner `A j` is closer than `B i` to the line through the tip and `B k`. Here we have the other case, `1 ≤ q j i`. Suppose:
- `A j` is also farther than `A i` from this line.
- The vertex `A k` is on the inner side of the lines through `B i`, `A j` and through `A j`, `A i`. So the outline is the pentagon tip, `B i`, `A j`, `A i`, `B k`. For the second line, `A k` can also be on the line, if the determinant of `q` is positive. Then a small tilt of the view
  brings `A k` to the inner side.
- `A i` and `A j` are higher than the tip and `B i`, where the direction from `B j` to `B k` is up.
- The last inequality holds. It compares the two sides of the pentagon at `B i`, `A j` and at `A i`, `B k`.

Then the solid is locally Rupert. The test has no free number. If `q j i = 1`, then the last inequality is always true, since its left side is zero.

Why: Let `q j i > 1`. Turn the solid such that a point `v` with the coordinates `v i`, `v j`, `v k` moves with the speed `-W j * v j` parallel to the edge from the tip to `B i`, and with the speed `W i * v i - z * (W k * v k - W j * v j)` parallel to the edge from the tip to `B k`. For all
numbers `z` this is a rigid motion. Add a small shift into the angle at the tip. Then the ends of the five sides move to the inner side if `z` is positive and satisfies one upper bound, from the side `B i`, `A j`, and three lower bounds. Since the pentagon is convex, two of the lower bounds
are smaller than the upper bound or follow from the third one. The third one is from the side `A i`, `B k`, and it is smaller than the upper bound by the last inequality. A small tilt of the view hides `B j` and changes nothing else.

If `q j i = 1`, then the sides from the tip to `B k` and from `B i` to `A j` are parallel. No motion is strictly inward at the view itself. Tilt the view by a small `e`. Now `B i` is higher than the tip, and a motion with speeds of the size `e` across these two sides is strictly
inward. -/
def EdgeViewWithAFarCornerIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ W : Fin 3 → ℝ, (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
      1 ≤ q j i → q i i < q j i → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      ((q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) ∨
        (q i j + q i k - q j j - q j k) * (q k i - q j i) = (q i i - q j i) * (q k j + q k k - q j j - q j k) ∧ 0 < Matrix.det (Matrix.of q)) →
      W j * q i j < W k * q i k → W j * q j j < W k * q j k →
      (W k * q j k - W j * q j j) * (q j i - 1) * (W i * q i i ^ 2 + W j * q i j * (q i j + q i k - 1)) <
        (W k * q i k - W j * q i j) * q i i * (W i * q j i * (q j i - 1) + W j * q j j * (q j j + q j k)) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two parallel triangles with perpendicular sides.** The solid has the tip `0` with right angles, and the ends `p 0`, `p 1`, `p 2` of the edges at the tip. The numbers `c i` are positive with the sum 1, and they are proportional to `1 / ‖p i‖ ^ 2`. So `∑ i, c i • p i` is the point of the
plane of `p 0`, `p 1`, `p 2` that is closest to the tip. There are three more vertices `A 0`, `A 1`, `A 2`, and their coordinates in the basis `p` are given by the `c i` and one more number `R`. The plane of the second triangle is parallel to the plane of the first one, and its distance from the
tip is larger by the factor `1 + R`. Each side of the second triangle is parallel to an altitude of the first one, so it is perpendicular to one of its sides.

If `1 ≤ R`, then the solid is locally Rupert. So there is a family with three parameters, not counting the size, and the lengths of the three edges at the tip can be different.

An example has the edges `(30, 0, 0)`, `(0, 30, 0)`, `(0, 0, 30)` and the vertices `(11, 21, 31)`, `(31, 11, 21)`, `(21, 31, 11)`, with `c i = 1 / 3` and `R = 11 / 10`.

Why: The sum of the three numbers `c i * (R + (1 - c i) / (c 0 * c 1 + c 1 * c 2 + c 2 * c 0))` is `R + 2`. So one of them is at least 1. For this `i`, use the view of `EdgeViewWithAFarCornerIsLocallyRupert`, with `j = i + 1` and `k = i + 2`. At this view the second triangle is seen from the side: Its
three vertices are on a line of the screen, and `A i` and `A j` have the same height. The difference of the two sides of the last inequality is a product of positive numbers. -/
def ParallelTrianglesWithPerpendicularSidesAreLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (s R : ℝ), (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) → (∀ i, 0 < c i) → c 0 + c 1 + c 2 = 1 → 0 < s → (∀ i, c i * ‖p i‖ ^ 2 = s) → 1 ≤ R →
    let L := 1 / (c 0 * c 1 + c 1 * c 2 + c 2 * c 0)
    IsLocallyRupert (tipAndTwoTriangles p
      ![![R * c 0, c 1 * (R + L * c 0), c 2 * (R + L * (1 - c 2))],
        ![c 0 * (R + L * (1 - c 0)), R * c 1, c 2 * (R + L * c 1)],
        ![c 0 * (R + L * c 2), c 1 * (R + L * (1 - c 1)), R * c 2]])

end EdgeViewWithAFarCorner

section LengthsAtTheTip

open scoped RealInnerProductSpace

/-! ## Very different lengths at a right-angled tip -/

/-- **A solid is Rupert if it contains a triangle that holds a box around one of its shadows.** Let `P`, `Q`, `T` be three points of the solid, such that the angles of the triangle at `P` and at `Q` are not obtuse. The number `S` is twice its area. Look at the solid on a screen with
the axes `e 0` and `e 1`, and suppose that the shadow has at most the width `c` in the direction `e 0` and at most the width `a` in the direction `e 1`. A rectangle with the sides `c` and `a`, with the side `c` on `PQ`, fits into the triangle if `c + a ‖PQ‖² / S ≤ ‖PQ‖`. If the
inequality is strict, then the solid is Rupert. Nothing else is assumed: The solid is any finite set of points whose hull has inner points, and `PQ` need not be an edge.

An example is the triangle with the corners `0`, `(5, 0, 0)`, `(0, 5, 0)` in a solid between the planes `z = 0` and `z = 1`, with the side `PQ` of length `5 √2 = 7.07`. If the solid has at most the width 5 in the direction of the `x` axis, then the condition is `5 + 2 < 7.07`.

Why: Cut the triangle parallel to `PQ`, a little farther from `PQ` than `a`. This gives a trapezoid that contains the rectangle, and `EdgeLongerThanShadowIsRupert` applies. -/
def TriangleHoldsBoxAroundShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 2 → ℝ³) (P Q T : ℝ³) (S a c : ℝ), Orthonormal ℝ e → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    P ∈ convexHull ℝ (V : Set ℝ³) → Q ∈ convexHull ℝ (V : Set ℝ³) → T ∈ convexHull ℝ (V : Set ℝ³) →
    0 ≤ ⟪T - P, Q - P⟫ → 0 ≤ ⟪T - Q, P - Q⟫ → 0 < S → S ^ 2 = ‖Q - P‖ ^ 2 * ‖T - P‖ ^ 2 - ⟪T - P, Q - P⟫ ^ 2 →
    (∀ v ∈ V, ∀ w ∈ V, ⟪e 0, w - v⟫ ≤ c ∧ ⟪e 1, w - v⟫ ≤ a) → c + a * ‖Q - P‖ ^ 2 / S < ‖Q - P‖ → IsRupert V

/-- **A solid in a box is Rupert if it contains a corner of the box and one edge of the box is short.** The box has the edges `L 0`, `L 1`, `L 2` in the directions `e 0`, `e 1`, `e 2`. The solid is any finite set of points in the box, such that its hull contains one corner `o` of the box and
the three corners next to it. If one of the three edges is shorter than `(√2 - 1) / 2 = .2071` times each of the others, then the solid is Rupert.

An example is the box with the edges `1`, `5`, `5`. The points `(0, 0, 0)`, `(1, 0, 0)`, `(0, 5, 0)`, `(0, 0, 5)`, with any other points of the box, are a Rupert solid.

Why: Look along the longest edge. The shadow is in a rectangle with the sides `L i` and `m`, where `m` is the middle one of the three lengths. The solid contains a right-angled triangle with two legs of length `m`. The rectangle fits into this triangle, with the long side on the hypotenuse,
if `m + 2 L i < √2 m` (`TriangleHoldsBoxAroundShadowIsRupert`). -/
def BoxCornerWithAShortEdgeIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) →
    (∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) → o ∈ convexHull ℝ (V : Set ℝ³) → (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) →
    ∀ i, (∀ j, j ≠ i → L i < (√2 - 1) / 2 * L j) → IsRupert V

/-- **A solid in a box is Rupert if it contains a corner of the box and one edge of the box is long.** The solid and the box are as in `BoxCornerWithAShortEdgeIsRupert`. If one of the three edges is at least `2 + √2 = 3.4143` times as long as each of the others, then the solid is Rupert.

An example is the box with the edges `7`, `2`, `2`. The points `(0, 0, 0)`, `(7, 0, 0)`, `(0, 2, 0)`, `(0, 0, 2)`, with any other points of the box, are a Rupert solid.

Why: Look along the long edge. The shadow is in a rectangle with the two short lengths `m ≤ M` as sides. Take the triangle of the three corners next to `o`. Its shortest side `PQ` joins the ends of the two short edges, and its height over `PQ` is larger than the long edge.
The rectangle fits into this triangle, with the side `m` on `PQ`: The length of `PQ` is at least `√2 m`, and at the height `M` the triangle has lost less than `1 / (2 + √2)` of its width (`TriangleHoldsBoxAroundShadowIsRupert`). -/
def BoxCornerWithALongEdgeIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) →
    (∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) → o ∈ convexHull ℝ (V : Set ℝ³) → (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) →
    ∀ i, (∀ j, j ≠ i → (2 + √2) * L j ≤ L i) → IsRupert V

/-- **The lengths at a right-angled tip of a Nopert are not very different.** The solid is as in `SixTestsForRightAnglesAtTheTip`: It has the type of the Septopert, the outer normals of the three faces that have one vertex next to the tip have positive products with the
edges at the tip, and the three angles at the tip are right angles. If the solid is not Rupert, then each edge at the tip is at least `.2071` times as long as the shorter one of the other two, and less than `3.4143` times as long as the longer one.

Why: Such a solid is in a box with a corner at the tip. So `BoxCornerWithAShortEdgeIsRupert` and `BoxCornerWithALongEdgeIsRupert` apply. The passage is not a small motion. -/
def LengthsAtTheRightAngledTipOfANopert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, L l = ‖![x 0, x 1, x 2] l - x 6‖) → ¬ IsRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (√2 - 1) / 2 * min (L j) (L k) ≤ L i ∧ L i < (2 + √2) * max (L j) (L k)

/-- **The view through two piercing points.** The solid is as in `PiercingPointsOfSolidThatIsNotLocallyRupert`, and `c i = q i i / R i` are the piercing numbers. The lengths and the angles are arbitrary. For two of the three edges at the tip, `i` and `j`, look from the tip along the point `u` of
the plane of `x 0`, `x 1`, `x 2` with the coordinates `c i`, `c j`, and `1 - c i - c j` for the third edge `k`. If the solid is not locally Rupert, then the end of the edge `i` is not higher than the end of the edge `k` in this direction. By symmetry, the same is true for the edge `j`.

Why: After a small tilt, the shadow is a quadrilateral. Its corners are the ends of the edges and the vertex opposite to `k`, and the diagonal from the end of the edge `k` is in front. So its ends must be higher than those of the other one. -/
def ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6) →
      ⟪![x 0, x 1, x 2] i - x 6, u⟫ ≤ ⟪![x 0, x 1, x 2] k - x 6, u⟫

/-- **Piercing numbers and lengths at a right-angled tip.** The solid is as in `ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from the tip to `x l`. If the solid is not locally Rupert, then
`W i * c i ≤ W k * (1 - c i - c j)` for all six orders. So `c i` is less than `W j / (W i + W j)`: The altitude from the tip in the face with the edges `i` and `j` divides the side in this ratio. For equal lengths this is `2 c i + c j ≤ 1`, see
`PiercingNumbersOfRightAngledSolidThatIsNotLocallyRupert`. For the squared lengths `1`, `4`, `4` it says that the piercing number of a long edge is less than `1 / 5`.

Why: This is `ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert`, with the products for right angles. -/
def PiercingNumbersAndLengthsAtARightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * c i ≤ W k * (1 - c i - c j) ∧ c i * (W i + W j) < W j

/-- The conditions of `SixTestsForRightAnglesAtTheTip` for the order `i`, `j`, `k` and the number `r`, multiplied by `W j`, where the last one is replaced: The heights `R i` and `R j` are in the places of `1 - q i k` and `1 - q j k`. -/
def ShortTest (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ) : Prop :=
  let X := 1 - q i k
  let Y := 1 - q j k
  let C := W j * q i j - r * W i * q i i
  let E := r * W i * q j i - W j * q j j
  0 < r ∧ r < 1 ∧ W j * X < C ∧ r * W i * Y < E ∧ W k * Y * (q j i + r * (q j j - Y)) < E * q j i ∧
    (q i i + q i j - 1) * (q j i + r * q j j) * (C * R j + E * R i) <
      (1 - r) * R i * (E * (q i j * q j i - q i i * q j j) + W k * Y * (Y * (q i i + r * q i j) - X * (q j i + r * q j j)))

/-- **Two short tests together.** The solid is as in `SixTestsForRightAnglesAtTheTip`. If the short tests for the two orders `i`, `j`, `k` and `j`, `i`, `k` both succeed, each for its own number, then the solid is locally Rupert. The lengths are arbitrary.

This is useful if `q i k` and `q j k` are both almost `1`. Then both sides of the last condition of `SixTestsForRightAnglesAtTheTip` are almost zero, but those of the short tests are not.

Why: If `(1 - q j k) / R j ≤ (1 - q i k) / R i`, then the short test for `i`, `j`, `k` implies the full one: Multiply by `(1 - q i k) / R i`. In the other case the same is true for `j`, `i`, `k`. -/
def TwoShortTestsForRightAnglesAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ r s : ℝ, ShortTest q R W i j k r → ShortTest q R W j i k s → IsLocallyRupert (Finset.univ.image x)

end LengthsAtTheTip

section RightAngledComparison

open scoped RealInnerProductSpace

/-- **The base triangle is acute.** The solid has nine faces of the type of the Septopert, with the tip `x 6`, and the outer normals of the three faces that have one vertex next to the tip have positive products with the three edges at the tip. The angles at the tip and the
lengths are arbitrary. If the solid is not locally Rupert, then the triangle `x 0`, `x 1`, `x 2` has three acute angles. The first inequality is stronger: The left side is not negative, since the angles at the tip are at least 90 degrees. The product for the angle at `x i` is the
difference of the two sides, plus the number `-⟪x i - x 6, x k - x 6⟫`, which is not negative.

So there is a point which sees the three sides of this triangle under right angles, see `RightAngledTipForSolidThatIsNotLocallyRupertExists`.

The conditions can hold: `RightAngledComparison.exampleLowerTip` is a solid near the SeptopertM18 with a lower tip.

Why: Let `c l` be the piercing numbers. The altitude from the tip in the face with the ends `x i` and `x j` bounds the product of the edges to `x j` and `x k` by the length of the edge to `x j`, with the factor `c j / (1 - c j)`. In the view through the piercing points of the edges `j`
and `k`, the vertex `x j` is not higher than `x i` (`ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert`). Put the bound into this inequality. Then the factor `1 - c j - c k` cancels. -/
def BaseOfSolidThatIsNotLocallyRupertIsAcute : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      -⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ ∧
      0 < ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫

/-- **The right-angled tip exists.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`. If it is not locally Rupert, then there is a point `O` on the side of the tip such that the edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular. The numbers `t l` are the coordinates
of the tip `x 6` in the basis of these edges, and `q i l` are those of `x 3`, `x 4`, `x 5`. The inequality `∑ l, t l < 1` says that `O` and the tip are on the same side of the plane of `x 0`, `x 1`, `x 2`.

Why: The triangle is acute. Go from its orthocenter perpendicular to its plane. The height is the square root of `W 0 * W 1 * W 2 / (W 0 * W 1 + W 1 * W 2 + W 2 * W 0)`, where `W l` is the product of the two sides at `x l`. -/
def RightAngledTipForSolidThatIsNotLocallyRupertExists : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∃ (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ), (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) ∧ x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) ∧ ∑ l, t l < 1 ∧
      ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)

/-- **An arbitrary tip in the coordinates of the right-angled tip.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O`, `t`, `q` are as in `RightAngledTipForSolidThatIsNotLocallyRupertExists`. Let `W l` be the squared length of the edge from `O` to `x l`, and
`R i = ∑ l, q i l - 1`. If the solid is not locally Rupert, then
- all numbers `q i l` and `R i` are positive.
- The numbers `q i i / R i` satisfy the same inequalities as for a right-angled tip, see `PiercingNumbersAndLengthsAtARightAngledTip`. The place of the tip does not occur in them.
- `∑ l, W l * t l ^ 2 ≤ W i * t i + W j * t j`: The angles at the tip are at least 90 degrees. So at most one of the coordinates of the tip is negative or zero, if the tip is not `O`.
- For each `k` there are two upper bounds for `t k` over `1 - ∑ l, t l`. The first one is from the altitudes. The second one says that the coordinates of `x 3`, `x 4`, `x 5` in the basis of the edges from the old tip, with different indices, are less than `1`.

For the solid M7, with `W l = 1`, `q i i = 2 / 7` and `q i j = 11 / 14`, and a tip on the axis, `t l = s`, the first bound is `s ≤ 1 / 24`.

Why: The tip and `O` have different coordinates, but the differences are simple: The number `q i l / R i` is replaced by `(1 - ∑ m, t m) * (q i l / R i) + t l`. Take the inequalities of `PiercingPointsOfSolidThatIsNotLocallyRupert` and
`ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert` for the tip. The coordinates of the tip cancel in some of them. The altitude in the face of `x i`, `x j` and the tip has the coordinates `W j * z`, `W i * z` and `-(W i + W j) * t k` with `z = 1 - ∑ l, t l + t k`. So after a
division, only `t k / (1 - ∑ l, t l)` occurs in its inequality. The hard part is `0 < q i i` if one coordinate of the tip is negative. Then the other two are large enough, by the inequality for the angles, and the altitude for one of them gives the sign. -/
def BoundsForAnArbitraryTipFromTheRightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)) → (∀ i, R i = ∑ l, q i l - 1) → (∀ l, W l = ‖![x 0, x 1, x 2] l - O‖ ^ 2) →
    (∀ i, 0 < R i ∧ ∀ l, 0 < q i l) ∧
    (∑ i, q i i / R i ≤ 1 ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * (q i i / R i) ≤ W k * (1 - q i i / R i - q j j / R j)) ∧
    (∀ i j, i ≠ j → ∑ l, W l * t l ^ 2 ≤ W i * t i + W j * t j ∧ (x 6 ≠ O → 0 < t i ∨ 0 < t j)) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      q i k / R i + (q i k / R i * ((W 0 * W 1 + W 1 * W 2 + W 2 * W 0) / (W i * W j)) - 1) * (t k / (1 - ∑ l, t l)) ≤ 1 ∧
      R i * (t k / (1 - ∑ l, t l)) < 1 - q i k

/-- **The comparison solid with a right-angled tip has the same faces.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O` and `t` are as in `RightAngledTipForSolidThatIsNotLocallyRupertExists`. Suppose that the solid is not locally Rupert. Replace the tip by
`O`. Then the ten triangles of the type of the Septopert that are faces before are faces after it, and an outer normal of a face without the tip is still an outer normal. If the coordinates `t l` of the old tip are not negative, then the outer normals of the three faces that have one
vertex next to the tip have positive products with the new edges at the tip, too. So the new solid satisfies the conditions on the faces in the theorems about right-angled tips. It is not claimed that the new solid is not locally Rupert.

Why: By `BoundsForAnArbitraryTipFromTheRightAngledTip` the coordinates `q i l` are positive. This gives the three faces at `O`. Take another face, with the outer normal `m`, and a vertex `x 3`, `x 4` or `x 5` of it, with the number `i`. The distance of `O` from its plane, times `R i`, is
the sum of the distances of `x 0`, `x 1`, `x 2`, times `q i l`. So it is positive. -/
def SolidWithTheRightAngledTipHasTheSameFaces : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (Function.update x 6 O) s m) ∧
    (∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x s m → IsOuterNormal (Function.update x 6 O) s m) ∧
    ((∀ l, 0 ≤ t l) → ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal (Function.update x 6 O) s m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - O⟫)

end RightAngledComparison

section LengthsForAnyTip

open scoped RealInnerProductSpace

/-- **A solid that contains a triangle on three perpendicular axes, and is narrow in one direction, is Rupert.** The solid is any finite set of points whose hull has inner points. It contains the three points at the distances `L l` from `o` on three perpendicular axes. The point `o` need
not be in the solid. Let `L k ≤ L j` for two of the axes. Suppose that the solid has at most the width `L k` along the axis `k`, and at most the width `a` along the third axis `i`. If `a ≤ (√2 - 1) / 2 * L k`, then the solid is Rupert. The factor is `.2071`. Nothing is assumed about the
width along the axis `j`, and nothing about `L i`.

`BoxCornerWithAShortEdgeIsRupert` is the case where the solid is in the box with the edges `L l`, contains `o`, and `a = L i`.

An example has the points `(1, 0, 0)`, `(0, 5, 0)`, `(0, 0, 5)`, `(1, 1, 1)`, with `a = 1`.

Why: Look along the axis `j`. The shadow is in a rectangle with the sides `L k` and `a`. Take the triangle of the three points, with the side `PQ` between the axes `j` and `k`. Its length `N` is at least `√2 L k`, and at most `√2 L j`. Twice the area of the triangle is larger than
`L j * L k`. So the rectangle fits into the triangle, with the side `L k` on `PQ`, if `a N² ≤ (N - L k) L j L k` (`TriangleHoldsBoxAroundShadowIsRupert`). The two bounds for `N` give this. -/
def TriangleOnThreeAxesInANarrowSolidIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³) (a : ℝ), Orthonormal ℝ e → (∀ l, 0 < L l) → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) → ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L k ≤ L j →
    (∀ v ∈ V, ∀ w ∈ V, ⟪e k, w - v⟫ ≤ L k ∧ ⟪e i, w - v⟫ ≤ a) → a ≤ (√2 - 1) / 2 * L k → IsRupert V

/-- **A solid that contains a long triangle on three perpendicular axes is Rupert.** The solid and the three points are as in `TriangleOnThreeAxesInANarrowSolidIsRupert`. Suppose that for two of the axes the solid has at most the width `L j` along the axis `j`. If the third length is at
least `2 + √2 = 3.4143` times as large as each of these two, then the solid is Rupert. Nothing is assumed about the width along the third axis.

`BoxCornerWithALongEdgeIsRupert` is the case where the solid is in the box with the edges `L l` and contains `o`.

An example has the points `(7, 0, 0)`, `(0, 2, 0)`, `(0, 0, 2)`, `(1, 1, 1)`.

Why: Look along the long axis. The proof of `BoxCornerWithALongEdgeIsRupert` uses only the triangle of the three points and the shadow. -/
def LongTriangleOnThreeAxesIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) → ∀ i, (∀ j, j ≠ i → (∀ v ∈ V, ∀ w ∈ V, ⟪e j, w - v⟫ ≤ L j) ∧ (2 + √2) * L j ≤ L i) → IsRupert V

/-- **The lengths for an arbitrary tip of a Nopert.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O`, `t`, `q` are as in `RightAngledTipForSolidThatIsNotLocallyRupertExists`: From `O` the three sides of the base triangle are seen under right angles, and `t` and `q`
are the coordinates of the tip `x 6` and of `x 3`, `x 4`, `x 5`. Let `L l` be the distance from `O` to `x l`. The three lengths are arbitrary. If the solid is not Rupert, then for each order `i`, `j`, `k` of the axes:
- If `t j` and `t k` are not negative, then `L i` is less than `2 + √2` times the larger one of `L j` and `L k`.
- If `t i` and `t k` are not negative and `L k ≤ L j`, then `L i` is larger than `(√2 - 1) / 2` times `L k`.
- If `t i ≤ 0 ≤ t k` and `L k ≤ L j`, then the same is true for `L i * (M - t i)` in the place of `L i`. Here `M` is any number that is at least `1` and at least each coordinate `q n i`. The solid has at most this width along the axis `i`.

At most one of the numbers `t l` is negative, by `BoundsForAnArbitraryTipFromTheRightAngledTip`. For `t = 0` this is `LengthsAtTheRightAngledTipOfANopert`.

Why: The points `x 0`, `x 1`, `x 2` are on the three axes. Along an axis with `0 ≤ t l`, all coordinates are between 0 and 1. For the points `x 3`, `x 4`, `x 5` this holds since `q n l + R n * t l / (1 - ∑ m, t m)` is a coordinate for the old tip, which is less than 1. For the tip it
follows from the angles at the tip. So `LongTriangleOnThreeAxesIsRupert` and `TriangleOnThreeAxesInANarrowSolidIsRupert` apply. The point `O` is in general not in the solid. The passage is not a small motion. -/
def LengthsForAnArbitraryTipOfANopert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)) → (∀ l, L l = ‖![x 0, x 1, x 2] l - O‖) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ t k →
      (0 ≤ t j → L i < (2 + √2) * max (L j) (L k)) ∧
      (L k ≤ L j → 0 ≤ t i → (√2 - 1) / 2 * L k < L i) ∧
      (L k ≤ L j → t i ≤ 0 → ∀ M, 1 ≤ M → (∀ n, q n i ≤ M) → (√2 - 1) / 2 * L k < L i * (M - t i))

end LengthsForAnyTip

section OppositeEdges

open scoped RealInnerProductSpace

/-- **An inequality for two opposite edges that does not contain the tip.** The solid has the type of the Septopert: ten triangular faces, the tip `x 6` with the neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5`, where
`x (l + 3)` is opposite to `x l`. The outer normals of the three faces that have one vertex next to the tip have positive products with the three edges at the tip. The angles at the tip and the lengths are arbitrary. For different `i`, `j`, `k` take the edge `e` from the vertex `i` of
the base `x 0`, `x 1`, `x 2` to the vertex opposite to `j`. If the solid is not locally Rupert, then

* the vertex opposite to `k` is not lower than the one opposite to `j`, in the direction `e`, or
* the edge `e` and the edge from the vertex `j` of the base to the vertex opposite to `k` do not form an acute angle, as vectors.

The tip does not occur in the two products. For fixed `i`, the first case holds for at most one of the two orders of `j` and `k`: The two products are for two angles of one triangle, and their sum is the square of a side. So the second case holds for one order at least.

For right angles and equal lengths at the tip, the first case is impossible, see `OppositeEdgesAtARightAngledTipFormNoAcuteAngle`.

Why: If both cases fail, then these are the first two conditions of `OppositeEdgesAtAnAcuteAngleAreLocallyRupert` for the edge `e`. The other conditions always hold. Let `q` be the coordinates of `PiercingPointsOfSolidThatIsNotLocallyRupert`. The normal of the face at the vertex `j` does not
point down, since `1 ≤ q j j + q j i`. The normal of the face at the tip without the vertex `i` points up, since `q j i < 1`. The tip is lower than the vertex `k`: The angles at the tip are at least 90 degrees, and the altitudes there (`AltitudesAtTheTipOfSolidThatIsNotLocallyRupert`) bound
the product of the edges to the vertices `j` and `k`. -/
def OppositeEdgesOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0 ∨ ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0

/-- **For right angles and equal lengths at the tip, opposite edges form no acute angle.** The solid is as in `OppositeEdgesOfSolidThatIsNotLocallyRupert`. Suppose also that the three angles at the tip are right angles, and that the three edges there have the same length. If the solid is
not locally Rupert, then for all six orders `i`, `j`, `k` the edge from the vertex `i` of the base to the vertex opposite to `j`, and the edge from the vertex `j` of the base to the vertex opposite to `k`, do not form an acute angle, as vectors.

No symmetry is assumed for the vertices `x 3`, `x 4`, `x 5`. For the symmetric solids in `EveryTipBeyondTheEdgeWallIsLocallyRupert` with the tip `0`, the six products are `x ^ 2 + 2 d x - x - d`. So this is the edge wall of these solids.

Why: By `SixProductsOfRightAngledSolidThatIsNotLocallyRupert`, the first case of `OppositeEdgesOfSolidThatIsNotLocallyRupert` is impossible. -/
def OppositeEdgesAtARightAngledTipFormNoAcuteAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0

end OppositeEdges

section NearTheSeptopertFamily

/-! ## Solids close to the Septopert family -/

open scoped RealInnerProductSpace

/-- **Close to the Septopert, a solid without one of the three mirrors is Rupert.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the same distance `L` from the origin. The solid has these three vertices, the tip
`t (p 0 + p 1 + p 2)` with `0 ≤ t ≤ 1 / 24`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. If `q` has the number `z` on the diagonal and `x` everywhere else, then the solid is a member of the family of the
Septopert, and it has three mirrors: the exchanges of two axes. Here each entry of `q` may differ from this by `3 / 500 * (1 - 16 t)`. This is `3 / 500` if the tip is the origin, and it decreases to `1 / 500` for `t = 1 / 24`. If the exchange
of the axes `i` and `j` changes `q`, then the solid is Rupert. Nothing is assumed about the two other exchanges.

The three inequalities for `z` and `x` describe a triangle. The SeptopertM7 (`z = 2 / 7`, `x = 11 / 14`, `t = 0`) is on its boundary, where `x - z = 1 / 2`. The bound for the changes is explicit: This is not only a theorem about
arbitrarily small changes. The hypotheses can hold: `SlideCore.Example.isRupert` is the SeptopertM7 with one coordinate changed by `1 / 200`.

Why: Compare the solid with its mirror image, in a view with a pentagon as shadow, and let one side of the pentagon slide along itself. A third corner stays where it is. The two other corners react in opposite directions: one moves in, and the
other one moves out. The one that needs help reacts more, so there is a time at which both are inside, and then a small turn also moves the first three corners inside. -/
def SolidNearTheSeptopertWithoutAMirrorIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x t L : ℝ) (i j : Fin 3), 0 < L → (∀ k l, ⟪p k, p l⟫ = if k = l then L ^ 2 else 0) → 0 ≤ t → t ≤ 1 / 24 →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ k l, |q k l - if k = l then z else x| ≤ 3 / 500 * (1 - 16 * t)) →
    (∃ k l, q (Equiv.swap i j k) (Equiv.swap i j l) ≠ q k l) →
    IsRupert ({t • (p 0 + p 1 + p 2), p 0, p 1, p 2} ∪ Finset.univ.image fun k => ∑ l, q k l • p l)

/-- **Close to the Septopert, a solid that is not Rupert is a member of the family.** The solid is as in `SolidNearTheSeptopertWithoutAMirrorIsRupert`: It has the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, at the same distance `L`
from the origin, the tip `t (p 0 + p 1 + p 2)`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. The matrix `q` is close to one with `z` on the diagonal and `x` everywhere else. If the solid is not Rupert, then all
diagonal entries of `q` are equal, and all others are equal. So the solid has all three mirrors.

This does not say that the members of the family are not Rupert. The three lengths must be equal, and the three angles at the origin must be right angles.

Why: Each exchange of two axes preserves `q`, by `SolidNearTheSeptopertWithoutAMirrorIsRupert`. The three exchanges move each diagonal entry to each other diagonal entry, and each of the other entries to each of the others. -/
def NopertNearTheSeptopertIsInTheFamily : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x t L : ℝ), 0 < L → (∀ k l, ⟪p k, p l⟫ = if k = l then L ^ 2 else 0) → 0 ≤ t → t ≤ 1 / 24 →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ k l, |q k l - if k = l then z else x| ≤ 3 / 500 * (1 - 16 * t)) →
    ¬ IsRupert ({t • (p 0 + p 1 + p 2), p 0, p 1, p 2} ∪ Finset.univ.image fun k => ∑ l, q k l • p l) →
    ∃ z' x', ∀ k l, q k l = if k = l then z' else x'

/-- **Close to the Septopert, a solid with two different lengths of the axes is Rupert.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these three vertices, the
tip `0`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. As in `SolidNearTheSeptopertWithoutAMirrorIsRupert`, the matrix `q` is close to one with `z` on the diagonal and `x` everywhere else, here with errors up to
`3 / 500`. The axis `i` is longer than the axis `k`. Let `M` be the mean of these two lengths. They differ by at most `M / 25`, and the third length is within `M / 50` of `M`. It can be anywhere in this range, also longer than `L i` or
shorter than `L k`.

The exchange of the axes `i` and `k` may change the entries of `q`, but not too much: by at most `(L i - L k) / (2 (L i + L k))`. So the difference of the lengths dominates. The lengths are positive by these hypotheses. They can hold:
`LongerAxis.Example.isRupert` is the SeptopertM7 with the lengths 1.01, 1, 0.99.

Why: Compare the solid with its image under the exchange of the axes `i` and `k`, in a view with a pentagon as shadow, and let one side of the pentagon slide along itself. The vertex on the third axis stays where it is. In this view the change of
the two lengths moves both upper corners of the inner copy down and to the inside. -/
def SolidNearTheSeptopertWithALongerAxisIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x : ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    L k < L i → L i - L k ≤ (L i + L k) / 50 → |2 * L j - (L i + L k)| ≤ (L i + L k) / 50 → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ a b, |q a b - if a = b then z else x| ≤ 3 / 500) →
    (∀ a b, 2 * (L i + L k) * |q a b - q (Equiv.swap i k a) (Equiv.swap i k b)| ≤ L i - L k) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, q a b • p b)

/-- **A member of the Septopert family with unequal axes is Rupert.** The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, and the vertices `z p 0 + x p 1 + x p 2`, `x p 0 + z p 1 + x p 2`,
`x p 0 + x p 1 + z p 2`. If the three lengths are not all equal, but differ by at most 4 percent of their mean, then the solid is Rupert. The inequality for the lengths also says that they are positive.

Why: Use `SolidNearTheSeptopertWithALongerAxisIsRupert` for the longest axis and the shortest one. No exchange changes the matrix. -/
def SeptopertWithUnequalAxesIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (z x : ℝ) (L : Fin 3 → ℝ), (∀ i j, L i - L j ≤ (L i + L j) / 50) → (∃ i j, L i ≠ L j) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, (if a = b then z else x) • p b)

end NearTheSeptopertFamily

section CoordinatesBelowOne

/-! ## The type of the Septopert, if the coordinates of the lower vertices from the tip are below one -/

open scoped RealInnerProductSpace

/-- **The view through two piercing points, if the coordinates are below one.** The solid is as in `ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert`, but the outer normals of the three faces with one vertex next to the tip need not have positive
products with the edges at the tip. Instead of that, suppose only that `q i l < 1` for `i ≠ l`: The vertex `x (3 + i)` is on the same side as the tip of the plane through `x l` that is parallel to the face at the tip without `x l`. If all the products are positive,
then this is true, so this statement contains the old one. The lengths and the angles are arbitrary, and the conclusion is the same: If the solid is not locally Rupert, then in the direction `u` the end of the edge `i` is not higher than the end of the edge `k`.

Why: The view and the proof are the same. The quadrilateral is the shadow if two of the three normals have positive products with `u`. One of them can have one negative product with an edge at the tip. But its product with the part of `u` that belongs to
the other two edges is positive: The face contains two vertices away from the tip, with a coordinate below one, and the part of `u` is between their directions. -/
def ViewThroughTwoPiercingPointsForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6) →
      ⟪![x 0, x 1, x 2] i - x 6, u⟫ ≤ ⟪![x 0, x 1, x 2] k - x 6, u⟫

/-- **Piercing numbers and lengths at a right-angled tip, if the coordinates are below one.** The solid is as in `ViewThroughTwoPiercingPointsForCoordinatesBelowOne`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from
the tip to `x l`. If the solid is not locally Rupert, then the inequalities of `PiercingNumbersAndLengthsAtARightAngledTip` hold. That statement is the special case where the products of the normals are positive.

Why: This is `ViewThroughTwoPiercingPointsForCoordinatesBelowOne`, with the products for right angles. -/
def PiercingNumbersAndLengthsForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * c i ≤ W k * (1 - c i - c j) ∧ c i * (W i + W j) < W j

/-- **The altitudes at a right-angled tip, if the coordinates are below one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces and right angles at the tip. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the
three edges at the tip, and `q i l < 1` for `i ≠ l`. If the solid is not locally Rupert, then `1 ≤ q i i + q i l` for all `i ≠ l`. In other words, `x (3 + i)` is not on the same side as the tip of the plane through `x i` and `x l` that is parallel to the third edge.
If the products of the outer normals with the edges at the tip are positive, this is a part of `PiercingPointsOfSolidThatIsNotLocallyRupert`. Here they may be negative.

Why: Suppose that `q i i + q i j < 1`, and let `k` be the third edge. The view along the altitude in the face with the edges `i` and `j` shows that the outer normal of the face at `x j` has a negative product with it. From this and from views close to the direction of an edge (`ViewCloseToAnEdgeForCoordinatesBelowOne`) it follows that the other five inequalities hold, and that `x j` is the highest edge over the plane of `x 3`, `x 4`, `x 5`, then `x i`, then `x k`. There are two more tests.
If `W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j`, then `TwoSignsForCoordinatesBelowOne` applies to the order `i`, `j`, `k`. If the edge from `x j` to `x (3 + k)` and the edge from `x i` to `x (3 + j)` form an acute angle, and `x (3 + j)` is higher than
`x (3 + k)` in the direction of the second edge, then `OppositeEdgesAtAnAcuteAngleAreLocallyRupert` applies. Both tests cannot fail: The equations of the faces and the order of the heights give a lower bound for the distance between `q k k` and `q i k`, and with this bound the two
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

Why: Let `B l = x l` and `A l = x (3 + l)`. Look from `B k` to `B j`. By the first condition the outline, after a small tilt, is the pentagon tip, `B i`, `A j`, `A i`, `B j`. If `W j * q i j < W k * q i k`, then `EdgeViewOfRightAngledTipIsLocallyRupert` applies.
Its last inequality is always true, or the solid is locally Rupert for another reason (`PiercingNumbersAndLengthsForCoordinatesBelowOne`). In the other case, turn the view from this direction to the one from `B k` to `A i`. The view stays parallel to the face `B j`, `B k`,
`A i`, and the outline stays the same. The tip is lower than its two neighbors, and `A i` is higher than `B i` on the way. `A j` is lower than `B i` at the beginning, and higher at the end by the last inequality. Shortly after they have the same height, the heights go up from the tip
over `B i` and `A j` to `A i`. So the outline has one hill (`OneHillNextToAViewIsLocallyRupert`).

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
The vertex `B i` is lower than the tip, and it is the farthest corner from the line through the tip and `B k`, because `q j i < 1`. So `LevelLineOfRimIsLocallyRupert` applies, if `A i` is lower than `B i`. This is true if `W i * (1 - q i i) < r * W k * q i k`. The outline is this pentagon
if `r * q i i < q i j + q i k - 1`. There is such a number `r` if `W i * q i i * (1 - q i i) < W k * q i k * (q i j + q i k - 1)`. This inequality is not a hypothesis, because it follows from `PiercingNumbersAndLengthsForCoordinatesBelowOne` and `AltitudesForCoordinatesBelowOne` if
the solid is not locally Rupert. -/
def TwoSignsAndOneProductForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ m n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → IsOuterNormal x {3, 4, 5} n →
      0 < ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → 0 < ⟪n, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ →
      (W j * q i j ≤ W k * q i k ∨ W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A vertex over the foot of an altitude, or beyond it.** The solid is as in `TwoSignsAndOneProductForCoordinatesBelowOne`. The numbers `c l` are the piercing numbers of `ThreeStripsAtTheTip`, and their sum is `1`. If the solid is not locally Rupert, then the tip is straight over the orthocenter
of the triangle `x 0`, `x 1`, `x 2`, and the planes through the sides of this triangle and `x 3`, `x 4`, `x 5` are the walls of a right prism. For the order `i`, `j`, `k`, the inequality `q i j * c k ≤ q i k * c j` says that `x (3 + i)` is over the foot of the altitude from `x i`, or over a point of the line
through `x j` and `x k` on the side of `x k` of this foot. If also the direction from `x k` to `x j` has positive products with the two normals, then the solid is locally Rupert. The lengths of the edges at the tip do not occur.

Why: Since the sum is `1`, the inequalities `W i * c i ≤ W k * (1 - c i - c j)` of `PiercingNumbersAndLengthsForCoordinatesBelowOne` for all orders say that the products `W l * c l` are equal. So `W j * q i j ≤ W k * q i k`, and `TwoSignsAndOneProductForCoordinatesBelowOne` applies. -/
def VertexOverTheFootOfAnAltitudeForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ∑ l, c l = 1 →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ m n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → IsOuterNormal x {3, 4, 5} n →
      0 < ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → 0 < ⟪n, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ → q i j * c k ≤ q i k * c j →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two opposite right-angled corners.** The solid is as in `TwoSignsAndOneProductForCoordinatesBelowOne`: It has the type of the Septopert, with right angles at the tip `T = x 6`, and `q i l < 1` for `i ≠ l`. Suppose that the products `q i l * W l` for `i ≠ l` have one value `D`. This is the inner product of the edges from `T`
to `x (3 + i)` and to `x l`. In other words, there is a point `Q` on the line through `T` that is perpendicular to the plane of `x 0`, `x 1`, `x 2`, and `x (3 + i) = Q - t i (x i - T)`. So the triangle `x 3`, `x 4`, `x 5` is seen from `Q` at right angles, and the three edges at `Q` are parallel to those
at `T`. The number `t i` is `q j i - q i i`, for any `j ≠ i`.
- If the numbers `t i` are not all equal, then the solid is locally Rupert.
- If the solid is not Rupert, then it is in the family of the Septopert: The three edges at the tip have the same length, and the numbers `q i i` are equal.

Why: Each vertex `x (3 + i)` is in the direction `x j - x k` at the same height as the tip, so equality holds in the first inequality of `TwoSignsAndOneProductForCoordinatesBelowOne`. Since `x (3 + j)` and `x (3 + k)` are in the face at `x i`, the products of its normal with the edges to `x j` and `x k` have the ratio `t k : t j`.
The same is true for the normal of `x 3`, `x 4`, `x 5`. So for `t j < t k` both signs are right. If the `t i` are equal, then the two triangles are parallel, and `TwoParallelTrianglesAreRupertOrSymmetric` applies. -/
def OppositeRightAngledCornersAreRupertOrSymmetric : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (D : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ i l, i ≠ l → q i l * W l = D) →
    ((∃ i j, i ≠ j ∧ q j i - q i i ≠ q i j - q j j) → IsLocallyRupert (Finset.univ.image x)) ∧
      (¬ IsRupert (Finset.univ.image x) → (W 0 = W 1 ∧ W 1 = W 2) ∧ q 0 0 = q 1 1 ∧ q 1 1 = q 2 2)

/-- **Three vertices over the feet of the altitudes.** The solid is as in `VertexOverTheFootOfAnAltitudeForCoordinatesBelowOne`, with `c 0 + c 1 + c 2 = 1`, and each of `x 3`, `x 4`, `x 5` is over the foot of an altitude of the triangle `x 0`, `x 1`, `x 2`: `q i j * c k = q i k * c j`. Let `s i = R i * (1 - c i)`. This is also
`q i j + q i k - 1`. The six numbers `c i`, `s i` with one equation determine the solid up to the lengths at the tip. Suppose that the solid is not locally Rupert.
- For each order `i`, `j`, `k`: If `s k * c k < s j * c j`, then `c j * (s i + s j - s k) ≤ c k * (s i + s k - s j)`.
- If `c k ≤ c j` and `s k ≤ s j`, then both are equalities. So the vertex with the larger `c` has the smaller `s`. In particular, if the three `c i` are equal, then the three `R i` are equal, too. This is the family of the Septopert, because then the three edges at the tip have the same length.
- If `q i l = D * c l` for all `i ≠ l` with one number `D`, then the three `c i` are equal and the three `R i` are equal. This is the case of `OppositeRightAngledCornersAreRupertOrSymmetric`.

The first inequality can be true for all six orders if the `c i` are not equal, for instance for `c = (17, 16, 15) / 48` and `s = (253, 264, 275) / 480`. The statement does not decide these solids. `VerticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric` does.

Why: The normals of the faces can be computed. Up to positive factors, the products of the edge from `x k` to `x j` with the normals at `x i` and of `x 3`, `x 4`, `x 5` are `s j * c j - s k * c k` and `c j * (s i + s j - s k) - c k * (s i + s k - s j)`.
If both are positive, then `VertexOverTheFootOfAnAltitudeForCoordinatesBelowOne` applies. -/
def VerticesOverTheFeetOfTheAltitudesOfNopert : Prop :=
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

/-- **Three vertices over the feet of the altitudes: the solid is Rupert or in the family of the Septopert.** The solid is as in `VerticesOverTheFeetOfTheAltitudesOfNopert`. It has the type of the Septopert with all ten faces, right angles at the tip `x 6`, `q i l < 1` for `i ≠ l`, and `c 0 + c 1 + c 2 = 1`. Each of `x 3`, `x 4`, `x 5`
is over the foot of an altitude of the triangle `x 0`, `x 1`, `x 2`: `q i j * c k = q i k * c j`. The heights `R 0`, `R 1`, `R 2` are arbitrary, so this is a family with five parameters, up to scaling. If the solid is not Rupert, then the three edges at the tip have the same length, and the three numbers `q i i` are equal.

Why: If the solid is not locally Rupert, then the tip is straight over the orthocenter of the triangle, and `W l * c l` is constant. If all `c l` are equal, then `VerticesOverTheFeetOfTheAltitudesOfNopert` says that the heights are equal, too. Otherwise let `c i` be the largest and `c j` the smallest of the three numbers.
There is a view in which `x k`, `x i`, `x (3 + k)`, `x j` is a kite, and the other three vertices are strictly inside (`RightAngledTipWithAKiteIsRupert`). The kite and its mirror image have the same outline, but the depths of `x i` and `x j` are different. So a small turn makes room at both side corners, and the solid is Rupert.
This passage is not close to the trivial one.

The three vertices are inside because of the altitudes (`AltitudesForCoordinatesBelowOne`). With `s l = R l * (1 - c l)`, they say `c k ≤ s l * (1 - c k)`, and `q l k < 1` says `s l * c j < c k`, for all orders `j`, `k`, `l`. For the largest `p`, the smallest `q` and the other one `r` of the numbers `c`, and `σ = s k`, we have
`p / (1 - p) ≤ σ < q / p`. The two inequalities `p - q < r * σ ^ 2` and `(p - q) * (1 + σ) < σ * (1 - r - r * σ)` follow from this, and they are the conditions for the two vertices and the tip. No other view is needed.

An example has edges of the lengths 40, 41, 42 at the tip, and `q l m = D l * c m` for `l ≠ m`, with `D = (7 / 3, 37 / 16, 16 / 7)`. For this solid, the inequalities of `VerticesOverTheFeetOfTheAltitudesOfNopert` and `AltitudesForCoordinatesBelowOne` are true. -/
def VerticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric : Prop :=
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

Then the solid is locally Rupert. For `t = 1` and `q j i < 1` this is `EdgeViewWithALevelLineIsLocallyRupert` for a solid with ten faces: The conditions on the normals are the third and the fourth inequality there, and the first condition is always true.

Why: Tilt the view a little away from `B i`. If the product in the last condition is positive, then the outline is the quadrilateral tip, `B i`, `A j`, `B k`. The tip is higher than `B i`, and `B i` is higher than the other two corners, so there is one hill. Otherwise the outline is
the pentagon tip, `B i`, `A j`, `A i`, `B k`. The tip is the only corner that is higher than `B i`, and `B i` is farther from the line through the tip and `B k` than its two neighbors, because of `q j i < 1`. So `LevelLineOfRimIsLocallyRupert` applies. -/
def ViewCloseToAnEdgeIsLocallyRupert : Prop :=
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

/-- **A view close to the direction of an edge, for right angles at the tip.** This is `ViewCloseToAnEdgeIsLocallyRupert` for a solid as in `AltitudesForCoordinatesBelowOne`: The three angles at the tip are right angles, and `q i l < 1` for `i ≠ l`. The number `W l` is the
squared length of the edge from the tip to `x l`. For the order `i`, `j`, `k` and the view `v = (x j - x 6) - t (x k - x 6)` with `0 < t ≤ 1`, only these conditions are left:
- the outer normal of the face with `x i` as the only vertex next to the tip has a positive product with `v`, and `W j * q j j < t * W k * q j k`,
- the outer normal of the face with `x k` as the only vertex next to the tip has a positive product with `v`, or both `W j * q i j < t * W k * q i k` and the outer normal of `x 3`, `x 4`, `x 5` has a positive product with `v`.

All of them are linear inequalities for `t`, so for each of the six orders one has to test whether two intervals are empty. For `t = 1` this is `EdgeViewOfRightAngledTipIsLocallyRupert`. A smaller `t` can be used if one of the conditions on the normals is an equality for `t = 1`, or has
the wrong sign. If a solid has a mirror that exchanges the edges `j` and `k`, then `W j * q i j = W k * q i k`, so the second alternative fails for this order.

Why: `x i` has the same height as the tip, and the other conditions of `ViewCloseToAnEdgeIsLocallyRupert` are true, or the solid is locally Rupert because of a triangular shadow. -/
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
right sign or are zero, and inside they have the right sign. The heights go up from `B i` over `A j` to `A i`, and `T` is lower than one of its neighbors. So only `A i` or `B j` can be a peak. They are neighbors, and the outline has one hill (`OneHillNextToAViewIsLocallyRupert`). -/
def ViewFromAVertexIsLocallyRupert : Prop :=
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
- `OppositeEdgesAtAnAcuteAngleAreLocallyRupert`. Here `l = 1` on the first segment.

There are solids for which the conditions fail at both ends of the first segment, but not between them, and for which these two older statements and `ViewCloseToAnEdgeForCoordinatesBelowOne` fail for all six orders. One of them is an example in the proof (`Below.exampleView`). `SixTestsForCoordinatesBelowOne`, which is not about outlines with one hill, does apply to it.

Why: This is `ViewFromAVertexIsLocallyRupert`. For right angles `B j` is always higher than the tip in the direction `v`. -/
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

Then the solid is locally Rupert. If all products are positive, then the first two conditions are true, and the last one is, too, or the solid is locally Rupert for another reason (`PiercingPointsOfSolidThatIsNotLocallyRupert`).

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

In `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert` the outer normals of `x 0`, `x 4`, `x 5` and `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` have positive products with the three edges. Then the six numbers are less than `1`. The converse is not true, so the condition here is weaker, but
the tenth face `x 3`, `x 4`, `x 5` is used.

Why: Suppose that an angle is acute, and take the largest of the three products of the edges, say of the edges to `x 0` and `x 1`. At most one of the products of the normal of `x 2`, `x 3`, `x 4` with these two edges is not positive, so we can suppose that the one with the edge to `x 0` is positive.
Look along the edge to `x 0`, and tilt the view a little away from the other two edges. The outline is the tip, `x 1`, `x 3`, `x 2`, and there can be one or two more corners between `x 1` and `x 3`: `x 5`, or `x 5` and `x 4`. With four or five corners there is one hill. With six corners there is one hill, or `x 5`
is lower than `x 1` and `x 4`. In that case the view next to the edge to `x 1` has one hill (`OneHillNextToAViewIsLocallyRupert`). -/
def NoAcuteAngleAtTheTipOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i j, i ≠ j → q i j < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0

end CoordinatesBelowOne

section AcuteBase

open scoped RealInnerProductSpace

/-- **The view along an altitude, if the coordinates are below one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges
at the tip, and `q i l < 1` for `i ≠ l`. The vector `u` has the direction of the altitude from the tip in the face with the edges to `x i` and `x j`. So `x i` and `x j` have the same height in the direction `u`. Suppose that the outer normal of the face that contains only `x j` of
the three vertices `x 0`, `x 1`, `x 2` has a positive product with `u`. If the solid is not locally Rupert, then `x (3 + i)` is not lower than `x i` in the direction `u`. The lengths and the angles are arbitrary.

In `AltitudesAtTheTipOfSolidThatIsNotLocallyRupert` nine products of normals have to be positive, here only one. For right angles at the tip `AltitudesForCoordinatesBelowOne` says that this condition is not needed. For other angles this is open.

Why: Turn the view `u` a little toward the edge to `x i`, and then a little such that the tip is hidden. The outline is `x i`, `x j`, `x (3 + i)`, `x k`, and then there can be `x (3 + j)`, or `x (3 + j)` and `x (3 + k)`. If the conclusion is false, then the heights go down from `x i` to
`x k`. If `x (3 + k)` is a corner, then it is not lower than both of its neighbors. So there is one hill (`OneHillNextToAViewIsLocallyRupert`). -/
def AltitudeForCoordinatesBelowOneAtAnyMetric : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → ∀ u m : ℝ³,
      u = ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ • (![x 0, x 1, x 2] i - x 6) + ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ • (![x 0, x 1, x 2] j - x 6) →
      IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 < ⟪m, u⟫ → 0 ≤ ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i, u⟫

/-- **A piercing number and a side of the base.** The solid is as in `AltitudeForCoordinatesBelowOneAtAnyMetric`. Let `R i = ∑ l, q i l - 1` and `c i = q i i / R i`. The number `c i` is the piercing number of the vertex `x (3 + i)`. If the solid is not locally Rupert, then the foot of the altitude
from the tip in the face with the edges to `x i` and `x j` divides the side from `x j` to `x i` such that the part next to `x j` is at least `c i` times the whole side. No condition on the products of the normals is needed, and the lengths and the angles are arbitrary.

Another way to say this: In the direction of the altitude, the face with `x (3 + i)` and without `x i` that is next to the tip is not visible.

Why: Suppose that it is visible. Look along the direction in which this face is seen as a line, in the plane of the tip, `x i` and `x j`. Tilt the view a little such that the tip is hidden. The outline is `x j`, `x i`, `x (3 + j)`, `x k`, and `x (3 + k)` can be a corner between `x i` and
`x (3 + j)`. Now `x i` is higher than `x j`, and `x (3 + j)` is higher than `x k`. If `x (3 + k)` is a corner, then it is not lower than both of its neighbors. So there is one hill. -/
def PiercingNumberAndSideForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j, i ≠ j → c i * ‖![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j‖ ^ 2 ≤ ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫

/-- **The base triangle is acute, if the coordinates are below one.** The solid is as in `AltitudeForCoordinatesBelowOneAtAnyMetric`. If it is not locally Rupert, then the triangle `x 0`, `x 1`, `x 2` has three acute angles. The first part is a stronger inequality. It needs one positive product:
of the outer normal of the face that contains only `x i` of the three vertices with the edge to `x j`.

In `BaseOfSolidThatIsNotLocallyRupertIsAcute` all products of the normals are positive. Then the numbers `q i l` with `i ≠ l` are less than `1`, so for a solid with the tenth face `x 3`, `x 4`, `x 5` that statement is a special case of this one.

Why: The face that contains only `x i` contains `x (3 + j)`, and `q j i < 1`. So its normal has a positive product with the edge to `x j` or to `x k`. By symmetry let it be `x j`. Then `AltitudeForCoordinatesBelowOneAtAnyMetric` applies to `x (3 + j)` and the face with the edges to `x i`
and `x j`. This inequality and `ViewThroughTwoPiercingPointsForCoordinatesBelowOne` together give the first part. The angle at `x i` is acute, because the angles at the tip are not (`NoAcuteAngleAtTheTipOfSolidThatIsNotLocallyRupert`). -/
def BaseIsAcuteForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m → 0 < ⟪m, ![x 0, x 1, x 2] j - x 6⟫ →
        -⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫) ∧
      0 < ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫

/-- **The right-angled tip exists, if the coordinates are below one.** The solid is as in `BaseIsAcuteForCoordinatesBelowOne`, and the conclusion is that of `RightAngledTipForSolidThatIsNotLocallyRupertExists`: If the solid is not locally Rupert, then there is a point `O` on the side of the tip
such that the edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular. The numbers `t l` are the coordinates of the tip `x 6` in the basis of these edges, and `r i l` are those of `x 3`, `x 4`, `x 5`.

This does not say that the solid with the tip `O` has the same faces.

Why: The triangle is acute by `BaseIsAcuteForCoordinatesBelowOne`. Then the construction is the same: `O` is over the orthocenter. -/
def RightAngledTipExistsForCoordinatesBelowOne : Prop :=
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
- `p j`, `p k`, `A i`: The plane is `∑ l, v l - v i / c i = 1`. The number `c i` is the piercing number `q i i / R i` with `R i = ∑ j, q i j - 1`, as in `ThreeStripsAtTheTipIsLocallyRupert`.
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
order, with a small tilt toward `p k`. The outline is a pentagon with the corners `0`, `p i`, `A k`, `A i`, `p k`. If `p k` is lower than the tip, there is one hill. So `⟪p j, p k⟫ ≤ ⟪p i, p k⟫`. The three inequalities of this kind form a
cycle, so the three products are equal, and then the three lengths are equal. So the solid has a third of a turn, and it is locally Rupert by `TwistedSeptopertIsLocallyRupert`. -/
def TipAndCyclicTriangleIsLocallyRupert : Prop :=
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
def TwoViewsWithTheSameQuadrilateralIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (r s h A B : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    i ≠ j → j ≠ k → i ≠ k → 0 < b i j → 0 < b k j → 0 < r →
    (∀ z, z = r ∨ z = s → c j * (1 + z) < 1 ∧ c k * (1 + z) < z ∧ b i j + z * b i k < 0 ∧ 0 < 1 + z * b j k ∧ 0 < H j + z * H k) →
    h * q j i = q k i → h ≤ 1 → A = h * q j k - q k k → B = q k j - 1 + h * (1 - q j j) → 0 < A → 0 < B → r * B < s * A → r * A < s * B → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **The sum of the piercing numbers is one.** The solid is as in `ThreeStripsAtTheTipIsLocallyRupert`, with the nine faces that contain `x 0`, `x 1`, `x 2` or the tip `x 6`. If the sum of the three numbers `q i i / R i` is larger than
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

section PlaneThroughTwoEdges

open scoped RealInnerProductSpace

/-- **The plane through the apexes and one vertex of a pentagonal bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. The plane through `5`, `6` and `0` contains the
edges from `0` to `5` and to `6`. Suppose that it forms an angle of less than 90 degrees with each of the four faces at these two edges. (Each angle is measured at the edge, between the face and the half-plane that contains the
other apex. In the statement it is the angle between two cross products.) Then the solid is locally Rupert, with one possible exception: One of the edges `12`, `23`, `34` is perpendicular to the plane, and the shadow of this edge, which
is a point `c`, forms angles of at least 90 degrees with `0` both at `5` and at `6`. Every vertex of the pentagon can have the name `0`.

In `BipyramidWithSplitRadiiIsLocallyRupert` the view is the same, but there the conditions are about the angles between the radii, and `2` and `3` have to be on different sides of the plane.

An example is given by the apexes `(0, 0, ±10)` and the pentagon `(10, 0, 0)`, `(3, 9, 1)`, `(-8, 6, 0)`, `(-7, -5, 2)`, `(2, -9, -1)`.

Why: Look perpendicular to the plane. By the condition on the angles, the edges `50` and `06` are sides of the outline. So `5`, `0`, `6` are consecutive corners, and they have the same height, say zero. The rest of the outline goes from `6` to `5` along
the pentagon, without `0`, in one of the two directions. The vertex `1` is above the plane and `4` is below. On the way from `1` to `4` the sign of the height changes only once, because the plane cuts the surface in a convex polygon.
A vertex above the plane is higher than one of its two neighbors in the pentagon, because the segment between these neighbors passes through the triangle of the vertex, `5` and `6`, or below the plane. In the same way a vertex below the plane is lower than one
of its neighbors. So this part of the outline has one peak above the plane at most, and one valley below it at most. If it has both, tilt the view a little, such that `5`, `0`, `6` go up or down in the direction that fits. This does not
work if the direction of this part of the outline depends on the tilt. That happens only if an edge of the pentagon is a point `c` on the screen. Then a tilt can make the outline a quadrilateral `5`, `0`, `6`, `c`. If the angle at `5` or `6` is acute, there is
such a tilt with one hill. -/
def PlaneThroughTwoEdgesAtSmallAnglesIsLocallyRupert : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ k ∈ ({1, 4} : Finset (Fin 7)), 0 < ⟪cross (x k - x 0) (x 5 - x 0), cross (x 6 - x 0) (x 5 - x 0)⟫ ∧ 0 < ⟪cross (x k - x 0) (x 6 - x 0), cross (x 5 - x 0) (x 6 - x 0)⟫) →
    (∀ e ∈ ({(1, 2), (2, 3), (3, 4)} : Finset (Fin 7 × Fin 7)), ⟪x e.2 - x e.1, x 5 - x 0⟫ = 0 → ⟪x e.2 - x e.1, x 6 - x 0⟫ = 0 →
      0 < ⟪x 0 - x 5, x e.1 - x 5⟫ ∨ 0 < ⟪x 0 - x 6, x e.1 - x 6⟫) →
    IsLocallyRupert (Finset.univ.image x)

end PlaneThroughTwoEdges

section LevelSideInAFacePlane

open scoped RealInnerProductSpace

/-- **A level side in the plane of a face.** The outline has the five corners `r 0, …, r 4`, next to the view `u`. The side from `r 2` to `r 3` is level (perpendicular to `u`), and it is an edge of a face with the outer normal `m`. Usually `u` is in the plane of
this face. Then the other vertices of the face are on the line of this side on the screen, and `u` itself does not have this outline. We need it for the views that are tilted a little to the hidden side of the face. In the statement:
* Each triangle of a side of the pentagon and another point `x j` has the orientation given by the sign of `σ`. The exception is a point on the line of the side from `r 2` to `r 3`. Then the triangle has this orientation after a tilt in the direction `-m`.
* The corner `r 1` is lower than `r 2` and `r 3`, and `r 4` is at least as high as these two.

Then the solid is locally Rupert. The height of `r 0` does not matter. The solid can have any number of vertices.

Why: Tilt the view in the direction `-m`, and by a much smaller amount in the direction from `r 2` to `r 3`. Then `r 3` is higher than `r 2`. If `r 4` had the same height, it is now higher than `r 3`, because it is behind the plane of the face. So the heights
increase from `r 1` to `r 2` to `r 3` to `r 4`, and the outline has one hill for any height of `r 0`. (At the view `u` itself, `r 2` and `r 4` can be two peaks that are not neighbors. So `OneHillNextToAViewIsLocallyRupert` does not apply directly.) -/
def LevelSideInAFacePlaneIsLocallyRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (r : Fin 5 → Fin n) (u m : ℝ³) (σ : ℝ), Function.Injective r →
    let area := fun i j => det3 (x (r (i + 1)) - x (r i)) (x j - x (r i))
    (∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < σ * area i j u ∨ i = 2 ∧ area i j u = 0 ∧ 0 < σ * area i j (-m)) →
    ⟪u, x (r 3) - x (r 2)⟫ = 0 → ⟪m, x (r 3) - x (r 2)⟫ = 0 → ⟪m, x (r 4) - x (r 2)⟫ < 0 →
    ⟪u, x (r 1)⟫ < ⟪u, x (r 2)⟫ → ⟪u, x (r 3)⟫ ≤ ⟪u, x (r 4)⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A bipyramid seen along one of its faces.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The view `d` is in the plane of the face `235` and perpendicular to the edge `35`. Call a face visible if its outer normal has a positive
product with `d`, and hidden if the product is negative. Suppose that `015`, `345`, `346` and `046` are visible, and `016`, `125` and `236` are hidden. Suppose also that `1` is lower than `5`, and `6` is at least as high as `5`. Then the solid is locally Rupert.

If `d` points away from the vertex `2`, then the last condition says that the angle at the edge `35` between the face `235` and the plane `356` is at least 90 degrees. The height of `0` does not matter. The faces `045` and `126` are not used.

An example is given by the points `(-5, 3, 5)`, `(-3, -4, 5)`, `(0, -4, 2)`, `(0, 0, 0)`, `(-1, 2, 1)`, `(0, 0, 3)`, `(-5, 0, 1)` and `d = (0, 1, 0)`. There `5` and `6` have the same height, so the angle is 90 degrees. With `(-3, 5, 5)`, `(2, 3, 5)`, `(5, -1, 2)`,
`(1, -4, -1)`, `(-1, -1, -3)`, `(2, 0, -1)`, `(-3, -4, 0)` and `d = (-52, 13, -51)` the angle is larger, and `0` is lower than `6`.

Why: If the view is tilted to the hidden side of the face `235`, the outline is the pentagon `0`, `1`, `5`, `3`, `6`. The rest is the argument of `LevelSideInAFacePlaneIsLocallyRupert`. -/
def BipyramidSeenAlongAFaceIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d n015 n125 n235 n345 n016 n236 n346 n046 : ℝ³),
    IsOuterNormal x {0, 1, 5} n015 → IsOuterNormal x {1, 2, 5} n125 → IsOuterNormal x {2, 3, 5} n235 → IsOuterNormal x {3, 4, 5} n345 →
    IsOuterNormal x {0, 1, 6} n016 → IsOuterNormal x {2, 3, 6} n236 → IsOuterNormal x {3, 4, 6} n346 → IsOuterNormal x {0, 4, 6} n046 →
    ⟪n235, d⟫ = 0 → ⟪x 5 - x 3, d⟫ = 0 →
    0 < ⟪n015, d⟫ → 0 < ⟪n345, d⟫ → 0 < ⟪n346, d⟫ → 0 < ⟪n046, d⟫ → ⟪n016, d⟫ < 0 → ⟪n125, d⟫ < 0 → ⟪n236, d⟫ < 0 →
    ⟪x 1, d⟫ < ⟪x 5, d⟫ → ⟪x 5, d⟫ ≤ ⟪x 6, d⟫ →
    IsLocallyRupert (Finset.univ.image x)

end LevelSideInAFacePlane

section TwoWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with two walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
Look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`. They are in the plane of the face `125` and turn about its normal. A face is visible if its normal has a positive product with the view, and hidden if the product is negative. Suppose that `0 < b < a < 1`, and:
* At `w a`, the face `345` is seen from the side, and `346` is hidden. The faces `045` and `046` are visible.
* At `w b`, the face `346` is seen from the side. The faces `016` and `046` are visible.
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.
* The determinant of the directions `5 → 3`, `5 → 1`, `4 → 6` or that of `5 → 3`, `6 → 1`, `4 → 6` has the same sign as the determinant of `5 → 2`, `5 → 1`, `5 → 6`.

All this does not change if a linear bijection `A` is applied to the solid. The statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the angle at the edge `15` between the face `125` and the plane `156` is less than 90 degrees.

Why: Suppose that the image is not locally Rupert. Next to `w a` the outline is the quadrilateral `1 5 4 6`, and the diagonal `14` is in front, so `1` and `4` are at least as high as `5` and `6` there. Next to `w b` the outline is `1 5 3 6`, and now `56` is in front, so `5` is at least as high as `1` and `3`.
Therefore the view `w t` that is perpendicular to the edge `15` has `b ≤ t ≤ a`. If the angle is not less than 90 degrees, then `6` is at least as high as `1` and `5` in this view, and the five inequalities and the condition on the determinants show that `3` is lower than `5`, or `t = b`.
Now tilt the view a little to the hidden side of the face `125`, such that `1` is higher than `5`. The outline is `1 5 3 4 6` or `1 5 3 6` or `1 5 4 6`, with increasing heights from `5` to `1` to `6`. In the pentagon, `3` is lower than `5`. So there is one hill, whatever the height of `4` is.
If `t = b` and `3` has the same height as `5`, one can choose the tilt such that `3` becomes lower than `5` or that the outline is a quadrilateral.

An example is given by the points `(1, 0, 0)`, `(0, 2, 0)`, `(-1, 1, 1)`, `(-1, 0, 1)`, `(1, -1, 0)`, `(0, 0, 1)`, `(0, -1, -1)`, with `a = 1 / 3` and `b = 2 / 7`. There the angle is more than 90 degrees, so this solid is locally Rupert. -/
def BipyramidWithTwoWallsHasAnAcuteAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a → a < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      0 < ⟪cross (A (x 2 - x 5)) (A (x 1 - x 5)), cross (A (x 6 - x 5)) (A (x 1 - x 5))⟫

end TwoWalls

section EdgeViewOfABipyramid

open scoped RealInnerProductSpace

/-- **The heights in the view along an edge of a bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `w = x 6 - x 3` along the edge `36`, the faces `015` and `125` are visible, and `045` is hidden. Then the outline next to this view is the pentagon `0 4 3 2 5`. (In the view `w` itself, `3` and `6` are the same point of the screen.)
* In the view `x 2 - x 3` along the edge `23`, the faces `015` and `016` are visible, and `045` and `046` are hidden. Then the outline next to this view is the quadrilateral `0 5 2 6`.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles. The height of a vertex is its product with the view `w`. If the image is not locally Rupert, then:
* `2` is higher than `3`.
* If in the view `x 0 - x 4` the faces `125` and `126` are not hidden and the face `235` is not visible, then `0` is higher than `4`.
* If this is the case, or if the plane of `0`, `2`, `3` separates `4` from `6` (this means that in the view `w` the diagonal `03` of the pentagon passes in front of the diagonal `24`), then the apex `5` is not higher than `0`, and not higher than `2`.

Why: Next to the view `x 2 - x 3` the outline is the quadrilateral `0 5 2 6`. If this outline never has one hill, then its views have a nonnegative product with each direction `z` for which its four corners turn to the left in the projection along `z`, and a positive product if all four turns are strict.
The direction `w` has this property: The turns at `6` and `2` are strict because `0` and `5` are behind the plane of the face `236`. The turns at `5` and `0` are strict because `0 4 3 2 5` is the outline next to `w`, and `2 5 0` and `5 0 3` are triangles of this pentagon.
So the product of `w` and `x 2 - x 3` is positive, and `2` is higher than `3`. The view `x 0 - x 4` is a limit of views with the outline `0 5 2 6`, too, if the condition in the second item is true. So `0` is higher than `4`.
Now suppose that `5` is higher than `0` or `2`. Tilt the view `w` a little, such that all heights are different. The outline `0 4 3 2 5` does not have one hill, so it has two peaks. `3` is not a peak, because it is lower than `2`, and `0` and `2` are not both peaks, because `5` is not lower than both.
If `4` and `5` are the peaks, both are higher than `0` and `3`. But the diagonal `03` passes in front of the edge `45`, because this edge is on the hidden side of the solid. At the crossing, the point in front is higher, a contradiction.
If `2` and `4` are the peaks, both are higher than `0` and `3`. Then `0` is not higher than `4`, and `03` does not pass in front of `24`.

An example is given by the points `(-2, 3, 3)`, `(-1, 0, -1)`, `(0, 0, -1)`, `(3, -3, 0)`, `(1, 0, 3)`, `(0, 2, 1)`, `(-1, -1, -1)`. It satisfies all conditions, also both in the third item. There `5` is higher than `2`, so this solid is locally Rupert. -/
def HeightsInTheViewAlongAnEdgeOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 6 - x 3⟫ → 0 < ⟪U 1, x 6 - x 3⟫ → ⟪U 4, x 6 - x 3⟫ < 0 →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    let c := 0 ≤ ⟪U 1, x 0 - x 4⟫ ∧ 0 ≤ ⟪V 1, x 0 - x 4⟫ ∧ ⟪U 2, x 0 - x 4⟫ ≤ 0
    let front := det3 (x 2 - x 0) (x 3 - x 0) (x 4 - x 0) * det3 (x 2 - x 0) (x 3 - x 0) (x 6 - x 0) < 0
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      let h := fun i => ⟪A (x 6) - A (x 3), A (x i)⟫
      h 3 < h 2 ∧ (c → h 4 < h 0) ∧ (c ∨ front → h 5 ≤ h 0 ∧ h 5 ≤ h 2)

/-- **Two products at an edge of a bipyramid.** This is the last part of `HeightsInTheViewAlongAnEdgeOfABipyramid` with other names of the vertices: The pentagon is `0 1 2 3 4`, the apexes are `5` and `6`, and the view is along the edge `26`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1`, with the apex `5` and with the apex `6`.
If an image of the solid under a linear bijection is not locally Rupert, then the direction from `6` to `2` has nonnegative products with the directions from `3` to `5` and from `0` to `5`.

Why: The names `0, 1, 2, 3, 4` here are the names `0, 4, 3, 2, 1` there. The two products are the differences of the heights of `3` and `5`, and of `0` and `5`, in the view from `2` to `6`. -/
def ProductsAtAnEdgeOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 4, x 6 - x 2⟫ → 0 < ⟪U 3, x 6 - x 2⟫ → ⟪U 0, x 6 - x 2⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    (0 ≤ ⟪U 3, x 0 - x 1⟫ ∧ 0 ≤ ⟪V 3, x 0 - x 1⟫ ∧ ⟪U 2, x 0 - x 1⟫ ≤ 0) ∨
      det3 (x 3 - x 0) (x 2 - x 0) (x 1 - x 0) * det3 (x 3 - x 0) (x 2 - x 0) (x 6 - x 0) < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      0 ≤ ⟪A (x 2) - A (x 6), A (x 5) - A (x 3)⟫ ∧ 0 ≤ ⟪A (x 2) - A (x 6), A (x 5) - A (x 0)⟫

end EdgeViewOfABipyramid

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
then there would be one hill. If we tilt to the other side, then the hub is hidden, and the outline is the pentagon `3, 6, 1, 2, 5`. Here `2` is lower than `1`, and `5` is lower than `3`. If `6` were higher than `1` or `3`, then there would be one hill. That `5` is lower than `3`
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

Why: Tilt the view a little, so that the face `036` is hidden. The outline is the pentagon `3, 6, 1, 2, 5`. If the solid is not locally Rupert, then `2` is lower than `1` and `3`, and `5` is lower than `3`, and there is not one hill. So `1` and `3` are not lower than `6`, and all three are higher than `5` and `2`. If `2` is lower
than `5`, then the level of `5` leaves the shadow through `5` and the side `12`. If `5` is lower than `2`, then the level of `2` leaves the shadow through `2` and the side `35`. By the first bound for `t`, this corner is the farthest one from this side, and `LevelLineOfRimIsLocallyRupert` applies. -/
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

Why: If `b₁₂ = d₁`, use `TricappedWithFaceParallelToABaseEdgeIsLocallyRupert`. Otherwise take any view of `TwoComparisonsNextToAHubEdge` with `t > 0`. By the condition, the two comparisons follow from three inequalities: `2` is not higher than `5` in the view along `03` (see `HeightsInTheViewAlongAHubEdge`), and the direction in which we turn has nonnegative products with `x 3 - x 0` and `x 3 - x 2`. -/
def TricappedWithTwoSimilarCapsIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → d₃ < 1 → b₁₃ - b₂₃ ≤ (1 - d₂ / b₂₁) * (d₁ + b₂₁) → IsLocallyRupert (Finset.univ.image x)

/-- **A region of sizes of the three caps.** The numbers of the caps are as in `TricappedWithTwoSimilarCapsIsLocallyRupert`, but the last condition there may be wrong. Suppose that `b₁₂ < d₁` and `b₂₃ ≤ d₂`, and that some `t > 0` satisfies seven inequalities between `t` and the nine numbers: the three upper bounds of
`TwoComparisonsNextToAHubEdge`, and four inequalities that say that the two comparisons there are true. Then the solid is locally Rupert, for all lengths and angles.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,12,-1)/19`, `(-6,5,5)/5`, `(4,-2,1)/5`. The numbers are `d₁, b₁₂, b₁₃ = 6, 5, 5`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 1, 3`, and `t = 1` is possible.
Here `b₁₃ - b₂₃ = 9/2` is larger than `(1 - d₂ / b₂₁) (d₁ + b₂₁) = 4`.

Why: Suppose that the solid is not locally Rupert. Let `u` be the direction in which we turn, and `y = x 3 - x 2`. The inequalities for the views in the plane of the base (see `OuterFacesOfTricappedNoperts`) at two other places say that two more products are not negative, one with the cap `5` and one with the cap `4`. In a combination of these two, the
product of `y` with itself cancels. This gives the lower bound `a₁ p + a₀ v` for `⟪u, u⟫ + κ ⟪u, y⟫`, where `p` and `v` are the products of `x 3 - x 0` with `u` and `y`. So the differences of heights in the two comparisons are at least `P₁ p + V₁ v` and `P₂ p + V₂ v`, up to positive factors, and `p ≥ 0`, `v > 0`. Here `P₁`, `V₁`, `P₂`, `V₂` are the
right sides of the last four inequalities. -/
def TricappedWithViewNextToAHubEdgeIsLocallyRupert : Prop :=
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

/-- **Two angles at a vertex of a bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `x 1 - x 6` along the edge `16`, the face `235` is visible, and `345` and `045` are hidden. Then the outline next to this view is the pentagon `0 1 2 3 5`.
* In the view `x 3 - x 2` along the edge `23`, the faces `045` and `046` are visible, and `015` and `016` are hidden. Then the outline next to this view is the quadrilateral `0 5 3 6`.
* The view `x 0 - x 1` along the edge `01` is a limit of views with the outline `0 5 3 6`: The faces `345` and `346` are not hidden, and `235` and `236` are not visible.
* The plane of `0`, `5`, `6` does not separate `3` from `1`. This means that in these views the edge from `5` to `6` passes in front of the one from `0` to `3`.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles. If the image is not locally Rupert, then the plane of `1`, `5`, `6` forms an angle of less than 90 degrees with the face `015` at the edge `15`,
and also with the face `016` at the edge `16`. (Each angle is measured between the face and the half-plane that contains the other apex. In the statement it is the angle between two cross products.) The first four products in the conclusion are used in the proof.

Why: If the outline `0 5 3 6` never has one hill, then `5` and `6` are at least as high as `0` and `3` in all limits of these views. So the product of `x 0 - x 1` with `x 5 - x 0` and with `x 6 - x 0` is not negative.
The product of `x 6 - x 1` with these limits is positive, because in the projection along `16` the quadrilateral `0 5 3 6` is a part of the pentagon `0 1 2 3 5`, so it turns to the same side at each corner. Therefore in the view along `16`, from `6` to `1`, `1` is higher than `0`, and `2` is higher than `3`.
If `0` were higher than `5`, then `5`, `0`, `1` go up and `2`, `3` go down, so the pentagon would have one hill. So `5` is at least as high as `0`. The rest is `TwoAnglesFromThreeProducts` for the vectors from `1` to `0`, `5` and `6`.

An example is given by the points `(0, 1, 2)`, `(0, 1, 0)`, `(1, 0, -2)`, `(1, -2, -1)`, `(0, -1, 2)`, `(2, 1, 0)`, `(-1, -2, 2)`. -/
def TwoAnglesAtAVertexOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    0 < det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      let y := fun i => A (x i)
      0 ≤ ⟪y 0 - y 1, y 5 - y 0⟫ ∧ 0 ≤ ⟪y 0 - y 1, y 6 - y 0⟫ ∧ 0 ≤ ⟪y 1 - y 6, y 5 - y 0⟫ ∧ 0 < ⟪y 3 - y 2, y 6 - y 1⟫ ∧
      0 < ⟪cross (y 0 - y 1) (y 5 - y 1), cross (y 6 - y 1) (y 5 - y 1)⟫ ∧ 0 < ⟪cross (y 0 - y 1) (y 6 - y 1), cross (y 5 - y 1) (y 6 - y 1)⟫

/-- **Bipyramids that are locally Rupert for every choice of the lengths and angles.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`, as in `BipyramidWithTwoWallsHasAnAcuteAngle` and `TwoAnglesAtAVertexOfABipyramid`. Suppose that it satisfies the hypotheses of both, with the numbers `a` and `b` for the two walls.
(Three of them are not in the list below, because they follow from the others: `a < 1`, the plane of `1`, `5`, `6` does not separate `2` from `3`, and the plane of `0`, `5`, `6` does not separate `1` from `3`.)
Take the vertex `1` as the origin, and the vectors from `1` to `0`, `5`, `6` as a basis. `c`, `d`, `e` are the coordinates of `2`, `3`, `4`. (So a point is on the same side of the plane of `0`, `5`, `6` as `1` if the sum of its coordinates is less than one.) Suppose also that:
* `e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a)`.
* There is a point on the edge from `3` to `4`, given by `t`, such that the plane of `0`, `5`, `6` does not separate it from `1`, and it is not farther from the plane of the face `015` than the apex `6`. (If `d 2 ≤ 1`, this is true for `t = 0`.)

Then the image of the solid under every linear bijection is locally Rupert.

Why: Suppose that an image is not locally Rupert. We show that the plane of `1`, `5`, `6` satisfies the hypotheses of `PlaneThroughTwoEdgesAtSmallAnglesIsLocallyRupert`. The angle with the face `125` is less than 90 degrees by `BipyramidWithTwoWallsHasAnAcuteAngle`. The angles with `015` and `016` are less than 90 degrees by `TwoAnglesAtAVertexOfABipyramid`.
For the angle with `126`, look at the solid along the edge `16`, and let `α`, `π` be the squares of the lengths of the shadows of the edges `10` and `15`, and `j` the product of these two shadows. By the products in `TwoAnglesAtAVertexOfABipyramid`, `α ≤ j`. In the view of the wall `a`, `4` is at least as high as `5`, and `1` is at least as high as `6`. This gives
`0 ≤ -c 0 * e 0 * α - (-c 0 * (1 - e 1) + (a + c 1 - 1) * e 0) * j + (a + c 1 - 1) * (1 - e 1) * π`. If the angle is not less than 90 degrees, then `c 1 * π ≤ -c 0 * j`, and the three inequalities contradict the condition on `c` and `e`.
It remains to exclude that an edge of the pentagon is perpendicular to the plane and forms angles of at least 90 degrees at both apexes. The edge `23` has a positive product with `x 6 - x 1`. If `04` is perpendicular, the angle at `5` is the one of the triangle with `0`, and it is less than 90 degrees because the foot of `0` on the edge `15` is between `1` and `5`.
If `34` is perpendicular, all its points have the same foot on the line `16`, and for the point given by `t` this foot is closer to `1` than `6`.

An example is given by the points `(0, 1, 2)`, `(0, 1, 0)`, `(1, 0, -2)`, `(1, -2, -1)`, `(0, -1, 2)`, `(2, 1, 0)`, `(-1, -2, 2)`, with `a = 3 / 4`, `b = 2 / 3` and `t = 0`. There `c = (-4/3, 2/3, 1/3)`, `d = (-3/2, 1, 1)`, `e = (1/3, 1/3, 2/3)`. -/
def BipyramidWithTwoWallsIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b t : ℝ) (c d e : Fin 3 → ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the two walls
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    -- the views along the edges `16`, `23` and `01`
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    -- the coordinates
    let y := fun p : Fin 3 → ℝ => p 0 • (x 0 - x 1) + p 1 • (x 5 - x 1) + p 2 • (x 6 - x 1)
    x 2 - x 1 = y c → x 3 - x 1 = y d → x 4 - x 1 = y e →
    e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a) →
    0 ≤ t → t ≤ 1 → (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1 → (1 - t) * d 2 + t * e 2 ≤ 1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A second condition for bipyramids that are locally Rupert for every choice of the lengths and angles.** The solid is the one of `BipyramidWithTwoWallsIsLocallyRupert`, and the numbers `a`, `b`, `t`, `c`, `d`, `e` have the same meaning. Instead of the inequality between `c` and `e` there is a weaker condition. (That inequality says `q < k` in the notation below.
Then `near r m` is never true, so the last two conditions are empty.) The numbers `r` and `m` are the feet of `0` and `5` on the line `16`: `r = 0` or `m = 0` is the point `1`, and `r = 1` or `m = 1` is the point `6`. If the solid is not locally Rupert, and the angle at the edge `16` between the face `126` and the plane `156` is not less than 90 degrees, then `near r m` is true. Suppose that:
* `a < 1` and `c 1 ≤ 1`.
* If `near r m`, then in the view `r • (x 6 - x 1) - (x 0 - x 1)` the faces `235` and `236` are visible, and `345` and `346` are hidden. This view is perpendicular to the edge `16` and in the plane of the face `016`, and the outline next to it is the pentagon `3 5 2 1 6` or the quadrilateral `3 5 1 6`.
* `0 < d 0 + d 1`, or the following: In the view `x 5 - x 2` along the edge `25`, the faces `046` and `346` are visible and `016` is hidden, and the three inequalities at the end are true for all `r`, `m` with `near r m`.

Then the image of the solid under every linear bijection is locally Rupert.

Why: As before, we have to show that the angle with the face `126` is less than 90 degrees. Suppose that it is not. In the view of the second condition, `1` and `6` have the same height, and `5` is lower. `3` is lower than `1`, too: This follows from `α ≤ j` if `0 < d 0 + d 1`. Otherwise it follows from the product of `x 2 - x 5` with `x 6 - x 3`, which is not negative by
`ProductsAtAnEdgeOfABipyramid` with the names of the apexes exchanged. Now tilt the view a little, such that `016` is hidden and `1` is higher than `6`. The outline is `3 5 2 1 6` or `3 5 1 6`, and `6` is lower than `1`, `3` is lower than `6`, and `5` is lower than `2` and `1`. So there is one hill, whatever the height of `2` is.

An example is given by the points `(1, 1, 2)`, `(0, -1, 3)`, `(-3, -3, 1)`, `(-2, 0, -1)`, `(2, 0, -1)`, `(-2, 3, 0)`, `(3, -2, -1)`, with `a = 9 / 13`, `b = 1 / 3` and `t = 0`. There `d 0 + d 1 < 0`, and `r` is between 0.21 and 0.24 if `near r m`.
With `(-1, 3, 2)`, `(-2, 1, 0)`, `(-1, -3, -2)`, `(1, -1, 1)`, `(1, 1, 2)`, `(0, 1, 3)`, `(3, -1, -2)`, and `a = 4 / 5`, `b = 3 / 4`, `t = 0`, we have `0 < d 0 + d 1`. Both solids do not satisfy the inequality in `BipyramidWithTwoWallsIsLocallyRupert`. -/
def BipyramidWithTwoWallsAndALowCornerIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b t : ℝ) (c d e : Fin 3 → ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the two walls
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a → a < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    -- the views along the edges `16`, `23` and `01`
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    -- the coordinates
    let y := fun p : Fin 3 → ℝ => p 0 • (x 0 - x 1) + p 1 • (x 5 - x 1) + p 2 • (x 6 - x 1)
    x 2 - x 1 = y c → x 3 - x 1 = y d → x 4 - x 1 = y e → c 1 ≤ 1 →
    0 ≤ t → t ≤ 1 → (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1 → (1 - t) * d 2 + t * e 2 ≤ 1 →
    -- the numbers `r` and `m`
    let k := (1 - e 1) * -c 0 * (1 - a) + e 0 * c 1 * (a + c 1 - 1)
    let q := e 0 * c 1 * -c 0
    let g := fun r m : ℝ => c 0 * r + (a + c 1 - 1) * m + c 2
    let near := fun r m : ℝ => 0 < r ∧ r < 1 ∧ m ≤ r ∧ k * (r - m) ≤ (q - k) * (1 - r) ∧ 0 ≤ g r m ∧ c 1 * g r m * (e 0 * r + (e 1 - 1) * m + e 2) ≤ (q - k) * (r * (1 - r))
    (∀ r m, near r m → let v := r • (x 6 - x 1) - (x 0 - x 1); 0 < ⟪U 2, v⟫ ∧ 0 < ⟪V 2, v⟫ ∧ ⟪U 3, v⟫ < 0 ∧ ⟪V 3, v⟫ < 0) →
    (0 < d 0 + d 1 ∨ 0 < ⟪V 4, x 5 - x 2⟫ ∧ 0 < ⟪V 3, x 5 - x 2⟫ ∧ ⟪V 0, x 5 - x 2⟫ < 0 ∧ ∀ r m, near r m →
      let p := m - c 0 * r - c 1 * m - c 2
      let p' := 1 - d 0 * r - d 1 * m - d 2
      0 < p ∧ 0 < p' ∧ (1 - c 1) * (c 1 * d 0 - c 0 * d 1) * -d 0 * (r * (1 - r)) < c 1 * d 1 * (p * p')) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end AnglesAtAVertexOfABipyramid

section FaceParallelToABaseEdge

/-! ## A face at the hub that is parallel to an edge of the base

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. -/

open scoped RealInnerProductSpace

/-- **A face at the hub is parallel to an edge of the base.** The plane of the face `035` has the distances `b₁₂ : d₁` from `1` and `2`. Suppose that these are equal: The face is parallel to the edge `12`. Then the solid is locally Rupert, for all lengths and angles, with one possible exception:
The outer face `124` is parallel to the edge `03` (`d₃ = 1`), and `b₃₂ < d₁`. In this case we do not know the answer. By symmetry the same is true for all six numberings. The numbers of the cap `6` are not needed.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,4,-1)/7`, `(-1,1,2)/3`, `(4,-2,1)/5`. Then `d₁ = b₁₂ = 1`, and `d₃ = 1/2`, `b₃₂ = 2`. So this solid and all its linear images are locally Rupert. If the cap `4` is at
`(2,5,-2)/6`, then `d₃ = 2`, and the solid is also locally Rupert.

Why: Suppose that it is not. Look along the edge `12`, with `2` in front. The last part of `OuterFacesOfTricappedNoperts` says on which side of the hub the cap `4` is. At the tie it is true for both directions of the view, so the cap `4` has the height of the hub, and then `1` and `3` are lower. Tilt the view a little.
* Let `d₃ < 1`. Hide the corner `2`. The outline is the pentagon `1, 3, 5, 0, 4`. The caps `4` and `5` are not lower than the hub. If `1` is higher than `3`, then take the level of `1`, which leaves the shadow through the side `35`. The cap `4` is farther than `1` from this side, so `LevelLineOfRimIsLocallyRupert` applies.
  If `3` is higher than `1`, then take the level of `3` and the side `14`. Both comparisons of the distances are the same inequality, and in the limit it is `d₃ < 1`. If `d₃ = 1`, then it is `d₁ ≤ b₃₂`.
* Let `1 < d₃`. Tilt the view such that the outer face `124` is visible, and the caps `5` and `6` are hidden. The outline is the quadrilateral `3, 1, 4, 0`. Here `3` is lower than the hub, and `1` is lower than the cap `4`. So there is one hill. -/
def TricappedWithFaceParallelToABaseEdgeIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ = d₁ → d₃ ≠ 1 ∨ d₁ ≤ b₃₂ → IsLocallyRupert (Finset.univ.image x)

/-- **A face is visible along a line.** Look along the line in which the planes of the faces `t` and `s` meet, from the side from which the face `t'` is visible. Then the face `o` is visible. This is `IsHiddenAlong` with the other sign. If the face `o` is parallel to the line, then it is neither hidden nor visible. -/
def IsVisibleAlong (x : Fin 7 → ℝ³) (t s t' o : Finset (Fin 7)) : Prop :=
  ∀ m n m' k : ℝ³, IsOuterNormal x t m → IsOuterNormal x s n → IsOuterNormal x t' m' → IsOuterNormal x o k →
    ∀ u : ℝ³, ⟪m, u⟫ = 0 → ⟪n, u⟫ = 0 → 0 < ⟪m', u⟫ → 0 < ⟪k, u⟫

/-- **Two caps with different values: The outer face is seen from outside in one of two views.** Let the solid be a tetrahedron with three caps that is not locally Rupert. The notation is that of `OuterFacesOfTricappedNoperts`: `a` is a corner of the base, `p` is the cap on `0ab`, `q` is the cap on `0ac`, and `bco` is the outer face across the base. There are two views at `a`. If
`p` has a larger value than `q`, then the outer face is hidden in the view along the plane of `0ap`, and not hidden in the view along the plane of `0aq`. Here we add: It is visible in the second view, if it is not parallel to the edge `0a`. So it is not seen from the side.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(2,4,-1)/7`, `(-1,1,2)/3`, `(4,-2,1)/5`. At the corner `3`, the outer face `124` is hidden in the view along the plane of `036`, and seen from the side in the view along the plane of `035`.
It is not parallel to the edge `03`. So the solid and all its linear images are locally Rupert.

Why: The outer face `bco` contains the edge `bc`. It is seen from the side only if we look along this edge. Then the face `0aq` is parallel to `bc`, and `TricappedWithFaceParallelToABaseEdgeIsLocallyRupert` applies. -/
def OuterFacesOfTricappedNopertsAreVisibleInOneView : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ s ∈ ({(1, 2, 3, 4, 5, 6), (1, 3, 2, 6, 5, 4), (2, 3, 1, 5, 6, 4), (2, 1, 3, 4, 6, 5), (3, 1, 2, 6, 4, 5), (3, 2, 1, 5, 4, 6)} :
        Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (a, b, c, p, o, q) := s
      (∀ k, IsOuterNormal x {b, c, o} k → ⟪k, x a - x 0⟫ ≠ 0) → ⟪x a - x 0, x c - x 0⟫ < ⟪x a - x 0, x b - x 0⟫ →
        IsVisibleAlong x {0, a, q} {1, 2, 3} {0, a, p} {b, c, o}

end FaceParallelToABaseEdge

section LargeCoordinates

/-! ## A tip and two triangles with coefficients larger than one

The solid is `tipAndTwoTriangles p q`, the type of the Septopert: the tip `0`, the vertices `p 0`, `p 1`, `p 2` next to it, and `A i = ∑ m, q i m • p m`. The coefficients are positive. In the Septopert they are smaller than `1`. Here some of the coefficients outside the diagonal are `1` or
larger. Often no length and no angle is needed.

The numbers `a l m = q l m / (∑ n, q l n - 1)` are used in some statements. For `m ≠ i` they are the coordinates of the direction from `p i` to `A l`, divided by a positive number such that the sum of the three coordinates is `1`. The numbers `a l l` are the piercing numbers of
`ThreeStripsAtTheTipIsLocallyRupert`. -/

open scoped RealInnerProductSpace

/-- **One view with the outline `p j`, `p k`, `A j`, `A k`.** The matrix `b` and the numbers `c` describe the nine faces as in `HasFacesAroundTheTip`, and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. Take any direction `u = ∑ l, r l • p l` that satisfies the eight
conditions on `r`. They say that in this direction each face is visible, hidden or edge-on in the way that belongs to the outline. If `p j` is lower than `A k` in the direction `u`, and `A j` is higher than `p k` or higher than `A k`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`. Then `c l = 1 / 4`, `b l m = -1 / 7` for `l ≠ m`, and `H l = 1 / 3`. The numbers `r i = 2`, `r j = r k = 7` satisfy the conditions.

Why: Next to `u` there is a view with the outline `p j`, `p k`, `A j`, `A k`. If `r i = 0`, then the outline also has the corner `0` between `p j` and `p k`. Some faces can be edge-on at `u`, but one small tilt makes all of them visible or hidden in the right way. (The two faces that must become visible,
`p j`, `A i`, `A k` and `p k`, `A i`, `A j`, are opposite faces at the corner `A i`. So they are not both edge-on.) By the conditions on the heights, two corners that are not neighbors are never both peaks. If the tip is a corner, then it is lower than `p j` or `p k`, because `u` is a positive
combination of the two. So there is one hill (`OneHillNextToAViewIsLocallyRupert`). -/
def QuadrilateralViewWithOneHillIsLocallyRupert : Prop :=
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
`QuadrilateralViewWithOneHillIsLocallyRupert`. For right angles, the height of `∑ m, v m • p m` in the direction `u` is the sum of `v m * r m * ‖p m‖ ^ 2`. All three terms are at least as large for `A k` as for `p j`, because `q k j` is at least `1`, and one
is larger. The same is true for `A j` and `p k`. -/
def RightAngledTipWithReciprocalLargePairIsLocallyRupert : Prop :=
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

Why: There is always a view with one hill, and the tip is hidden or a valley. For right angles, the height of `∑ m, v m • p m` in the direction `∑ m, r m • p m` is the sum of `v m * r m * ‖p m‖ ^ 2`. The comparison of `a j` with the other two rows gives three cases.

First suppose that `a k i ≤ a j i`, and that `a j k ≤ a i k` or that the direction from `p i` to `A j` is on the right side of the faces. (If both inequalities point to row `j`, then this is true for `i` or for `k`, or the solid is in the second region or has three large coefficients as in
`ThreeLargeCoefficientsBelowRightAnglesIsLocallyRupert`.) Then there is a view with the outline `p j`, `p k`, `A j`, `A k`, and `A j` is higher than `p k`. If there are two hills, then `p j` and `A j` are the peaks, and the segment between them is above the segment from `p k` to `A k` where the two cross in the shadow. The
inequality `a k i ≤ a j i` says the opposite. If `q j i = 1`, the tip can be on the outline. Then there are two views next to the direction from `p i` to `A j`, and one of them has one hill.

Now suppose that `a j k < a i k` and `a j i < a k i`. If `q i j` or `q k j` is at least `1`, there are three large coefficients. Otherwise use that the segment from `p j` to `A j` is not an edge. So `q j k * (1 - q i j) < q i k * (1 - q j j)`, or the same is true with `i` and `k` exchanged. Suppose the first. If
`q j k * ‖p k‖ ^ 2 ≤ q j j * ‖p j‖ ^ 2`, look along the edge from `p k` to `p j`. The outline is `0`, `p j`, `A i`, `A j`, `p i`, and only `p j` and `A i` can be peaks. If not, there is a view with the outline `p j`, `p k`, `A j`, `A k`, and the first three have increasing heights. It is the direction from `p i` to `A j`, or
a direction in the plane of the face `p j`, `p k`, `A i`. -/
def RightAngledTipWithFullLargeRowIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (q i k ≤ 1 ∧ q k i ≤ 1 ∨ 1 ≤ q i j ∨ 1 ≤ q k j ∨ a i k ≤ a j k ∨ a k i ≤ a j i) →
    (1 ≤ q i k ∨ 1 ≤ q k i ∨ a j k ≤ a i k ∨ a j i ≤ a k i ∨ 1 ≤ a i i + a j j + a i k ∨ 1 ≤ a k k + a j j + a k i) →
    IsLocallyRupert (tipAndTwoTriangles p q)

/-- **A cyclic second triangle that is turned a lot, for all lengths and angles.** The solid has the tip `0`, any independent `p 0`, `p 1`, `p 2`, and the three points `d • p i + a • p (i + 1) + b • p (i + 2)` (the indices are modulo `3`), as in `TipAndCyclicTriangleIsLocallyRupert`. If `2 * a < b + d`, then the
solid is locally Rupert. The first inequalities say that it has the type of the Septopert.

An example is `d = 1 / 4`, `a = 1 / 2`, `b = 7 / 8`. So no coefficient has to be large. If the solid has a third of a turn, then the second triangle is turned by more than 30 degrees from the position opposite to the first one.

Why: Look along `p 2 - p 1`, with a small tilt. The outline is the pentagon `0`, `p 0`, `A 1`, `A 0`, `p 2`. By `ConsecutiveCornersOfAnOutline`, a solid that is not locally Rupert satisfies `0 ≤ ⟪p 2 - p 1, y⟫` for all `y` in a cone. Take the same `y` for the three cyclic orders of the indices. The sum of the
three products is `(y 2 - y 1) / 2` times the sum of the squared sides of the triangle `p 0`, `p 1`, `p 2`. All other products cancel. For `y = A 1 - A 0` or for `y = (s, -d, -a)` with a large `s`, the vector is in the cone, and `y 2 - y 1` is negative (here `y 0`, `y 1`, `y 2` are the coordinates of `y`). -/
def TipAndTurnedCyclicTriangleIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → 0 < d → d < a → 1 < d + a + b → 2 * a < b + d →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

/-- **A cyclic second triangle with a large coefficient, for all lengths and angles.** The solid is as in `TipAndTurnedCyclicTriangleIsLocallyRupert`. If `a` or `b` is larger than `1`, then the solid is locally Rupert. The conditions `d < a` and `d < b` only say that it has the type of the Septopert.

An example is `d = 1 / 2`, `a = b = 5 / 4`. For `a = b` the planes and the sides of the two triangles are parallel. The Septopert has `d = 2 / 7` and `a = b = 11 / 14`.

Why: Let `a ≤ b`. If `2 * a < b + d`, use `TipAndTurnedCyclicTriangleIsLocallyRupert`. If `a + b < 1 + 2 * d`, use `ThreeStripsAtTheTipIsLocallyRupert`. If both are equalities, use `TipAndCyclicTriangleIsLocallyRupert`. Otherwise take a view as in `QuadrilateralViewWithOneHillIsLocallyRupert`. The outline is the
quadrilateral `p 1`, `p 2`, `A 1`, `A 2`. By `ConsecutiveCornersOfAnOutline`, a solid that is not locally Rupert has `A 2` not lower than `A 1`. The sum of the three inequalities of this kind is again a multiple of the sum of the squared sides of the triangle, and the factor is negative. -/
def TipAndCyclicTriangleWithLargeCoefficientIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ), LinearIndependent ℝ p → 0 < d → d < a → d < b → (1 < a ∨ 1 < b) →
    IsLocallyRupert (tipAndTwoTriangles p ![![d, a, b], ![b, d, a], ![a, b, d]])

/-- **A cyclic second triangle with a coefficient of at least one, and right angles at the tip.** This is `TipAndCyclicTriangleWithLargeCoefficientIsLocallyRupert` with the case that the larger one of `a` and `b` is exactly `1`, but only for right angles. The lengths of the three edges are arbitrary.

An example is `d = 1 / 2`, `a = b = 1`.

Why: The proof is the same. For `b = 1` the tip can be a corner of the outline. But `A 2` is higher than `p 1`, because the angles are right and `b` is at least `1`. So if `A 2` were lower than `A 1`, there would be one hill. -/
def RightAngledTipAndCyclicTriangleIsLocallyRupert : Prop :=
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

`ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert` has a stronger hypothesis: There, the `b l m` are positive, and this implies the two inequalities.

For example, the Septopert (`q l l = 2 / 7` and `q l m = 11 / 14`) has `c l = 1 / 3`, and both inequalities are `2 / 7 < 11 / 14`. The three `p l` have the same height.

Why: After a small tilt, the outline is `p i`, `p k`, `p j`, `A k`. The segment from `p i` to `p j` is an edge of the lower side of the solid, so the other diagonal, from `p k` to `A k`, is above it. If there are two hills, then `p k` and `A k` are the peaks. No other face matters: Four edges between a visible and a hidden face that
form a closed path are the whole outline. -/
def HeightsInTheViewThroughTwoPiercingPoints : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) (V : Finset ℝ³), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → i ≠ j → j ≠ k → i ≠ k →
    (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) → ¬ IsLocallyRupert V →
    (1 - c i - c j) * (∑ m, q j m - 1) < q j k → (1 - c i - c j) * (∑ m, q i m - 1) < q i k →
    let A := fun l => ∑ m, q l m • p m
    let u := c i • p i + c j • p j + (1 - c i - c j) • p k
    ⟪p i, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p i, u⟫ ≤ ⟪A k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪A k, u⟫

/-- **All views with the outline `p j`, `p k`, `A j`, `A k`.** The conditions on `r` are those of `QuadrilateralViewWithOneHillIsLocallyRupert`, but with `0 < r i`: The tip is hidden in the direction `u`. The lengths and the angles are arbitrary. Suppose that the solid is not locally Rupert. (As in
`HeightsInTheViewThroughTwoPiercingPoints`, the tip can also be replaced by any points `V` of the solid.) Then one inequality for the coefficients, which does not contain `r`, decides which two corners are the higher ones: If `q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1)`, then neither `p j` nor `A j` is
higher than `p k` or `A k`. For `≥`, it is the other way round.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, with `r i = 2`, `r j = r k = 7`. Then both sides of the inequality are equal, so all four corners must have the same height, or the solid is locally Rupert.

Why: Two hills on four corners mean that both ends of one diagonal of the outline are higher than both ends of the other one. Then this diagonal is higher at the point where the two cross in the shadow. The two sides of the inequality compare the heights at this point, and the result is the same for all these views. -/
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
def RightAngledTipWithALargeCoefficientIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (V : Finset ℝ³), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k → (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) →
    1 < q i j → 0 ≤ q i i + b i k * (q i j + q i k - 1) → 0 < H i * q i i + H k * (q i j + q i k - 1) →
    (1 - c i - c j) * (∑ m, q j m - 1) < q j k →
    ((1 - c i - c j) * (∑ m, q i m - 1) < q i k ∨ q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1)) →
    (q i j * (q k k + q k i - 1) < q k j * (q i k + q i i - 1) ∨ q k k ≤ q i k ∧ (1 - c i - c j) * (q k i - q i i) < (1 - c i) * (q i k - q k k)) →
    IsLocallyRupert V

/-- **One hill at the view along an edge of the triangle.** The lengths and the angles are arbitrary, and the coefficients can be larger than `1`. Look from `p k` to `p j`. The first two conditions say that the faces `p i`, `A j`, `A k` and `A 0`, `A 1`, `A 2` are hidden in the direction `u`. Then, after a small tilt, the outline is
the pentagon tip, `p i`, `A j`, `A i`, `p k`. The tip has the height `0`. Suppose that `p k` is higher than the tip, that `A j` is higher than `p i`, and that `A i` is higher than one of its neighbors `A j` and `p k`. Then the solid is locally Rupert.

An example is `q = ![![1/3, 7/6, 3/2], ![7/6, 1/2, 2/3], ![1/2, 3/2, 1/2]]`, with `i`, `j`, `k = 0, 1, 2` and perpendicular `p l` of length `1`. The heights of `p k`, `A j`, `A i` are `1`, `1/6`, `1/3`.

Why: The tip is lower than `p k`, and `p i` is lower than `A j`. So only `A j`, `A i`, `p k` can be peaks, and `A i` is not lower than both neighbors. So there is one hill. -/
def ViewAlongAnEdgeWithOneHillIsLocallyRupert : Prop :=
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

Why: Let `W l` be the squared length of `p l`, and suppose that the solid is not locally Rupert. The view through two piercing points gives `W j * c j ≤ W k * w`. So the two inequalities with `w` say that `A i` and `A j` are higher than the tip in the direction from `p j` to `p k`. If `q j i < 1`, then `EdgeViewOfRightAngledTipIsLocallyRupert`
applies. Otherwise use `ViewAlongAnEdgeWithOneHillIsLocallyRupert` or `EdgeViewWithAFarCornerIsLocallyRupert`. The last inequality there is linear in the ratio `W j / W k`, up to a positive factor, so it is enough to know it at both ends of the interval for this ratio. -/
def RightAngledTipWithARowAndAnEdgeViewIsLocallyRupert : Prop :=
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

section TipGoesDown

/-! ## A vertex that moves into the solid

A vertex `O` moves to a point `O + s • (y - O)` with `0 ≤ s < 1`, where `y` is any point of the solid. The other vertices `w` do not move, and their number is arbitrary. When does a view with one hill still have one hill? -/

open scoped RealInnerProductSpace

/-- **A hidden vertex moves into the solid.** The vertices are `O` and `w`. Take a view with the outline `c` and with one hill (only the neighbors `p` and `p + 1` can be peaks), such that `O` projects strictly inside. Then the solid is still locally Rupert if `O` moves to `O + s • (y - O)`.

For example, let `O` be a tip in front of a quadrilateral with one hill. Then the tip can move down to any point that is closer to the quadrilateral.

Why: The outline does not change. -/
def HiddenVertexMovesInwardIsLocallyRupert : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (O y u : ℝ³) (s : ℝ) (c : Fin (k + 3) → Fin n) (p : Fin (k + 3)), Function.Injective c →
    HasOutline (Fin.cons O w : Fin (n + 1) → ℝ³) u (fun i => (c i).succ) →
    (∀ i, i ≠ p → i ≠ p + 1 → ⟪w (c i), u⟫ < ⟪w (c (i - 1)), u⟫ ∨ ⟪w (c i), u⟫ < ⟪w (c (i + 1)), u⟫) →
    y ∈ convexHull ℝ (insert O (Set.range w)) → 0 ≤ s → s < 1 → IsLocallyRupert (Finset.univ.image (Fin.cons (O + s • (y - O)) w : Fin (n + 1) → ℝ³))

/-- **A valley moves into the solid.** The vertices are `O` and `w`. Take a view in which the outline of the points `w` is `c`, and the outline of the solid is `O`, `c 0`, `c 1`, …: So `O` is a corner between the last corner and the first corner of `c`, and without `O` no other vertex
becomes a corner. Suppose that there is one hill, and `O` is lower than its two neighbors. If the new point `T = O + s • (y - O)` is lower than one of the two neighbors, then the solid with `T` in place of `O` is locally Rupert. (This is true if `y` is not higher than the higher neighbor.)

For example, let `O`, `w 0`, `w 1`, `w 2` be the outline, and let `w 1` be the only peak. Then `O` can move to any point `T` as above that is lower than `w 0` or lower than `w 2`.

Why: While `T` projects outside the side between the two neighbors, it is a corner between them. It is not a peak. A neighbor that is a peak now was a peak before. When `T` becomes hidden, the outline is `c`. If a corner is removed that is not a peak, one hill remains one hill. If `T` projects to the line
of the two neighbors, tilt the view a little.

It is not enough that `O` is not a peak. If the neighbors `a` and `b` satisfy `b < O < a`, then `T` can be lower than `b`, and `b` becomes a second peak. A vertex that was hidden can also become a corner, at any height. -/
def ValleyMovesInwardIsLocallyRupert : Prop :=
  ∀ (n k : ℕ) (w : Fin n → ℝ³) (O y u : ℝ³) (s : ℝ) (c : Fin (k + 3) → Fin n) (p : Fin (k + 4)), Function.Injective c → HasOutline w u c →
    let x : Fin (n + 1) → ℝ³ := Fin.cons O w
    let r : Fin (k + 4) → Fin (n + 1) := Fin.cons 0 fun i => (c i).succ
    let T := O + s • (y - O)
    HasOutline x u r → (∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) →
    ⟪O, u⟫ < ⟪w (c 0), u⟫ → ⟪O, u⟫ < ⟪w (c (Fin.last _)), u⟫ → y ∈ convexHull ℝ (insert O (Set.range w)) → 0 ≤ s → s < 1 →
    (⟪T, u⟫ < ⟪w (c (Fin.last _)), u⟫ ∨ ⟪T, u⟫ < ⟪w (c 0), u⟫) → IsLocallyRupert (Finset.univ.image (Fin.cons T w : Fin (n + 1) → ℝ³))

/-- **A peak moves into the solid, and one hidden vertex becomes a corner.** The vertices are `O` and `w`. In the view `u`, the outline of the points `w` is `c`. In the outline of the solid, `O` replaces the corner `c 0`. So the neighbors of `O` are `c 1` and the last corner of `c`. Suppose that every corner except `O` is lower than
one of its neighbors. If the new point `T = O + s • (y - O)` and the hidden vertex `c 0` are higher than both neighbors of `O`, then the solid with `T` in place of `O` is locally Rupert. (`T` must not be on the lines through `c 0` and one of the two neighbors.)

For example, see `RightAngledPeakMovesInwardIsLocallyRupert`.

Why: There are four possible outlines next to `u`: Between the two old neighbors there is `T`, or `c 0`, or both of them in one of the two orders. So only `T` and `c 0` can be peaks, and they are neighbors. -/
def PeakMovesInwardIsLocallyRupert : Prop :=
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

Why: The height of `T` is `t i * ‖p i‖ ^ 2 - a * (t j * ‖p j‖ ^ 2) - b * (t l * ‖p l‖ ^ 2)`, and the heights of `p j` and `p l` are `-a * ‖p j‖ ^ 2` and `-b * ‖p l‖ ^ 2`. So `T` is higher than both, and `PeakMovesInwardIsLocallyRupert` applies. -/
def RightAngledPeakMovesInwardIsLocallyRupert : Prop :=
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
do not depend on the tip. So `QuadrilateralViewWithOneHillIsLocallyRupert` applies to the new solid. -/
def ViewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ) (r : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ z → z ≤ 1 →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, r l • p l
    r i + r j + r k = 1 → 0 ≤ r i → r i ≤ a i i →
    (1 - z) * a j j + z * a k j ≤ r j → r j ≤ a i j → (1 - z) * a j k + z * a k k ≤ r k → r k ≤ a i k →
    (r i = a i i ∨ r j = (1 - z) * a j j + z * a k j ∧ r k = (1 - z) * a j k + z * a k k) →
    ⟪p j, u⟫ < ⟪A k, u⟫ → (⟪p k, u⟫ < ⟪A j, u⟫ ∨ ⟪A k, u⟫ < ⟪A j, u⟫) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A reciprocal pair of large coefficients, for all tips below right angles.** Suppose that `p 0`, `p 1`, `p 2` are perpendicular to each other. The other conditions are those of `RightAngledTipWithReciprocalLargePairIsLocallyRupert`. The tip is not `0`, but any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`.
The coefficients `q` belong to the comparison solid with the tip `0`. At the new tip the angles need not be right.

For example, let `q l l = 1 / 2` and `q l m = 5 / 4` for `l ≠ m`, `z = 1 / 2`, and `t l = 1 / 4`.

Why: As in the proof for the tip `0` there is a view for `ViewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert`. -/
def ReciprocalLargePairBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j k → 1 ≤ q k j → 0 ≤ z → z ≤ 1 →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (1 - z) * a j j + z * a k j ≤ a i j → (1 - z) * a j k + z * a k k ≤ a i k → (1 - z) * (a j j + a j k) + z * (a k j + a k k) ≤ 1 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **Three large coefficients, for all tips below right angles.** The conditions are some of those of `RightAngledTipWithFullLargeRowIsLocallyRupert`. The tip is any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. In particular it is enough that two rows of `q` have only coefficients of at least `1` outside
the diagonal.

An example is `q = ![![1/4, 3/4, 7/8], ![1, 1/4, 1], ![3/4, 1, 1/4]]` with `i`, `j`, `k = 0, 1, 2`, and `t l = 1 / 4`.

Why: There is a number `z` for `ReciprocalLargePairBelowRightAnglesIsLocallyRupert`. -/
def ThreeLargeCoefficientsBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k → 1 ≤ q k j →
    (1 ≤ q k i ∨ q j k / (∑ n, q j n - 1) ≤ q i k / (∑ n, q i n - 1)) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **At least five large coefficients, for all tips below right angles.** If at most one of the six coefficients outside the diagonal is smaller than `1`, then the solid is locally Rupert for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The three vectors `p l` are perpendicular, and their lengths are arbitrary.

An example is `q l l = 1 / 2`, `q l m = 5 / 4` for `l ≠ m`, and `t l = 1 / 4`.

Why: Two rows have only large coefficients outside the diagonal, and `ThreeLargeCoefficientsBelowRightAnglesIsLocallyRupert` applies. -/
def FiveLargeCoefficientsBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → (∀ l m, l ≠ m → (l, m) ≠ (i, j) → 1 ≤ q l m) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A row with two large coefficients, for all tips below right angles.** The conditions are those of `RightAngledTipWithFullLargeRowIsLocallyRupert`. The tip is not `0`, but any point `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The coefficients `q` belong to the comparison solid with the tip `0`. At the new
tip the angles need not be right.

An example is `q = ![![1/4, 3/4, 7/8], ![1, 1/4, 1], ![7/8, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`, and `t l = 1 / 4`.

Why: The views are the same as for the tip `0`. In each of them the faces away from the tip are visible or hidden as before, and the new tip is hidden, or it is a corner between the same two neighbors and lower than one of them. The heights of the other vertices do not change. -/
def FullLargeRowBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j i → 1 ≤ q j k →
    let a := fun l m => q l m / (∑ n, q l n - 1)
    (q i k ≤ 1 ∧ q k i ≤ 1 ∨ 1 ≤ q i j ∨ 1 ≤ q k j ∨ a i k ≤ a j k ∨ a k i ≤ a j i) →
    (1 ≤ q i k ∨ 1 ≤ q k i ∨ a j k ≤ a i k ∨ a j i ≤ a k i ∨ 1 ≤ a i i + a j j + a i k ∨ 1 ≤ a k k + a j j + a k i) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end TipGoesDown

section WallsInTheOtherOrder

open scoped RealInnerProductSpace

/-- **A bipyramid with two walls in the other order.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyramidWithTwoWallsHasAnAcuteAngle`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
There, `346` was seen from the side at a smaller `r` than `345`. Here the order is the other one. Suppose that `a < b < 1`, and:
* At `w a`, the face `345` is seen from the side. The faces `346` and `016` are visible.
* At `w b`, the face `346` is seen from the side. The face `045` is visible.
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.

All this does not change if a linear bijection `A` is applied to the solid. The statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees.
So the conclusion is the opposite of the one in `BipyramidWithTwoWallsHasAnAcuteAngle`.

Why: Suppose that the image is not locally Rupert. Next to `w a` the outline is the quadrilateral `1 5 3 6`, and the diagonal `56` is in front, so `5` is at least as high as `1` there. Next to `w b` the outline is `1 5 4 6`, and the diagonal `14` is in front, so `1` is at least as high as `5`.
Therefore the view `w t` that is perpendicular to the edge `15` has `a ≤ t ≤ b`. Suppose that the angle is less than 90 degrees. Then `6` is lower than `1` and `5` in this view.
Now compare `3` and `4`. From `a < b` it follows that `4` is closer to the plane of the face `125` than `3`. So the direction from `4` to `3` is `p • (x 2 - x 5) + q • (x 6 - x 5)` plus a multiple of the edge `15`, with positive `p` and `q`. In the view `w t`, `2` is lower than `5`, and `6` is lower than `5`. So `3` is lower than `4`.
Tilt the view a little to the hidden side of the face `125`, such that `5` is higher than `1`. The outline is `1 5 4 3 6`. If `t = a` it can also be `1 5 3 6`, and if `t = b` it can also be `1 5 4 6`. The heights satisfy `6 < 1 < 5` and `3 < 4`. So there is one hill, and its top is `5` or `4` or `3`.

An example is given by the points `(1, 1, 0)`, `(-1, 2, 0)`, `(-2, 1, -2)`, `(0, 0, -2)`, `(1, 1, -1)`, `(1, 2, -2)`, `(0, -2, 1)`, with `a = 5 / 6` and `b = 6 / 7`. There the angle is less than 90 degrees, so this solid is locally Rupert. -/
def BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 3, w a⟫ → 0 < ⟪V 0, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪U 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      ⟪cross (A (x 2 - x 5)) (A (x 1 - x 5)), cross (A (x 6 - x 5)) (A (x 1 - x 5))⟫ ≤ 0

end WallsInTheOtherOrder

section PerpendicularSide

open scoped RealInnerProductSpace

/-- **A side of the pentagon that is perpendicular to a plane.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `x 2 - x 3` along the side `23`, the faces `015` and `016` are visible, and `045` and `046` are hidden.
* The plane of `0`, `5`, `6` does not have `2` and `3` strictly on the same side.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the side `23` is perpendicular to the plane of `0`, `5`, `6`.

Why: Next to the view `x 2 - x 3` the outline is the quadrilateral `0 6 2 5`, and next to the opposite view `x 3 - x 2` it is `0 5 3 6`. The side `23` crosses the plane of `0`, `5`, `6`. So in the first view the diagonal `02` passes in front of `56`, because `2` is on the side of the viewer, and in the second view `03` passes in front of `56`.
If the image is not locally Rupert, then the diagonal in front has the higher ends. So `0` is at least as high as `5` and `6` in both views. But the views are opposite, so `0`, `5` and `6` have the same height.

An example is given by the points `(-2, 1, -1)`, `(-1, -1, 1)`, `(1, -1, 1)`, `(1, 1, -2)`, `(-1, 2, -2)`, `(-1, -2, -2)`, `(-1, 2, 0)`. There the side `23` is not perpendicular to the plane, so this solid is locally Rupert. -/
def SideOfABipyramidIsPerpendicularToAPlane : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      ⟪A (x 2 - x 3), A (x 5 - x 0)⟫ = 0 ∧ ⟪A (x 2 - x 3), A (x 6 - x 0)⟫ = 0

/-- **The pentagon as an outline, if a side is perpendicular to a plane.** The solid satisfies the hypotheses of `SideOfABipyramidIsPerpendicularToAPlane`. Let `u` be a view in the plane of `0`, `5`, `6`. Suppose that the faces with the apex `5` are visible and the faces with the apex `6` are hidden, but `235` and `236` can be seen from the side.
Then for every linear bijection `A`, the image is locally Rupert, or in the view `A u` one of these is true:
* `0` and `2` are both at least as high as `1` and `4`.
* `1` and `4` are both at least as high as `0` and `2`.

The height of a vertex is its product with the view. Here `2` and `3` have the same height, so `2` stands for both.

Why: Suppose that the image is not locally Rupert. By `SideOfABipyramidIsPerpendicularToAPlane`, the side `23` is perpendicular to `A u`. Tilt the view a little, such that the outline is the pentagon and all heights are different. Take `2` higher than `3` if `1` is at least as high as `4`, and `3` higher than `2` otherwise.
There are two tops, because there is not one hill. If they are `0` and `2` or `0` and `3`, we have the first case. If they are `1` and `4`, we have the second case. If they are `2` and `4`, then `3` is lower than `2`, so `4` is not higher than `1` before the tilt. Then `1`, `2`, `3`, `4` had the same height, and `0` was not higher. This is the second case, too. The tops `1` and `3` are similar.

An example is given by the points `(0, -1, -2)`, `(-2, 0, 0)`, `(-1, 0, 1)`, `(0, -2, 1)`, `(1, -2, 0)`, `(2, 0, 1)`, `(-2, -2, 0)` and `u = 2 • (x 5 - x 0) - 3 • (x 6 - x 0) = (10, 5, 0)`. There the side `23` is perpendicular to the plane. The heights of `0`, `1`, `2`, `3`, `4` are `-5`, `-20`, `-10`, `-10`, `0`, so this solid is locally Rupert. -/
def PentagonNextToAPerpendicularSideHasTwoHills : Prop :=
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

Why: Suppose that the solid is not locally Rupert. Every view with one hill gives an inequality between the coefficients and the squares of the three lengths. The view from `p j` to `A i` works, if two products are positive. If the first one is not positive, then the views from `p i` to `A j` and `A k` and from `p j` to `A k` show that
it is positive for another order of the indices, and one of the numbers `b` for this order is not positive, either. So the first product is positive, and the second one is not. This bounds the length of `p i` from below. With this bound, and with the views through two piercing points and close to an edge, both products for the view
from `p k` to `A j` are positive. So this view works. The last step is about nine coefficients and two quotients of lengths. No geometry is left there. -/
def RightAngledTipWithNonpositiveProductIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l m, l ≠ m → q l m < 1) → b i j ≤ 0 → IsLocallyRupert (tipAndTwoTriangles p q)

end RightAngledTip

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

/-- **One hill, next to the view in which `3` is at the level of the hub.** Four inequalities between the numbers of the caps imply that the solid is locally Rupert, for all lengths and angles. The first three say: The plane of the face `035` is not farther from `1` than from `2`
(`b₁₂ ≤ d₁`), the plane of the face `016` is not farther from `2` than from `3` (`b₂₃ ≤ d₂`), and the outer face `124` is closer to the hub than to `3` (`d₃ < 1`). This face can also have the same distance from both (`d₃ = 1`), if `b₁₂ < d₁`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,8,-1)/15`, `(-6,5,4)/5`, `(5,-4,2)/7`. The numbers are `d₁, b₁₂, b₁₃ = 3, 5/2, 2`, and `d₂, b₂₁, b₂₃ = 1, 5/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1/4, 1, 2`.
Then `1 + b₁₃ = 3`, `d₁ + d₂ = 4`, and the last condition is `0 < 6`. Here the last condition of `TricappedWithTwoSimilarCapsIsLocallyRupert` is wrong: `b₁₃ - b₂₃ = 3/2` is larger than `(1 - d₂ / b₂₁) (d₁ + b₂₁) = 17/20`.

Why: Suppose that it is not. Let `r` be the direction of the line in which the plane of `035` meets the plane of the base. In the view `-r`, the corner `3` is below the hub, the cap `4` is not above the hub, and the corner `2` is above the hub. Now turn the view toward the edge `03`,
in the plane of the face `035`, until `3` has the height of the hub. There `2` is still above the hub, and by the last condition the cap `4` is also above the hub. So a little after the cap `4` has passed the level of the hub, the order is `2`, `4`, hub, `3`, from high to low. Tilt the view such
that the outline is the pentagon `4, 0, 3, 1, 2`. For any height of the corner `1` there is one hill.

For the heights at the last view one needs that the angle at the cap `5` between the hub and the corner `2` is not acute. This follows from the view along the line through `5` and `2`, where the outline is the quadrilateral `0, 6, 3, 5`. If `d₁ + d₂ = 1 + b₁₃`, then the outer face `136` is parallel to this line, and this outline does not exist. Then the angle follows from
`HeightsInTheViewAlongTheEdgeToACap`. If also `b₁₃ = d₁` and `d₂ = 1`, then the faces `025` and `136` are parallel to each other, and one needs four outlines next to these two views. -/
def TricappedWithHillAtTheLevelOfACornerIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → (d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁) → (1 + b₁₃ - d₁) * b₃₁ < d₁ * b₃₂ → IsLocallyRupert (Finset.univ.image x)

/-- **An acute angle at a corner of the base.** Suppose that the plane of the face `035` is not farther from `1` than from `2` (`b₁₂ ≤ d₁`), and that the two outer faces `235` and `124` are close enough to the hub: `d₁ + d₃ < 1 + b₁₂`, or `d₁ + d₃ = 1 + b₁₂` and `b₁₂ ≤ b₃₂`. If the angle at `1` between
the hub and `2` is acute, then the solid is locally Rupert. If `b₁₂ = d₁`, then the angle is not needed. The numbers of the cap `6` are not needed.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(4,8,-1)/15`, `(-6,5,4)/5`, `(5,-4,2)/7`. Then `d₁ = 3`, `b₁₂ = 5/2`, `d₃ = 1/4`, and the angle is 45 degrees.

Why: Look along the edge `12`, with `2` in front. Then `1` is below the hub because of the angle, and `3` is below the hub if the solid is not locally Rupert. Tilt the view such that the outline is the pentagon `1, 3, 5, 0, 4`. If `1` is higher than `3`, then take the level of `1`, which leaves the shadow
through the side `35`. If `3` is higher than `1`, then take the level of `3` and the side `14`. In both cases the comparison of the distances in `LevelLineOfRimIsLocallyRupert` follows from the condition for `d₁ + d₃`. -/
def TricappedWithAnAcuteAngleIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → d₁ + d₃ < 1 + b₁₂ ∨ d₁ + d₃ = 1 + b₁₂ ∧ b₁₂ ≤ b₃₂ →
    b₁₂ = d₁ ∨ ⟪x 1 - x 0, x 2 - x 0⟫ < ⟪x 1 - x 0, x 1 - x 0⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub.** Suppose that two of the three numbers `d₁`, `d₂`, `d₃` are smaller than `1`: Two of the three outer faces at the base are closer to the hub than to the opposite corner. With the first two conditions of `TricappedWithHillAtTheLevelOfACornerIsLocallyRupert`, the solid is locally Rupert, for all lengths
and angles. (If a solid is not locally Rupert, then some numbering satisfies these two conditions. See `TricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert`.)

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(3,2,-1)/24`, `(-100,91,80)/171`, `(10,-9,5)/16`. The numbers are `d₁, b₁₂, b₁₃ = 1, 91/100, 4/5`, and `d₂, b₂₁, b₂₃ = 9/10, 1, 1/2`, and `d₃, b₃₁, b₃₂ = 1/20, 3/20, 1/10`.
Here the last conditions of `TricappedWithHillAtTheLevelOfACornerIsLocallyRupert` and `TricappedWithTwoSimilarCapsIsLocallyRupert` are wrong.

Why: Suppose that it is not locally Rupert. Then the last conditions of these two theorems are wrong, also for other numberings. This gives inequalities between the nine numbers, and `d₃ < 1`. Every view with a known outline gives an inequality that is linear in the inner products of the edges at the hub. Some of them are known: For example, the angle at `1`
between the hub and `2` is not acute (`TricappedWithAnAcuteAngleIsLocallyRupert`), and there are inequalities from views in the plane of the base. One more view is new. There the outline has four corners, and `3` is an end of the diagonal in front:
- If `d₁ < 1`, look along the line in which the planes of the faces `016` and `124` meet. After a small tilt the outline is `1, 2, 3, 6`, and the segment `13` is in front. So `3` is not lower than `2`.
- If `d₁ ≥ 1`, look along the line in which the planes of the faces `136` and `124` meet. After a small tilt the outline is `3, 1, 2, 5`, and the segment `23` is in front. So `3` is not lower than `1`.

In both cases a combination of these inequalities is a contradiction. The weights depend only on the nine numbers. In the first case one has to show that a function of five numbers is positive. It is linear in one of them, monotone in another one, and concave in a third one, so it is enough to look at the ends. There it is a polynomial without negative
coefficients. -/
def TricappedWithTwoCloseOuterFacesIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₁ < 1 ∧ d₂ < 1 ∨ d₁ < 1 ∧ d₃ < 1 ∨ d₂ < 1 ∧ d₃ < 1 → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub, for any numbering.** This is `TricappedWithTwoCloseOuterFacesIsLocallyRupert` without a condition for the order of the caps: If two of the three outer faces at the base are closer to the hub than to the opposite corner, then the solid is locally Rupert, for all lengths and angles. No other condition is needed. The example
is the same. See `TricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert` for a statement without the nine numbers.

Why: For each edge of the base, one of the two caps next to it is not too large, for example `b₁₂ ≤ d₁` or `b₂₁ ≤ d₂`. Otherwise the solid is locally Rupert. So the three corners of the base can be put in an order `i`, `j`, `k` with `b i j ≤ d i` and `b j k ≤ d j`. Then the other theorem applies. -/
def TricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    d₁ < 1 ∧ d₂ < 1 ∨ d₁ < 1 ∧ d₃ < 1 ∨ d₂ < 1 ∧ d₃ < 1 → IsLocallyRupert (Finset.univ.image x)

/-- **Two outer faces that are closer to the hub than to the opposite corner.** Take a tetrahedron and put a cap on three of its faces. The common vertex of these three faces is the hub `0`, and the fourth face is the base `123`. At each side of the base there is one *outer face*, between the base and a cap: `235`, `136`, `124`.
Its plane separates the solid from the outside, so it has a distance from the hub and a distance from the corner of the base that is across from it: `1`, `2`, `3`. If for two of the three outer faces the hub is closer than this corner, then the solid is locally Rupert.

There is no other condition: The lengths and angles, the third cap, and the sizes of the caps are arbitrary. So in a solid of this type that is not locally Rupert, at most one outer face is closer to the hub than to the opposite corner.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, with the caps `4`, `5`, `6` at `(3,2,-1)/24`, `(-100,91,80)/171`, `(10,-9,5)/16`. The distances from the hub and from the opposite corner are equal for the face `235`. Their quotient is `9/10` for the face `136`, and `1/20` for the face `124`.

Why: The quotient of the two distances is the number `d₁`, `d₂`, or `d₃` of the cap. So this is `TricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert`. -/
def TricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert : Prop :=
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
through the side `35`. The inequality says that `1` is farther than `4` from this side, so `LevelLineOfRimIsLocallyRupert` applies. That this view is in the range with this outline follows from the inequalities for the views in the plane of the base, see `OuterFacesOfTricappedNoperts`. -/
def TricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert : Prop :=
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

For example, let the solid be that of `TricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert`. The first inequality is `1 < 2`, and the two numbers in the last condition are `1` and `1`.

Why: Look along `x 1 - a x 2 - (1 - a) x 3`, where `a = (y·z) / (y·y)`. In this view `2` and `3` have the same height, and the first inequality says that they are lower than the hub. Tilt the view a little, so that `1` is hidden and `3` is lower than `2`. The outline is the pentagon `2, 3, 6, 0, 4`, and the caps `4` and `6` are not lower than the hub, if the solid is not locally Rupert.
So the level of `2` leaves the shadow through the side `36`. The other condition says that `2` is farther than `4` from this side. The comparison of these distances is linear in `a`, and the two numbers in the last condition are its values at the ends of the interval in which `a` is. -/
def TricappedWithTwoCornersAtOneLevelIsLocallyRupert : Prop :=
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

For example, all these conditions on the caps are true for the solid of `TricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert`. So a linear image of it that is not locally Rupert satisfies `4 (l·l - l·w) ≤ 5 (l·m - l·w)` and `(y·y) (z·w) ≤ (y·w) (y·z)`. (We do not say that there is one.)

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
locally Rupert, then some numbering satisfies these two conditions.) If the solid is not locally Rupert, then `0 < m·w < l·w < w·w`. So the angle at the hub between `2` and `3` is acute, and the angle at `3` between the hub and `1` is acute. The fourth inequality is stronger than the third one, because `b₁₃ ≤ d₁`.

If `b₁₃ = d₁` and `d₂ = 1`, then the proof does not work. In this case the faces `025` and `136` are parallel.

For example, all conditions on the caps are true for the solid of `TricappedWithViewsAlongAHubFaceIsLocallyRupert`. So a linear image of it that is not locally Rupert satisfies the four inequalities. (We do not say that there is one.)

Why: `m·w < l·w` follows from the views in the plane of the base, see `OuterFacesOfTricappedNoperts`. In the view along the edge from the hub to `3`, the cap `5` is not lower than `2`, and the cap `6` is not higher than `1` (`HeightsInTheViewAlongAHubEdge`). These are two bounds for `m·w`, one from above and one from below.
We can assume that `1 ≤ d₂`, because of `TricappedWithTwoCloseOuterFacesIsLocallyRupert`. Then the two bounds contradict each other if `w·w ≤ l·w`, and the lower bound is positive if `l·w < w·w`. -/
def TricappedNopertsHaveOrderedProductsWithACorner : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 → b₁₃ < d₁ ∨ 1 < d₂ → ¬ IsLocallyRupert (Finset.univ.image x) →
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    0 < g 2 3 ∧ g 2 3 < g 1 3 ∧ g 1 3 < g 3 3 ∧ d₁ * (g 1 3 - g 2 3) < b₁₃ * (g 3 3 - g 2 3)

/-- **Two comparisons in one view.** Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`. Look along `u = (d₁ - b₁₃) d₂ m + (d₂ - 1) (b₁₃ w - d₁ l)`. If `1 < d₂`, this is the direction of the line in which the planes of the faces `025` and `136` meet. If `d₂ = 1`, it is the direction of the edge from the hub to `2`.
If the corner `1` and the cap `4` are both higher than the corner `3` in this view, then the solid is locally Rupert. (The height of a vertex is its product with `u`.) Each of the two comparisons is one inequality, linear in the scalar products of `l`, `m`, `w`.

The conditions for the numbers of the caps are:
* `b₁₂ ≤ d₁` and `b₂₃ ≤ d₂`. If a solid is not locally Rupert, then some numbering satisfies them.
* `d₃ < 1`: The outer face `124` is closer to the hub than to `3`. (If also `d₂ < 1`, then the comparisons are not needed, see `TricappedWithTwoCloseOuterFacesIsLocallyRupert`.)
* `b₁₂ < b₃₂`.
* `b₁₃ (d₂ + d₃ - 1) < d₁ d₃`. This says that there are views in the plane of the face `025` in which the face `124` is visible and the face `136` is hidden.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(2,1,0)`, `(0,0,2)`, with the caps `4`, `5`, `6` at `(41,4,-2)/38`, `(6,7,10)/8`, `(-4,-5,4)/7`. The numbers are `d₁, b₁₂, b₁₃ = 2, 7/4, 5/4`, and `d₂, b₂₁, b₂₃ = 5/4, 3/2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/2, 33/2, 2`.
Then `u = (22,15,10)/16`, and the heights of `1`, `4`, `3` are `11/8`, `471/304`, `5/4`. For this solid with this numbering, the last conditions of `TricappedWithHillAtTheLevelOfACornerIsLocallyRupert`, `TricappedWithAnAcuteAngleIsLocallyRupert` and `TricappedWithTwoSimilarCapsIsLocallyRupert` are wrong.

Why: Suppose that it is not locally Rupert. Then `1 ≤ d₂`. Look along `y m - l + (b₁₃ / d₁) w`, for a number `y`. These views are in the plane of the face `025`, and `3` is higher than the hub in all views that we need, because of `TricappedNopertsHaveOrderedProductsWithACorner`. The number `y` begins where the view is also in the plane of `124`. There `1` is not higher than `3`:
After a small tilt the outline is `3, 1, 2, 5`, and the segment `23` is in front. At the end the view is `u`, and `1` and `4` are higher than `3`. Take the last view in which `1` or `4` has the height of `3`. There `5` is lower than `3`, or `4` is higher than `1`. Now go a little further, so that `1` and `4` are higher than `3`.
There are three cases:
* `5` is lower than `3`, and `2` is higher. Tilt the view so that the face `025` is visible. The outline is the hexagon `3, 1, 4, 2, 0, 5`. The level of `3` separates `1`, `4`, `2` from `0`, `5` and leaves the shadow through the side `20`. The corner `3` is farther from this side than its neighbors, so `LevelLineOfRimIsLocallyRupert` applies.
* `5` is lower than `3`, and `2` is not higher. Tilt the view so that the face `025` is hidden. The outline is the pentagon `3, 1, 4, 2, 5`, and only `1` and `4` can be peaks. So there is one hill.
* `5` is not lower than `3`, and `4` is higher than `1`. Then `2` is higher than `5`. With the same pentagon, only `4` and `2` can be peaks. -/
def TricappedWithViewsAlongAHubFaceIsLocallyRupert : Prop :=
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

Why: On the outline, the heights rise from `2` to `0` and to `6`, and from `1` to `3`. Only the sides `12` and `63` are left. So only `6` and `3` can be peaks, and they are neighbors: There is one hill. If some of the heights are equal, then tilt the view a little. This is possible because the three vectors
`-m`, `x 6 - x 0` and `w - l` are linearly independent, so some direction has a positive product with each of them. For the second part, suppose that the solid is not locally Rupert. Then there are pairs `(y, z)` with this outline (otherwise the solid has a triangular shadow), and we can move the view a little toward one of them. -/
def TricappedWithHubBetweenACornerAndACapIsLocallyRupert : Prop :=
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

In the second part, the last five inequalities may be equalities, and the comparisons of the heights are strict. This contains the hexagon of `TricappedWithViewsAlongAHubFaceIsLocallyRupert`: There `z = b₁₃ / d₁`, and `u` is in the plane of the face `025`. Now `z` can be smaller.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(-5,0,4)`, `(-5,-3,3)`, `(0,0,6)`. Let `d₁, b₁₂, b₁₃ = 7/4, 3/2, 1`, and `d₂, b₂₁, b₂₃ = 7/4, 9/4, 5/4`, and `d₃, b₃₁, b₃₂ = 7/4, 19/4, 9/2`. Take `y = 5/4` and `z = 9/20`.
The heights of `1`, `4`, `2` are `321/20`, `12987/680`, `497/20`. The height of `3` is `147/10`, and those of `0`, `5` are `0`, `273/20`.

Why: The level of `3` separates `1`, `4`, `2` from `0`, `5`. So it meets the outline only in `3` and in the side `20`. The corner `3` is farther from this side than its neighbors `1` and `5`, so `LevelLineOfRimIsLocallyRupert` applies. If there are equalities, then tilt the view a little. In the second part, increase `y` and decrease `z` by the same amount. -/
def TricappedWithLevelOfACornerIsLocallyRupert : Prop :=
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

The inequalities for `y`, `z` say in this order: The faces `035` and `024` are hidden, `025` is visible, and `136` and `124` are hidden. The base is then visible (`1 < y + z`), or the solid has a triangular shadow, and it is locally Rupert by `TriangularShadowIsLocallyRupert`.

In the second part, the last three inequalities may be equalities, and the comparisons are strict. For example, `u` may be the direction of the line in which the planes of `124` and `136` meet, `(1 - d₂ - d₃) l + d₂ m + d₃ w`, divided by `d₂ + d₃ - 1`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(4,0,7)`, `(5,-3,6)`, `(0,0,8)`. Let `d₁, b₁₂, b₁₃ = 11/4, 2, 2`, and `d₂, b₂₁, b₂₃ = 2, 13/4, 5/4`, and `d₃, b₃₁, b₃₂ = 1, 9/4, 11/4`. Take `y = 19/20` and `z = 9/20`.
The heights of `2`, `1`, `3`, `5` are `261/10`, `191/10`, `92/5`, `1459/90`.

Why: On the outline, only the sides next to the hub are left. So only `2` and the hub can be peaks, and they are neighbors: There is one hill. If there are equalities, then tilt the view a little. -/
def TricappedWithFourFallingHeightsIsLocallyRupert : Prop :=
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
def TricappedWithLevelOfACapIsLocallyRupert : Prop :=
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

section AltitudeSigns

/-! ## The altitude at the tip, from the signs of a few normals -/

open scoped RealInnerProductSpace

/-- **A view along an altitude at the tip.** The solid has the type of the Septopert: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges at the tip. Take an order `i`, `j`, `k` of the edges
at the tip. Suppose that the edge `k` is perpendicular to the edges `i` and `j`, and that the foot of the altitude `u` from the tip in the face with the edges `i` and `j` is inside the edge from `x i` to `x j`. Suppose that `q i i + q i j < 1`, so that `x (3 + i)` is on the same side as the tip of
the plane through `x i` and `x j` that is parallel to the edge `k`. Then the solid is locally Rupert, if the face with only `x j` of the triangle `x 0`, `x 1`, `x 2` is not hidden along `u`, and one of these conditions holds:
- The face with only `x k` is not hidden.
- The two faces from `x k` to `x (3 + i)` and to `x (3 + j)` over an edge of the triangle are hidden, and the face `x 3`, `x 4`, `x 5` is visible. Then `x k` is hidden.
- The first of these two faces is not hidden, and `1 < q j i + q j j`.

The coordinates may be larger than one, and no other lengths or angles are needed. For the SeptopertM7 with its right angles, `q i i + q i j = 15 / 14`, so the statement does not apply, as it must be.

Why: Along `u`, `x i` and `x j` have the same depth, `x (3 + i)` is lower, and `x k` and the tip are still lower. Turn the view a little such that `x i` is higher than `x j`. Then the outline goes down from `x i` to `x j`. If `x (3 + k)` is a corner, then it is not a valley: It is higher than `x i`, or else the
solid is locally Rupert by `PiercingPointsOfSolidThatIsNotLocallyRupert`. So a second valley could only be at `x (3 + i)` or `x (3 + j)`. In each of the ten possible outlines the signs exclude this. In one of them, `x (3 + i)` is between `x (3 + j)` and `x (3 + k)`, and the face of these three points is hidden. Then `x k` is
on the visible side of its plane, but lower than `x (3 + i)`, so `x (3 + i)` is not the lowest of the three. -/
def AltitudeViewAtTheTipIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (P : ℝ) (u : ℝ³), P = ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ → P < ‖![x 0, x 1, x 2] i - x 6‖ ^ 2 → P < ‖![x 0, x 1, x 2] j - x 6‖ ^ 2 →
      ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] k - x 6⟫ = 0 → ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ = 0 →
      u = (‖![x 0, x 1, x 2] j - x 6‖ ^ 2 - P) • (![x 0, x 1, x 2] i - x 6) + (‖![x 0, x 1, x 2] i - x 6‖ ^ 2 - P) • (![x 0, x 1, x 2] j - x 6) → q i i + q i j < 1 →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, u⟫) →
      ((∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → 0 ≤ ⟪m, u⟫) ∨
        ((∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] i) m → ⟪m, u⟫ < 0) ∧ (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] j) m → ⟪m, u⟫ < 0) ∧ ∀ m, IsOuterNormal x {3, 4, 5} m → 0 < ⟪m, u⟫) ∨
        (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] i) m → 0 ≤ ⟪m, u⟫) ∧ 1 < q j i + q j j) →
      IsLocallyRupert (Finset.univ.image x)

/-- **The altitudes at a right-angled tip, with three coordinates below one.** The solid is as in `AltitudesForCoordinatesBelowOne`, with right angles at the tip, but only three of the six coordinates have to be below one. Take an order `i`, `j`, `k` of the edges at the tip, and suppose `q i k < 1`, `q j k < 1` and
`q k j < 1`. Suppose that the outer normal of the face with only `x j` of the triangle `x 0`, `x 1`, `x 2` does not have a negative product with the altitude from the tip in the face with the edges `i` and `j`. If the solid is not locally Rupert, then `1 ≤ q i i + q i j` or `q j i + q j j ≤ 1`.
The SeptopertM7 satisfies all these conditions.

So `q j i` and `q k i` may be large. If `q j i ≥ 1`, then the second case is not possible. For example, if `q 1 0` is the only one of the six coordinates that is not below one, then `1 ≤ q 1 1 + q 1 0` is clear, and `1 ≤ q 0 0 + q 0 1` holds if the normal of `x 1`, `x 3`, `x 5` has the right sign.

Why: This is `AltitudeViewAtTheTipIsLocallyRupert`. The view through two piercing points shows that the face `x i`, `x k`, `x (3 + j)` is hidden. If the face `x j`, `x k`, `x (3 + i)` is hidden, too, then the face with only `x k` is visible, because `q i k` and `q j k` are below one. If not, then the last case of
that statement applies. -/
def AltitudeWithThreeCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i k < 1 → q j k < 1 → q k j < 1 →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ W j * ⟪m, ![x 0, x 1, x 2] i - x 6⟫ + W i * ⟪m, ![x 0, x 1, x 2] j - x 6⟫) → 1 ≤ q i i + q i j ∨ q j i + q j j ≤ 1

end AltitudeSigns

section SameFacesBelowOne

open scoped RealInnerProductSpace

/-- **The right-angled solid has the same faces, if the coordinates are below one.** The solid is as in `RightAngledTipExistsForCoordinatesBelowOne`, and `O`, `t`, `r` are as there: The edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular, and `t l` and `r i l` are the coordinates of the tip `x 6` and of
`x 3`, `x 4`, `x 5` in the basis of these edges. Suppose that no `t l` is negative. If the solid is not locally Rupert, then all `r i l` are positive, and `r i l < 1` for `i ≠ l`. If the tip is replaced by `O`, then the ten faces remain, and an outer normal of a face without the tip is still an outer normal.

For example, let the tip be `O` itself, or a point a little below it. The conditions can hold: `SameFaces.exampleLowerTip_conditions` is a solid near the SeptopertM18 with `t l = 1 / 1000`.

In `SolidWithTheRightAngledTipHasTheSameFaces` nine products of normals have to be positive, and here they can be negative. On the other hand, one of the `t l` can be negative there.

Why: Let `C l` be the piercing number of `x (3 + l)`, that is, `q l l` divided by `∑ m, q l m - 1`. The hard part is `t i < C i`: Then `O` is on the inner side of the face with `x (3 + i)` that is next to the tip. Let `j`, `k` be the other two indices, with `C k ≤ C j`. By
`PiercingNumberAndSideForCoordinatesBelowOne` for `x (3 + j)`, the outer normal of the face that contains only `x j` has a positive product with the altitude from the tip in the face with the edges `i` and `j`. So `AltitudeForCoordinatesBelowOneAtAnyMetric` applies. In the coordinates of `O` its conclusion
says that `r i k` is not larger than `∑ l, r i l - 1`. Since `r i j < 1`, this gives `0 < r i i`. The other faces follow, because `x 3`, `x 4`, `x 5` have positive coordinates. -/
def RightAngledSolidHasTheSameFacesForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q r : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, r i l • (![x 0, x 1, x 2] l - O)) →
    (∀ i, 1 < ∑ l, r i l ∧ t i < q i i / (∑ l, q i l - 1)) ∧ (∀ i l, 0 < r i l ∧ (i ≠ l → r i l < 1)) ∧
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (Function.update x 6 O) s m) ∧
    ∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x s m → IsOuterNormal (Function.update x 6 O) s m

end SameFacesBelowOne

section LowerTipTests

/-! ## Tests for tips below a right-angled point

The solid has the vertices `p 0`, `p 1`, `p 2` and `A l = ∑ m, q l m • p m`, and the tip `T = ∑ l, t l • p l`. The coefficients `q` are those of the comparison solid with the tip `0`. That solid has ten faces. -/

open scoped RealInnerProductSpace

/-- **The direction `p j - r • p k`, for all tips below right angles.** The edges `p 0`, `p 1`, `p 2` are perpendicular, with any lengths. The conditions are for the comparison solid with the tip `0`, except the last one: The new tip is not lower than `0` in the direction `u = p j - r • p k`. For this direction, `A j` has to be lower than `0`, the face
with `p i`, `A j`, `A k` is visible, and one of two things is true: The face with `p k`, `A i`, `A j` is visible, or the face `A 0`, `A 1`, `A 2` is visible and `A i` is also lower than `0`. The only bounds for the numbers are `q j i < 1` and `c j * (1 - r) < 1`. The second one is true if the piercing number `c j` is below `1`.

For example, let `p` be orthonormal, `q l l = 1 / 5` and `q l m = 7 / 10` for `l ≠ m`, `r = 3 / 10`, and `t l = 1 / 4`. Then `c l`, and the normals `b i l` for `i ≠ l`, are `1 / 3`.

Why: Look along `u - a • p i` with a small `a > 0`. Take the level line of `p i`. The outline goes from `p i` over the tip or `p j` to `p k`, and back over `A j`. Above the level line there are only `p j` and the tip. So the level line ends on the edge before `p k`. On the screen, `p i` is
on the outer side of the parallel to this edge through each of its two neighbors, because `q j i < 1` and `t i < 1`. So `LevelLineOfRimIsLocallyRupert` applies. The edge before `p k` starts at `p j` or at the tip. The second case only occurs for `t i ≤ 0`. -/
def EdgeDifferenceBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 < r → r ≤ 1 → c j * (1 - r) < 1 → q j i < 1 →
    r * b i k < b i j → q j j * ‖p j‖ ^ 2 < r * (q j k * ‖p k‖ ^ 2) → (r < b k j ∨ r * H k < H j ∧ q i j * ‖p j‖ ^ 2 < r * (q i k * ‖p k‖ ^ 2)) → r * (t k * ‖p k‖ ^ 2) ≤ t j * ‖p j‖ ^ 2 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **The direction `p j - r • p k`, for tips next to the right-angled solid.** This is `EdgeDifferenceBelowRightAnglesIsLocallyRupert` without the condition that all `t l` are at least `0`. Instead, the sum is still below `1`, and the new tip is on the inner side of the seven faces of the comparison solid that do not contain the tip. These are the first four
conditions for `t`. Also `t j` is not negative, `t i < 1`, and `t k + r * t j < 1`. If no `t l` is negative and the sum is below `1`, then all of this is true.

For example, take the solid of `EdgeDifferenceBelowRightAnglesIsLocallyRupert` with `t i = -1 / 10`, `t j = 1 / 10` and `t k = 0`.

Why: The proof is the same. The new solid has the same ten faces. If `t i` is negative, then the outline can go directly from the tip to `p k`. The conditions for this edge are linear in `t i`, and a negative number only helps. -/
def EdgeDifferenceNextToRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → ∑ l, t l < 1 → (∀ l, 0 < (1 - ∑ m, t m) * c l + t l) → (∀ l, ∑ m, b l m * t m < 1) → ∑ m, H m * t m < 1 →
    i ≠ j → j ≠ k → i ≠ k → 0 < r → r ≤ 1 → t i < 1 → 0 ≤ t j → t k + r * t j < 1 → c j * (1 - r) < 1 → q j i < 1 →
    r * b i k < b i j → q j j * ‖p j‖ ^ 2 < r * (q j k * ‖p k‖ ^ 2) → (r < b k j ∨ r * H k < H j ∧ q i j * ‖p j‖ ^ 2 < r * (q i k * ‖p k‖ ^ 2)) → r * (t k * ‖p k‖ ^ 2) ≤ t j * ‖p j‖ ^ 2 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A view between three edge views, for all tips below right angles.** The view is `u = x • (p j - p k) + y • (A i - p k) + z • (A j - p k)`, and no weight is negative. The numbers `v l` are its coordinates. The face with `p i`, `A j`, `A k` and the face `A 0`, `A 1`, `A 2` are not hidden, but they can be edge-on. The face with `p j`, `A i`, `A k` is
visible, or `z = 0`. The points `p i`, `A j`, `A i` are in this order of heights. Then the solid is locally Rupert for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The lengths of the perpendicular edges `p l` are arbitrary.

For example, let `p` be orthonormal, `q l l = 1 / 5` and `q l m = 9 / 10` for `l ≠ m`, `x = z = 0` and `y = 1`, and `t l = 1 / 4`. So the view is an edge view.

Why: Tilt the view a little toward `A j - p k`. The outline is `p i`, `p j`, `A i`, `A j`, and between `p i` and `p j` there can be the tip. The tip is lower than one of the two, because the angles are right and only `v k` is negative. So there is one hill. -/
def WeightedViewBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (x y z : ℝ) (v : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, v l • p l
    v i = y * q i i + z * q j i → v j = x + y * q i j + z * q j j → v k = y * q i k + z * q j k - (x + y + z) → v k < 0 →
    0 ≤ ∑ m, b i m * v m → 0 ≤ ∑ m, H m * v m → (z = 0 ∨ 0 < ∑ m, b j m * v m) → ⟪p i, u⟫ < ⟪A j, u⟫ → ⟪A j, u⟫ < ⟪A i, u⟫ → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A view between three edge views, for all lengths and angles.** This is `WeightedViewBelowRightAnglesIsLocallyRupert` without right angles, and some `t l` can be negative. The new tip is on the inner side of the seven faces of the comparison solid that do not contain the tip. The last condition says that in this view the
tip is not on the outline, or that it is lower than `p i` or `p j`.

For example, take the solid of `WeightedViewBelowRightAnglesIsLocallyRupert` with `t i = -1 / 10`, `t j = 1 / 10` and `t k = 0`.

Why: The new solid has the same ten faces. The first number in the last condition is positive if the face with the tip, `p i` and `p j` is hidden. Otherwise the tip is between `p i` and `p j` on the outline, and there is one hill. -/
def WeightedViewNextToTheTipIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (x y z : ℝ) (v : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    ∑ l, t l < 1 → (∀ l, 0 < (1 - ∑ m, t m) * c l + t l) → (∀ l, ∑ m, b l m * t m < 1) → ∑ m, H m * t m < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, v l • p l
    v i = y * q i i + z * q j i → v j = x + y * q i j + z * q j j → v k = y * q i k + z * q j k - (x + y + z) → v k < 0 →
    0 ≤ ∑ m, b i m * v m → 0 ≤ ∑ m, H m * v m → (z = 0 ∨ 0 < ∑ m, b j m * v m) → ⟪p i, u⟫ < ⟪A j, u⟫ → ⟪A j, u⟫ < ⟪A i, u⟫ →
    (0 < (1 - ∑ m, t m) * v k + (∑ m, v m) * t k ∨ ⟪∑ l, t l • p l, u⟫ < ⟪p i, u⟫ ∨ ⟪∑ l, t l • p l, u⟫ < ⟪p j, u⟫) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A cyclic second triangle with a coefficient of at least one, for all tips below right angles.** This is `RightAngledTipAndCyclicTriangleIsLocallyRupert` for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The lengths of the perpendicular edges `p l` are arbitrary. At the new tip the coefficients are not cyclic.

For example, let `d = 1 / 2`, `a = b = 1` and `t l = 1 / 4`.

Why: Let `a ≤ b`. There are four cases, as in the proof for the tip `0`. If `a + b < 1 + 2 * d`, then the sum of the piercing numbers is larger than `1` at the new tip too. If `2 * a < b + d`, look along `p 2 - p 1` for a cyclic order of the indices in which `p 2` is not shorter than `p 1`. The outline is the tip, `p 0`, `A 1`, `A 0`, `p 2`, and there is one hill.
In general there is a view with a quadrilateral as outline. The differences of heights do not depend on the tip, so their sum over the three cyclic orders is a multiple of the sum of the squared lengths, and the factor is negative. If both inequalities are equalities, then the piercing numbers have the sum `1`, and `PiercingSumOneGivesEqualHeights` shows
that the three lengths are equal. If the `t l` are equal, use `TipAndCyclicTriangleIsLocallyRupert`. Otherwise look along `p 2 - p 1` with `t 2 < t 1`. -/
def CyclicTriangleBelowRightAnglesIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ) (t : Fin 3 → ℝ), LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → 0 < d → d < a → d < b → (1 ≤ a ∨ 1 ≤ b) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, (![![d, a, b], ![b, d, a], ![a, b, d]] : Fin 3 → Fin 3 → ℝ) l m • p m)

/-- **The altitude in a face at the tip, if the base has a right or obtuse angle.** The solid is `tipAndTwoTriangles p q`. The angles at the tip `0` between `p i` and the two other edges are at least 90 degrees, and so is the angle of the triangle `p 0`, `p 1`, `p 2` at `p i`. The point `u = (1 - a) • p i + a • p j` is the foot of the altitude from the tip in the
face `0`, `p i`, `p j`. The three faces with only one of the `p l` are visible in the direction `u`. If also `q j i < 1`, and `A i` is higher than `p k`, then the solid is locally Rupert.

For example, let `p i = (1, 0, 0)`, `p j = (0, 1, 0)`, `p k = (0, -1, 1)`, `q l l = 1 / 5` and `q l m = 7 / 10` for `l ≠ m`. Then `a = 1 / 2`.

In `BaseOfSolidThatIsNotLocallyRupertIsAcute` nine products of normals are positive. Here only three numbers have to be positive.

Why: Look along `u` with a small tilt. If the sum of the piercing numbers is larger than `1`, use `ThreeStripsAtTheTipIsLocallyRupert`. Otherwise the outline is `p i`, `p j`, `A i`, `p k` without or with `A j`, or `p i`, `p j`, `p k`, `A j`. The points `p i` and `p j` have the same height, and `p k` is lower than `A i`. If `A j` is on the outline, then its piercing number is at most
`a`. The angles and `q j i < 1` then show that `A j` is lower than `p i`. So there is one hill. -/
def AltitudeWithObtuseBaseIsLocallyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (a : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → i ≠ j → j ≠ k → i ≠ k →
    ⟪p i, p j⟫ ≤ 0 → ⟪p i, p k⟫ ≤ 0 → ⟪p j - p i, p k - p i⟫ ≤ 0 → a * ‖p i - p j‖ ^ 2 = ⟪p i, p i - p j⟫ →
    0 < (1 - a) + a * b i j → 0 < (1 - a) * b j i + a → 0 < (1 - a) * b k i + a * b k j → q j i < 1 →
    ⟪p k, (1 - a) • p i + a • p j⟫ < ⟪∑ m, q i m • p m, (1 - a) • p i + a • p j⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

end LowerTipTests

section ThreeWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with three walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
Suppose that `a < b < c < 1`, and:
* The three walls: The face `345` is seen from the side at `w a`, the face `346` at `w b`, and the face `046` at `w c`. Also, `016` is visible at `w a`, and `045` is visible at `w c`.
* In the view `x 0 - x 1` along the side `01`, the faces `235` and `236` are hidden, and `345` is not hidden.
* The plane of `1`, `5`, `6` has `2` and `4` on different sides. The plane of `0`, `5`, `6` has `1` and `3` on the same side.
* An inequality for three ratios. `p` compares the distances of `6` and `0` from the plane of the face `125`. `q` compares the distances of `6` and `2` from the plane of the face `015`. `l` is the number such that `x 0 - l • w c` is on the line `46`. The inequality says that the walls `b` and `c` are not too close to each other.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles.

Why: Suppose that the image is not locally Rupert. By `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle`, the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees, and the view `w t` perpendicular to `15` has `a ≤ t ≤ b`. Now look along this edge.
First, `0` is higher than `6` in the view `x 1 - x 5`. Otherwise we have a contradiction as follows. Next to the view `x 0 - x 1` the outline is the quadrilateral `5 3 6 0` with the diagonal `56` in front. So `5` is at least as high as `0`, and this says that `0` is in the ball with the diameter `15`. Next to `w c` the outline is `1 5 4 6` with the diagonal `14` in front, so `4` is at least as high as `6`.
Because of the angle, `0` is higher than `5` in the view `w t`, by some `W`. The second row says that `(1 - l * p / q) * W` is at least `l * (c - t) ^ 2` times the square of the edge `15`. But `0` is in the ball, so `W` is at most `p / (4 * q)` times this square. This contradicts the inequality.
Second, tilt the view `x 1 - x 5` a little, such that the faces `015` and `125` are hidden. The outline is `1 0 6 3 2` or `1 0 6 2`. Here `1` is higher than `0`, `0` is higher than `6`, and `1` is higher than `2`. So the only possible second hill has the top `3`, and `3` is at least as high as `2` and `6`. But then the edge `26` is visible, so it passes in front of the diagonal `13`, and a point of `26` is higher than a point of `13`. This is a contradiction, because `1` and `3` are at least as high as `2` and `6`. So there is one hill.

An example is given by the points `(0, 2, 0)`, `(-1, 0, 3)`, `(0, -2, 1)`, `(1, -1, -1)`, `(-1, 1, -2)`, `(-2, 1, -2)`, `(3, 0, 0)`, with `a = 1 / 3`, `b = 4 / 9`, `c = 25 / 27`. There `p = 51 / 29`, `q = 37 / 29`, `l = 9 / 13`. -/
def BipyramidWithThreeWallsIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < c → c < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 0, w a⟫ → ⟪V 3, w b⟫ = 0 → ⟪V 4, w c⟫ = 0 → 0 < ⟪U 4, w c⟫ →
    ⟪U 2, x 0 - x 1⟫ < 0 → ⟪V 2, x 0 - x 1⟫ < 0 → 0 ≤ ⟪U 3, x 0 - x 1⟫ →
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 →
    0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) →
    let p := ⟪U 1, x 6 - x 1⟫ / ⟪U 1, x 0 - x 1⟫
    let q := ⟪U 0, x 6 - x 1⟫ / ⟪U 0, x 2 - x 1⟫
    let l := ⟪V 3, x 0 - x 6⟫ / ⟪V 3, w c⟫
    p * (q - l * p) < 4 * l * (q * (c - b)) ^ 2 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end ThreeWalls

section KiteShadow

open scoped RealInnerProductSpace

/-- **A shadow with a mirror line, and pairs of corners at different depths.** Look at the solid `V` along `u`. The vectors `e` and `n` are the other two directions of a right-angled frame. Their lengths can be anything. On the screen, `K` and `N` are on a line
parallel to `e`, and this line is the mirror line of the shadow. (Only the shadow has a mirror line. The solid does not have to be symmetric.) Suppose that every other point `p` of `V` is of one of the following two kinds:
* `p` is strictly inside the shadow.
* `p` has a partner `q`, which is its mirror image on the screen. The height of the two is strictly between `K` and `N`. In each pair the point on the side of `n` has the larger product with `u`.

Then the solid is Rupert. There can be any number of pairs. If all pairs have the opposite order of depths, use `-n` for `n`.

Why: The mirror image of the shadow is also a shadow of the solid, seen from the back. So start with two copies that have the same shadow, where the inner picture is the mirror image of the outer one. Turn both copies about the axis `e`, by the same small angle.
On the screen the points move sideways, and the speed is the depth. The inner picture of `p` was at the outer picture of its partner `q`. Now it is next to `q` on the horizontal line through `q`, and because the depths are different, it has moved
toward the inside if the direction of the turn is right. This works for all pairs at the same time.
Only `K` and `N` are still at the same places in both pictures. Tilt the inner copy such that `N` goes down on the screen and `K` stays where it is. In one of the two directions this is possible, also if `KN` is parallel to the screen, because then `N` goes down in both directions. At last, move the inner copy up
by a much smaller distance, so that `K` is inside too.

This passage is not close to the trivial one, so the theorem does not say that the solid is locally Rupert. A view in a mirror plane of a symmetric solid does not satisfy the conditions, because there the two points of a pair have the same depth. -/
def ShadowWithAMirrorLineIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (K N u e n : ℝ³), K ∈ V → N ∈ V → n ≠ 0 → ⟪e, u⟫ = 0 → ⟪n, u⟫ = 0 → ⟪n, e⟫ = 0 → ⟪n, N - K⟫ = 0 →
    (∃ p ∈ V, p ≠ K ∧ p ≠ N) →
    (∀ p ∈ V, p ≠ K → p ≠ N → (∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ q ∈ V, ⟪n, (p - K) + (q - K)⟫ = 0 ∧ ⟪e, p - q⟫ = 0 ∧ ⟪e, K⟫ < ⟪e, p⟫ ∧ ⟪e, p⟫ < ⟪e, N⟫ ∧ 0 < ⟪n, p - q⟫ * ⟪u, p - q⟫) →
    IsRupert V

/-- **A solid with a kite as its shadow.** The shadow of the solid along `u` is a quadrilateral with the corners `K`, `L`, `N`, `M`, and all other points are strictly inside. It is a kite with the axis `KN`:
* On the screen, `LM` is perpendicular to `KN`.
* On the screen, the midpoint of `LM` is on the line `KN`.

If `L` and `M` have different depths, then the solid is Rupert. The number of points is arbitrary, and there is no condition on the depths of `K`, `N` and the points inside.

Why: This is `ShadowWithAMirrorLineIsRupert` with one pair. The midpoint of `LM` is strictly between `K` and `N` on the screen, because the quadrilateral is convex.

An example is given by `K = (0, 0, -3)`, `L = (-6, 7, 2)`, `N = (0, 11, -3)`, `M = (6, 7, 3)`, and the points `(5, 7, -3)`, `(-5, 7, -3)`, `(0, 1, 3)`, with `u = (0, 0, 1)`.

If the solid has a mirror plane that contains `u`, and `L` and `M` are mirror images of each other, then their depths are equal, and the theorem says nothing. -/
def KiteShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (K L N M : Fin n), Function.Injective ![K, L, N, M] → HasOutline x u ![K, L, N, M] →
    ⟪x L - x M, x N - x K⟫ * ⟪u, u⟫ = ⟪x L - x M, u⟫ * ⟪x N - x K, u⟫ →
    det3 ((x L - x K) + (x M - x K)) (x N - x K) u = 0 →
    ⟪u, x L⟫ ≠ ⟪u, x M⟫ → IsRupert (Finset.univ.image x)

/-- **A shadow that is a parallelogram, with a condition in numbers.** The shadow of the solid along `u` is a parallelogram with the diagonals `xy` and `zw`, and all other points are strictly inside. (The first hypothesis says that the diagonals have the same midpoint on the screen. The
determinant says that the parallelogram is not flat.) Let `P = x - y` and `Q = z - w` be the diagonals, let `d` and `e` be the differences of depth of their ends, and let `H = e • P - d • Q`. This vector is parallel to the screen. If one of the four numbers in the list is positive and
one is negative, then the solid is Rupert.

This is close to `ParallelogramShadowIsRupert`, which has the same passage and describes the exception with a double normal. Here the condition is a list of numbers, and the four corners can be in one plane. Then `u` is any direction that is not in this plane.

If `d = 0` and `e` is not zero, the condition says that `|⟪P, Q⟫|` is larger than `⟪P, P⟫`. If `d` and `e` are both zero, all four numbers are zero, and the theorem says nothing.

Why: Turn a copy by a half-turn about the line in the direction `u` through the middle of the shadow. The two shadows are equal, and the ends of each diagonal are exchanged. Now turn the copy a little more about this line, and tilt the view. The tilt moves each corner by an amount proportional to the
difference of depth `d` or `e`, and its direction can be chosen. If the four numbers have both signs, then this can be done such that all four corners move inside.

An example is given by `x, y = (±4, 0, 0)`, `z, w = ±(6, 4, 1)`, and the points `(2, 1, 5)`, `(1, 1, -5)`, `(3, 2, -6)`, with `u = (0, 0, 1)`. -/
def ParallelogramShadowWithTwoSignsIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (x y z w u : ℝ³) (c : ℝ), x ∈ V → y ∈ V → z ∈ V → w ∈ V → x + y - (z + w) = c • u → det3 (x - y) (z - w) u ≠ 0 →
    (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w → ∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) →
    let P := x - y
    let Q := z - w
    let d := ⟪u, P⟫
    let e := ⟪u, Q⟫
    let H := e • P - d • Q
    let f : Fin 4 → ℝ := ![e * ⟪H, Q - P⟫, -(e * ⟪H, P + Q⟫), d * ⟪H, Q - P⟫, d * ⟪H, P + Q⟫]
    (∃ i, 0 < f i) → (∃ i, f i < 0) → IsRupert V

end KiteShadow

section TrapezoidShadow

open scoped RealInnerProductSpace

/-- **A solid with an isosceles trapezoid as its shadow.** The shadow of the solid along `u` is a quadrilateral with the corners `A`, `B`, `C`, `D`, and all other points are strictly inside. It is an isosceles trapezoid with the bases `AB` and `CD`:
* On the screen, `AB` and `CD` are parallel.
* On the screen, the line through the midpoints of the bases is perpendicular to `AB`.

Suppose that `AB` is longer than `CD` on the screen, that `A` and `B` have different depths, and that the midpoints of `AB` and `CD` have different depths. Then the solid is Rupert. The number of points is arbitrary. It does not matter which of `C` and `D` is deeper.

Why: The mirror image of the shadow is also a shadow of the solid, seen from the back. So start with two copies that have the same shadow, where the inner picture is the mirror image of the outer one, and turn them a little. There are two kinds of turns.
* Tilt the copies in opposite directions about an axis parallel to the bases. On the screen, each corner of the inner copy moves up or down relative to the outer one. The speed is the sum of the depths of the two ends of its base, so it is the same for both ends. The sums are different for the two bases. So together with a shift,
the long base can move up and the short base can move down (if the short base is on top).
* Turn both copies about the mirror line. Now the two ends of a base move horizontally, in opposite directions. With the right direction of the turn, both ends of the long base move toward the inside.

At the short base the angles are obtuse, so a corner that moves down moves to the inside, also if it moves a little to the side at the same time. At the long base the angles are acute. There the corners must move to the inside, and up by a much smaller amount. This can be done with a slow turn of the second kind. For a rectangle the
argument fails, because a corner that moves down along the side does not move to the inside.

This passage is not close to the trivial one, so the theorem does not say that the solid is locally Rupert. An example is given by `A = (-6, 0, -1)`, `B = (6, 0, 1)`, `C = (3, 6, 0)`, `D = (-3, 6, 2)`, and the points `(0, 1, 5)`, `(1, 3, -5)`, `(-1, 4, 5)`, with `u = (0, 0, 1)`. -/
def TrapezoidShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (A B C D : Fin n), Function.Injective ![A, B, C, D] → HasOutline x u ![A, B, C, D] →
    let P := x B - x A
    let Q := x C - x D
    let W := x A + x B - (x C + x D)
    det3 P Q u = 0 → ⟪P, W⟫ * ⟪u, u⟫ = ⟪P, u⟫ * ⟪W, u⟫ →
    ⟪Q, Q⟫ * ⟪u, u⟫ - ⟪Q, u⟫ ^ 2 < ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 →
    ⟪u, x A⟫ ≠ ⟪u, x B⟫ → ⟪u, W⟫ ≠ 0 → IsRupert (Finset.univ.image x)

/-- **Four vertices with a trapezoid as their shadow.** This is `TrapezoidShadowIsRupert` with a formula for the view. Let `A`, `B`, `C`, `D` be four vertices such that `AB` and `CD` are not parallel. Let `N` be perpendicular to `AB` and `CD`. There is only one direction in which the shadow of the four points can be an isosceles trapezoid with the bases
`AB` and `CD`: The vector `W` from the midpoint of `CD` to the midpoint of `AB` (times 2), projected to the plane perpendicular to `N`. The vector `u` is this projection, times `⟪N, N⟫`.

Suppose that in this view the outline is `ABCD`, that `AB` is longer than `CD`, and that `A` and `B` have different depths. Then the solid is Rupert.

Why: In this view `AB` and `CD` are parallel, because `u` is in the plane of their directions. The rest of `W` is parallel to `N`, so the line through the midpoints is perpendicular to the bases. The difference of depth of the midpoints is the length of the projection, and it is not zero.

If `AB` and `CD` are parallel, then `N = 0` and `u = 0`, and the theorem says nothing. In this case there can be many views with an isosceles trapezoid.

The example of `TrapezoidShadowIsRupert` is also an example here, and the formula gives `u = (0, 0, -2592)`. -/
def FourVerticesWithATrapezoidShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (A B C D : Fin n), Function.Injective ![A, B, C, D] →
    let P := x B - x A
    let Q := x C - x D
    let W := x A + x B - (x C + x D)
    let N := cross P Q
    let u := ⟪N, N⟫ • W - ⟪N, W⟫ • N
    HasOutline x u ![A, B, C, D] →
    ⟪Q, Q⟫ * ⟪u, u⟫ - ⟪Q, u⟫ ^ 2 < ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 →
    ⟪u, x A⟫ ≠ ⟪u, x B⟫ → IsRupert (Finset.univ.image x)

/-- **A shadow with a mirror line that has a corner or a side at each end.** This contains `ShadowWithAMirrorLineIsRupert`. Look at the solid `V` along `u`. The vectors `e` and `n` are the other two directions of a right-angled frame, and the shadow has a mirror line parallel to `e`. At the lower end of the shadow there is a side `KK'` perpendicular to the mirror line,
or only one corner `K = K'`. At the upper end there is a side `NN'`, or only one corner `N = N'`. Every other point `p` of `V` is strictly inside the shadow, or it has a partner `q`, which is its mirror image on the screen, and the height of the two is strictly between `K` and `N`.

Suppose that in each pair the point on the side of `n` has the larger product with `u`. This includes the pairs `K`, `K'` and `N`, `N'`, if they are not single points. Also suppose that the midpoints of `KK'` and `NN'` have different depths. (This is not needed if both ends are single points.) Then the solid is Rupert.
There can be any number of pairs. If all pairs have the opposite order of depths, use `-n` for `n`.

Why: If both ends are single points, this is `ShadowWithAMirrorLineIsRupert`. If not, use the two turns in `TrapezoidShadowIsRupert`. Here the turn about the mirror line is the fast one, and it moves all pairs horizontally to the inside. The tilt is much slower. It moves the lower end up and the upper end down.

`TrapezoidShadowIsRupert` is not a special case, because there the order of depths at the short base is arbitrary. (With more pairs this would not work: The tilt must be the fast turn then, and it can move the other pairs in a wrong direction.)

An example is given by `K, K' = (3, 0, 1), (-3, 0, 0)`, the pair `(5, 4, 1)`, `(-5, 4, 0)`, `N = N' = (0, 9, 0)`, and the points `(0, 3, 6)`, `(0, 4, -6)`, with `u = (0, 0, 1)`. The shadow is a pentagon. -/
def ShadowWithAMirrorLineAndEndsIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (K K' N N' u e n : ℝ³), K ∈ V → K' ∈ V → N ∈ V → N' ∈ V → n ≠ 0 → ⟪e, u⟫ = 0 → ⟪n, u⟫ = 0 → ⟪n, e⟫ = 0 →
    ⟪n, (N + N') - (K + K')⟫ = 0 → ⟪e, K - K'⟫ = 0 → ⟪e, N - N'⟫ = 0 → ⟪e, K⟫ < ⟪e, N⟫ →
    (∃ p ∈ V, p ≠ K ∧ p ≠ N) →
    (K = K' ∨ 0 < ⟪n, K - K'⟫ * ⟪u, K - K'⟫) → (N = N' ∨ 0 < ⟪n, N - N'⟫ * ⟪u, N - N'⟫) →
    (⟪u, K + K'⟫ ≠ ⟪u, N + N'⟫ ∨ (K = K' ∧ N = N')) →
    (∀ p ∈ V, p ≠ K → p ≠ K' → p ≠ N → p ≠ N' → (∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ q ∈ V, ⟪n, (p + q) - (K + K')⟫ = 0 ∧ ⟪e, p - q⟫ = 0 ∧ ⟪e, K⟫ < ⟪e, p⟫ ∧ ⟪e, p⟫ < ⟪e, N⟫ ∧ 0 < ⟪n, p - q⟫ * ⟪u, p - q⟫) →
    IsRupert V

end TrapezoidShadow

section PentagonNextToACopy

open scoped RealInnerProductSpace

/-- **A passage with three contacts: two on a side and one at a corner.** The vectors `X`, `Y` give a picture `P` of the points `x` on a screen, and `X'`, `Y'` give another picture `Q`, which can also be moved. The two pairs of vectors have the same products. So both pictures are shadows of the
solid, up to one linear map of the screen. This is the case, for example, if one of the pictures is made from a mirror image of the solid. `D A B C` is positive if `C` is on the left of the line from `A` to `B`. Suppose that:
* The points `P (r 0)`, `P (r 1)`, ... are the corners of a strictly convex polygon, and its first side is horizontal. (For any other side, take other combinations of `X`, `Y` and of `X'`, `Y'`.)
* `Q a` and `Q b` are strictly inside the first side. `Q c` is at the corner `P (r m)`, which is not an end of this side. All other points of `Q` are strictly inside the polygon.
* In one of the two copies, the plane of the three contacts is not vertical: It is not parallel to `Y`, or not parallel to `Y'`. (For the outer copy, this is the plane through the first side and the corner `r m`.)

Then the solid is Rupert. The number of points and the number of corners are arbitrary. Nothing is assumed about the points of `P` that are not corners, and the depths of the points are only used in the last condition.

Why: Suppose that the plane is not vertical in the outer copy. Turn this copy a little about its first side. In the right direction, this moves the corner `r m` up on the screen, and the side stays where it is. Now move the inner picture up by half of this distance. Then `a` and `b` are above the side, and `c` is below its corner.
The horizontal position of the inner picture is still free. The first side is below the corner, so there is a direction from the corner to the inside that goes down, and `c` can move in this direction. For the inner copy, turn it about the line through `a` and `b`, in the same way.

The condition on the planes says that such a turn exists. If both planes are vertical, then a turn about the side does not change the height of the corner, to first order.

The passage does not have to be close to the trivial one. In `CopyWithContactsOnTheScreenIsRupert` there are three contacts, too, but there the condition on the depths is that each contact can move in any direction. Here it is enough that two of them move up and one moves down. -/
def ContactsOnASideAndAtACornerIsRupert : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (X Y X' Y' : ℝ³) (g h : ℝ) (r : Fin (k + 3) → Fin n) (m : Fin (k + 3)) (a b c : Fin n), ⟪X, X⟫ = ⟪X', X'⟫ → ⟪X, Y⟫ = ⟪X', Y'⟫ → ⟪Y, Y⟫ = ⟪Y', Y'⟫ →
    let P : Fin n → Fin 2 → ℝ := fun i => ![⟪X, x i⟫, ⟪Y, x i⟫]
    let Q : Fin n → Fin 2 → ℝ := fun i => ![⟪X', x i⟫ + g, ⟪Y', x i⟫ + h]
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun A B C => (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < D (P (r i)) (P (r (i + 1))) (P (r j))) → P (r 1) 1 = P (r 0) 1 →
    (Q a 1 = P (r 0) 1 ∧ P (r 0) 0 < Q a 0 ∧ Q a 0 < P (r 1) 0) → (Q b 1 = P (r 0) 1 ∧ P (r 0) 0 < Q b 0 ∧ Q b 0 < P (r 1) 0) → m ≠ 0 → m ≠ 1 → Q c = P (r m) →
    (∀ i, i ≠ a → i ≠ b → i ≠ c → ∀ j, 0 < D (P (r j)) (P (r (j + 1))) (Q i)) →
    (det3 (x (r 1) - x (r 0)) (x (r m) - x (r 0)) Y ≠ 0 ∨ det3 (x b - x a) (x c - x a) Y' ≠ 0) → IsRupert (Finset.univ.image x)

/-- **A right-angled tip, and a pentagon next to a copy with other axes.** The solid is `tipAndTwoTriangles a q`: the tip `0`, the vertices `a l` on three perpendicular axes, with the lengths `L l`, and `∑ m, q l m • a m`. No faces are assumed. The seven vertices have the numbers `0`, `1`, `2` (for `a`), `3`, `4`, `5`, and `6` for the tip,
and `c i` are the coordinates of the vertex `i`.

Take two copies. The outer copy has its axes in the order `u`, `v`, `w`, and the inner copy in the order `u'`, `v'`, `w'`. If this is the exchange of two axes, then the inner copy is a mirror image. Any of the three exchanges is possible, and also a cyclic order. The four numbers `p`, `r`, `κ`, `t` describe the pictures: `p`, `r` is the view, `t` is the
position in a slide, and `κ` is given by the lengths: `κ * r * (L v' + L v) = L v' - L v`. If the lengths of the axes `v` and `v'` are equal, then `κ = 0` and `r ≠ 0`. The outer picture `O` uses `κ`, `t`, and the inner picture `I` uses `-κ`, `-t`. In both pictures, the tip and the first axis are on the horizontal line with the height `0`, and
the ends of the axes `v` and `v'` are at the same point. The vertices `d`, `e` are any two vertices. Suppose that:
* On the horizontal line, the inner tip and the end of `u'` are strictly between the outer tip and the end of `u`.
* The outer picture has the strictly convex pentagon `6`, `u`, `d`, `e`, `v`.
* The four other points of the inner picture are strictly inside the pentagon.

Then the solid is Rupert. If the numbers `q`, `L`, `p`, `r`, `t` are rational, then `κ` is rational, too, and this is a finite test with rational numbers, for all exchanges and all lengths. All heights are independent of `t`, and all abscissas are affine in `t`. So each condition has the form `0 < α + β * t`, and for a given view, the good
numbers `t` are an interval with rational ends.

Why: The rows of the two screens are `(1, 0, p)` and `(0, 1, r)`, plus or minus `(p * t, r * t + p * κ, -t)` and `(0, r * κ, -κ)`. The products of the rows are equal for both signs. So the pictures are shadows of the two copies, up to one linear map. There are three contacts, and `ContactsOnASideAndAtACornerIsRupert` describes the small
motion that removes them. The second rows are `(0, 1 ± r * κ, r ∓ κ)`. The plane of the contacts is the plane of the first two axes. So the condition on the planes says that one of the numbers `r - κ` and `r + κ` is not zero.

For the outline that is used most, `d` is the vertex `3 + v` and `e` is the vertex `3 + u`. -/
def RightAngledTipWithAPentagonIsRupert : Prop :=
  ∀ (a : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ), (∀ l m, l ≠ m → ⟪a l, a m⟫ = 0) → (∀ l, L l = ‖a l‖) → (∀ l, L l ≠ 0) →
    ∀ u v w u' v' w' : Fin 3, u ≠ v → v ≠ w → u ≠ w → u' ≠ v' → v' ≠ w' → u' ≠ w' → ∀ (d e : Fin 7) (p r κ t : ℝ), (r ≠ 0 ∨ κ ≠ 0) → κ * r * (L v' + L v) = L v' - L v →
    let B : Fin 3 → Fin 7 := ![0, 1, 2]
    let c : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]
    let O : Fin 7 → Fin 2 → ℝ := fun i => ![(1 + p * t) * (c i u * L u) + (r * t + p * κ) * ((c i v - 1) * L v) + (p - t) * (c i w * L w), (1 + r * κ) * (c i v * L v) + (r - κ) * (c i w * L w)]
    let I : Fin 7 → Fin 2 → ℝ := fun i => ![(1 - p * t) * (c i u' * L u') - (r * t + p * κ) * ((c i v' - 1) * L v') + (p + t) * (c i w' * L w'), (1 - r * κ) * (c i v' * L v') + (r + κ) * (c i w' * L w')]
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun A B C => (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    (O 6 0 < I 6 0 ∧ I 6 0 < O (B u) 0) → (O 6 0 < I (B u') 0 ∧ I (B u') 0 < O (B u) 0) →
    (0 < D (O (B u)) (O d) (O 6) ∧ 0 < D (O (B u)) (O d) (O (B v))) → (0 < D (O d) (O e) (O 6) ∧ 0 < D (O d) (O e) (O (B u)) ∧ 0 < D (O d) (O e) (O (B v))) →
    (0 < D (O e) (O (B v)) (O 6) ∧ 0 < D (O e) (O (B v)) (O (B u))) →
    (∀ i, i ≠ 6 → i ≠ B u' → i ≠ B v' → 0 < D (O 6) (O (B u)) (I i) ∧ 0 < D (O (B u)) (O d) (I i) ∧ 0 < D (O d) (O e) (I i) ∧ 0 < D (O e) (O (B v)) (I i) ∧ 0 < D (O (B v)) (O 6) (I i)) →
    IsRupert (tipAndTwoTriangles a q)

end PentagonNextToACopy

section TwoEdgeViews

open scoped RealInnerProductSpace

/-- **A bipyramid, seen along two edges.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* The hypotheses of `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle` hold, with the walls `a < b < 1` and the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`. Here `2` and `3` on the same side of the plane of `1`, `5`, `6` is not needed. Instead, `1` and `3` are on the same side of the plane of `0`, `5`, `6`.
* In the view `x 0 - x 1` along the side `01`, the faces `235` and `236` are hidden, and `345` is not hidden.
* In the view `x 4 - x 6` along the edge `46`, the face `235` is visible.
* The view `v = s • (x 6 - x 1) - (x 2 - x 1)` is in the planes of the faces `126` and `346`, and `015` is visible there.
* Four inequalities for the coordinates of `6`, `4` and `3`. The origin is `1`. The letters `m`, `f` and `n` are only used to write the coordinates.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles. In `BipyramidWithThreeWallsIsLocallyRupert` the walls `b` and `c` must not be too close to each other. This is not needed here.

Why: Suppose that the image is not locally Rupert. By `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle`, the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees, and the view `w t` perpendicular to `15` has `a ≤ t ≤ b`.
There are three quadrilateral outlines. In the view `x 0 - x 1`, `5` and `6` are at least as high as `0`. In the views `w b` and `v`, `4` is at least as high as `6`. In the view along `15`, `0` is not higher than `6`, because otherwise there is one hill, as in `BipyramidWithThreeWallsIsLocallyRupert`.
Now look along `x 4 - x 6`, with a small tilt such that `346` and `046` are hidden. The outline is the pentagon `0 1 2 3 4`.
First, `4` is higher than `3`. The points `3`, `4`, `6` and the view `w b` are in one plane, so this follows from the row at `w b`.
Second, `4` is higher than `0`. This follows from the row at `x 0 - x 1`, the angle, and the inequality with `(p + 2)`.
Third, `2` is not both at least as high as `1` and at least as high as `3`. Otherwise the row at `v` and the inequality for `α` show that `5` is not higher than `1`. But `5` is higher than `1`: `0` is in the ball with the diameter `15`, and it is not higher than `6` in the view along `15`.
Fourth, `1` is not both at least as high as `0` and at least as high as `2`. Otherwise the angle and the ball contradict the last inequality.
So `4` is the only top, and there is one hill.

An example is given by the points `(0, 2, 0)`, `(-1, 0, 3)`, `(0, -2, 2)`, `(1, -1, -1)`, `(-1, 1, -2)`, `(-2, 1, -2)`, `(3, 0, 0)`, with `a = 5 / 9`, `b = 2 / 3`, `s = 3 / 10`. There `p = 47 / 26`, `q = 37 / 26`, `j = 36 / 47`, `e = 78 / 1739`, `α = 20 / 47`, `γ = 33 / 47`. -/
def BipyramidWithTwoEdgeViewsIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b s p q m j e f α γ n : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    let v := s • (x 6 - x 1) - (x 2 - x 1)
    a < b → b < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 3, w a⟫ → 0 < ⟪V 0, w a⟫ → ⟪V 3, w b⟫ = 0 → 0 < ⟪U 4, w b⟫ →
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 →
    0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) →
    ⟪U 2, x 0 - x 1⟫ < 0 → ⟪V 2, x 0 - x 1⟫ < 0 → 0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 < ⟪U 2, x 4 - x 6⟫ →
    ⟪V 3, v⟫ = 0 → 0 < ⟪U 0, v⟫ →
    x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 6 = f • (x 5 - x 1) - j • (x 6 - x 1) - (e * q) • (x 2 - x 1) →
    x 3 - x 1 = α • (x 6 - x 1) + γ • (x 2 - x 1) + n • (x 5 - x 1) →
    0 < j - (p - 1) * e → (1 - (j + e)) * (p + 2) * (j + e) ^ 2 ≤ (j - (p - 1) * e) ^ 2 → (1 - γ) * s ≤ α → p * (p - 1) * e ≤ q * (1 - b) * (j - (p - 1) * e) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TwoEdgeViews

section FourWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with four walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyramidWithThreeWallsIsLocallyRupert`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
Suppose that `a < b < c < 1`, and:
* The face `345` is seen from the side at `w a`, and the face `346` at `w b`. The face `016` is visible at `w b`, and `045` is visible at `w c`. (In `BipyramidWithThreeWallsIsLocallyRupert`, `016` had to be visible at `w a`, too. Here its wall can be anywhere before `b`.)
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.
* `p`, `q`, `m` are the coordinates of `6`: `x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)`.
* The point `x 0 - l • w c` is on the line `46`, and `l` is positive. (So `046` is seen from the side at `w c`.)
* There is a number `ρ ≥ 0` with the following property. The view `v = (x 0 - x 1) + ρ • (x 5 - x 1)` is in the plane of the face `015`, and it is the view along the side `01` if `ρ = 0`. The faces `235` and `236` are hidden there, `345` is not hidden, and the plane of `0`, `5`, `6` has `1` and `3` on the same side.
  Or `235` and `236` are not hidden there, and the plane of `0`, `5`, `6` has `1` and `2` on the same side.
* An inequality with two variables `t` and `z`, on a polygon. It is linear in `ρ` and quadratic in `t` and `z`. It is true, for example, if `p * (q - l * p) * (1 + ρ) ^ 2 ≤ 4 * l * (q * (c - b)) ^ 2`.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles.

Why: Suppose that the image is not locally Rupert. Let `w t` be the view perpendicular to the edge `15`. As in `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle`, `1` is at least as high as `5` at `w b`, and this gives `t ≤ b`. So `1` is higher than `2` in the view along the edge `15`.
First, tilt this view a little, such that the faces `015` and `125` are hidden. The outline is `1 0 6 3 2` or `1 0 6 2`. In the first case the edge `26` is visible. It passes in front of the diagonals `13` and `03`, so the ends of such a diagonal are not both higher than `2` and `6`. If `0` is higher than `6`, or at least as high as `1`, then it follows that there is one hill.
(If `0` and `1` have the same height, then choose the tilt such that `0` is higher.) So `0` is lower than `1`, and `6` is at least as high as `0`.
Second, `p` is larger than `1`, because `016` is visible at `w b`. With the heights of the first step it follows that `016` is visible at `w t`, too. Now the proof of `BipyramidWithTwoWallsInTheOtherOrderHasALargeAngle` works: `a ≤ t`, and the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees.
Third, there are two more quadrilateral outlines. Next to `w c` it is `1 5 4 6` with the diagonal `14` in front, so `1` and `4` are at least as high as `6`. Next to `v` it is `5 3 6 0` or `5 2 6 0` with the diagonal `56` in front, so `5` is at least as high as `0`. Let `z` be the height of `1` above `0` in the view along `15`, divided by the height of `1` above `5`.
In the view `w t`, `0` is higher than `1` by some `W`. The angle and the heights at `w c` say that `W` is large. The heights at `v` say that `0` is in a ball, so `W` is small. Together this contradicts the inequality at `t` and `z`.

An example with small numbers is given by the points `(1, 1, -5)`, `(1, 0, 0)`, `(-5, 1, -1)`, `(-4, 1, -4)`, `(-2, -2, -5)`, `(-2, -3, -4)`, `(-2, 4, -5)`, with `a = 1 / 13`, `b = 3 / 11`, `c = 3 / 4`, `p = 4 / 3`, `q = 17 / 21`, `m = 13 / 21`, `l = 4 / 7`, `k = 1 / 3`, `ρ = 0`.
There `016` is hidden at `w a`, and `235` and `236` are visible at `v`. So `BipyramidWithThreeWallsIsLocallyRupert` can't be used with these names of the vertices. -/
def BipyramidWithFourWallsIsLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c p q m l k ρ : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < c → c < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪U 4, w c⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5) →
    0 < l → x 0 - x 6 = l • w c + k • (x 4 - x 6) →
    let v := (x 0 - x 1) + ρ • (x 5 - x 1)
    let e := det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0)
    0 ≤ ρ →
    (⟪U 2, v⟫ < 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 ≤ ⟪U 3, v⟫ ∧ 0 < e * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) ∨
      (0 ≤ ⟪U 2, v⟫ ∧ 0 ≤ ⟪V 2, v⟫ ∧ 0 < e * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) →
    (∀ t z, a ≤ t → t ≤ b → 0 < z → z < 1 →
      let n := m - q * (1 - t)
      (p - 1) * z ≤ n → n ≤ p * z →
      p * (q - l * p) * ((1 - z) * (z + ρ)) ≤ q ^ 2 * (l * (c - t) ^ 2 + (c - t) * (n - (p - 1) * z))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end FourWalls

end MinimalityExtra
