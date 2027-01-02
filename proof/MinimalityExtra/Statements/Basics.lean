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
# Basic notions: views, unimodality and shared predicates

Definitions that the statements of several subjects use: cross products and orientation tests, cyclically unimodal
depths, the rim of a view, first-order passages, and a few predicates on solids. There are no results of their own
here; the other files in this directory import this one.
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
these files have the form `0 < det3 (b - a) (c - a) w`, which says that `a`, `b`, `c` turn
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

section MetricUniform

open Matrix

/-- `det3` for coordinate vectors. -/
def tripleProduct (a b c : Fin 3 → ℝ) : ℝ :=
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
    (a 0 * b 1 - a 1 * b 0) * c 2

end MetricUniform

section TetrahedronViews

/-- `StrictRim` for a family indexed by any `Fin n`. -/
def StrictRimN {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (u : ℝ³) (lab : ZMod k → Fin n) : Prop :=
  ∀ (m : Fin n) (i : ZMod k), m ≠ lab i → m ≠ lab (i + 1) →
    0 < det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u

/-- The view `w` of `V` is *free*: Some motion has a `TiltCert` at every point, as in
`HasFirstOrderPassage`. A view is *rigid* if it is not free. -/
def FreeAt (V : Finset ℝ³) (w : ℝ³) : Prop :=
  ∃ ω τ : ℝ³, ∀ y ∈ V, TiltCert V w ω τ y

end TetrahedronViews

section Box

/-- The sign of coordinate `j` at corner `i` of a box: `1` exactly when bit `j` of `i` is set. -/
noncomputable def boxSign (j : ℕ) (i : Fin 8) : ℝ := if i.val / 2 ^ j % 2 = 1 then 1 else -1

/-- The eight corners of the box with half-sides `a`, `b`, `c`. -/
noncomputable def boxPts (a b c : ℝ) : Fin 8 → ℝ³ :=
  fun i => !₂[boxSign 0 i * a, boxSign 1 i * b, boxSign 2 i * c]

end Box

section RobustUnimodal

/-- The cyclic sequence has no *weak alternation*: No four entries in cyclic order `a, b, c, d` have
`min (z a, z c) ≥ max (z b, z d)`. -/
def WeakAlternationFree {k : ℕ} (z : ZMod k → ℝ) : Prop :=
  ∀ (B : ZMod k) (b c d : ℕ), 0 < b → b < c → c < d → d < k →
    ¬ (z (B + b) ≤ z B ∧ z (B + b) ≤ z (B + c) ∧ z (B + d) ≤ z B ∧ z (B + d) ≤ z (B + c))

end RobustUnimodal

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

/-- `i` is a strict cyclic local maximum of `z`. -/
def IsCyclicPeak {k : ℕ} [NeZero k] (z : ZMod k → ℝ) (i : ZMod k) : Prop :=
  z (i - 1) < z i ∧ z (i + 1) < z i

section SilhouetteCodes

/-- The 9 faces of type 24 as cyclic vertex lists (`sevenTypeFaces 23` of the proof). -/
def type24Faces : Fin 9 → List (Fin 7) :=
  ![[0,1,2],[0,1,6],[0,2,5],[0,4,3,5],[0,4,6],[1,2,6],[2,3,5],[2,3,6],[3,4,6]]

end SilhouetteCodes

/-- The seven points have a quadrilateral face: `x 0, .., x 3` lie on a plane and
`x 4, x 5, x 6` strictly below it. -/
def HasQuadFace (x : Fin 7 → ℝ³) : Prop :=
  ∃ (n : ℝ³) (h : ℝ), n ≠ 0 ∧ (∀ i : Fin 7, i.val < 4 → ⟪n, x i⟫ = h) ∧
    (∀ i : Fin 7, 4 ≤ i.val → ⟪n, x i⟫ < h)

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

section LocallyRupert

/-- The points `vs` can be numbered by `0, …, 6` so that every set of numbers in `fs` belongs to a face:
Some affine function is zero at the points of the set and negative at the others. -/
def HasFaces (vs : Finset ℝ³) (fs : List (Finset (Fin 7))) : Prop :=
  ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = vs ∧
    ∀ f ∈ fs, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)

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

end TetrahedronChain

section PlaneView

open Finset

/-- `m` is an outer normal of the points `x`, and the points that are extreme along `m` are those with
labels in `t`. For three labels this says that `t` is a triangular face, with outer normal `m`. -/
def IsOuterNormal (x : Fin 7 → ℝ³) (t : Finset (Fin 7)) (m : ℝ³) : Prop :=
  ∀ i ∈ t, ∀ j, (j ∈ t → ⟪m, x j⟫ = ⟪m, x i⟫) ∧ (j ∉ t → ⟪m, x j⟫ < ⟪m, x i⟫)

end PlaneView

section SlidingSides

/-- The *side* `pq` of the shadow along `u`: All other points of `V` are strictly on the left of the line from `p`
to `q`, seen from the side of `u`. -/
def IsStrictSide (V : Finset ℝ³) (p q u : ℝ³) : Prop :=
  ∀ v ∈ V, v ≠ p → v ≠ q → 0 < det3 (q - p) (v - p) u

end SlidingSides

section TricappedNoperts

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

/-- `HasOutline x u r` says that the shadow of the points `x` along `u` is a convex polygon with the corners `r 0, r 1, …, r k`, in this order, and that all
other points project strictly inside: For each side of the closed path `r` there is a direction `m` perpendicular to `u` in which the two ends of
the side are the farthest points, and all others are strictly less far. -/
def HasOutline {n : ℕ} (x : Fin n → ℝ³) (u : ℝ³) {k : ℕ} (r : Fin (k + 1) → Fin n) : Prop :=
  u ≠ 0 ∧ ∀ i, ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, x (r (i + 1)) - x (r i)⟫ = 0 ∧ ∀ j, j ≠ r i → j ≠ r (i + 1) → ⟪m, x j - x (r i)⟫ < 0

end TricappedNoperts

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

end ReciprocalViews

end MinimalityExtra
