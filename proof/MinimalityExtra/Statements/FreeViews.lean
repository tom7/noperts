module

public import MinimalityExtra.Statements.Basics

/-!
# When a view is free or rigid

Criteria for a single view to allow a small passage. Start with `DepthSeparatedViewIsFree`,
`CoplanarSilhouetteIsRupert` and `ViewIsFreeIffSomeMotionIsInward`. `FirstOrderPassageNoUnimodalView` shows that
the unimodal criterion has no converse. Then follow rim cells, the box rule and motions without counterforces.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-- **Converse of the unimodal criterion fails.**  There are seven points in `ℝ³`, all
exposed vertices of their convex hull, four of them spanning a quadrilateral face (the other
three strictly below its plane), which have a first-order passage but no unimodal view. -/
def FirstOrderPassageNoUnimodalView : Prop :=
  ∃ x : Fin 7 → ℝ³,
    (∀ i, ∃ c : ℝ³, ∀ j, j ≠ i → ⟪c, x j⟫ < ⟪c, x i⟫) ∧
    (∃ (n : ℝ³) (h : ℝ), n ≠ 0 ∧ (∀ i : Fin 7, i.val < 4 → ⟪n, x i⟫ = h) ∧
      (∀ i : Fin 7, 4 ≤ i.val → ⟪n, x i⟫ < h)) ∧
    HasFirstOrderPassage (univ.image x) ∧
    ¬ HasUnimodalView x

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

/-!
## Core criteria

The basic criteria in the vocabulary of `Statements/Basics.lean`, proved in `ProofOfMinimalityExtra/` from the
repository's theorems.
-/

section Core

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

/-- **Robustly unimodal means no alternation (Lemma AQ).** For `k ≥ 4` the three conditions of
robust unimodality amount to one: no up-down-up-down quartet, even with ties. -/
def RobustUnimodalIffNoAlternation : Prop :=
  ∀ (k : ℕ) [NeZero k], 4 ≤ k → ∀ z : ZMod k → ℝ, IsRobustUnimodal z ↔ WeakAlternationFree z

end RobustUnimodal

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
def NoCounterforcesNearViewLocally : Prop :=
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
def ViewInAMirrorPlaneLocally : Prop :=
  ∀ (V : Finset ℝ³) (o n e w : ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ‖n‖ = 1 → e ≠ 0 → w ≠ 0 →
    ⟪n, e⟫ = 0 → ⟪n, w⟫ = 0 → ⟪e, w⟫ = 0 → (∀ p ∈ V, p - (2 * ⟪p - o, n⟫) • n ∈ V) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q → 0 ≤ ⟪n, p - o⟫ → 0 ≤ ⟪n, q - o⟫ →
      (∀ t : ℝ, p + t • w ∉ interior (convexHull ℝ (V : Set ℝ³))) → (∀ t : ℝ, q + t • w ∉ interior (convexHull ℝ (V : Set ℝ³))) →
      ⟪e, p⟫ ≤ ⟪e, q⟫ → ⟪w, p⟫ < ⟪w, q⟫) →
    IsLocallyRupert V

end MirrorPlaneView

end MinimalityExtra
