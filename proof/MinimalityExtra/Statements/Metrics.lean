module

public import MinimalityExtra.Statements.Basics

/-!
# What holds at every metric

Statements about a shape and all its linear images at once. Start with `TwoPeakedRimOpenSetOfMetrics` and
`CoplanarRimDepthUnimodal`: a rim that is not planar is two-peaked at some metrics, a planar one at none. Then follow
what a metric can do to one or two views, and how two tests can cover all metrics between them.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-!
## Depth at every metric

Results about metrics use coordinate vectors `Fin 3 → ℝ`, on which matrices act directly.
-/

section MetricUniform

open Matrix

/-- The depth of `x` along the view `v` in the metric `G`, written as the functional `G v` applied
to `x`. -/
def depth (G : Matrix (Fin 3) (Fin 3) ℝ) (v x : Fin 3 → ℝ) : ℝ := (G *ᵥ v) ⬝ᵥ x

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
def CoplanarConvexQuadNeverTwoPeaked : Prop :=
  ∀ (x : ZMod 4 → Fin 3 → ℝ) (n : Fin 3 → ℝ),
    IsStrictConvexPlanarCycle x n → ∀ l : Fin 3 → ℝ, ¬ TwoCyclicPeaks4 (fun i => l ⬝ᵥ x i)

end MetricUniform

/-! ## Rim shape against first-order freedom -/

section TetrahedronViews

/-- Distinct reals, read cyclically, with exactly two local maxima (hence exactly two local minima).
For `k = 4` this is `TwoCyclicPeaks4` for distinct entries. -/
def IsCyclicTwoPeaked {k : ℕ} [NeZero k] (z : ZMod k → ℝ) : Prop :=
  Function.Injective z ∧
    (Finset.univ.filter (fun i : ZMod k => z (i - 1) < z i ∧ z (i + 1) < z i)).card = 2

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
`TwoOutlinesWithOppositeTurnsLocally`. -/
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

end MinimalityExtra
