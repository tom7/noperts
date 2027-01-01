module

public import MinimalityExtra

/-!
# Statements about pentagonal bipyramids (type 33), part 4 of 4

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* A cap that is not beyond the middle corner
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section BipyramidWithTwoOrThreeQuadrilateralOutlines

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

/-- **Two quadrilateral outlines and a nearly flat vertex.** The vertices `x 0, …, x 6` are `A B C D E P Q`, with faces `{i, i + 1, 5}` (outer normals `U i`) and
`{i, i + 1, 6}` (outer normals `V i`), and `x 5 = a x 2 + b x 4 - m x 6`, `x 0 = J x 5 + c x 4 + k x 6`, `x 1 = i x 5 - d x 4 + f x 6` taken from `x 3`.

The letters: `s₁`, `R` are the slopes of the face `ABP`, `H`, `s₀` of the face `ABQ`, `N` of the face `BCQ`; `ell = (b - m) J / (c + k - 1)`;
`B₀ ≥ 0` is a number with `B₀ ≤ b - 1 - m (1 - J - c) / k` at which the faces `ABQ`, `BCQ` have not yet turned;
`Δ = c (a - 1 - m) - b (J + k - 1) ≥ 0` measures how far the vertex `A` is from the plane `C P Q`. The last hypothesis says that `Δ` is small:
`Δ (1 + ell) (a + B₀) < λ B₀ (a - 1 - ell)`, where `λ` is the smaller of `J b + c` and `(J + k - 1) b + c (1 + m)`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Write `o = C`. Suppose that the solid is not locally Rupert. In the view `(1 + ell) p - a o` (outline `A E D P`) the vertex `P` is at least as high as `D`.
In the views `a o` and `a o + B₀ p` (outline `A P C Q`, with the diagonal `PQ` in front) the apices `P` and `Q` are at least as high as `A` and `C`.
Put `t = P - C`. Combining the comparison of `Q` and `A` with one of the other comparisons at `a o + B₀ p` gives `(a o + B₀ p) · (Δ o - λ t) ≥ 0`.
The view `a o` gives `o · t ≥ 0`. With the weights `B₀ λ` on the row of the first view, `1 + ell` on the row at `a o + B₀ p`, and a positive weight on `o · t ≥ 0`,
the sum is a negative multiple of `o · o`. -/
def BipyTwoQuadOutlsNearlyFlatVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 N ell B0 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    ell * (c + k - 1) = (b - m) * J →
    1 < c + k → b * s1 < m → m ≤ b → R * ell + b * s1 < m → 0 < k * (ell + b) - (1 - J - c) * m →
    0 ≤ B0 → k * (1 + B0 - b) + (1 - J - c) * m ≤ 0 → 0 < H + m - b * s0 → 0 ≤ H * (1 + B0) + m - b * s0 → 0 ≤ a + B0 * N →
    0 ≤ c * (a - 1 - m) - b * (J + k - 1) →
    0 < min (J * b + c) ((J + k - 1) * b + c * (1 + m)) →
    (c * (a - 1 - m) - b * (J + k - 1)) * (1 + ell) * (a + B0) < min (J * b + c) ((J + k - 1) * b + c * (1 + m)) * B0 * (a - 1 - ell) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **Three quadrilateral outlines with nonnegative multipliers.** The same solid and letters as in
`BipyTwoQuadOutlsNearlyFlatVertexLocally`, and `G`, the slope of the face `BCP`. Let `Z = b + (c + k - 1) / J`, let `be`, `de`, `al` be the numbers with
`be Z = a - m`, `de Z H = b m (Z + a - m)` and `al (m - b s₀) = be (Z (a - 1) - m) + (be (2 - a) + B₀ + 2) b s₀ + de s₀ + (1 + B₀) (a - m) - m`.
If `al ≥ 0`, `al + be (2 - a) + B₀ + 2 ≥ 0` and `al ell ≤ 1 + B₀ - be (a - 1)`, then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. In the view `(1 + ell) p - a C` (outline `A E D P`) the vertex `P` is at least as high as `D`.
In the view `p - b e + (b + (c + k - 1) / J) g` (outline `A P C Q`) the vertex `P` is at least as high as `C`. In the views `e - s₀ g` and `s₀ p - H e`
(outline `A P D Q`) the vertex `D` is at least as high as `P` and as `Q`. In the view `a C + B₀ p` (outline `A P C Q`) the vertex `Q` is at least as high as `C`.
The five rows, with the multipliers `al`, `be`, `b (al + be (2 - a) + B₀ + 2)`, `de` and `1`, add to
`-(1 + B₀ - be (a - 1) - al ell) p·p - b² (1 + be) e·e`, which is negative. -/
def BipyramidThreeQuadOutlinesNonnegLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 G N ell B0 Z be de al : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    ell * (c + k - 1) = (b - m) * J → (Z - b) * J = c + k - 1 →
    1 < c + k → 0 < s0 → b * s0 < m → 0 < H → b * s0 < H → s0 < H → m ≤ a → m ≤ b → R * ell + b * s1 < m → 0 < k * (ell + b) - (1 - J - c) * m →
    k * (1 - b) + (1 - J - c) * Z < 0 → 0 < a + G * (Z - m) →
    0 ≤ B0 → k * (1 - b) + (1 - J - c) * m < 0 → k * (1 + B0 - b) + (1 - J - c) * m ≤ 0 → 0 ≤ a + B0 * N →
    0 ≤ c * (a - 1 - m) - b * (J + k - 1) →
    be * Z = a - m → de * Z * H = b * m * (Z + a - m) →
    al * (m - b * s0) = be * (Z * (a - 1) - m) + (be * (2 - a) + B0 + 2) * (b * s0) + de * s0 + (1 + B0) * (a - m) - m →
    0 ≤ al → 0 ≤ al + be * (2 - a) + B0 + 2 → al * ell ≤ 1 + B0 - be * (a - 1) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon with a large third coordinate of a vertex.** The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices
`P`, `Q`, with the ten outer normals `U`, `V` and the three equations. The numbers `s₁`, `R`, `H`, `s₀`, `ell` are given by their equations. Suppose that some
faces are in a given order, and that `c a < c m + b k`. Then every linear image of the solid is locally Rupert.

Why: Look along the plane of the face `P C D`, at the view where `P` is as high as `D`. The older rows say that `C` is not higher than `Q` there. The view next to it has
the outline `A P D E Q`, so `A` is not higher than `D`, and `C` is at least `(m + b k / c) / a` times as high as `Q`. -/
def BipyramidViewsInPlaneOfApexFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R ell : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 → J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    ell * (c + k - 1) = (b - m) * J →
    0 < s1 → 0 < b * (1 - i) - d * (a - 1) → 1 < c + k → m ≤ b → R * ell + b * s1 < m → k * (1 - b) + (1 - J - c) * m < 0 → b * s0 ≤ H + m →
    b * (J + k - 1) ≤ c * (a - 1 - m) → b * s0 < m → H * ell + b * s0 ≤ m →
    c * a < c * m + b * k →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

end BipyramidWithTwoOrThreeQuadrilateralOutlines

section BipyramidWithTwoQuadrilateralViewsAtANearApex

/-- **Two quadrilateral views of a bipyramid over a pentagon.** The vertices `x 0, …, x 6` are `A B C D E P Q`, with faces `{i, i + 1, 5}` (outer normals `U i`) and
`{i, i + 1, 6}` (outer normals `V i`), and `x 5 = a x 2 + b x 4 - m x 6`, `x 0 = J x 5 + c x 4 + k x 6`, `x 1 = i x 5 - d x 4 + f x 6` taken from `x 3`.

The letters: `s₀` with `s₀ (c i + J d) = i (1 - k) - J (1 - f)`; `τ` with `(τ + m) (b (1 - i) - d (a - 1)) = a (b f - d m)`; `t` with `t (J + c - 1) = k (1 - b)`;
`M = 1 - J - c / b`; `T = τ + m`, `X = m - b s₀`. Suppose that `1 < J + c`, `0 ≤ s₀`, `b s₀ < m ≤ b`, `0 ≤ τ`, `t + τ < 0` and `0 < M`, and that there are `al`, `be` and `lam ≥ 0` such that, with
`E = -lam (τ + t) ((b - 1) s₀ + τ) - al² - M X ((1 - J) τ - k + s₀ b M)`, one has `0 ≤ E`, `T (be² T - 2 be (al + M X) + lam (m / b - τ - t)) ≤ E`,
`0 ≤ b M (M X - ((1 - J) τ - k + s₀ b M) + 2 al) + lam (τ + t) (b - 1)` and `0 ≤ M (1 - J) - lam (b - 1) / b - 2 M be`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. In the view `-b e + m g` (outline `0 5 3 6`) the vertex `5` is at least as high as `0`, and in the view `-e + s₀ g` the vertex `6` is at least as high as `3`.
In the view `p - b e - τ g` (outline `2 3 4 5`) the vertices `3` and `5` are at least as high as `2`, and in the view `p - b e + t g` the vertex `5` is at least as high as `4`.
With nonnegative multipliers the five rows add to minus a sum of squares, one of which is not zero. -/
def BipyramidTwoQuadViewsAtNearApexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s0 τ t M al be lam E : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s0 * (c * i + J * d) = i * (1 - k) - J * (1 - f) → (τ + m) * (b * (1 - i) - d * (a - 1)) = a * (b * f - d * m) → t * (J + c - 1) = k * (1 - b) →
    M = 1 - J - c / b →
    1 < J + c → 0 ≤ s0 → b * s0 < m → m ≤ b → 0 ≤ τ → t + τ < 0 → 0 < M → 0 ≤ lam →
    E = -(lam * (τ + t) * ((b - 1) * s0 + τ)) - al ^ 2 - M * (m - b * s0) * ((1 - J) * τ - k + s0 * b * M) →
    0 ≤ E → (τ + m) * (be ^ 2 * (τ + m) - 2 * be * (al + M * (m - b * s0)) + lam * (m / b - τ - t)) ≤ E →
    0 ≤ b * M * (M * (m - b * s0) - ((1 - J) * τ - k + s0 * b * M) + 2 * al) + lam * (τ + t) * (b - 1) →
    0 ≤ M * (1 - J) - lam * (b - 1) / b - 2 * M * be →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

end BipyramidWithTwoQuadrilateralViewsAtANearApex

section NumbersOfABipyramid

/-- **The numbers of a bipyramid over a pentagon.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and all ten faces are strict. Seen from the vertex `3`, with
the vectors `p`, `e`, `g` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`.
The linear form that is `1` on the face `016` is `H` at `p` and `s0` at `e`. The linear form that is constant on the face `015` and `1` at `g` is `s1` at `e`.
The last line says that `s1 g - e`, which is parallel to the face `015`, is a view with the faces `235` and `126` visible and `016` hidden. -/
def HasBipyramidNumbers (x : Fin 7 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ) : Prop :=
  (∀ j : Fin 5, (∃ n, IsOuterNormal x {j.castAdd 2, (j + 1).castAdd 2, 5} n) ∧ ∃ n, IsOuterNormal x {j.castAdd 2, (j + 1).castAdd 2, 6} n) ∧
  x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧
  x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
  x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧
  J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧
  0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < i ∧ 0 < d ∧ 0 < f ∧ 0 < c ∧ 0 < k ∧ i < J ∧ J < 1 ∧ d < i * b ∧ d * m < b * f ∧
  0 < s1 ∧ s1 < s0 ∧ s1 < 1 ∧ 1 - J < c * s1 + k ∧ b * s1 < m ∧ 1 - f - i * (a - m) < (i * b - d) * s1

/-- **An apex on the far side of a face, or in its plane.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`, with `0 < i < J < 1`, `0 < c`, `0 < d`, `0 < k`, `d < i b` and `d m < b f`.
The linear form that is `1` on the face `016` is `H` at `p`, `s₀` at `e` and `1` at `g`: `J H + c s₀ + k = 1` and `i H - d s₀ + f = 1`. Suppose that:
* `H ≤ 0`: The plane through `3` parallel to the face `016` does not have `5` strictly on the side of the face.
* `b s₀ ≤ m`. As `H ≤ 0`, this contains the case that the face `016` is not hidden in the view from `3` to `2`, which is `b s₀ ≤ H + m`.
* `b (J + k - 1) < c (a - 1 - m)`: The plane of `0`, `5`, `6` has `2` strictly on the side of `3` and `4`.
* `k < J m`, `m ≤ a`, and `J (f - d) ≤ (1 - i) (1 - c - k)`: The face `046` is not visible in the view from `5` to `1`.
* `J + k < 1` and `1 + m < b + a (i + f - d)`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So this is a condition on the shape only, for all lengths and angles.
Examples: `J = 9/10`, `c = 4`, `k = 1/12`, `i = 3/4`, `d = 4`, `f = 22/7`, `a = 8`, `b = 7`, `m = 5`; `J = 3/4`, `c = 5`, `k = 1/13`, `i = 1/2`, `d = 5`, `f = 2`, `a = 3`, `b = 11`, `m = 7/3`.

Why: Let `w = p - h e + η g` be the view in the planes of the faces `045` and `125`. In this view the faces `235`, `126`, `046` are hidden and `015` is visible.
* If `016` is not hidden, then the outline near `-w` is `0 5 1 6`, around the side `01`, and `BipyramidWithOutlineAroundSideLocally` applies.
* If `016` is hidden, then a view near `w` has the outline `0 1 2 5`, a second view `w + t e` has the outline `1 5 4 6`, and `BipyramidWithTranslatedViewLocally` applies. -/
def BipyramidWithApexOnFarSideOfFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → 0 < k → 0 < i → i < J → J < 1 → d < i * b → d * m < b * f →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    H ≤ 0 → b * s0 ≤ m → b * (J + k - 1) < c * (a - 1 - m) → k < J * m → m ≤ a → J * (f - d) ≤ (1 - i) * (1 - c - k) →
    J + k < 1 → 1 + m < b + a * (i + f - d) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end NumbersOfABipyramid

section EveryBipyramidOverAPentagonIsRupert

/-- **A narrow vertex with two faces that are not seen.** Let a bipyramid over a pentagon have numbers as in `HasBipyramidNumbers`. Suppose that
* `b (J + c + k - 1) < c (a - 1 + b - m)` (the vertex is narrow): the plane of `0`, `5`, `6` has `2` strictly on the side of `3` and `4`.
* `b (1 - i) ≤ d (a - 1)`: the face `125` is not visible in the view from `3` to `6`.
* `J (f - d) ≤ (1 - i) (1 - c - k)`: the face `046` is not visible in the view from `5` to `1`.

Suppose further that one of the following holds. Here `b s0 ≤ H + m` says that `016` is not hidden in the view from `3` to `2`.
* `0 ≤ H` and `H + m ≤ b s0`.
* `b s0 ≤ H + m`, `m ≤ a`, and either `H ≤ 0` (the apex `5` is on the far side of the face `016`, or in its plane) and `k < J m`, or in the view
from `3` to `2` the faces `045` (front: `(1 - b) k + m (1 - J - c) < 0`) and `046` (far: `1 - c - k + J (m - b) < 0`) are hidden and `c + k < 1`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So this is a condition on the shape only, for all lengths and angles.
In particular this settles the narrow vertex with `045`, `046` hidden and `c + k < 1`, with all its ties, where the other two inequalities hold and
`m ≤ a`.

Why: If `H + m ≤ b s0`, two wide angles give a passage. If `H ≤ 0`, a view in two planes of faces does. Otherwise a test with a stopped view applies unless
an inequality fails at one of two ends, and then a lower bound on a quotient of the shape gives a product inequality, which is enough for a sweep through a
face. The bound is proved by hand at one end; at the other end it is an inequality in four letters, with a cover by boxes that the kernel checks. -/
def BipyNarrowVertexAndTwoUnseenFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ), HasBipyramidNumbers x a b m i d f J c k H s0 s1 →
    b * (J + c + k - 1) < c * (a - 1 + b - m) → b * (1 - i) ≤ d * (a - 1) → J * (f - d) ≤ (1 - i) * (1 - c - k) →
    (0 ≤ H ∧ H + m ≤ b * s0) ∨
      (b * s0 ≤ H + m ∧ m ≤ a ∧
        (H ≤ 0 ∧ k < J * m ∨ (1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ c + k < 1)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon with numbers, outside of one region.** Let a bipyramid over a pentagon have numbers as in `HasBipyramidNumbers`. Suppose that
* Not all of these hold: in the view from `3` to `2` the faces `045` and `046` are hidden and `016` is not, the plane of `0`, `5`, `6` has `2` strictly on the
  side of `3` and `4`, and the face `125` is visible in the view from `3` to `6`.
* If `045` and `046` are hidden in the view from `3` to `2`, and `016` is hidden or edge-on there or `J m ≤ k`, then in some view the outline is `3 5 0 6`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So the first is a condition on the shape only, for all lengths and
angles, and the second one is used in some of the cases only. In the region that is excluded the solid is Rupert, by `PentagonalBipyramidIsRupert`, but the
passage of the proof can be far from the trivial position.

Why: The cases are the signs of `045` and `046` in the view from `3` to `2`, and the sign of `125` in the view from `3` to `6`. In each case some views of the
solid give inequalities between heights that have no solution, or two faces are parallel and a test for such solids applies. If both faces are hidden, inequalities
between the numbers are left. They are proved by hand, except one in four letters, which has a cover by boxes that the kernel checks. -/
def BipyramidNumbersOutsideOneRegionLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ), HasBipyramidNumbers x a b m i d f J c k H s0 s1 →
    ¬ ((1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * s0 ≤ H + m ∧ b * (J + c + k - 1) < c * (a - 1 + b - m) ∧
      d * (a - 1) < b * (1 - i)) →
    ((1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 → H + m ≤ b * s0 ∨ J * m ≤ k → ∃ u : ℝ³, HasOutline x u ![3, 5, 0, 6]) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end EveryBipyramidOverAPentagonIsRupert

section BipyramidPairsOfOutlines

/-- **The letters of a bipyramid over a pentagon and of its faces.** The pentagon (the ring) is `0 1 2 3 4`, the apices are `5` and `6`, and all ten faces are strict.
Three equations write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`:
`p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`.

The other letters are the coefficients of the faces. A face has the letters of the equation with its number:
* `015` contains the direction `s1 g - e`, and `R` is the value of `p` on it, in units of the value of `g`.
* `016` contains the direction `s0 g - e`, and `H` is the value of `p` on it, in the same units.
* `125` has `G` and `u`, `126` has `N` and `v`, `045` has `F`, `046` has `I`. The other four faces need no letters.

Why this is no restriction on the solid: for strict faces each equation has exactly one solution. -/
structure HasBipyramidFaceLetters (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ) : Prop where
  faces : ∀ j : Fin 5, (∃ n, IsOuterNormal x {j.castAdd 2, (j + 1).castAdd 2, 5} n) ∧ ∃ n, IsOuterNormal x {j.castAdd 2, (j + 1).castAdd 2, 6} n
  hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3)
  hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)
  hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3)
  c0 : 0 < c
  d0 : 0 < d
  iJ : i < J
  J1 : J < 1
  e015s : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  e015 : R * (1 - J) = c * s1 + k
  e016A : J * H + c * s0 + k = 1
  e016B : i * H - d * s0 + f = 1
  e125G : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)
  e125u : u * b = m * G + 1 - a
  e126N : N * (i * b - d) = b * (1 - f) + d * (m - a)
  e126v : v * b = N + m - a
  e045 : F * k = 1 - J - c
  e046 : I * J = 1 - c - k

/-- **A view of the ring against a view of a quadrilateral.** A bipyramid over a pentagon with the letters of `HasBipyramidFaceLetters`. Suppose that the listed
inequalities of the shape hold, that there is a `t > 0` with the four inequalities in `t`, and that there is a `q ≥ 0` with the four rows in `q`. Then the solid is
locally Rupert, and so is every image of it under a linear bijection. So this is a condition on the shape only, for all lengths and angles. The values of `H` and
`b (1 - i) - d (a - 1)` may be zero; only `1 < a` is used of the latter.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Put `C' = a (x 2 - x 3)`. Next to the vector `C' + t g` there are views with the quadrilateral outline
`0 5 2 6`; the inequalities in `t` say this. The vector `(x 5 - x 0) + q (x 5 - x 2)` is a limit of views whose outline is the ring: all faces at `5` are visible next
to it, and the rows in `q` say that the faces at `6` are hidden. No turn of the quadrilateral at this vector is wrong, and no turn of the ring at `C' + t g` is
right. -/
def BipyramidWithRingViewAndQuadViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I t q : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    1 < a → b * (J + k - 1) ≤ c * (a - 1 - m) → k ≤ J * m → k ≤ f → b * s1 ≤ R + m → b * s0 ≤ H + m →
    0 < t → 0 < c * (i * m - f) + d * (J * m - k) - b * (J * f - k * i) + t * (c * i + J * d - (c + d + b * (J - i)) / a) →
    1 - b + m * F + F * t < 0 → I - b + m + t < 0 → 0 < a + G * t →
    0 ≤ q → H - 1 + q * (H - (H + m - b * s0) / a) ≤ 0 → (1 - J) * N - c * v - k + q * (N - 1) ≤ 0 → -(1 - J) + c / b - q ≤ 0 →
    I - 1 + q * (I - (I - b + m) / a) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The limit `t = 0`, `q = 0`.** The same solid and letters as in `BipyramidWithRingViewAndQuadViewLocally`, without a parameter: suppose that
`c (i m - f) + d (J m - k) ≥ b (J f - k i)`, `c ≤ b (1 - J)` and `(1 - J) N - c v - k ≤ 0`, besides the inequalities of the shape. All three may be equalities. Then
the solid is locally Rupert, and so is every image of it under a linear bijection.

Why: Take `q = 0` and a small `t > 0`. The inequality in `t` holds, since the faces give `H + m - b s0 < a`. -/
def BipyramidRingViewAndLimitQuadViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    1 < a → b * (J + k - 1) ≤ c * (a - 1 - m) → k ≤ J * m → k ≤ f → b * s1 ≤ R + m → b * s0 ≤ H + m →
    1 - b + m * F < 0 → I - b + m < 0 →
    b * (J * f - k * i) ≤ c * (i * m - f) + d * (J * m - k) → c ≤ b * (1 - J) → (1 - J) * N - c * v - k ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two outlines next to the view from the vertex `3` to the apex `5`.** A bipyramid over a pentagon with the letters of `HasBipyramidFaceLetters`. Suppose that
`0 < I`, `m < b`, `m F < b`, `b s1 < m` and `b s0 ≤ m`, and that either `0 < H`, or `0 < N` and `b s0 < m`. Then the solid is locally Rupert, and so is every image of
it under a linear bijection. So this is a condition on the shape only, for all lengths and angles. The sign of `N` is free if `0 < H`.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Next to `p` the outline is `1 2 3 4 6` if the face `126` is hidden there, and `2 3 4 6` if it is visible.
Next to the vector `(m/b) g - e` the outline is the quadrilateral `0 5 3 6`, and the two turn to opposite sides. -/
def BipyramidVisibleFaceAtApexVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    0 < I → m < b → m * F < b → b * s1 < m → b * s0 ≤ m → 0 < H ∨ 0 < N ∧ b * s0 < m →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two outlines, one of them next to the view from the vertex `3` to the vertex `0`.** A bipyramid over a pentagon with the letters of `HasBipyramidFaceLetters`.
Suppose that `N < 0`, that `m c < b (1 - k)` and `G < J + u c + G k`, that `a ≤ N (1 - b + m F)` and `a I ≤ N (I - b + m)` with `I - b + m < 0`, that
`b (J + k - 1) < c (a - 1 - m)`, `b s1 ≤ m`, `b s0 ≤ H + m`, `b (f - 1) ≤ d m` and `m < a + b`. Then the solid is locally Rupert, and so is every image of it under a
linear bijection. So this is a condition on the shape only, for all lengths and angles. The last inequality but one follows from `0 ≤ H`. The signs of `H` and `I`
are free.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Next to the vector `x 0 - x 3` the outline is `1 2 3 4 6`. Next to the vector `x 2 - x 3 - (1 / N) (x 5 - x 3)`,
taken `a` times, the outline is the quadrilateral `0 5 2 6`, and the two turn to opposite sides. -/
def BipyramidWithViewNextToRingVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    N < 0 → m * c < b * (1 - k) → G < J + u * c + G * k → a ≤ N * (1 - b + m * F) → a * I ≤ N * (I - b + m) → I - b + m < 0 →
    b * (J + k - 1) < c * (a - 1 - m) → b * s1 ≤ m → b * s0 ≤ H + m → b * (f - 1) ≤ d * m → m < a + b →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two outlines next to the view from the vertex `3` to the apex `5`, one of them with the edge `15`.** A bipyramid over a pentagon with the letters of
`HasBipyramidFaceLetters`. Suppose that `0 < N`, `m ≤ a`, `R ≤ b s1` and `H < b s0`, and that one of the following holds: `0 < I`; or `I = 0` and `m < b`; or
`0 < H`; or `H = 0`, `I < 0` and `m < b s0`. Then the solid is locally Rupert, and so is every image of it under a linear bijection. So this is a condition on the
shape only, for all lengths and angles.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Next to `p` the outline is `2 3 4 6` if the face `046` is visible there, and `0 4 3 2 6` if it is hidden.
Next to the vector `p - b e` the outline is the quadrilateral `1 5 3 6`, and the two turn to opposite sides. -/
def BipyramidWithViewNextToApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    0 < N → m ≤ a → R ≤ b * s1 → H < b * s0 → 0 < I ∨ I = 0 ∧ m < b ∨ 0 < H ∨ H = 0 ∧ I < 0 ∧ m < b * s0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A view along two faces at one apex.** A bipyramid over a pentagon with the letters of `HasBipyramidFaceLetters`. The vector `p - h e + eta g` is the one along
the faces `125` and `045`. Suppose that `h` and `eta` are positive, that at this vector the faces `015`, `016`, `046` are visible and the face `126` is hidden (four
strict inequalities), and that the listed inequalities of the shape hold, where `b s0 - H` is positive. Then the solid is locally Rupert, and so is every image of it
under a linear bijection. So this is a condition on the shape only, for all lengths and angles. The inequality `b s0 ≤ H + m` may be an equality only if `H < 0`.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Put `t = b s0 - H`. Next to `p - h e + eta g` there are views with the quadrilateral outline `1 5 4 6`.
Next to the vector `p - b e + t g` there are views with the quadrilateral outline `0 5 3 6`. All turns of the second quadrilateral have the same sign at
`p - h e + eta g` as in its own views; this needs no hypothesis. All turns of the first one at `p - b e + t g` have the sign opposite to that in its own views. -/
def BipyramidViewAlongTwoFacesAtApexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I h eta : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    1 - u * h + G * eta = 0 → 1 - h + F * eta = 0 → 0 < h → 0 < eta →
    0 < R - s1 * h + eta → 0 < H - s0 * h + eta → 0 < I - h + eta → N - v * h + eta < 0 →
    H < b * s0 → b * s0 ≤ H + m → b * s0 < H + m ∨ H < 0 → 1 - H ≤ d * (1 - s0) → b * s1 < R + (b * s0 - H) →
    1 - b + F * (b * s0 - H) < 0 → I - b + (b * s0 - H) < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A view next to the direction from an apex to a vertex, and a view next to a diagonal.** A bipyramid over a pentagon with the letters of
`HasBipyramidFaceLetters`. Suppose that the listed inequalities of the shape hold. Then the solid is locally Rupert, and so is every image of it under a linear
bijection. So this is a condition on the shape only, for all lengths and angles. The inequalities `f ≤ i m` and `0 ≤ (J - i) (a f - m) + (f - k) (i a - 1)` may be
equalities.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Next to the vector `x 0 - x 6` there are views in which the pentagon is the outline. Next to `e` there are
views with the quadrilateral outline `1 5 4 6`. No turn of the pentagon at `-e` has the sign opposite to that in its own views, and all turns of the quadrilateral
at `x 0 - x 6` have the sign that they have in its own views. -/
def BipyramidApexEdgeRingDiagonalLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    u < 0 → v < 0 → 0 < s1 → 0 < s0 → f ≤ i * m → 0 ≤ (J - i) * (a * f - m) + (f - k) * (i * a - 1) → m * c < b * (1 - k) → G < J + u * c + G * k →
    0 < d * (J + k - 1) + (f + i - 1) * c → (1 + d - i) * (1 - k) < f * (J + c) → i * I < 1 + d - f →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A view next to a diagonal of the pentagon, and a view along two faces at one apex.** A bipyramid over a pentagon with the letters of
`HasBipyramidFaceLetters`. Suppose that the listed inequalities of the shape hold. Then the solid is locally Rupert, and so is every image of it under a linear
bijection. So this is a condition on the shape only, for all lengths and angles. The inequalities `J + k - 1 + c u ≤ 0`, `G ≤ 1`, the last one and
`b s0 ≤ H + m` may be equalities.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Next to the vector `x 2 - x 3` there are views with the quadrilateral outline `0 5 2 6`. Next to the vector
`e - u p`, along the faces `125` and `345`, there are views with the quadrilateral outline `1 5 4 6`. No turn of the first quadrilateral at `e - u p` has the sign
opposite to that in its own views, and all turns of the second one at `x 2 - x 3` have the sign opposite to that in its own views. -/
def BipyramidRingDiagonalApexFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ), HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I →
    u < 0 → 0 ≤ s1 → b * s1 < R + m → b * s0 ≤ H + m → H * u < s0 →
    d * (1 + m) < b * (f + i - 1) → (1 + d - i) * m < f * (b - 1) → 1 + m < b → 1 + d - f < i * (b - m) → v < u * N → u * I < 1 →
    J + k - 1 + c * u ≤ 0 → G ≤ 1 → (a - m) * (J + c * u) ≤ (1 - k) * (a - m * G) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end BipyramidPairsOfOutlines

/-- **Two outlines, the heights along an apex edge, and one polynomial.** The vertices `x 0, …, x 6` are `A B C D E P Q`, with faces `{i, i + 1, 5}` (outer normals `U i`)
and `{i, i + 1, 6}` (outer normals `V i`), and `x 5 = a x 2 + b x 4 - m x 6`, `x 0 = J x 5 + c x 4 + k x 6`, `x 1 = i x 5 - d x 4 + f x 6` taken from `x 3`.
`s₁`, `R` are the slopes of the face `ABP`, `H`, `s₀` of the face `ABQ`, `ell = (b - m) J / (c + k - 1)` and `I = (1 - c - k) / J`. Put
`ε = c (a - 1 - m) / b - (J + k - 1)`, `lam = J + c / b`, `kap = k + m c / b`, `δ = b - m - I`, and for numbers `q`, `l` define `W` by
`δ kap W = (a + δ) ε + (1 - lam) (a q - δ l)`. Suppose that

`a ell (1 + q) (1 + W) < (1 + ell) (a - 1 + l) (1 - l)`

for all `q`, `l` with `0 ≤ q`, `lam q ≤ ε`, `0 ≤ l`, `δ l ≤ a q` and `a - 1 + l ≤ (m - b s₁) (1 + W)`. This is a condition on the shape alone. Then every image of
the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert, and let `o = C - D`. Normalise the metric by `g·g = 1`, let `Z = o·g`, `X = p·g`, and put `q = o·(p - o) / Z`,
`l = (Z - X) / Z`, `w = (1 - Z) / Z`. Three views give comparisons of heights:
in the view `ell p + b e - m g` (outline `A E D P`) `P` is at least as high as `D`;
in the view `a o` (outline `A P C Q`) `P` and `Q` are at least as high as `C` and `A`;
in the view `a o + δ g` (outline `A P C Q`) `P` is at least as high as `C` and `A`.
The heights along the edge `D Q` (`ApexEdgeHeights.heights`) say that `0 ≤ X ≤ Z`, that `0 < Z`, that the height `S` of `E` is at least `s₁` and that `p·e ≤ S X`.
The rows of the view `a o` give `0 ≤ q` and `lam q ≤ ε`; the height `0 ≤ l`; the second view `δ l ≤ a q` and `w ≤ W`; `S ≥ s₁` gives
`a - 1 + l ≤ (m - b s₁) (1 + w)`; and the first view with `p·e ≤ S X` gives `(1 + ell) (a - 1 + l) (1 - l) ≤ a ell (1 + q) (1 + w)`. As `w ≤ W`, the
point `(q, l)` is in the region and violates the inequality. -/
def BipyPositivePolynomialAtApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 ell I ep lam kap de : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → ell * (c + k - 1) = (b - m) * J → I * J = 1 - c - k →
    ep * b = c * (a - 1 - m) - b * (J + k - 1) → lam * b = J * b + c → kap * b = k * b + m * c → de = b - m - I →
    0 < s1 → 1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) →
    1 < c + k → m ≤ b → R * ell + b * s1 < m →
    k * (1 - b) + (1 - J - c) * m < 0 → k * (1 - b) + (1 - J - c) * (b - I) < 0 → b * s0 < H + m → 0 ≤ ep →
    (∀ q l W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) → 0 ≤ q → lam * q ≤ ep → 0 ≤ l → de * l ≤ a * q →
      a - 1 + l ≤ (m - b * s1) * (1 + W) → a * ell * (1 + q) * (1 + W) < (1 + ell) * (a - 1 + l) * (1 - l)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **The same with two inequalities.** The solid and the letters of `BipyPositivePolynomialAtApexEdgeLocally`, with `lam ≤ 1`. Put `e₀ = ε / lam`,
`w₀ = (a + δ) ε / (δ kap)` and `w₁ = (1 - lam) a / (δ kap)`. If

`a ell (1 + e₀) (1 + w₀ + w₁ e₀) < (1 + ell) (a - 1)` and `a ell (1 + e₀) (1 + w₀) < (1 + ell) (a - 1 + a e₀ / δ) (1 - a e₀ / δ)`,

then every image of the solid under a linear bijection is locally Rupert.

Why: The polynomial condition holds on the triangle `0 ≤ q ≤ e₀`, `0 ≤ l ≤ a q / δ`. It is concave in `l`; on the side `l = 0` it decreases in `q`, and on the side
`δ l = a q`, where `W = w₀`, it is concave in `q`. -/
def BipyTwoQuadraticBoundsAtApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 ell I ep lam kap de e0 w0 w1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → ell * (c + k - 1) = (b - m) * J → I * J = 1 - c - k →
    ep * b = c * (a - 1 - m) - b * (J + k - 1) → lam * b = J * b + c → kap * b = k * b + m * c → de = b - m - I →
    0 < s1 → 1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) →
    1 < c + k → m ≤ b → R * ell + b * s1 < m →
    k * (1 - b) + (1 - J - c) * m < 0 → k * (1 - b) + (1 - J - c) * (b - I) < 0 → b * s0 < H + m → 0 ≤ ep →
    lam ≤ 1 → lam * e0 = ep → de * kap * w0 = (a + de) * ep → de * kap * w1 = (1 - lam) * a →
    a * ell * (1 + e0) * (1 + w0 + w1 * e0) < (1 + ell) * (a - 1) →
    a * ell * (1 + e0) * (1 + w0) < (1 + ell) * (a - 1 + a * e0 / de) * (1 - a * e0 / de) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **A quadratic test at the short edge.** The vertices `x 0, …, x 6` are `A B C D E P Q`, with faces `{i, i + 1, 5}` (outer normals `U i`) and `{i, i + 1, 6}`
(outer normals `V i`), and `x 5 = a x 2 + b x 4 - m x 6`, `x 0 = J x 5 + c x 4 + k x 6`, `x 1 = i x 5 - d x 4 + f x 6` taken from `x 3`. `s₁`, `R` are the slopes of
the face `ABP`, `H`, `s₀` of the face `ABQ`, and `p = d / (b (1 - i))`. Put `t = b s₁` and `n = m - t`. Suppose that for every `v` in `[0, b (s₀ - s₁)]`

`(R - t) (t + v) ((1 + p b) (n - v) - (a - 1) (R + p t)) < t m ((a - 1) (R - p v) - (n - v))`.

Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert, and normalise the metric by `g·g = 1`. Let `X = p·g`, `S = e·g` and `v = b S - t`. The heights along the edge `D Q`
say that `s₁ ≤ S ≤ s₀`, so `v` is in the interval, that `(a - 1) X ≤ n - v`, and that `e·e ≤ p·e ≤ S X`. Two rows at the short edge, with these comparisons, give
`t m (R - p v - X) ≤ (R - t) (t + v) ((1 + p b) X - (R + p t))`. With `(a - 1) X ≤ n - v` this contradicts the inequality at `v`. -/
def BipyNegativeQuadraticAtShortEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 p : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → p * (b * (1 - i)) = d →
    0 < s1 → b * s1 < m → b * s1 ≤ R → J * m < k → 1 ≤ J + c → 1 ≤ b * J + c → d * (a - 1) < b * (1 - i) →
    b * (J + c + k - 1) < c * (a - 1 + b - m) → (1 - i) * (1 - c - k) < J * (f - d) →
    (∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) →
      (R - b * s1) * (b * s1 + v) * ((1 + p * b) * (m - b * s1 - v) - (a - 1) * (R + p * (b * s1))) <
        b * s1 * m * ((a - 1) * (R - p * v) - (m - b * s1 - v))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **Two outlines, the short edge and two rows at a view on two faces.** The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and
the apices `P`, `Q`, with faces `{i, i + 1, 5}` (outer normals `U i`) and `{i, i + 1, 6}` (outer normals `V i`). The positions are `x 5 = a x 2 + b x 4 - m x 6`,
`x 0 = J x 5 + c x 4 + k x 6`, `x 1 = i x 5 - d x 4 + f x 6`, all taken from `x 3`. `s₁`, `R` are the slopes of the face `ABP`, `H`, `s₀` those of the face `ABQ`,
`ell = (b - m) J / (c + k - 1)`, `I = (1 - c - k) / J`, `ε = c (a - 1 - m) / b - (J + k - 1)`, `lam = J + c / b`, `kap = k + m c / b`, `δ = b - m - I`,
and `p = d / (b (1 - i))`. Put `t = b s₁` and `n = m - t`, and define `W` by `δ kap W = (a + δ) ε + (1 - lam) (a q - δ l) - a (ε + kap) σ`.
Suppose that there are no numbers `q`, `l`, `σ`, `v`, `X` with `0 ≤ q`, `0 ≤ σ < 1`, `0 ≤ l`, `δ l ≤ a q`, `0 ≤ v ≤ b (s₀ - s₁)`, `v < n`,
`X (a - 1 + l) = (1 - l) (n - v)` and

* `lam q + (ε + kap - 1) σ ≤ ε`,
* `a - 1 + l ≤ (n - v) (1 + W)`,
* `(1 + ell) (1 - l) (n - v) ≤ a ell (1 + q - σ)`,
* if `1 ≤ b`: `(t + v) (m (a - 1 + l) - (b - 1) (1 - l) (n - v)) ≤ a (q + (a - 1) σ - (a - 1 - m)) (n - v)`,
* `t a (1 + q - σ) ≤ (1 + ell) R (t + v) (1 - l)`,
* `t m (R - p v - X) ≤ (R - t) (t + v) ((1 + p b) X - (R + p t))`,
* `J a (q (R + n) + K σ) ≤ (k - J m) (R + n) l + K (J (a - m) + k)`, where `K = (a - 1) R - n`.

This is a condition on the shape alone. Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. Take `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, `o = C - D`, and normalise the metric by `g·g = 1`. Let
`Z = o·g`, `X = p·g`, `S = e·g`, `M = p·e`, `Y = e·e`, and put `q = o·(p - o) / Z` (how much higher `P` is than `C` in the view `o`), `σ = o·(g - o) / Z` (the same for
`Q`; so `o·o = (1 - σ) Z` is the length of the side `CD`), `l = (Z - X) / Z`, `v = b S - t` and `w = (1 - Z) / Z`. The heights along the edge `D Q` say that
`0 ≤ X ≤ Z`, `0 < Z`, `s₁ ≤ S ≤ s₀` and `M ≤ S X`; those at the short edge say that `Y ≤ M` and `(t / R) p·p ≤ b M`. From `b S = X + m - a Z` one gets
`a - 1 + l = (n - v) (1 + w)`, so `v < n` and `X (a - 1 + l) = (1 - l) (n - v)`. Three views give comparisons of heights:
in the view `ell p + b e - m g` (outline `A E D P`) `P` is at least as high as `D`, so `a o·p ≤ (1 + ell) p·p`;
in the view `a o` (outline `A P C Q`) `P` and `Q` are at least as high as `C` and `A`;
in the view `a o + δ g` (outline `A P C Q`) `P` is at least as high as `C` and `A`.
The rows of the view `a o` give `0 ≤ q`, `0 ≤ σ` and the first inequality (`Q` above `A`), and `o ≠ 0` gives `σ < 1`; the second view gives `δ l ≤ a q` and `w ≤ W`,
hence the second inequality. The first view with `M ≤ S X` gives the third. The fourth is `Y ≤ M`, written with `b e = p + m g - a o`, and `M ≤ S X`. The fifth is the
first view with `(t / R) p·p ≤ b M` and `M ≤ S X`. The sixth comes from two rows at the short edge, with `Y ≤ M ≤ S X`.
The seventh comes from the view `(R + n) p - R a o`, which lies on the planes of two faces at `P`. The outline near it is `A E D P`, and in the limit `E` is at least as
high as `D` and as `A`. The two rows bound `p·p` from both sides, and `1 ≤ b J + c` gives the inequality. -/
def BipyNoMetricShortEdgeFaceRowsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 ell I ep lam kap de p : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → ell * (c + k - 1) = (b - m) * J → I * J = 1 - c - k →
    ep * b = c * (a - 1 - m) - b * (J + k - 1) → lam * b = J * b + c → kap * b = k * b + m * c → de = b - m - I → p * (b * (1 - i)) = d →
    0 < s1 → 0 < b * (1 - i) - d * (a - 1) →
    1 < c + k → m ≤ b → R * ell + b * s1 < m →
    k * (1 - b) + (1 - J - c) * m < 0 → k * (1 - b) + (1 - J - c) * (b - I) < 0 → b * s0 < H + m → 0 < ep →
    b * s1 ≤ R → J * m < k → 1 ≤ J + c → 1 ≤ b * J + c → (1 - i) * (1 - c - k) < J * (f - d) →
    (∀ q l sig v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig →
      0 ≤ q → 0 ≤ sig → sig < 1 → 0 ≤ l → de * l ≤ a * q → 0 ≤ v → v ≤ b * (s0 - s1) → v < m - b * s1 → X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) →
      lam * q + (ep + kap - 1) * sig ≤ ep →
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) →
      (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig) →
      (1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v)) →
      b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * s1 + v) * (1 - l) →
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) →
      J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤
        (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a - m) + k) → False) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

/-- **A quadratic test at the short edge, only beyond a lower bound.** The solid, the letters and the other hypotheses of
`BipyNoMetricShortEdgeFaceRowsLocally`. Put `t = b s₁`, `n = m - t`. Suppose that the inequality of
`BipyNegativeQuadraticAtShortEdgeLocally` holds for every `v` in `[0, b (s₀ - s₁)]` with `v < n` and `t (n - v) ≤ R ell (t + v)`:

`(R - t) (t + v) ((1 + p b) (n - v) - (a - 1) (R + p t)) < t m ((a - 1) (R - p v) - (n - v))`.

Then every image of the solid under a linear bijection is locally Rupert.

Why: In the conditions of the theorem cited, the third and the fifth inequality give `t (n - v) ≤ R ell (t + v)` (multiply them and cancel `(1 + q - σ) (1 - l)`), and
`(a - 1) X ≤ n - v`, so the quadratic test excludes the sixth. -/
def BipyramidQuadraticBeyondBoundLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 ell I ep lam kap de p : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → ell * (c + k - 1) = (b - m) * J → I * J = 1 - c - k →
    ep * b = c * (a - 1 - m) - b * (J + k - 1) → lam * b = J * b + c → kap * b = k * b + m * c → de = b - m - I → p * (b * (1 - i)) = d →
    0 < s1 → 0 < b * (1 - i) - d * (a - 1) →
    1 < c + k → m ≤ b → R * ell + b * s1 < m →
    k * (1 - b) + (1 - J - c) * m < 0 → k * (1 - b) + (1 - J - c) * (b - I) < 0 → b * s0 < H + m → 0 < ep →
    b * s1 ≤ R → J * m < k → 1 ≤ J + c → 1 ≤ b * J + c → (1 - i) * (1 - c - k) < J * (f - d) →
    (∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) → v < m - b * s1 → b * s1 * (m - b * s1 - v) ≤ R * ell * (b * s1 + v) →
      (R - b * s1) * (b * s1 + v) * ((1 + p * b) * (m - b * s1 - v) - (a - 1) * (R + p * (b * s1))) <
        b * s1 * m * ((a - 1) * (R - p * v) - (m - b * s1 - v))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j))

end MinimalityExtra
