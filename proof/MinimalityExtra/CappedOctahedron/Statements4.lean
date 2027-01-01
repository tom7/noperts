module

public import MinimalityExtra
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# Statements about octahedra with one capped face (type 34), part 4 of 5

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* Two views with one free number each, for an octahedron with a cap
* Two linear rows from a quadrilateral view, for an octahedron with a cap
* A cap that is not beyond the middle corner
* One wrong sign below the cap, and bipyramids squeezed by two labels
* Right-angled solids: two bumps on a triangle
* Two copies with one common corner and opposite tilts
* One wrong sign with two products which are not positive
* Right-angled solids: two views with the same apex angle
* Right-angled solids: cycles of arrows and cyclic coordinates
* The type of the Septopert with two wrong signs
* The type of the Septopert with one wrong sign: shape inequalities
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section TwoViewsWithAFreeNumber

/-! ## Two views with one free number each, for an octahedron with a cap -/

open scoped RealInnerProductSpace

/-- **A pentagon view with one free number.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. The free number is
`s ≥ 0`, with `q i j < 1 + s`. Let `w = (x (3 + i) - x j) + s • (x k - x j)`. The view is `-w`. Suppose that `w` has a positive product with the normal of the face with only `x i` next to the tip and with the normal of the face away from the tip. Suppose that in the direction `w` the vertex `x (3 + k)` is higher than `x i`,
and `x (3 + i)` is higher than `x (3 + k)` (or they are equal and `⟪p k - p j, x (3 + k) - x (3 + i)⟫ < 0`), and that either `x k` is higher than `x (3 + i)` or `x k` is higher than the tip. Then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, let `x 6 = 0`, `x 0 = (8/5, 0, 0)`, `x 1 = (0, 1, 0)`, `x 2 = (0, 0, 1)`, let the rows of `q` be `(3/20, 43/50, 17/20)`, `(19/20, 2/5, 67/100)`, `(1, 59/100, 11/25)`, and `i = 0`, `j = 1`, `k = 2`, `s = 1/5`.

Why: Next to the direction `w` the face `x j`, `x k`, `x (3 + i)` is seen almost edge-on. There the outline has the corners `x i`, `x (3 + k)`, `x (3 + i)`, `x k`, `x 6`. By the conditions the heights of these corners go up once and down once. A solid with such a view is locally Rupert. If two of the heights are equal, first increase `s` a little. -/
def LocallyByPentagonViewWithFreeNumber : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → ∀ (s : ℝ), 0 ≤ s → q i j < 1 + s →
    ∀ (w : ℝ³), w = (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j) + s • (![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j) →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (h : ℝ³), IsOuterNormal x {3, 4, 5} h →
    0 < ⟪G i, w⟫ → 0 < ⟪h, w⟫ →
    0 < ⟪w, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ →
    (⟪w, ![x 3, x 4, x 5] k - ![x 3, x 4, x 5] i⟫ < 0 ∨ ⟪w, ![x 3, x 4, x 5] k - ![x 3, x 4, x 5] i⟫ = 0 ∧
      ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] k - ![x 3, x 4, x 5] i⟫ < 0) →
    (⟪w, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ < 0 ∨ 0 < ⟪w, ![x 0, x 1, x 2] k - x 6⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A quadrilateral view with one free number.** The solid is as in `LocallyByPentagonViewWithFreeNumber`, but the face away from the tip is not needed. Let `i`, `j`, `k` be different, and let `u = p i - a • p j - c • p k` with `a > 0` and `c ≥ 0`. Suppose that the normal of the face with only `x j` next to the tip has a
nonnegative product with `u`, and that the normal of the face with only `x k` has a positive product with `u`. If in the direction `u` the heights of `x j`, `x (3 + i)`, `x k` increase, then the solid is locally Rupert. The lengths and the angles are arbitrary. One can take the number `a` for which `u` is parallel to the face with only `x j`; then `c ≥ 0` is free.

For example, let `x 6 = 0`, `x 0 = (27/10, 0, 0)`, `x 1 = (0, 13/10, 0)`, `x 2 = (0, 0, 1)`, let the rows of `q` be `(1/20, 24/25, 19/20)`, `(99/100, 7/20, 7/10)`, `(1, 11/25, 3/5)`, and `i = 0`, `j = 1`, `k = 2`, `a = 127/230`, `c = 0`.

Why: Next to the direction `u` there is a view whose outline is the quadrilateral `x j`, `x (3 + i)`, `x k`, `x 6`. A solid which is not locally Rupert has alternating heights at every outline with four corners. The heights of `x j`, `x (3 + i)`, `x k` increase, so they do not alternate. Hence the solid is locally Rupert. -/
def LocallyByQuadrilateralViewWithFreeNumber : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → ∀ (a c : ℝ), 0 < a → 0 ≤ c →
    ∀ (u : ℝ³), u = (![x 0, x 1, x 2] i - x 6) - a • (![x 0, x 1, x 2] j - x 6) - c • (![x 0, x 1, x 2] k - x 6) →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    0 ≤ ⟪G j, u⟫ → 0 < ⟪G k, u⟫ →
    ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] i - x 6, u⟫ →
    ⟪![x 3, x 4, x 5] i - x 6, u⟫ < ⟪![x 0, x 1, x 2] k - x 6, u⟫ →
    IsLocallyRupert (Finset.univ.image x)

end TwoViewsWithAFreeNumber

section RowsOfAQuadrilateralViewWithAFreeNumber

/-! ## Two linear rows from a quadrilateral view, for an octahedron with a cap -/

open scoped RealInnerProductSpace

/-- **Two linear rows from a quadrilateral view, for any lengths and angles.** Let `p l = x l - x 6`, and let `G j`, `G k` be outer normals of
the faces that contain only `x j`, only `x k` of `x 0`, `x 1`, `x 2`. Suppose that the entries of `q` off the diagonal are below `1` and that
`p i` has a positive product with `G j` and `G k`. If the solid is not locally Rupert, then `(p i - a • p j) · (x (3 + i) - x k) ≥ 0` for every
`a ≥ 0` for which the direction `p i - a • p j` does not have a negative product with `G j` or with `G k`. The left side is linear in `a`.

For example, `a = 0` gives `p i · (x (3 + i) - x k) ≥ 0`. The largest `a` is the smaller of `⟪G j, p i⟫ / ⟪G j, p j⟫` and, if
`⟪G k, p j⟫ > 0`, of `⟪G k, p i⟫ / ⟪G k, p j⟫`.

Why: Next to the direction `p i - a • p j` there is a view whose outline is the quadrilateral `x j`, `x (3 + i)`, `x k`, `x 6`. The row of the
altitude in the face with `x i`, `x j`, `x 6` shows that `x j` is lower than `x (3 + i)`. A solid which is not locally Rupert has alternating
heights at every outline with four corners, so `x k` is not higher than `x (3 + i)`. The ends of the interval follow by continuity. -/
def RowsOfAQuadrilateralViewWithAFreeNumber : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    0 < ⟪G j, ![x 0, x 1, x 2] i - x 6⟫ → 0 < ⟪G k, ![x 0, x 1, x 2] i - x 6⟫ →
    ∀ a : ℝ, 0 ≤ a →
    a * ⟪G j, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪G j, ![x 0, x 1, x 2] i - x 6⟫ →
    a * ⟪G k, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪G k, ![x 0, x 1, x 2] i - x 6⟫ →
    0 ≤ ⟪(![x 0, x 1, x 2] i - x 6) - a • (![x 0, x 1, x 2] j - x 6), ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫

/-- **A negative row of a quadrilateral view makes the solid locally Rupert.** The solid, the letters and the conditions on `a` are those of
`RowsOfAQuadrilateralViewWithAFreeNumber`. If `(p i - a • p j) · (x (3 + i) - x k) < 0` for one such `a`, then the solid is locally Rupert.
The lengths and the angles are arbitrary.

For example, let `x 6 = 0`, `x 0 = (27/10, 0, 0)`, `x 1 = (0, 13/10, 0)`, `x 2 = (0, 0, 1)`, let the rows of `q` be `(1/20, 24/25, 19/20)`,
`(99/100, 7/20, 7/10)`, `(99/100, 11/25, 3/5)`, and `i = 0`, `j = 1`, `k = 2`, `a = 127/230`.

Why: This is the contrapositive of `RowsOfAQuadrilateralViewWithAFreeNumber`. -/
def LocallyByNegativeRowOfQuadrilateralView : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    0 < ⟪G j, ![x 0, x 1, x 2] i - x 6⟫ → 0 < ⟪G k, ![x 0, x 1, x 2] i - x 6⟫ →
    ∀ a : ℝ, 0 ≤ a →
    a * ⟪G j, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪G j, ![x 0, x 1, x 2] i - x 6⟫ →
    a * ⟪G k, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪G k, ![x 0, x 1, x 2] i - x 6⟫ →
    ⟪(![x 0, x 1, x 2] i - x 6) - a • (![x 0, x 1, x 2] j - x 6), ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ < 0 →
    IsLocallyRupert (Finset.univ.image x)

end RowsOfAQuadrilateralViewWithAFreeNumber

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

open scoped RealInnerProductSpace in
/-- **A test of the shape from two extreme metrics, for one wrong sign.** The solid and the signs are those of `SweepFromAnEdgeForOneWrongSign`: the
normals `F`, `G`, `K` of the faces with only `x i`, `x j`, `x k` next to the tip have the signs of that statement, and the normal `h` of the face `x
3`, `x 4`, `x 5` has no negative product with the edge to `x i`. The other letters are numbers computed from the coordinates `q`:
- `a`, `b`, `c` and `r`, `d`, `e` are the coordinates of `x (3 + i)` and `x (3 + j)` in the order `i`, `j`, `k`.
- `s`, `t` are the piercing numbers of `j` and `k`, `n = 1 - s - t`, `g = 1 - e`, and `m` is the smaller of `(a + b - 1) / c` and `(r + d - 1) / e`.
- The two entries of `P`, `Q`, `H` belong to two extreme metrics.

The test: `r * P v - (1 - d) * Q v - e * H v` is positive for both `v`. If `(a + b - 1) / c` is larger than `(r + d - 1) / e`, then also `(r - a) * P
v - (b - d) * Q v - (e - c) * H v` is positive for both `v`. Then the solid is locally Rupert. The lengths and angles at the tip are arbitrary. There
is no view to find and no condition on the metric.

Why: the views are along `V = x (3 + j) - x k`, and the two expressions are heights of `x (3 + j)` over `x j` and over `x (3 + i)`. If the solid is
not locally Rupert, then the altitudes and two views through piercing points bound the products of the edges at the tip. A height in the view `V` is
linear in these products, and the bound at the two extreme values gives its sign. Then use `SweepFromAnEdgeForOneWrongSign` or
`LocallyRupertForAViewAtADirectedCorner`. -/
def TwoExtremeMetricsForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F G K h : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K → IsOuterNormal x {3, 4, 5} h →
    0 < ⟪F, ![x 0, x 1, x 2] j - x 6⟫ → 0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪G, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪G, ![x 0, x 1, x 2] k - x 6⟫ →
    0 < ⟪K, ![x 0, x 1, x 2] j - x 6⟫ → ⟪K, ![x 0, x 1, x 2] i - x 6⟫ < 0 → 0 ≤ ⟪h, ![x 0, x 1, x 2] i - x 6⟫ →
    ∀ (a b c r d e s t n g m : ℝ), a = q i i → b = q i j → c = q i k → r = q j i → d = q j j → e = q j k →
    s = q j j / (∑ l, q j l - 1) → t = q k k / (∑ l, q k l - 1) → n = 1 - s - t → g = 1 - e → m = min ((a + b - 1) / c) ((r + d - 1) / e) →
    ∀ (P Q H : Fin 2 → ℝ), P = ![r + g * m, r] → Q = ![d * (n - t * m) / s, (d + g * m) * n / (s - t * m)] →
    H = ![m * P 0 + g * (1 + m) * (n - t * m) / t, m * Q 1 + g * (1 + m) * n / t] →
    (∀ v, 0 < r * P v - (1 - d) * Q v - e * H v) →
    ((a + b - 1) / c ≤ (r + d - 1) / e ∨ ∀ v, 0 < (r - a) * P v - (b - d) * Q v - (e - c) * H v) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **The overlap of two directed corners, for the type of the Septopert with one wrong sign.** The
solid is an octahedron with a cap `x 6` on the face `x 0`,
`x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`,
with `q l m < 1` for `l ≠ m`. Let `i`, `j`, `k` be different,
and let `F`, `N`, `K` be the normals of the faces with only `x i`, `x j`,
`x k` next to the tip. The product of `K` with `p i` is not positive, the one of `F`
with `p k` is not negative, and the coordinates `a b c`, `r d e`, `l s t` of `x (3 + i)`,
`x (3 + j)`, `x (3 + k)` satisfy `1 ≤ a + b`, `t < c` and `t < e`.

The number `Γ` is a bound from one of two altitudes and `Δ` a bound from a third one, and `ρ`,
`κ` are the numbers of two views through piercing points.
The four forms `Φ n` are combinations of the comparisons of heights for the views along `x (3 + k) -
x i` and `x (3 + i) - x j`, written in the products
`L`, `M`, `u`, `v`, `w` of the edges at the tip (the squared length of `p k` does not occur in
them). If each form passes the test at two rays and at eight
points, which depend only on the coordinates, then the solid is locally Rupert. The lengths and the
angles are arbitrary.

Why: One of the two views is at a directed corner which opens. Otherwise some form is not positive,
but the altitudes and the view through two piercing points
keep the products of the edges in a region where it is positive. -/
def OverlapOfTwoDirectedCornersOneSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5},
        {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l →
        q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F N K : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F →
        IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) N →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K →
    ⟪K, ![x 0, x 1, x 2] i - x 6⟫ ≤ 0 → 0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ →
    ∀ (a b c r d e l s t : ℝ), a = q i i → b = q i j → c = q i k → r = q j i → d = q j j →
        e = q j k →
    l = q k i → s = q k j → t = q k k → 1 ≤ a + b → t < c → t < e →
    ∀ (Γ Δ ρ κ μ : ℝ),
    (0 ≤ ⟪N, ![x 0, x 1, x 2] i - x 6⟫ ∧ a + b - 1 ≤ Γ * c) ∨ (0 ≤ ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ∧
        r + d - 1 ≤ Γ * e) →
    t + l - 1 ≤ Δ * s → ρ = a / (a + b + c - 1) → κ = t / (l + s + t - 1) → μ = 1 - ρ - κ →
    0 < μ - κ * Γ → 0 < ρ + min 0 (ρ - μ) * Δ - κ * Γ →
    ∀ (prod : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
    (prod = fun y z L M u v w => y 0 * z 0 * L + y 1 * z 1 * M - (y 0 * z 1 + y 1 * z 0) * u - (y 0
        * z 2 + y 2 * z 0) * v
      - (y 1 * z 2 + y 2 * z 1) * w) →
    ∀ (X Y Z W J : Fin 3 → ℝ), X = ![a, b, c] → Y = ![r, d, e] → Z = ![l, s, t] → W = Z - ![1, 0,
        0] → J = X - ![0, 1, 0] →
    ∀ (D E B C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ), D = prod (Y - ![0, 0, 1]) W → E = prod (Z - Y) W →
        B = prod (Z - ![1, 0, 0]) J → C = prod (X - Z) J →
    ∀ (Φ : Fin 4 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
    (Φ = ![fun L M u v w => c * D L M u v w + (1 - e) * B L M u v w,
      fun L M u v w => c * E L M u v w + (e - t) * B L M u v w,
      fun L M u v w => c * (c - t) * D L M u v w + (1 - e) * t * C L M u v w,
      fun L M u v w => c * (c - t) * E L M u v w + (e - t) * t * C L M u v w]) →
    (∀ n, 0 ≤ Φ n 0 1 0 0 0 ∧ 0 ≤ Φ n 0 1 0 0 Γ ∧ ∀ U, U = 0 ∨ U = Δ → ∀ V, V = 0 ∨ V = Γ → ∀ A,
        A = ρ + (ρ - μ) * U - κ * V →
      0 < Φ n 1 (A / μ) U V 0 ∧ 0 < Φ n 1 (A / (μ - κ * Γ)) U V (Γ * A / (μ - κ * Γ))) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **Two linear rows from an altitude and two views through piercing points.** The solid is an octahedron with a cap
`x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m` with `q l m < 1` for `l ≠ m`, and let `c l = q l l / (∑ m, q l m - 1)`.
Let `i`, `j`, `k` be different. Let `F` and `G` be outer normals of the faces that contain only `x i`, resp. only `x j`,
of the three vertices `x 0`, `x 1`, `x 2`. Let `Γ` be a bound from an altitude in the face `x i`, `x j`, `x 6`: either
`⟪G, p i⟫ ≥ 0` and `q i i + q i j - 1 ≤ Γ * q i k`, or `⟪F, p j⟫ ≥ 0` and `q j j + q j i - 1 ≤ Γ * q j k`
(if both signs hold, `Γ` can be the smaller of the two quotients). Let `L`, `M` be the squared lengths of `p i`, `p j`
and `u = -⟪p i, p j⟫`, `v = -⟪p i, p k⟫`, `w = -⟪p j, p k⟫`. Suppose that the solid is not locally Rupert.

Then `w + A * (v + Γ * u) ≤ Γ * M` and `w + Γ * u ≤ B * (Γ * L - v)` for all numbers `A` and `B ≥ 0` such that
* `A * (1 - c i) ≤ c i` or `A * (1 - c i - c k) ≤ c i - c k * Γ`, and
* `1 - c j ≤ B * c j` or `1 - c j - c k ≤ B * (c j - c k * Γ)`.

The first choice in each line holds without any condition on `Γ`: one can take `A = c i / (1 - c i)` and
`B = (1 - c j) / c j`. The second choice is the sharper one if `c i - c k * Γ > 0`, resp. `c j - c k * Γ > 0`.
Nothing is assumed about the other signs of the normals. -/
def TwoCutsFromAltitudeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (p : Fin 3 → ℝ³), (∀ l, p l = ![x 0, x 1, x 2] l - x 6) →
    ∀ (c : Fin 3 → ℝ), (∀ l, c l = q l l / (∑ m, q l m - 1)) →
    ∀ (F G : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G →
    ∀ (Γ : ℝ), (0 ≤ ⟪G, p i⟫ ∧ q i i + q i j - 1 ≤ Γ * q i k) ∨ (0 ≤ ⟪F, p j⟫ ∧ q j j + q j i - 1 ≤ Γ * q j k) →
    ∀ (A B : ℝ), A * (1 - c i) ≤ c i ∨ A * (1 - c i - c k) ≤ c i - c k * Γ → 0 ≤ B →
    1 - c j ≤ B * c j ∨ 1 - c j - c k ≤ B * (c j - c k * Γ) →
    -⟪p j, p k⟫ + A * (-⟪p i, p k⟫ + Γ * -⟪p i, p j⟫) ≤ Γ * ⟪p j, p j⟫ ∧
      -⟪p j, p k⟫ + Γ * -⟪p i, p j⟫ ≤ B * (Γ * ⟪p i, p i⟫ - -⟪p i, p k⟫)

open scoped RealInnerProductSpace in
/-- **The necessary linear rows for the Gram matrix of the edges at the tip.** `q` is as in
`TwoCutsFromAltitudeBelowOne`, `n a b` is the product of `p b` with an outer normal of the face that
contains only `x a` of `x 0`, `x 1`, `x 2`, and `g a b` stands for `⟪p a, p b⟫`. Only the signs of `n a b` are used.

The rows are: `g` is symmetric with positive diagonal and no positive entry off the diagonal (no acute angle at the
tip); for different `a`, `b`, `d` the view through two piercing points; and for every bound `Γ` from an altitude and
all admissible `A`, `B` the two rows of `TwoCutsFromAltitudeBelowOne`. All rows are linear in `g`. -/
def LinearRowsAtTheTip (q n g : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a b, g a b = g b a) ∧ (∀ a, 0 < g a a) ∧ (∀ a b, a ≠ b → g a b ≤ 0) ∧
  ∀ (c : Fin 3 → ℝ), (∀ l, c l = q l l / (∑ m, q l m - 1)) →
    ∀ (a b d : Fin 3), a ≠ b → b ≠ d → a ≠ d →
      c a * g a a + c b * g a b + (1 - c a - c b) * g a d ≤ c a * g d a + c b * g d b + (1 - c a - c b) * g d d ∧
      ∀ (Γ : ℝ), (0 ≤ n b a ∧ q a a + q a b - 1 ≤ Γ * q a d) ∨ (0 ≤ n a b ∧ q b b + q b a - 1 ≤ Γ * q b d) →
        ∀ (A B : ℝ), A * (1 - c a) ≤ c a ∨ A * (1 - c a - c d) ≤ c a - c d * Γ → 0 ≤ B →
        1 - c b ≤ B * c b ∨ 1 - c b - c d ≤ B * (c b - c d * Γ) →
        -g b d + A * (-g a d + Γ * -g a b) ≤ Γ * g b b ∧ -g b d + Γ * -g a b ≤ B * (Γ * g a a - -g a d)

open scoped RealInnerProductSpace in
/-- **A test of the shape with two directed corners, for the type of the Septopert.** The solid and the letters are as in
`TwoCutsFromAltitudeBelowOne`, `G a` is an outer normal of the face that contains only `x a` of `x 0`,
`x 1`, `x 2`, and `n a b = ⟪G a, p b⟫`. Any number of the signs of `n` can be negative.

A directed corner is given by different `m`, `o`, `r`; let `v = x (3 + m) - x o` and suppose that `⟪G m, v⟫ > 0`. By
`LocallyRupertForAViewAtADirectedCorner` the solid is locally Rupert if the two numbers `⟪x (3 + r) - x m, v⟫` and
`⟪x (3 + m) - x (3 + r), v⟫` are positive. Both are sums `∑ a, ∑ b, α a * β b * ⟪p a, p b⟫` with coefficients from
`q`: `β = q m - e o`, and `α = q r - e m`, resp. `α = q m - q r`, where `e` is the standard basis.

The test takes two directed corners and asks: at every matrix `g` that satisfies `LinearRowsAtTheTip`, both numbers of
the first corner are positive, or both numbers of the second corner are positive. So the unknown metric `⟪p a, p b⟫` is
eliminated: the test is a statement about the shape (`q` and the signs of `n`) only. For a given shape it is a finite
linear feasibility problem in the six entries of `g`, for each of the four ways to choose one comparison at each corner.
If it holds, the solid is locally Rupert, whatever the lengths and angles at the tip are. -/
def TwoDirectedCornersWithLinearRowsBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ), (∀ a b, n a b = ⟪G a, ![x 0, x 1, x 2] b - x 6⟫) →
    ∀ (m o r : Fin 3), m ≠ o → m ≠ r → o ≠ r → 0 < ⟪G m, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫ →
    ∀ (m' o' r' : Fin 3), m' ≠ o' → m' ≠ r' → o' ≠ r' → 0 < ⟪G m', ![x 3, x 4, x 5] m' - ![x 0, x 1, x 2] o'⟫ →
    (∀ g : Fin 3 → Fin 3 → ℝ, LinearRowsAtTheTip q n g →
      (0 < ∑ a, ∑ b, (q r - Pi.single m 1 : Fin 3 → ℝ) a * (q m - Pi.single o 1 : Fin 3 → ℝ) b * g a b ∧
        0 < ∑ a, ∑ b, (q m - q r) a * (q m - Pi.single o 1 : Fin 3 → ℝ) b * g a b) ∨
      (0 < ∑ a, ∑ b, (q r' - Pi.single m' 1 : Fin 3 → ℝ) a * (q m' - Pi.single o' 1 : Fin 3 → ℝ) b * g a b ∧
        0 < ∑ a, ∑ b, (q m' - q r') a * (q m' - Pi.single o' 1 : Fin 3 → ℝ) b * g a b)) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **Heights along an edge of the base, if the coordinates are below one.** The solid is as in `BaseIsAcuteForCoordinatesBelowOne`, and it is not locally Rupert. Let `E = x j - x i` be an edge of the base and `x k` the third corner. Then, in the
direction `E` and measured from the tip, `x (3 + j)` is lower than `x k`, and `x k` is lower than `x (3 + i)`. This holds for all six orders, and no sign of a normal is needed.

For example, with right angles at the tip, equal lengths `1`, `q i i = 2 / 7` and `q i l = 11 / 14` otherwise, the three heights are `-1 / 2`, `0`, `1 / 2`. This is the Septopert, which is not locally Rupert.

Why: the view through the two piercing points (`ViewThroughTwoPiercingPointsBelowOne`) says that the height of `x (3 + i)` above `x k` is at least a positive multiple of the height of `x j` above `x k`. The latter is positive, because the
base is acute (`BaseIsAcuteForCoordinatesBelowOne`). The other inequality follows by exchanging `i` and `j`. -/
def HeightsAlongBaseEdgeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ E, E = ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i →
      ⟪![x 3, x 4, x 5] j - x 6, E⟫ < ⟪![x 0, x 1, x 2] k - x 6, E⟫ ∧ ⟪![x 0, x 1, x 2] k - x 6, E⟫ < ⟪![x 3, x 4, x 5] i - x 6, E⟫

open scoped RealInnerProductSpace in
/-- **Three heights along an edge of the base behind two faces.** The solid, `E` and `k` are as in `HeightsAlongBaseEdgeBelowOne`. Suppose that the direction `E` is not in front of two faces: the face with `x k`, `x (3 + i)`, `x (3 + j)`
(with outer normal `m`) and the face `x 3`, `x 4`, `x 5` (with outer normal `h`). If the solid is not locally Rupert, then in the direction `E` neither `x k` nor `x (3 + k)` is higher than the tip, and `x (3 + k)` is not higher than `x (3 + i)`.
Views along the two faces are allowed.

For example, for the solid in the example of `HeightsAlongBaseEdgeBelowOne` the normals `m` and `h` are positive multiples of `(1, 1, 5)` and `(1, 1, 1)` in the basis of the edges at the tip, if `k` is the third axis. So both products with
`E` are zero, and the heights of `x k`, `x (3 + k)`, `x (3 + i)` are `0`, `0`, `1 / 2`.

Why: tilt the view `E` a little such that the face at the tip without `x k` and the face `x i`, `x j`, `x (3 + k)` are both seen from the front, or both from the back. In both cases the corners of the shadow are known. If `x k` is above the tip, the
first view has a unimodal outline. If `x (3 + k)` is above the tip or above `x (3 + i)`, the second view has a unimodal outline, or an outline with a level line. -/
def ThreeHeightsAlongBaseEdgeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ E, E = ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i →
      ∀ m h : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → IsOuterNormal x {3, 4, 5} h → ⟪m, E⟫ ≤ 0 → ⟪h, E⟫ ≤ 0 →
        ⟪![x 0, x 1, x 2] k - x 6, E⟫ ≤ 0 ∧ ⟪![x 3, x 4, x 5] k - x 6, E⟫ ≤ 0 ∧ ⟪![x 3, x 4, x 5] k - x 6, E⟫ ≤ ⟪![x 3, x 4, x 5] i - x 6, E⟫

open scoped RealInnerProductSpace in
/-- **Piercing along an edge of the base.** The solid is as in `ThreeHeightsAlongBaseEdgeBelowOne`, `E = x j - x i` is an edge of the base, `k` the third corner, and `c l` is the piercing number
of `x (3 + l)`. Suppose that `E` is in front of neither the face `x k`, `x (3 + i)`, `x (3 + j)` (outer normal `m`) nor the face `x 3`, `x 4`, `x 5` (outer normal `h`), and that
`q k i * (1 - c i - c k) < q k j * c i`. Then the solid is locally Rupert. This is a condition on the shape only, not on the lengths or angles.

For example, take the edges `P = x 0 - x 6`, `Q = x 1 - x 6`, `R = x 2 - x 6` with squared lengths `2`, `1`, `1` and `⟪P, Q⟫ = 0`, `⟪P, R⟫ = -1/4`, `⟪Q, R⟫ = -1/2`, and the rows
`(1/4, 1/2, 7/8)`, `(3/4, 1/4, 5/8)`, `(3/4, 7/8, 1/8)` of `q`. Then `c = (2/5, 2/5, 1/6)`, and for `i = 0`, `j = 1` the two sides of the condition are `13/40` and `7/20`.

Why: Suppose that the solid is not locally Rupert. By `ThreeHeightsAlongBaseEdgeBelowOne` neither `x k` nor `x (3 + k)` is higher than the tip in the direction `E`. The view through two piercing points
(`ViewThroughTwoPiercingPointsBelowOne`) gives a linear inequality for the three heights of the base. With these two facts and `⟪x j - x 6, E⟫ > 0` the condition leads to a contradiction. -/
def BaseEdgePiercingForCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ E, E = ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i →
      ∀ c : Fin 3 → ℝ, (∀ l, c l = q l l / (∑ n, q l n - 1)) →
      ∀ m h : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → IsOuterNormal x {3, 4, 5} h → ⟪m, E⟫ ≤ 0 → ⟪h, E⟫ ≤ 0 →
        q k i * (1 - c i - c k) < q k j * c i → IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **Two angles at a base edge behind two faces.** The solid and `i`, `j`, `k`, `m`, `h` are as in `BaseEdgePiercingForCoordinatesBelowOne`, the solid is not locally Rupert, and `P`, `Q`, `R` are the edges from the
tip to `x i`, `x j`, `x k`, and `X` the edge from the tip to `x (3 + i)`. Suppose that `Q - P` is in front of neither face and that `⟪m, P⟫ > 0`. Then
(1) `⟪R, Q⟫ ≤ ⟪R, P⟫`, (2) for each outer normal `n` of the face `x j`, `x (3 + i)`, `x (3 + k)`: `⟪n, P⟫ * -⟪Q, R⟫ ≤ ⟪n, Q⟫ * -⟪P, R⟫`, and
(3) `X` has a nonnegative product with `⟪Q, R⟫ P - ⟪P, R⟫ Q`, the vector in the plane of `P`, `Q` that is perpendicular to `R`. No sign of `⟪n, P⟫` is assumed.

For example, the solid of `BaseEdgePiercingForCoordinatesBelowOne` satisfies the conditions for the faces, and (3) is false for it (with `i = 0`, `j = 1`), so it is locally Rupert. For the squared lengths `1`, `1`, `1`,
`⟪P, Q⟫ = 0`, `⟪P, R⟫ = -1/4`, `⟪Q, R⟫ = -3/4` and the rows `(1/8, 7/8, 7/8)`, `(1/2, 1/8, 3/4)`, `(3/4, 1/2, 1/8)` of `q`, (2) is false, since `⟪n, P⟫ / ⟪n, Q⟫ = 27/41 > 1/3`.

Why: (1) is a part of `ThreeHeightsAlongBaseEdgeBelowOne`. For (2) and (3) look along `t Q - P` with `0 < t < 1` and tilt the view a little toward `R`. The outline is `x 6`, `x j`, `x (3 + i)`, `x k` if
`t * ⟪n, Q⟫ < ⟪n, P⟫`, and `x 6`, `x j`, `x (3 + k)`, `x (3 + i)`, `x k` if `t * ⟪n, Q⟫ > ⟪n, P⟫`. If the conclusion is false for a suitable `t`, then this outline is unimodal. -/
def TwoAnglesAtBaseEdgeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ P Q R X : ℝ³, P = ![x 0, x 1, x 2] i - x 6 → Q = ![x 0, x 1, x 2] j - x 6 → R = ![x 0, x 1, x 2] k - x 6 → X = ![x 3, x 4, x 5] i - x 6 →
      ∀ m h : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → IsOuterNormal x {3, 4, 5} h → 0 < ⟪m, P⟫ → ⟪m, Q - P⟫ ≤ 0 → ⟪h, Q - P⟫ ≤ 0 →
        ⟪R, Q⟫ ≤ ⟪R, P⟫ ∧ (∀ n : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) n → ⟪n, P⟫ * -⟪Q, R⟫ ≤ ⟪n, Q⟫ * -⟪P, R⟫) ∧
          0 ≤ ⟪X, ⟪Q, R⟫ • P - ⟪P, R⟫ • Q⟫

open scoped RealInnerProductSpace in
/-- **Two linear rows at a base edge.** Everything is as in `TwoAnglesAtBaseEdgeBelowOne`. Let `G` be a number with one of the following: the face `x j`, `x (3 + i)`, `x (3 + k)` (outer normal `n`)
has `⟪n, P⟫ ≥ 0` and `q i i + q i j - 1 ≤ G * q i k`, or the face `x i`, `x (3 + j)`, `x (3 + k)` (outer normal `n`) has `⟪n, Q⟫ ≥ 0` and `q j j + q j i - 1 ≤ G * q j k`. So `G` can be the smaller one of the two
quotients for which the condition on the face holds. Then `(q i i + q i j) w ≤ G (q i j |Q|² - q i i s)` and `(q i i + q i j) (w - u) ≤ G (q i j ⟪Q, Q - P⟫ - q i i ⟪P, P - Q⟫)`,
where `s = -⟪P, Q⟫`, `u = -⟪P, R⟫`, `w = -⟪Q, R⟫`. Both rows are linear in the Gram matrix.

For example, for the squared lengths `1`, `1`, `1`, all three products `⟪P, Q⟫`, `⟪P, R⟫`, `⟪Q, R⟫` equal to `-1/4`, and the rows `(3/8, 7/8, 7/8)`, `(7/8, 1/8, 1/2)`, `(5/8, 5/8, 1/8)` of `q`, the conditions for the faces
hold with `i = 0`, `j = 1`, and `G = 2/7` is allowed. The first row would say `5/16 ≤ 25/112`, so this solid is locally Rupert.

Why: the altitude (`AltitudeBelowOneAtAnyMetric`) in the plane of `P`, `Q` bounds the projection of `-R` onto this plane. Add to it a suitable multiple of the third conclusion of
`TwoAnglesAtBaseEdgeBelowOne`. The squares of the unknown numbers cancel. -/
def TwoLinearRowsAtBaseEdgeBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ P Q R : ℝ³, P = ![x 0, x 1, x 2] i - x 6 → Q = ![x 0, x 1, x 2] j - x 6 → R = ![x 0, x 1, x 2] k - x 6 →
      ∀ m h : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → IsOuterNormal x {3, 4, 5} h → 0 < ⟪m, P⟫ → ⟪m, Q - P⟫ ≤ 0 → ⟪h, Q - P⟫ ≤ 0 →
      ∀ G : ℝ, (∃ n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) n ∧ 0 ≤ ⟪n, P⟫ ∧ q i i + q i j - 1 ≤ G * q i k) ∨
          (∃ n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) n ∧ 0 ≤ ⟪n, Q⟫ ∧ q j j + q j i - 1 ≤ G * q j k) →
        (q i i + q i j) * -⟪Q, R⟫ ≤ G * (q i j * ⟪Q, Q⟫ - q i i * -⟪P, Q⟫) ∧
          (q i i + q i j) * (-⟪Q, R⟫ - -⟪P, R⟫) ≤ G * (q i j * ⟪Q, Q - P⟫ - q i i * ⟪P, P - Q⟫)

section CapSplitAndSqueeze

/-! ## One wrong sign below the cap, and bipyramids squeezed by two labels -/

open scoped RealInnerProductSpace

/-- **One normal of the wrong sign, seen along a line in a plane.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q l m < 1` for `l ≠ m`. Let
`p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. The vector `G l` is an outer normal of the face next to the tip that contains only `x l` of
`x 0`, `x 1`, `x 2`, and `h` is an outer normal of the face `x 3`, `x 4`, `x 5`. The product of `G k` with `p j` is not positive, and the other five products of `G l` with `p m`, `l ≠ m`, are positive. The vertex `x j` is not higher than
`x i` in the direction `h`. If `x (3 + i) - x k` and `x (3 + k) - x j` have a positive product, then the solid is locally Rupert. The lengths and the angles are arbitrary.

So if the solid is not locally Rupert, this product is not positive.

Why: Suppose that the solid is not locally Rupert. Look along a vector `(x (3 + k) - x j) - s • (x j - x i)` with `s > 0`. If the product is positive, then there is a number `s` such that the view shows the pentagon with the corners
`x 6`, `x i`, `x (3 + k)`, `x (3 + i)`, `x k`, whose heights have one local maximum. That such a number exists follows from two altitudes, two heights along the edge from `x i` to `x j` and one view through two piercing points. The sums
`q i i + q i j`, `q j j + q j i` and `q k k + q k j` are at least `1`, since otherwise the solid is locally Rupert (`LocallyForTwoCoordinatesWithSumBelowOne`). -/
def OneWrongSignBelowTheCap : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (h : ℝ³), IsOuterNormal x {3, 4, 5} h →
    ∀ (p : Fin 3 → ℝ³), (∀ l, p l = ![x 0, x 1, x 2] l - x 6) →
    0 < ⟪G i, p j⟫ → 0 < ⟪G i, p k⟫ → 0 < ⟪G j, p i⟫ → 0 < ⟪G j, p k⟫ → 0 < ⟪G k, p i⟫ → ⟪G k, p j⟫ ≤ 0 →
    ⟪h, p j - p i⟫ ≤ 0 →
    0 < ⟪![x 3, x 4, x 5] i - x 6 - p k, ![x 3, x 4, x 5] k - x 6 - p j⟫ →
    IsLocallyRupert (Finset.univ.image x)

end CapSplitAndSqueeze

section TwoBumps

/-! ## Right-angled solids: two bumps on a triangle -/

open scoped RealInnerProductSpace

/-- **A right-angled solid is Rupert by two bumps on a triangle.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has
these three vertices, three more
vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`, and a tip `∑ l, t l • p l`, where `t l ≥ 0` and `t 0 + t 1 + t 2 ≤ 1`. The tip can be the origin. Suppose that the seven points `p l`,
`A l` and `0` have the type of the
Septopert, with `0` as the tip (the face `A 0 A 1 A 2` is not needed), and that the outer normals of the three faces with one vertex `p i` have positive products with the three edges at `0`.

Let `π` be a permutation of the axes that does not change the lengths, `i`, `j`, `k` the three axes in some order, and `i'`, `j'`, `k'` their images. Let `R a = q a 0 + q a 1 + q a 2 - 1`. Let
`v 0 + v 1 + v 2 = 1` with `v j > 0`,
`v k > 0`, `q i i < R i * v i`, `R j * v j < q j j`, `R k * v k < q k k`, and the same for the rows `i'`, `j'`, `k'` with the same three numbers: `q i' i' < R i' * v i`, `R j' * v j < q j' j'`,
`R k' * v k < q k' k'`. Let
`D = R i * v i - q i i`, `U = q i j - R i * v j`, `W = q i k - R i * v k`, and `D'`, `U'`, `W'` the same for the row `i'` with the columns `i'`, `j'`, `k'`. If `U * D' < U' * D` and
`W * D' < W' * D`, then the solid is Rupert.
The two inequalities are linear in `v`. An example is in the next theorem.

Why: Look along `∑ l, v l • p l`. The outline of the solid is the quadrilateral `p i`, `p j`, `A i`, `p k`. The copy with the axes permuted by `π` has the same three points `p l`, and the fourth
corner of its outline is inside
by the two inequalities. So all of its other vertices are inside, and `CopyWithContactsInATriangleIsRupert` applies. -/
def RightSolidRupertByTwoBumpsOnTriangle : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ l, L (π l) = L l) →
    ∀ (R v : Fin 3 → ℝ), (∀ a, R a = q a 0 + q a 1 + q a 2 - 1) → v i + v j + v k = 1 → 0 < v j → 0 < v k →
    q i i < R i * v i → R j * v j < q j j → R k * v k < q k k →
    q (π i) (π i) < R (π i) * v i → R (π j) * v j < q (π j) (π j) → R (π k) * v k < q (π k) (π k) →
    (q i j - R i * v j) * (R (π i) * v i - q (π i) (π i)) < (q (π i) (π j) - R (π i) * v j) * (R i * v i - q i i) →
    (q i k - R i * v k) * (R (π i) * v i - q (π i) (π i)) < (q (π i) (π k) - R (π i) * v k) * (R i * v i - q i i) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid with three equal lengths and equal differences off the diagonal is Rupert.** The solid is as in `RightSolidRupertByTwoBumpsOnTriangle`, with three equal lengths.
Suppose that in each row the two
coordinates off the diagonal differ by the same number `d` in absolute value, and that their sum is greater than 1. If two rows have different numbers on the diagonal, or different sums, then the
solid is Rupert. So the only
exceptions are the matrices with one number on the diagonal and the same unordered pair off the diagonal in every row.

An example: three equal lengths, the tip at the origin, and the rows `(0.31, 0.80, 0.75)`, `(0.75, 0.30, 0.80)`, `(0.80, 0.75, 0.30)` of `q`, with `d = 0.05`.

Why: Look from close to the direction of an axis `p i`, and compare the rows `i` and `r` with the larger number off the diagonal in the same place. The two inequalities say that the bump of the row
`r` is lower than the bump of the
row `i`. -/
def RightSolidEqualLengthsRupertByTwoBumps : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (ℓ d : ℝ), 0 < ℓ → (∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    ∀ R : Fin 3 → ℝ, (∀ a, R a = q a 0 + q a 1 + q a 2 - 1) → (∀ a, q a a < R a) → (∀ a, |q a (a + 1) - q a (a + 2)| = d) →
    (∃ a b, q a a ≠ q b b ∨ R a ≠ R b) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end TwoBumps

section OppositeTilts

/-! ## Two copies with one common corner and opposite tilts -/

open scoped RealInnerProductSpace

open Matrix

/-- **A right-angled solid is Rupert by opposite tilts with the tips together.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `|L 0|`, `|L 1|`, `|L 2|` from the
origin. The solid has these three vertices,
three more vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`, and a tip with the coordinates `t`. The axes are taken in an order `i`, `k`, `j`. The outer copy has the screen with the rows
`(1, 0, α)`, `(0, 1, β)` minus
`(h, s)` times `(α, β, -1)`, in the coordinates `L i x i`, `L k x k`, `L j x j`. The inner copy has the screen with the plus sign, and its axes are first permuted by `π`. Both pictures are translated
so that the tip is at `0`.

Suppose that the pictures of all six other vertices of the inner copy are strictly on the left of the five sides of the closed path through the outer pictures of the tip, `p i`, `A k`, `A i`, `p k`.
Then the solid is Rupert. No face,
no sign and no convexity of the path is assumed: a point on the left of all sides of a closed path is in the interior of the convex hull of its corners.
An example is `UnequalAxesRightAngledSolidsTiltsRupert`.

Why: The screens have the same row products (`OppositeTiltsOneContactPassage`), the outer picture of the tip is the one contact point, and by the thirty signs all other
pictures of the inner copy are in the interior of the outer shadow. -/
def RightAngledSolidRupertTiltsTipsTogether : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i k j : Fin 3), i ≠ k → k ≠ j → i ≠ j →
    (∀ l, L l ≠ 0) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) → ∀ (t : Fin 3 → ℝ) (α β h s : ℝ),
    let pic (σ : ℝ) (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
      ![L (e 0) * x (e 0) + α * (L (e 2) * x (e 2)) + σ * h * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2)),
        L (e 1) * x (e 1) + β * (L (e 2) * x (e 2)) + σ * s * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2))]
    let out (x : Fin 3 → ℝ) := pic (-1) ![i, k, j] x - pic (-1) ![i, k, j] t
    let inn (x : Fin 3 → ℝ) := pic 1 (π ∘ ![i, k, j]) x - pic 1 (π ∘ ![i, k, j]) t
    let c : Fin 6 → Fin 3 → ℝ := ![t, Pi.single i 1, q k, q i, Pi.single k 1, t]
    let side (U V X : Fin 2 → ℝ) := (V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)
    (∀ (m : Fin 5) (l : Fin 3), 0 < side (out (c m.castSucc)) (out (c m.succ)) (inn (Pi.single l 1)) ∧ 0 < side (out (c m.castSucc)) (out (c m.succ)) (inn (q l))) →
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- The right-angled solid with the lengths `L` along the coordinate axes, the lower vertices `q` and the tip at the origin. -/
noncomputable def rightAngledSolidOnTheAxes (L : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : Finset ℝ³ :=
  {0, EuclideanSpace.single 0 (L 0), EuclideanSpace.single 1 (L 1), EuclideanSpace.single 2 (L 2)} ∪ Finset.univ.image fun l => ∑ m, q l m • EuclideanSpace.single m (L m)

/-- **Two shapes with unequal axes.** The lengths are rational numbers close to the square roots of `(1.03306, .96749, .97683)` and of `(.98392, .98199, 1.03409)`. In both solids the tip is at the
origin, and both are Rupert.

Why: `RightAngledSolidRupertTiltsTipsTogether`; the thirty signs are computed. -/
def UnequalAxesRightAngledSolidsTiltsRupert : Prop :=
  IsRupert (rightAngledSolidOnTheAxes ![1016396 / 1000000, 983611 / 1000000, 988347 / 1000000]
      ![![27263 / 100000, 78238 / 100000, 79858 / 100000], ![77148 / 100000, 27829 / 100000, 77250 / 100000], ![77923 / 100000, 77630 / 100000, 28342 / 100000]]) ∧
  IsRupert (rightAngledSolidOnTheAxes ![991927 / 1000000, 990954 / 1000000, 1016902 / 1000000]
      ![![27694 / 100000, 77689 / 100000, 78487 / 100000], ![77733 / 100000, 27682 / 100000, 78093 / 100000], ![79755 / 100000, 79381 / 100000, 27907 / 100000]])

end OppositeTilts

section OneWrongSignTwoProducts

/-! ## One wrong sign with two products which are not positive -/

open scoped RealInnerProductSpace

/-- **One normal of the wrong sign, and two products which are not positive.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q l m < 1` for
`l ≠ m`. Let
`p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. The vector `G l` is an outer normal of the face next to the tip that contains only `x l` of `x 0`,
`x 1`, `x 2`,
and `h` is an outer normal of the face `x 3`, `x 4`, `x 5`. The product of `G k` with `p j` is not positive (the wrong sign), and the other five products of `G l` with `p m`, `l ≠ m`, are positive.
The vertex
`x j` is not higher than `x i` in the direction `h`. Let `P`, `Q`, `R` be `p i`, `p j`, `p k`, and let `X`, `Y`, `Z` be the edges from the tip to `x (3 + i)`, `x (3 + j)`, `x (3 + k)`. If `X - R` and
`Y - P`
have no positive product, and `Y - P` and `Z - Q` have no positive product, then the solid is locally Rupert. These two conditions are only needed if `-⟪G k, Q⟫ (|R|² - Q·R) < ⟪G k, R⟫ (|Q|² - Q·R)`.
The
lengths and the angles are arbitrary.

An example: the tip at the origin, `x 0`, `x 1`, `x 2` the three unit points of the axes, the rows `(0.70, 0.91, 0.96)`, `(0.85, 0.15, 0.92)`, `(0.99, 0.98, 0.03)` of `q`, and `i`, `j`, `k` equal to
`0`, `1`, `2`.

Why: If the solid is not locally Rupert, then `X - R` and `Z - Q` have no positive product (`OneWrongSignBelowTheCap`). On the other hand, views of such a solid give inequalities between the nine
numbers `q`, the
signs and the squared lengths and products of `P`, `Q`, `R`. Under the conditions above they imply that this product is positive: by a short identity if the altitude condition in the plane of `Q` and
`R` fails,
and by certificates with nonnegative coefficients otherwise. -/
def OneSignWithTwoNonpositiveProductsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³),
    ∀ (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (h : ℝ³),
    IsOuterNormal x {3, 4, 5} h →
    ∀ (p : Fin 3 → ℝ³),
    (∀ l, p l = ![x 0, x 1, x 2] l - x 6) →
    0 < ⟪G i, p j⟫ →
    0 < ⟪G i, p k⟫ →
    0 < ⟪G j, p i⟫ →
    0 < ⟪G j, p k⟫ →
    0 < ⟪G k, p i⟫ →
    ⟪G k, p j⟫ ≤ 0 →
    ⟪h, p j - p i⟫ ≤ 0 →
    (-⟪G k, p j⟫ * (⟪p k, p k⟫ - ⟪p j, p k⟫) < ⟪G k, p k⟫ * (⟪p j, p j⟫ - ⟪p j, p k⟫) →
      ⟪![x 3, x 4, x 5] i - x 6 - p k, ![x 3, x 4, x 5] j - x 6 - p i⟫ ≤ 0 ∧ ⟪![x 3, x 4, x 5] j - x 6 - p i, ![x 3, x 4, x 5] k - x 6 - p j⟫ ≤ 0) →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSignTwoProducts

section TwoViewsWithTheSameApexAngle

/-! ## Right-angled solids: two views with the same apex angle -/

open scoped RealInnerProductSpace

/-- **A right-angled solid is Rupert by two views with the same apex angle.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `|L 0|`, `|L 1|`, `|L 2|` from the
origin; let
`w l = 1 / L l ^ 2`. The solid has these three vertices, three more vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`, and a tip `∑ l, t l • p l`, where `t l ≥ 0` and
`t 0 + t 1 + t 2 ≤ 1`. Suppose
that the seven points `p l`, `A l` and `0` have the type of the Septopert, with `0` as the tip (the face `A 0 A 1 A 2` is not needed), and that the outer normals of the three faces with one vertex
`p i`
have positive products with the three edges at `0`.

Let `i`, `j`, `k` be the three axes in some order, `π` any permutation of the axes (the lengths need not be equal), and `i'`, `j'`, `k'` the images of `i`, `j`, `k`. Let
`R a = q a 0 + q a 1 + q a 2 - 1`.
The first view is along `v i • p i + v j • p j + v k • p k` and the second along `v' i • p i' + v' j • p j' + v' k • p k'`, where the coordinates of `v` and of `v'` have the sum 1. In the first view
the bump of
`A i` is on the outline: `q i i < R i * v i`, `R i * v j < q i j`, `R i * v k < q i k`. In the second view the bump of `A i'` is on the outline: `q i' i' < R i' * v' i`, `R j' * v' j < q j' j'`,
`R k' * v' k < q k' k'`, `0 ≤ v' j`, `0 ≤ v' k`.

The three equations say that there are `a`, `b` between 0 and 1 such that the Gram matrix of the coordinate functions of the first shadow of the triangle (in the basis of its sides `p j - p i`,
`p k - p i`) is the one of the second shadow, scaled by `a` and `b`. In other words: the two shadows have the same angle at the corner `p i`, resp. `p i'`, and the two sides there are `a` and `b`
times as long
in the second one. Let `U = q i j - R i * v j`, `W = q i k - R i * v k`, and `U'`, `W'` the same for the row `i'` with the columns `j'`, `k'` and the view `v'`. If the point `(a U', b W')` is
strictly below the two
far sides of the quadrilateral `(0, 0)`, `(1, 0)`, `(U, W)`, `(0, 1)`, then the solid is Rupert.

Why: Put the second shadow on the first one such that `p i'` is on `p i`. Then `p j'` and `p k'` are on the two sides of the outline at `p i`, strictly before their ends, the fourth corner `A i'` of
the
second outline is strictly inside, and so are the other vertices of the copy. A small translation towards an interior point gives a passage.

The case `a = b = 1` with `v' = v` and equal lengths is `RightSolidRupertByTwoBumpsOnTriangle`; there the outlines have three corners in common, and it is not a special case of this theorem.
If both views are along an axis, `v = p i` and `v' = p i'` (the coordinates are 0 and 1), then `a = |L j' / L j|`, `b = |L k' / L k|`, and the two far sides of the quadrilateral are the condition of
`RightAngledSolidRupertByExchangeOfAxes` (which also has the case that `a` or `b` is 1). -/
def RightSolidRupertByTwoViewsSameApexAngle : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ l, L l ≠ 0) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    ∀ (R v v' w : Fin 3 → ℝ) (a b : ℝ), (∀ l, R l = q l 0 + q l 1 + q l 2 - 1) → (∀ l, w l = (L l ^ 2)⁻¹) →
    v i + v j + v k = 1 → v' i + v' j + v' k = 1 → 0 ≤ v' j → 0 ≤ v' k →
    q i i < R i * v i → R i * v j < q i j → R i * v k < q i k →
    q (π i) (π i) < R (π i) * v' i → R (π j) * v' j < q (π j) (π j) → R (π k) * v' k < q (π k) (π k) →
    0 < a → a < 1 → 0 < b → b < 1 →
    (1 - v j) ^ 2 * w j + v j ^ 2 * (w i + w k) = a ^ 2 * ((1 - v' j) ^ 2 * w (π j) + v' j ^ 2 * (w (π i) + w (π k))) →
    v j * v k * w i - (1 - v j) * v k * w j - v j * (1 - v k) * w k =
      a * b * (v' j * v' k * w (π i) - (1 - v' j) * v' k * w (π j) - v' j * (1 - v' k) * w (π k)) →
    (1 - v k) ^ 2 * w k + v k ^ 2 * (w i + w j) = b ^ 2 * ((1 - v' k) ^ 2 * w (π k) + v' k ^ 2 * (w (π i) + w (π j))) →
    let U := q i j - R i * v j
    let W := q i k - R i * v k
    let U' := q (π i) (π j) - R (π i) * v' j
    let W' := q (π i) (π k) - R (π i) * v' k
    (1 - W) * (a * U') + U * (b * W') < U → W * (a * U') + (1 - U) * (b * W') < W →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end TwoViewsWithTheSameApexAngle

section CyclesOfArrows

/-! ## Right-angled solids: cycles of arrows and cyclic coordinates -/

open scoped RealInnerProductSpace

/-- **An arrow from the axis `j` to the axis `k`.** `W l` is the squared length of the edge `p l`. The conditions are those of `EdgeDifferenceBelowRightAnglesLocally` without the tip: There
is a number `r ≤ 1` such that the direction `p j - r • p k` works. -/
def RightAngledArrow (q b : Fin 3 → Fin 3 → ℝ) (c H W : Fin 3 → ℝ) (j k : Fin 3) : Prop :=
  ∃ (i : Fin 3) (r : ℝ), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ 0 < r ∧ r ≤ 1 ∧ c j * (1 - r) < 1 ∧ q j i < 1 ∧ r * b i k < b i j ∧ q j j * W j < r * (q j k * W k) ∧
    (r < b k j ∨ r * H k < H j ∧ q i j * W j < r * (q i k * W k))

/-- **A right-angled solid with a cycle of arrows is locally Rupert, for every tip.** The edges `p l` are perpendicular, with any lengths, and `q`, `b`, `c`, `H` are as in
`EdgeDifferenceBelowRightAnglesLocally`. Suppose that there is a nonempty set `S` of axes and an arrow from each `j ∈ S` to some `σ j ∈ S`. So the arrows contain a cycle.

Why: An arrow from `j` to `k` can be used if `t k * ‖p k‖ ^ 2 ≤ t j * ‖p j‖ ^ 2`, since `r ≤ 1`. This is true for the arrow that starts where `t j * ‖p j‖ ^ 2` is largest in `S`. -/
def RightAngledSolidWithCycleOfArrowsLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (S : Finset (Fin 3)) (σ : Fin 3 → Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → S.Nonempty → (∀ j ∈ S, σ j ∈ S) → (∀ j ∈ S, RightAngledArrow q b c H (fun l => ‖p l‖ ^ 2) j (σ j)) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **Equal row sums, equal diagonals and cyclic larger entries: locally Rupert for every tip.** The edges `p l` are perpendicular. The diagonal entries are all `z`, the row sums are all `s > 1`, and
the entries off the diagonal are between `z` and `1`. In a cyclic order `i`, `j`, `k` of the axes, the larger entry of the row `i` is in the column `k`, that of the row `j` in the column `i`, and
that of the row `k` in the column `j`. The three differences can be all different. The lengths only have to satisfy six inequalities, which are true for equal lengths and for lengths close to equal.

Why: There are arrows `j → k → i → j`, so `RightAngledSolidWithCycleOfArrowsLocally` applies. -/
def RightAngledSolidEqualRowSumsLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z s : ℝ) (t : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    0 < z → 1 < s → (∀ a, q a a = z) → (∀ a, ∑ m, q a m = s) → (∀ a b, a ≠ b → z < q a b) → (∀ a b, a ≠ b → q a b < 1) → q i j < q i k → q j k < q j i → q k i < q k j →
    z * ‖p j‖ ^ 2 < q j k * ‖p k‖ ^ 2 → q i j * ‖p j‖ ^ 2 < q i k * ‖p k‖ ^ 2 → z * ‖p k‖ ^ 2 < q k i * ‖p i‖ ^ 2 → q j k * ‖p k‖ ^ 2 < q j i * ‖p i‖ ^ 2 →
    z * ‖p i‖ ^ 2 < q i j * ‖p j‖ ^ 2 → q k i * ‖p i‖ ^ 2 < q k j * ‖p j‖ ^ 2 → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A sum of piercing numbers above `1` gives local Rupert, for every tip.** The points `p l` are linearly independent, with any lengths and angles. The entries of `q` are positive, the row sums
are larger than `1`, and the last condition says that the face with `p j`, `p k`, `A i` exists. The piercing number of the row `a` is `q a a / (∑ m, q a m - 1)`.

Why: Choose `v` with sum `1` and `0 < v l` smaller than the piercing number of the row `l`. Seen along `∑ l, v l • p l`, all vertices, and the tip, are strictly inside the triangle `p 0`, `p 1`,
`p 2`. -/
def RightSolidWithPiercingSumAboveOneLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ), LinearIndependent ℝ p → (∀ l m, 0 < q l m) → (∀ a, 0 < ∑ m, q a m - 1) →
    (∀ a l, l ≠ a → q a a * (∑ m, q l m - 1) < (∑ m, q a m - 1) * q l a) → 1 < ∑ a, q a a / (∑ m, q a m - 1) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **Equal lengths and chiral coordinates: locally Rupert for every tip.** The edges `p l` are perpendicular and of equal length. The rows of the second triangle are `(z, x, y)`, `(y, z, x)`,
`(x, y, z)` with `x ≠ y`, both larger than `z`.

For example, `z = 2 / 7`, `x = 11 / 14`, `y = 4 / 5`.

Why: If `x` or `y` is at least `1`, use `CyclicTriangleBelowRightAnglesLocally`. Otherwise the larger entries of the rows form a cycle, and
`RightAngledSolidEqualRowSumsLocally` applies. -/
def RightSolidEqualLengthsChiralLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (z x y : ℝ) (t : Fin 3 → ℝ), LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l m, ‖p l‖ = ‖p m‖) → 0 < z → z < x → z < y → 1 < z + x + y → x ≠ y →
    (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, (![![z, x, y], ![y, z, x], ![x, y, z]] : Fin 3 → Fin 3 → ℝ) l m • p m)

/-- **A right-angled solid with cyclic coordinates outside the symmetric family is Rupert.** The solid and the conditions for the faces are as in `RightSolidWithCyclicCoordinatesRupert`: the
entries off the diagonal are cyclic, and the diagonal and the lengths are arbitrary. The symmetric family consists of the solids with equal lengths, equal diagonal entries and `q 0 1 = q 1 0`. All
other solids are Rupert, for every tip.

Why: For unequal lengths use `RightSolidWithCyclicCoordinatesRupert`. For equal lengths and unequal diagonal entries use `RightSolidEqualLengthsRupertByTwoBumps`, or
`ThreeStripsAtTheTipLocally` if the sum of two entries off the diagonal is at most `1`. For equal lengths, equal diagonal entries and `q 0 1 ≠ q 1 0` use
`RightSolidEqualLengthsChiralLocally`.

The bound for the tip is strict: a tip in the plane of `p 0`, `p 1`, `p 2` is only covered for unequal lengths. -/
def CyclicRightAngledSolidOffFamilyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ), (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    q 0 1 = q 1 2 → q 1 2 = q 2 0 → q 1 0 = q 2 1 → q 2 1 = q 0 2 → ((∃ a b, L a ≠ L b) ∨ (∃ a b, q a a ≠ q b b) ∨ q 0 1 ≠ q 1 0) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A right-angled solid in a box with similar row gaps is Rupert.** Three equal perpendicular edges, the faces as in `RightSolidEqualLengthsRupertByTwoBumps`, the entries off the
diagonal between `0.76` and `0.82`, the diagonal entries between `0.25` and `0.31`, and the larger entries off the diagonal in a cycle. Let `d a` be the difference of the two entries off the diagonal
in the row `a`. If `4 * (d a - d b) ≤ d e` for all rows, then the solid is Rupert, for every tip.

For example, the diagonal `0.28` and the rows `(0.28, 0.785, 0.795)`, `(0.796, 0.28, 0.785)`, `(0.785, 0.797, 0.28)`.

Why: Suppose that the solid is not Rupert. By `EqualLengthSolidIsNotRupertHasNestedRows` the piercing numbers and the row sums are almost equal. Then there are the three arrows of
`RightAngledSolidWithCycleOfArrowsLocally`. -/
def RightSolidInBoxWithSimilarRowGapsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (ℓ : ℝ), 0 < ℓ → (∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ a b, a ≠ b → 19 / 25 ≤ q a b ∧ q a b ≤ 41 / 50) → (∀ a, 1 / 4 ≤ q a a ∧ q a a ≤ 31 / 100) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → q i j < q i k → q j k < q j i → q k i < q k j →
    (∀ a b e, 4 * (|q a (a + 1) - q a (a + 2)| - |q b (b + 1) - q b (b + 2)|) ≤ |q e (e + 1) - q e (e + 2)|) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end CyclesOfArrows

section RightAngledSolidNearTheSeptopert

/-- **Opposite tilts with a shift.** The solid, the two screens and the copy with the axes permuted by `π` are as in `RightAngledSolidRupertTiltsTipsTogether`, but the tips do not have to be together: the
picture of the copy is shifted by any `c`. The outer path goes through the pictures of the tip, `p i`, `A k`, `A i`, `p k`. If the pictures of all seven vertices of the shifted copy are strictly on the left of the five sides, then
the solid is Rupert.

Why: The screens have the same row products, and a point on the left of all sides of a closed path is in the interior of the convex hull of its corners. -/
def RightSolidRupertByOppositeTiltsWithShift : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i k j : Fin 3), i ≠ k → k ≠ j → i ≠ j →
    (∀ l, L l ≠ 0) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) → ∀ (t : Fin 3 → ℝ) (α β h s : ℝ) (c : Fin 2 → ℝ),
    let pic (σ : ℝ) (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
      ![L (e 0) * x (e 0) + α * (L (e 2) * x (e 2)) + σ * h * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2)),
        L (e 1) * x (e 1) + β * (L (e 2) * x (e 2)) + σ * s * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2))]
    let out (x : Fin 3 → ℝ) := pic (-1) ![i, k, j] x
    let inn (x : Fin 3 → ℝ) := pic 1 (π ∘ ![i, k, j]) x + c
    let o : Fin 6 → Fin 3 → ℝ := ![t, Pi.single i 1, q k, q i, Pi.single k 1, t]
    let side (U V X : Fin 2 → ℝ) := (V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)
    (∀ m : Fin 5, 0 < side (out (o m.castSucc)) (out (o m.succ)) (inn t) ∧
      ∀ l : Fin 3, 0 < side (out (o m.castSucc)) (out (o m.succ)) (inn (Pi.single l 1)) ∧ 0 < side (out (o m.castSucc)) (out (o m.succ)) (inn (q l))) →
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

end RightAngledSolidNearTheSeptopert

section TwoWrongSigns

/-! ## The type of the Septopert with two wrong signs -/

open scoped RealInnerProductSpace

/-- **One of two faces is seen along its chord.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`, with `q l m < 1` for `l ≠ m`, and let `c l = q l l / (∑ m, q l m - 1)` be the piercing numbers. Let `i`, `j`, `k` be different, with `c j + c k < 1`, and let `G` and `H` be the outer normals of the faces with only `x i` and only `x j`
next to the tip. Then `G` has a positive product with `x (3 + i) - x j`, or `H` has a positive product with `x (3 + j) - x i`. The lengths and the angles are arbitrary.

A solid that is not locally Rupert has `c 0 + c 1 + c 2 ≤ 1`, so the condition holds for it. The conclusion gives one of the hypotheses of `ShearInThePentagonForOneWrongSign`. For example, the rows `(4, 11, 11) / 14` of `q` give `c l = 1 / 3`.

Why: The nine numbers of the faces with one vertex next to the tip satisfy a polynomial identity. If neither product is positive, then its two sides have different signs. -/
def OneOfTwoFacesIsSeenAlongItsChord : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    q j j / (∑ m, q j m - 1) + q k k / (∑ m, q k m - 1) < 1 →
    ∀ (G H : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    0 < ⟪G, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ∨ 0 < ⟪H, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫

/-- **Three heights in order along a chord.** The solid and the numbers are those of `OneOfTwoFacesIsSeenAlongItsChord`. Let `K` be the outer normal of the face with only `x k` next to the tip, with `0 ≤ ⟪K, p j⟫`,
and let `V = x (3 + i) - x j`. If in the direction `V` the vertex `x k` is not higher than `x (3 + i)`, and `x (3 + j)` is not higher than `x k`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: Suppose that it is not. Then the angles at the tip are not acute, and `ViewThroughTwoPiercingPointsBelowOne` gives one inequality for heights. A combination of it with the two inequalities here says that a sum of squares and of nonnegative terms, one of them positive, is not positive. -/
def LocallyRupertForThreeHeightsAlongAChord : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (K : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K → 0 ≤ ⟪K, ![x 0, x 1, x 2] j - x 6⟫ →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j →
    ⟪![x 0, x 1, x 2] k - ![x 3, x 4, x 5] i, V⟫ ≤ 0 → ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, V⟫ ≤ 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two wrong signs at the same edge of the tip.** The solid and the numbers are those of `OneOfTwoFacesIsSeenAlongItsChord`. Let the normals `G`, `H` of the faces with only `x i`, only `x j` next to the tip have no positive
product with `p k`. If `x (3 + j)` is higher than `x i` in the direction `x (3 + i) - x k`, and `x (3 + i)` is higher than `x j` in the direction `x (3 + j) - x k`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: Apply `LocallyRupertForAViewAtADirectedCorner` at both corners. If neither applies, then the two inequalities that are left add up to `‖x (3 + i) - x (3 + j)‖² ≤ 0`. -/
def LocallyTwoSignsAndTwoRisingChords : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G H : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    ⟪G, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → ⟪H, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 →
    ⟪![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ < ⟪![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ →
    ⟪![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ < ⟪![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A test on the nine entries of the second triangle.** The rows of `x 3`, `x 4`, `x 5` are `(a, b, c)`, `(d, e, f)`, `(g, h, l)`. -/
def ShapeTestForTwoWrongSigns (a b c d e f g h l : ℝ) : Prop :=
  b ≤ h ∨ h * ((1 - a) / b) - (1 - g) ≤ 0 ∨
    l ≤ (1 - g) + h * ((a + c - 1) / b) + (h * ((1 - a) / b) - (1 - g)) * ((d + f - 1) / e - (a + c - 1) / b) / ((1 - a) / b + d / e)

/-- **Two wrong signs, a low vertex next to the tip and a second corner.** The solid and the numbers are those of `OneOfTwoFacesIsSeenAlongItsChord`. Let `G`, `H`, `K` be the outer normals of the faces with only `x i`, only `x j`, only `x k` next to the tip, with no positive product of `G` and `H` with `p k`, and `0 ≤ ⟪K, p i⟫`. If in the direction `x (3 + i) - x j` the vertex `x (3 + i)` is not higher than `x i`, and in the direction `x (3 + i) - x k` it is not higher than `x (3 + j)`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, take `i, j, k = 0, 1, 2`, `x 6 = 0`, the rows `(3/5, 4/5, 3/5)`, `(9/10, 9/20, 7/20)`, `(7/10, 13/20, 3/10)` of `q`, and `x 0 = (3, 6, 4)`, `x 1 = (-1, -5, 2)`, `x 2 = (1, -2, 1)`.

Why: Suppose that it is not. Then the angles at the tip are not acute. One view through two piercing points and one inequality from an altitude contradict the two inequalities of the statement. -/
def LocallyTwoSignsLowVertexAndSecondCorner : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G H K : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K →
    ⟪G, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → ⟪H, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → 0 ≤ ⟪K, ![x 0, x 1, x 2] i - x 6⟫ →
    ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ ≤ 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two wrong signs, three low vertices and a test on the entries.** As in `LocallyTwoSignsLowVertexAndSecondCorner`, and moreover `0 ≤ ⟪H, p i⟫`, `0 ≤ ⟪K, p j⟫`. Suppose that the rows of `x (3 + i)`, `x (3 + j)`, `x (3 + k)` pass `ShapeTestForTwoWrongSigns`. If in the direction `x (3 + i) - x j` the vertex `x (3 + i)` is not higher than `x (3 + k)` and `x (3 + j)` is not higher than `x k`, and in the direction `x (3 + i) - x k` the vertex `x (3 + i)` is not higher than `x (3 + j)`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, take `i, j, k = 0, 1, 2`, `x 6 = 0`, the rows `(3/10, 17/20, 11/20)`, `(7/10, 11/20, 2/5)`, `(3/5, 3/5, 1/5)` of `q`, and `x 0 = (-2, 5, 0)`, `x 1 = (3, 0, 1)`, `x 2 = (-2, -2, -2)`.

Why: The first two inequalities and the test give `⟪x (3 + i) - x i, x (3 + i) - x j⟫ ≤ 0`, and the previous statement applies. -/
def LocallyTwoSignsThreeLowVerticesShapeTest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G H K : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K →
    ⟪G, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → ⟪H, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → 0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ →
    0 ≤ ⟪K, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪K, ![x 0, x 1, x 2] j - x 6⟫ →
    ShapeTestForTwoWrongSigns (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) →
    ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ ≤ 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two wrong signs, a failed test on the entries and a second corner.** The solid and the numbers are those of `OneOfTwoFacesIsSeenAlongItsChord`, and `G`, `H`, `K` are as in `LocallyTwoSignsLowVertexAndSecondCorner`: no positive product of `G` and `H` with `p k`, and `0 ≤ ⟪K, p i⟫`, `0 ≤ ⟪K, p j⟫`. Suppose that the rows of `x (3 + i)`, `x (3 + j)`, `x (3 + k)` do not pass `ShapeTestForTwoWrongSigns`, and that `⟪K, x (3 + k) - x j⟫ ≤ 0`.
If in the direction `x (3 + i) - x k` the vertex `x (3 + i)` is not higher than `x (3 + j)`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

For example, take `i, j, k = 0, 1, 2`, `x 6 = 0`, the rows `(63, 99, 73) / 100`, `(99, 6, 95) / 100`, `(97, 18, 13) / 100` of `q`, and `x 0 = (0, 1, -3)`, `x 1 = (0, 1, 1)`, `x 2 = (-2, 3, 1)`.

Why: Suppose that it is not. Then the angles at the tip are not acute. The second corner, the view through two piercing points and one inequality from an altitude add up to a sum of squares and of nonnegative terms, one of them positive.
The signs of the coefficients of this sum follow from the failed test and from the fact that the three piercing numbers have a sum of at most `1`. -/
def LocallyTwoSignsFailedShapeTest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G H K : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K →
    ⟪G, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 → ⟪H, ![x 0, x 1, x 2] k - x 6⟫ ≤ 0 →
    0 ≤ ⟪K, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪K, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪K, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ¬ ShapeTestForTwoWrongSigns (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) →
    ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ ≤ 0 →
    IsLocallyRupert (Finset.univ.image x)

end TwoWrongSigns

section OneWrongSignShapeInequalities

/-! ## The type of the Septopert with one wrong sign: shape inequalities -/

open scoped RealInnerProductSpace

/-- **The shape inequality for two views.** With `c a = q a a / (∑ b, q a b - 1)`,
`t = q k j / q k k`, `g = (1 - q k i) / q k k`, `S = (q k k + q k j - 1) / q k i`,
`T = (q j j * q i k - (1 - q i j) * (1 - q j k)) / (q i k * q j i + q i i * (1 - q j k))` and `G = (1 - c i - c k) / c i`,
the inequality is `g * (1 + S) * G < t * (T - S)`. -/
def ShapeInequalityForTwoViews (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  ∀ c : Fin 3 → ℝ, (∀ a, c a = q a a / (∑ b, q a b - 1)) →
    (1 - q k i) / q k k * (1 + (q k k + q k j - 1) / q k i) * ((1 - c i - c k) / c i)
      < q k j / q k k * ((q j j * q i k - (1 - q i j) * (1 - q j k)) / (q i k * q j i + q i i * (1 - q j k)) - (q k k + q k j - 1) / q k i)

/-- **Two views and a shape inequality.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m` with `q l m < 1` for `l ≠ m`. Let `i`, `j`, `k` be different, and let `H` be an outer normal of the face that contains only
`x j` of `x 0`, `x 1`, `x 2`, with `⟪H, p k⟫ ≥ 0`. Suppose that
* in the direction `x (3 + i) - x j` the vertex `x (3 + k)` is not higher than `x i`,
* in the direction `x (3 + k) - x i` the vertex `x (3 + j)` is not higher than `x k`,
* the rows of `q` satisfy `ShapeInequalityForTwoViews`.

Then the solid is locally Rupert. The lengths and the angles are arbitrary. No other sign of the normals is assumed.

For example, take `i, j, k = 0, 1, 2`, `x 6 = 0`, `x 0 = (3, -7, -8)`, `x 1 = (-12, -2, 6)`, `x 2 = (-1, 12, 2)` and the rows `(540, 797, 460)`,
`(981, 110, 907)`, `(996, 796, 204)`, each divided by `1000`, of `q`. The ten faces are there, the sign and the two views hold, the shape inequality holds, and
no angle at the tip is acute.

Why: If not, then no angle at the tip is acute. The view through two piercing points and the row of an altitude give two more linear inequalities in the scalar
products of the edges at the tip. A combination of them with the two views, with nonnegative multipliers, has no squared lengths. Its coefficients of the three
scalar products are positive by the shape inequality. -/
def LocallyForTwoViewsAndShapeBound : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (H : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ ≤ 0 →
    ShapeInequalityForTwoViews q i j k →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two views with one wrong sign.** The solid and the letters are as in `LocallyForTwoViewsAndShapeBound`. Let `F`, `H`, `M` be outer normals of the
faces that contain only `x i`, only `x j`, only `x k` of `x 0`, `x 1`, `x 2`, and `W` an outer normal of the face `x 3`, `x 4`, `x 5`. Suppose that
* `⟪F, p j⟫ ≤ 0` (the wrong sign), and `⟪H, p i⟫`, `⟪H, p k⟫`, `⟪M, p i⟫`, `⟪M, p j⟫` are not negative,
* `⟪W, x k - x j⟫ ≤ 0`,
* `q i k * q j i ≤ q i i * q j k`,
* in the direction `x (3 + i) - x j` the vertex `x (3 + k)` is not higher than `x i`, and in the direction `x (3 + k) - x i` the vertex `x (3 + j)` is not higher
  than `x k`.

Then the solid is locally Rupert. The lengths and the angles are arbitrary. The sixth sign, of `⟪F, p k⟫`, is not used.

The solid of the example in `LocallyForTwoViewsAndShapeBound` satisfies all of these hypotheses with `i, j, k = 0, 1, 2`.

Why: The signs, `W` and the inequality of the entries imply `ShapeInequalityForTwoViews`, so `LocallyForTwoViewsAndShapeBound` applies. -/
def LocallyRupertForTwoViewsWithOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M W : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M → IsOuterNormal x {3, 4, 5} W →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    q i k * q j i ≤ q i i * q j k →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ ≤ 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **The sharp shape inequality for the view at a wrong sign**, a condition on the rows of `q` alone. With `u = q i i / q i k`, `v = (1 - q i j) / q i k`,
`p = (q i i + q i k - 1) / q i k`, `t = q k j / q k k`, `g = (1 - q k i) / q k k`, `o = q k k / q k i` and
`Q = (q k k + q k j - 1) / q k i`, let `α = q i i / (∑ b, q i b - 1)`, `β = q j j / (∑ b, q j b - 1)`, `δ = p / (1 - v + u)`,
`C = (1 - v + u) * (1 - α - β)`, `s = (β - α * Q) / (1 - α - β)` and `r = s + u * Q`. Let `I` be the bound
`C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + r)` for the first number of the view, and `T` the smaller of the two bounds
`δ + v * max 0 (1 - δ - δ * s) / (v + r)` and `α * (1 + Q) / (v + r)` for the second one. The inequality is `g * I + (1 + t) * T < 1`. -/
def SharpShapeBoundForViewAtWrongSign (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  ∀ u v p t g o Q α β δ s r C : ℝ, u = q i i / q i k → v = (1 - q i j) / q i k → p = (q i i + q i k - 1) / q i k →
    t = q k j / q k k → g = (1 - q k i) / q k k → o = q k k / q k i → Q = (q k k + q k j - 1) / q k i →
    α = q i i / (q i i + q i j + q i k - 1) → β = q j j / (q j i + q j j + q j k - 1) → δ = p / (1 - v + u) →
    s = (β - α * Q) / (1 - α - β) → r = s + u * Q → C = (1 - v + u) * (1 - α - β) →
    g * (C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + r))
      + (1 + t) * min (δ + v * max 0 (1 - δ - δ * s) / (v + r)) (α * (1 + Q) / (v + r)) < 1

/-- **The view at a wrong sign and the sharp shape inequality.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces.
Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m` with `q l m < 1` for `l ≠ m`. Let `i`, `j`, `k` be different, let `F`, `H`, `M` be outer
normals of the faces that contain only `x i`, only `x j`, only `x k` of `x 0`, `x 1`, `x 2`, and `W` an outer normal of the face `x 3`, `x 4`, `x 5`.
Suppose that
* `⟪F, p j⟫ ≤ 0` (the wrong sign), and `⟪H, p i⟫`, `⟪H, p k⟫`, `⟪M, p i⟫`, `⟪M, p j⟫` are not negative,
* `⟪W, x k - x j⟫ ≤ 0`,
* in the direction `x (3 + i) - x j` the vertex `x (3 + k)` is not higher than `x i`,
* the rows of `q` satisfy `SharpShapeBoundForViewAtWrongSign`.

Then the solid is locally Rupert. The lengths and the angles are arbitrary. The sixth sign, of `⟪F, p k⟫`, is not used.

For example, take `i, j, k = 0, 1, 2`, `x 6 = 0`, `x 0 = (0, 1, 0)`, `x 1 = (0, 0, 2)`, `x 2 = (1, 0, 0)` and the rows `(10, 35, 38)`, `(34, 18, 36)`,
`(38, 28, 15)` of `q`, each divided by `40`. All the hypotheses hold. The left side of the sharp inequality is `321877 / 436696`.

Why: If not, then no angle at the tip is acute. Divide the two products of the view by a linear form `R` in the scalar products at the tip. The view
through two piercing points gives `R ≥ (v + r) * (J·J - J·K)`. The rows of three altitudes then bound both quotients by numbers of the shape, so the
view fails. -/
def LocallyForViewAtWrongSignSharpShapeBound : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M W : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M → IsOuterNormal x {3, 4, 5} W →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    SharpShapeBoundForViewAtWrongSign q i j k →
    IsLocallyRupert (Finset.univ.image x)

/-- **The sharp shape inequality at a wrong sign.** As `LocallyForViewAtWrongSignSharpShapeBound`, but the hypothesis on the view is
replaced by: in the direction `x (3 + i) - x j` the vertex `x (3 + i)` is higher than `x (3 + k)`.

The solid of the example there satisfies these hypotheses too.

Why: At a wrong sign, a solid that is not locally Rupert has one of the two inequalities of `LocallyRupertForAViewAtADirectedCorner`. The second one is
excluded here, so the first one holds, and `LocallyForViewAtWrongSignSharpShapeBound` applies. -/
def LocallyForSharpShapeBoundAtWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M W : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M → IsOuterNormal x {3, 4, 5} W →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ →
    SharpShapeBoundForViewAtWrongSign q i j k →
    IsLocallyRupert (Finset.univ.image x)

/-- **The sharp shape inequality with the row next to the tip.** As `SharpShapeBoundForViewAtWrongSign`, where the bound `I` for the first
number may be replaced by the smaller of `I` and `Ck + max 0 (max 0 Bk * Q - Ck * v) / (v + r)`, with `Ck = u * o / c` and
`Bk = v - u * (o - Q) - u * Ck`. -/
def SharpShapeBoundWithRowForViewAtWrongSign (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (c : ℝ) : Prop :=
  ∀ u v p t g o Q α β δ s r C Ck Bk : ℝ, u = q i i / q i k → v = (1 - q i j) / q i k → p = (q i i + q i k - 1) / q i k →
    t = q k j / q k k → g = (1 - q k i) / q k k → o = q k k / q k i → Q = (q k k + q k j - 1) / q k i →
    α = q i i / (q i i + q i j + q i k - 1) → β = q j j / (q j i + q j j + q j k - 1) → δ = p / (1 - v + u) →
    s = (β - α * Q) / (1 - α - β) → r = s + u * Q → C = (1 - v + u) * (1 - α - β) → Ck = u * o / c → Bk = v - u * (o - Q) - u * Ck →
    g * min (C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + r)) (Ck + max 0 (max 0 Bk * Q - Ck * v) / (v + r))
      + (1 + t) * min (δ + v * max 0 (1 - δ - δ * s) / (v + r)) (α * (1 + Q) / (v + r)) < 1

/-- **The view at a wrong sign and the sharp shape inequality with the row next to the tip.** As
`LocallyForViewAtWrongSignSharpShapeBound`, with a number `c > 0` for which the direction `p k - c • p i` does not have a negative
product with `F` or with `H`, with `⟪H, p k⟫ > 0`, and with `SharpShapeBoundWithRowForViewAtWrongSign`.

The solid of the example there satisfies these hypotheses with `c = 1 / 6`.

Why: The row `(p k - c • p i) · (x (3 + k) - x j) ≥ 0` of `RowsOfAQuadrilateralViewWithAFreeNumber` gives a second bound for the first number of the
view. -/
def LocallyWrongSignSharpBoundRow : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M W : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M → IsOuterNormal x {3, 4, 5} W →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    0 < ⟪H, ![x 0, x 1, x 2] k - x 6⟫ → ∀ c : ℝ, 0 < c →
    c * ⟪F, ![x 0, x 1, x 2] i - x 6⟫ ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ →
    c * ⟪H, ![x 0, x 1, x 2] i - x 6⟫ ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    SharpShapeBoundWithRowForViewAtWrongSign q i j k c →
    IsLocallyRupert (Finset.univ.image x)

/-- **The view at a wrong sign and a small first coordinate.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces.
Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m` with `q l m < 1` for `l ≠ m`. Let `i`, `j`, `k` be different, let `F`, `H`, `M` be outer
normals of the faces that contain only `x i`, only `x j`, only `x k` of `x 0`, `x 1`, `x 2`, and `W` an outer normal of the face `x 3`, `x 4`, `x 5`.
Suppose that
* `⟪F, p j⟫ ≤ 0` (the wrong sign), and `⟪H, p i⟫`, `⟪H, p k⟫`, `⟪M, p i⟫`, `⟪M, p j⟫` are not negative,
* `⟪W, x k - x j⟫ ≤ 0`,
* in the direction `x (3 + i) - x j` the vertex `x (3 + k)` is not higher than `x i`,
* the rows of `q` satisfy `(1 + t) * u * (1 + Q) ≤ (1 - g) * (v + Z)`, where `u = q i i / q i k`, `v = (1 - q i j) / q i k`, `t = q k j / q k k`,
  `g = (1 - q k i) / q k k`, `Q = (q k k + q k j - 1) / q k i` and `Z = q j j / (q j i + q j k - 1)`.

Then the solid is locally Rupert. The lengths and the angles are arbitrary. The sixth sign, of `⟪F, p k⟫`, is not used.

Why: This condition implies `SharpShapeBoundForViewAtWrongSign`: the bound `I` for the first number is smaller than one, and the bound
`α * (1 + Q) / (v + r)` for the second one is at most `u * (1 + Q) / (v + Z)`. -/
def LocallyForViewAtWrongSignSmallCoordinate : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M W : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M → IsOuterNormal x {3, 4, 5} W →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 →
    0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    (1 + q k j / q k k) * (q i i / q i k) * (1 + (q k k + q k j - 1) / q k i)
      ≤ (1 - (1 - q k i) / q k k) * ((1 - q i j) / q i k + q j j / (q j i + q j k - 1)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **The shape inequality for two views.** With `α = c i`, `γ = c k`, `c a = q a a / (∑ b, q a b - 1)`, `g = (1 - q k i) / q k k`,
`t = q k j / q k k`, `s = (q k k + q k j - 1) / q k i` and the ratio `T` of the two coefficients of `x (3 + k) - x (3 + j)` after the third one is
removed by the first view: `g (1 + s) (1 - α - γ) / α < t (T - s)`. -/
def ShapeInequalityForTwoViewsOnTheSameSide (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  ∀ (c : Fin 3 → ℝ), (∀ a, c a = q a a / (∑ b, q a b - 1)) →
    ∀ (s T : ℝ), s = (q k k + q k j - 1) / q k i →
      T = ((q k j - q j j) - (1 - q i j) / q i k * (q j k - q k k)) / ((q k i - q j i) + q i i / q i k * (q j k - q k k)) →
      (1 - q k i) / q k k * (1 + s) * ((1 - c i - c k) / c i) < q k j / q k k * (T - s)

/-- **The box inequality.** `α, β, γ` are `c i`, `c j`, `c k`, the numbers `u`, `v` are the first two entries of the direction `x (3 + i) - x j` divided by
`q i k` (the second with a minus sign), and `z`, `χ` those of `x (3 + k) - x (3 + i)` divided by `q k i - q i i`, with minus signs. `P`, `Q` are the two
bounds from altitudes and `r₁`, `r₂` the two multipliers. The number `χ` is at least `(1 + u - v) (1 - α - β)`, and the affine function
`F₀ + Fa a + Fb b + Fc d` is negative on the whole box `0 ≤ a ≤ Q`, `0 ≤ b ≤ min (P / r₁) (Q / r₂)`, `0 ≤ d ≤ P`. -/
def BoxInequalityAtTheOtherCorner (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  ∀ (c : Fin 3 → ℝ), (∀ a, c a = q a a / (∑ b, q a b - 1)) →
    ∀ (u v z χ P Q C r₁ r₂ : ℝ), u = q i i / q i k → v = (1 - q i j) / q i k → z = (q i j - q k j) / (q k i - q i i) →
      χ = (q i k - q k k) / (q k i - q i i) → P = (q i i + q i j - 1) / q i k → Q = (q k k + q k j - 1) / q k i →
      C = (1 + u - v) * (1 - c i - c j) →
      r₁ = max (c i / (1 - c i)) ((c i - c k * P) / (1 - c i - c k)) →
      r₂ = max (c k / (1 - c k)) ((c k - c i * Q) / (1 - c i - c k)) →
      C ≤ χ ∧
        ((C - χ) * c j / (1 - c i - c j) + v * z)
          + Q * max 0 (1 - C + u * z - (C - χ) * c i / (1 - c i - c j))
          + min (P / r₁) (Q / r₂) * max 0 (C - u - 1 + χ * u + (C - χ) * c i / (1 - c i - c j))
          + P * max 0 ((C - χ) * c j / (1 - c i - c j) + v * z + (1 - v) * (χ + z - 1)) < 0

/-- **Two views on the same side and a shape inequality.** The solid and the letters are as in `LocallyRupertForAViewAtADirectedCorner`. Let `i`, `j`, `k`
be different, let `F` be the outer normal of the face with only `x i` among `x 0`, `x 1`, `x 2`, `H` that of `x j` and `M` that of `x k`. Suppose that `F` has
the wrong sign on `x j - x 6`, that `H` is not negative on `x k - x 6`, that `M` is not negative on `x i - x 6` and `x j - x 6`, that
`⟪x (3 + k) - x i, x (3 + i) - x j⟫ ≤ 0` and `⟪x (3 + k) - x (3 + j), x (3 + k) - x i⟫ ≤ 0`, and `ShapeInequalityForTwoViewsOnTheSameSide q i j k`.
Then the solid is locally Rupert. The lengths and the angles are arbitrary. No condition on the face `x 3`, `x 4`, `x 5` beyond its existence is used.

Why: The signs give `q j i < q k i` and `q k k < q j k`. So the second product plus a positive multiple of the first one is a positive multiple of
`⟪I + T J, g I - t J - K⟫`. This, one view through two piercing points and one row from an altitude contradict each other under the shape inequality, since the
angles at the tip are not acute. -/
def LocallyForTwoViewsOnSameSideShapeBound : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H M : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪M, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪M, ![x 0, x 1, x 2] j - x 6⟫ →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] k - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ ≤ 0 →
    ShapeInequalityForTwoViewsOnTheSameSide q i j k →
    IsLocallyRupert (Finset.univ.image x)

/-- **The view at the other corner and a box inequality.** The solid and the letters are as in `LocallyForTwoViewsOnSameSideShapeBound`.
Suppose that `F` has the wrong sign on `x j - x 6`, that `H` is not negative on `x i - x 6` and `x k - x 6`, that
`0 ≤ ⟪x (3 + i) - x j, x (3 + k) - x (3 + i)⟫`, and `BoxInequalityAtTheOtherCorner q i j k`. Then the solid is locally Rupert. The lengths and the angles are
arbitrary, and no sign of the normal of the face at `x k` is used.

Why: The wrong sign gives `q i i < q k i`. The product of the view is at most an affine function of the three products `-⟪I, J⟫`, `-⟪I, K⟫`, `-⟪J, K⟫`
divided by `⟪J, J⟫`, by the views through the piercing points on `x i`, `x j` and on `x j`, `x i`. These three numbers are not negative, and the two rows from
altitudes keep them in the box. -/
def LocallyForViewAtOtherCornerAndBoxBound : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (F H : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H →
    ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 → 0 ≤ ⟪H, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪H, ![x 0, x 1, x 2] k - x 6⟫ →
    0 ≤ ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] k - ![x 3, x 4, x 5] i⟫ →
    BoxInequalityAtTheOtherCorner q i j k →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSignShapeInequalities

end MinimalityExtra
