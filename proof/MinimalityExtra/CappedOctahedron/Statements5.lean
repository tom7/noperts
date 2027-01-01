module

public import MinimalityExtra

/-!
# Statements about octahedra with one capped face (type 34), part 5 of 7

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* The type of the Septopert with one wrong sign: the pentagon from a base vertex to a cap vertex, and four rows
* Three tests with four rows each
* The statements
* Six points and a tip with a tie in a pair of entries
* Six points and a tip: two views with no lengths or angles
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section OneWrongSignPentagonRows

/-! ## The type of the Septopert with one wrong sign: the pentagon from a base vertex to a cap vertex, and four rows -/

open scoped RealInnerProductSpace

/-- **The pentagon seen along the edge from a base vertex to a cap vertex.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all
ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`. Let `a`, `b`, `d` be different, with `q a b < 1` and `q b d < 1`, and let
`V = x (3 + b) - x d`. Suppose that the normal `G` of the face with only `x b` next to the tip does not have a negative product with `V`. Let `m ≥ 1`, with
`q a a * q b d ≤ q a d * q b a` if `m ≠ 1`, and
`m * (q a d * (1 - q b a) - q b d * (1 - q a a)) ≤ q a d * q b b - q a b * q b d`.
Then in the direction `V` the vertex `x (3 + a)` is not higher than `m` times `x b` (heights over the tip), or the solid is locally Rupert.
The lengths and the angles are arbitrary.

Why: At the views along `V + e • (p b - p d)` with a small `e > 0`, the outline is the pentagon `x 6`, `x a`, `x (3 + b)`, `x (3 + a)`, `x b`. If the inequality
fails, then `x b` is not a peak, and no two peaks of this pentagon are apart. For the tip and `x (3 + b)` this uses the sums of two entries of `q`; for the tip and
`x (3 + a)`, and for `x a` and `x (3 + a)`, it uses the face `x d`, `x (3 + a)`, `x (3 + b)`. -/
def PentagonFromABaseVertexToACapVertex : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (a b d : Fin 3), a ≠ b → b ≠ d → a ≠ d → q a b < 1 → q b d < 1 →
    ∀ G : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] b) G →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] b - ![x 0, x 1, x 2] d → 0 ≤ ⟪G, V⟫ →
    ∀ m : ℝ, 1 ≤ m → 0 ≤ (m - 1) * (q a d * q b a - q a a * q b d) →
    m * (q a d * (1 - q b a) - q b d * (1 - q a a)) ≤ q a d * q b b - q a b * q b d →
    0 ≤ ⟪V, m • (![x 0, x 1, x 2] b - x 6) - (![x 3, x 4, x 5] a - x 6)⟫ ∨ IsLocallyRupert (Finset.univ.image x)

/-- **The same with the factor `1`.** The solid and the letters are as in `PentagonFromABaseVertexToACapVertex`. If
`q b d * (q a a + q a b - 1) ≤ q a d * (q b a + q b b - 1)`, then in the direction `V = x (3 + b) - x d` the vertex `x (3 + a)` is not higher than `x b`, or the
solid is locally Rupert. -/
def BaseToCapPentagonNoFactor : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (a b d : Fin 3), a ≠ b → b ≠ d → a ≠ d → q a b < 1 → q b d < 1 →
    ∀ G : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] b) G →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] b - ![x 0, x 1, x 2] d → 0 ≤ ⟪G, V⟫ →
    q b d * (q a a + q a b - 1) ≤ q a d * (q b a + q b b - 1) →
    0 ≤ ⟪V, (![x 0, x 1, x 2] b - x 6) - (![x 3, x 4, x 5] a - x 6)⟫ ∨ IsLocallyRupert (Finset.univ.image x)

/-- **The conditions of the four rows on the coordinates.** The letters are `u = q i i / q i k`, `x = q i j / q i k`, `z = q j j / (q j i + q j k - 1)`,
`G = (1 - q j i) / q j k`, `λ = m / q i k - 1`, `Q = (q k k + q k j - 1) / q k i` and `s = (c j - c i * Q) / (1 - c i - c j)`, with
`c a = q a a / (∑ b, q a b - 1)`. The first three conditions belong to the pentagon along `x (3 + k) - x j` with the factor `m`, the fourth to the pentagon
along `x (3 + j) - x i`; the last is the shape inequality `G (x + s λ - u z) < u (s - z)`. -/
def FourRowShapeConditions (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (m : ℝ) : Prop :=
  1 ≤ m ∧ 0 ≤ (m - 1) * (q i j * q k i - q i i * q k j) ∧
  m * (q i j * (1 - q k i) - q k j * (1 - q i i)) ≤ q i j * q k k - q i k * q k j ∧
  q j i * (q k k + q k j - 1) ≤ q k i * (q j k + q j j - 1) ∧
  ∀ (c : Fin 3 → ℝ), (∀ a, c a = q a a / (∑ b, q a b - 1)) → ∀ u x z G l Q s : ℝ,
    u = q i i / q i k → x = q i j / q i k → z = q j j / (q j i + q j k - 1) → G = (1 - q j i) / q j k → l = m / q i k - 1 →
    Q = (q k k + q k j - 1) / q k i → s = (c j - c i * Q) / (1 - c i - c j) → G * (x + s * l - u * z) < u * (s - z)

/-- **One wrong sign and four rows.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q i l < 1` for
`i ≠ l`. Let `p l = x l - x 6`. Let `i`, `j`, `k` be different, and let `F`, `H` be outer normals of the faces with only `x j`, only `x k` next to the tip. Suppose
that `F` has no negative product with `p k` and with `x (3 + j) - x i`, and that `H` has no negative product with `x (3 + k) - x j`. If
`FourRowShapeConditions q i j k m`, then the solid is locally Rupert. The lengths and the angles at the tip are arbitrary, and no sign of the normal of the third
face is used.

Why: Suppose that the solid is not locally Rupert, and let `E = (x (3 + k) - x j) / q k i`. Then `c i + c j + c k < 1` (piercing points), and with
`q j k < 1` and the fourth condition this gives `s > 0`. The view through two piercing points and a row of an altitude give
`(p k + s p j) · E ≥ 0`, so `p k · E ≥ s n` with `n = -p j · E > 0`. The two pentagons give `p k · E ≤ G (p i · E) + d n` with `d = q j j / q j k`, and
`u (p i · E) ≤ x n + λ (p k · E)`. The shape inequality contradicts these three. -/
def LocallyRupertByFourRowsAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ F H : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) H →
    0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ → 0 ≤ ⟪F, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ → 0 ≤ ⟪H, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j⟫ →
    ∀ m : ℝ, FourRowShapeConditions q i j k m → IsLocallyRupert (Finset.univ.image x)

/-! ### Three tests with four rows each

The solid and the letters are as in `LocallyRupertByFourRowsAtTheTip`, and `q i l < 1` for `i ≠ l`. For different `i`, `j`, `k` let `I, J, K`
be the edges `p i, p j, p k` from the tip, and let `F`, `M` be outer normals of the faces with only `x j`, only `x k` next to the tip. Each
test takes four inequalities that are linear in the scalar products of `I`, `J`, `K`, adds them with weights that depend only on `q` such that
the squares of two edges cancel, and shows that the sum is negative.

The examples have right angles at the tip: the tip `x 6` is the origin, the `x l` are the unit vectors, and the `x (3 + a)` are the rows of
`q`. -/

/-- The piercing number `c a = q a a / (q a 0 + q a 1 + q a 2 - 1)`. -/
noncomputable def piercingNumber (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : ℝ := q a a / (∑ b, q a b - 1)

/-- The coefficient `Q = (q k k + q k j - 1) / q k i` of an altitude cut. -/
noncomputable def cutCoefficient (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : ℝ := (q k k + q k j - 1) / q k i

/-- The number `s = (c j - c i * Q) / (1 - c i - c j)` of an altitude cut, with `Q = cutCoefficient q i j k`. The cut is `(K + s J) · (I + Q K) ≥ 0`. -/
noncomputable def cutNumber (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  (piercingNumber q j - piercingNumber q i * cutCoefficient q i j k) / (1 - piercingNumber q i - piercingNumber q j)

/-- The conditions of `PentagonFromABaseVertexToACapVertex` on the coordinates, for the vertices `a`, `b`, `d` and the factor `m`. -/
def PentagonRowConditions (q : Fin 3 → Fin 3 → ℝ) (a b d : Fin 3) (m : ℝ) : Prop :=
  1 ≤ m ∧ 0 ≤ (m - 1) * (q a d * q b a - q a a * q b d) ∧ m * (q a d * (1 - q b a) - q b d * (1 - q a a)) ≤ q a d * q b b - q a b * q b d

/-- The condition of `BaseToCapPentagonNoFactor` for the vertices `k`, `j`, `i`. -/
def PentagonRowConditionWithoutFactor (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  q j i * (q k k + q k j - 1) ≤ q k i * (q j k + q j j - 1)

/-- The affine function `F0 F + Fa a + Fb b + Fc c` is negative for `0 < F` and `a, b, c ≥ 0` with `s a + b + s Q c ≤ Q F`: it is negative at the four
corners, and it does not increase along the free ray of `c` if `Q = 0`. -/
def NegativeOnTheBudget (Q s F0 Fa Fb Fc : ℝ) : Prop :=
  F0 < 0 ∧ s * F0 + Q * Fa < 0 ∧ F0 + Q * Fb < 0 ∧ s * F0 + Fc < 0 ∧ (Q = 0 → Fc ≤ 0)

/-- **The first test** (the pentagons along `x (3 + j) - x k` with the factor `m`, along `x (3 + k) - x i` with the factor `n`, along `x (3 + j) - x i`,
and the cut). The letters are those of the rows in the basis of the edges at the tip:
`x (3 + j) - x k = q j i • (I + l J - w K)`, `m J - Q i = q i k • (-u I + η J - K)`, `n K - Q j = q j i • (e K - I - l J)`,
`x i - x (3 + k) = q k k • (g I - t J - K)`, `x i - x (3 + j) = q j k • (G I - d J - K)`, `x (3 + k) - x j = q k i • (I - δ J + o K)`.
The numbers `τ`, `κ`, `σ` are the weights of the row without factor, of the row with `m` and of the row with `n`. -/
def ShapeConditionsForThreePentagonsAndACut (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (m n : ℝ) : Prop :=
  let u := q i i / q i k
  let η := (m - q i j) / q i k
  let w := (1 - q j k) / q j i
  let l := q j j / q j i
  let e := (n - q j k) / q j i
  let g := (1 - q k i) / q k k
  let t := q k j / q k k
  let G := (1 - q j i) / q j k
  let d := q j j / q j k
  let δ := (1 - q k j) / q k i
  let o := q k k / q k i
  let τ := l * (t * u - g * η)
  let κ := l * t * G + g * d * δ
  let σ := u * d * δ + l * η * G
  PentagonRowConditions q i j k m ∧ PentagonRowConditions q j k i n ∧ PentagonRowConditionWithoutFactor q i j k ∧ 0 ≤ t * u - g * η ∧
  NegativeOnTheBudget (cutCoefficient q i j k) (cutNumber q i j k)
    (-o * τ + w * κ + e * σ) ((G * δ + d) * τ + (u * l - η) * κ + (t - l * g) * σ)
    ((1 - G * o) * τ + (1 - w * u) * κ + (1 + e * g) * σ) ((d * o - δ) * τ + (l + w * η) * κ + (l - e * t) * σ)

/-- **The second test** (the pentagons along `x (3 + k) - x i` with the factor `n` and along `x (3 + j) - x i`, the cut, and the view through two piercing
points). The letters are those of `ShapeConditionsForThreePentagonsAndACut`, and `H = (1 - c i - c k) / c i`, `B = c k / c i`. -/
def TwoPentagonCutPiercingShape (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (n : ℝ) : Prop :=
  let l := q j j / q j i
  let e := (n - q j k) / q j i
  let g := (1 - q k i) / q k k
  let t := q k j / q k k
  let G := (1 - q j i) / q j k
  let d := q j j / q j k
  let δ := (1 - q k j) / q k i
  let o := q k k / q k i
  let H := (1 - piercingNumber q i - piercingNumber q k) / piercingNumber q i
  let B := piercingNumber q k / piercingNumber q i
  let τ := l * t - g * H
  let κ := G * l * t + g * d * δ
  let σ := d * δ + G * H
  PentagonRowConditions q j k i n ∧ PentagonRowConditionWithoutFactor q i j k ∧ 0 ≤ τ ∧
  NegativeOnTheBudget (cutCoefficient q i j k) (cutNumber q i j k)
    (-o * τ + e * σ) ((G * δ + d) * τ + (H - 1) * κ + (t - l * g) * σ) ((1 - G * o) * τ + B * κ + (1 + e * g) * σ)
    ((d * o - δ) * τ - B * κ + (l - e * t) * σ)

/-- **The third test** (the pentagons along `x (3 + j) - x k` with the factor `m` and along `x (3 + k) - x i` with the factor `n`, the view through two
piercing points, and the cut with `i`, `k` exchanged). The letters are those of `ShapeConditionsForThreePentagonsAndACut`, `H = (1 - c j - c k) / c k`,
`B = c j / c k`, `v = t w + η e` is the weight of the view, `P = cutCoefficient q k j i` and `r` is the larger of the two numbers for which the cut holds.
The budget here is `r P a + b + r c ≤ P F` with `a = -I · J`, `c = -J · K`, so that `Fa` and `Fc` are exchanged. -/
def TwoPentagonPiercingCutShape (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (m n : ℝ) : Prop :=
  let u := q i i / q i k
  let η := (m - q i j) / q i k
  let w := (1 - q j k) / q j i
  let l := q j j / q j i
  let e := (n - q j k) / q j i
  let g := (1 - q k i) / q k k
  let t := q k j / q k k
  let H := (1 - piercingNumber q j - piercingNumber q k) / piercingNumber q k
  let B := piercingNumber q j / piercingNumber q k
  let v := t * w + η * e
  PentagonRowConditions q i j k m ∧ PentagonRowConditions q j k i n ∧
  NegativeOnTheBudget (cutCoefficient q k j i) (max (piercingNumber q j / (1 - piercingNumber q j)) (cutNumber q k j i))
    (g * η - u * t + v * H) (t * l + η * l + η * t * w - η * e * t + v * B) (t + η - t * w * u + η * e * g + v * (H - 1))
    (l * (u * t - g * η) - v * B)

/-! ## The statements -/

/-- **Three pentagons and a cut.** If `F` has no negative product with `p k`, `x (3 + j) - x i`, `x (3 + j) - x k`, if `M` has none with
`x (3 + k) - x i`, and if the shape satisfies `ShapeConditionsForThreePentagonsAndACut q i j k m n`, then the solid is locally Rupert. Lengths and angles are arbitrary.

For example, the solid with the tip at the origin, `x 0, x 1, x 2` the unit vectors and `x 3, x 4, x 5` at `(5/14, 6/7, 5/7)`,
`(100/107, 40/107, 100/107)`, `(100/101, 86/101, 20/101)` qualifies, with `(i, j, k) = (0, 1, 2)` and `(m, n) = (1, 20/13)`.

Why: Three rows of pentagons and the cut are linear in the scalar products of the edges at the tip, and a weighted sum of them is negative. -/
def LocallyRupertByThreePentagonsAndACut : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ F M : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M →
    0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ → 0 ≤ ⟪F, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ → 0 ≤ ⟪F, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ → 0 ≤ ⟪M, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ →
    ∀ m n : ℝ, ShapeConditionsForThreePentagonsAndACut q i j k m n → IsLocallyRupert (Finset.univ.image x)

/-- **Two pentagons, a cut and a piercing view.** As `LocallyRupertByThreePentagonsAndACut`, without the sign of `F` on `x (3 + j) - x k`.

For example, the solid with the tip at the origin, `x 0, x 1, x 2` the unit vectors and `x 3, x 4, x 5` at `(5/14, 6/7, 5/7)`,
`(100/107, 40/107, 100/107)`, `(100/101, 86/101, 20/101)` qualifies, with `(i, j, k) = (0, 1, 2)` and `n = 20/13`.

Why: The view through two piercing points takes the place of one pentagon. -/
def LocallyByTwoPentagonsCutAndPiercingView : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ F M : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M →
    0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ → 0 ≤ ⟪F, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ → 0 ≤ ⟪M, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ →
    ∀ n : ℝ, TwoPentagonCutPiercingShape q i j k n → IsLocallyRupert (Finset.univ.image x)

/-- **Two pentagons, a piercing view and a cut.** If `F` has no negative product with `p i`, `x (3 + j) - x k`, if `M` has none with `x (3 + k) - x i`,
and if the shape satisfies `TwoPentagonPiercingCutShape q i j k m n`, then the solid is locally Rupert. Lengths and angles are arbitrary.

For example, the solid with the tip at the origin, `x 0, x 1, x 2` the unit vectors and `x 3, x 4, x 5` at `(1/10, 19/20, 9/20)`,
`(19/20, 9/20, 9/10)`, `(19/20, 17/20, 3/5)` qualifies, with `(i, j, k) = (0, 1, 2)` and `(m, n) = (1, 5/4)`.

Why: The weighted sum uses the view through two piercing points and the cut with `i` and `k` exchanged. -/
def LocallyByTwoPentagonsPiercingViewAndCut : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ F M : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M →
    0 ≤ ⟪F, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪F, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ → 0 ≤ ⟪M, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ →
    ∀ m n : ℝ, TwoPentagonPiercingCutShape q i j k m n → IsLocallyRupert (Finset.univ.image x)

end OneWrongSignPentagonRows

section TieInAPair

/-! ## Six points and a tip with a tie in a pair of entries

The six points are `P l` and `A l = b l • P (l + 1) + g l • P (l + 2)`, with indices modulo `3`, and the tip is `∑ l, c l • P l`. The origin is the common point of the three planes. The entries are the coefficients of the `A l`: `b 0` is the one of `A 0` at `P 1`, and `g 1`, the mirror entry, is the one of `A 1` at `P 0`. -/

open scoped RealInnerProductSpace

/-- **A tie in a pair of entries.** The entries `b l`, the coefficient of `A l` at `P (l + 1)`, and `g (l + 1)`, the coefficient of `A (l + 1)` at `P l`, are in
mirror positions. If one of the two is `1` and the other is at least `1`, the solid is locally Rupert, for all lengths and angles. As `l` runs over the three
labels, this covers every tie `1 = e ≤ e'` in a pair of mirror entries, in both orders.

The hypotheses hold for `b = (1, 3/4, 5/4)`, `g = (1/2, 5/4, 1)`, `c = (1/4, 1/4, 1/4)` and `l = 0`.

Why: Suppose that the solid is not locally Rupert. Put the origin at the common point of the three planes, and let `I`, `J`, `K` be the three points `P`, so
that the entry `1` is that of the point above `J` and `K`. A few views along edges and at `K` give a contradiction except when the edge from `K` to that point
has no positive product with `K`. Then look along `K`: a motion moves the corners of the shadow inward. If one further entry is `1`, two chords are parallel,
and the theorem on touching chords applies. -/
def SixVerticesWithTieInPairLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) →
    (∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) <
      b (l + 1) * g (l + 2)) →
    (∀ l, 0 < c l) → ∑ l, c l < 1 →
    ∀ l, b l = 1 ∧ 1 ≤ g (l + 1) ∨ g (l + 1) = 1 ∧ 1 ≤ b l →
    IsLocallyRupert (Finset.univ.image P ∪
      Finset.univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})

end TieInAPair

section TipAndTwoViews

/-! ## Six points and a tip: two views with no lengths or angles -/

/-- **A large coefficient and two views.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent, and
`X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh
point, the *tip*, is `T = c₁ I + c₂ J + c₃ K`, inside of the triangle `IJK` as seen from the origin. All nine numbers are positive,
`c₁ + c₂ + c₃ < 1`, `p + q > 1` and `b + v > 1`.

Suppose `a ≥ 1`, `b < 1`, and the two inequalities of the faces `IYZ` and `KXY` hold. The solid is locally Rupert, for all lengths and angles,
if some `r > 0` and `t > 0` satisfy:
* in the view `(r, -1, t)`, that is `r I - J + t K`, the point `Z` is inside of the side `I Y` and `X` is inside of the side `Y K`;
* four inequalities which say that the turns of the outline `I`, `K`, `X`, `Z` are negative in this view;
* with `s = 1 - c₁ - c₂ - c₃`, `M = c₂ (r + t - 1) - s`, `R = s r + c₁ (r + t - 1)` and `S = s t + c₃ (r + t - 1)`: `M < 0` and `R, S > 0`
  (the outline is then `I`, `Y`, `K`, `T`), or `R, S < 0` (the outline is `I`, `Y`, `K`, `J`).

The hypotheses hold for `a, u = 19/10, 1/10`, `b, v = 7/10, 23/10`, `p, q = 7/10, 9/10`, `c₁, c₂, c₃ = 1/10, 3/10, 1/20` and
`r, t = 212/1000, 857/1000`.

Why: The first view is `-K`, with the outline `I`, `K`, `X`, `Z`, and the second one is `(r, -1, t)`. One vector of each of these two views
is enough for a test with two rows, which needs no lengths or angles. -/
def SixTipLargeCoefficientAndTwoViewsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ r t : ℝ), LinearIndependent ℝ P →
    0 < u → 0 < b → 0 < v → 0 < p → 0 < q → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 → 1 < p + q → 1 < b + v →
    1 ≤ a → b < 1 →
    a * v * (1 - p) + u * q * (1 - b) < v * q → p * a * (1 - v) + q * b * (1 - u) < a * b →
    0 < r → 0 < t → q * (v * r + (1 - b) * t) < v * (1 - p) → a * ((1 - v) * r + b * t) < b * (1 - u) →
    1 - u < a * (r + t) → (1 - u) * p < (a - (1 - u) * q) * r + a * p * t →
    0 < u * (q * r - (1 - p)) + (q - a * (1 - p)) * t → 1 - p < q * (r + t) →
    (c₂ * (r + t - 1) < 1 - c₁ - c₂ - c₃ ∧ 0 < (1 - c₁ - c₂ - c₃) * r + c₁ * (r + t - 1) ∧
        0 < (1 - c₁ - c₂ - c₃) * t + c₃ * (r + t - 1)) ∨
      ((1 - c₁ - c₂ - c₃) * r + c₁ * (r + t - 1) < 0 ∧ (1 - c₁ - c₂ - c₃) * t + c₃ * (r + t - 1) < 0) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two views parallel to the plane of `I, J, K` and five rows.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly
independent, and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and
`I J Z`. The seventh point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. Suppose that
`p + q`, `a + u`, `b + v` are greater than `1`, and that `u, v, p, q` are less than `1`.

The solid is locally Rupert, for all lengths and angles, if there are two numbers `r₀, r₁` with:
* in the view `(r₁, 1 - r₁, -1)`, that is `r₁ I + (1 - r₁) J - K`, the point `Y` is not outside of the side `Z I`, and `X` is inside of it;
* in the view `(r₀, 1 - r₀, -1)` the point `X` is not outside of the side `J Z`, and `Y` is inside of it;
* `(r₁ - r₀) p q` is greater than `(p + q - 1) q r₁` and than `(p + q - 1) p (1 - r₀)`.

The hypotheses hold for `a, u = 1/2, 201/400`, `b, v = 1/2, 101/200`, `p, q = 3/4, 103/400`, `c₁ = c₂ = c₃ = 33/100` and
`r₀, r₁ = 100/201, 200/303`.

Why: The two views have the outline `J`, `Z`, `I`, `T`. They give one row each. The view `J` with the outline `J`, `K`, `Y`, `I` and the view
`I` with the outline `J`, `X`, `K`, `I` give two rows each, one of which gets the weight zero. The sum of these rows is a negative multiple of
`(I - J) (I - J)ᵀ`. -/
def SixTipWithTwoViewsAndFiveRowsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ r₀ r₁ : ℝ), LinearIndependent ℝ P →
    0 < u → 0 < v → 0 < p → 0 < q → u < 1 → v < 1 → p < 1 → q < 1 → 1 < p + q → 1 < a + u → 1 < b + v →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    q * (v * r₁ - (1 - b)) + v * (1 - p) * (1 - r₁) ≤ 0 →
    p * (u * (1 - r₀) - (1 - a)) + u * (1 - q) * r₀ ≤ 0 →
    (1 - p) * (a + u - 1) < (p + q - 1) * (1 - u * r₁) →
    b * (1 - q) < p * (1 - v) + v * (p + q - 1) * r₀ →
    (p + q - 1) * (q * r₁) < (r₁ - r₀) * p * q →
    (p + q - 1) * (p * (1 - r₀)) < (r₁ - r₀) * p * q →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Three parallel planes: two views and four rows.** Let `I, J, K = P 0, P 1, P 2` be linearly independent and `e = c₁ I + c₂ J + c₃ K` with
positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ = 1`. The points are `I`, `J`, `K`, `X = a J + (1 - a) K + tx e`, `Y = b I + (1 - b) K + ty e`,
`Z = p I + (1 - p) J + tz e` and the origin, the *tip*, with `0 < a, b, p < 1` and positive `tx, ty, tz`.

The solid is locally Rupert, for all lengths and angles, if there are two numbers `r₀ < r₁` with:
* in the view `(r₁, 1 - r₁, -1)`, that is `r₁ I + (1 - r₁) J - K`, the point `Y` is not outside of the side `Z I`, and `X` is inside of it;
* in the view `(r₀, 1 - r₀, -1)` the point `X` is not outside of the side `J Z`, and `Y` is inside of it.

The hypotheses hold for `a, b, p = 1/2, 1/2, 3/4`, `tx, ty, tz = 1/4, 1/2, 3/4`, `c₁ = c₂ = c₃ = 1/3` and `r₀, r₁ = 1/2, 2/3`.

Why: The two views have the outline `J`, `Z`, `I`, `T`. They give one row each. The view `e` is next to views with the outlines `J`, `K`, `Y`,
`I` and `J`, `X`, `K`, `I`. Each of them gives one row. The sum of the four rows is a negative multiple of `(I - J) (I - J)ᵀ`. -/
def SixTipThreeParallelPlanesTwoViewsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a b p tx ty tz c₁ c₂ c₃ r₀ r₁ : ℝ), LinearIndependent ℝ P →
    0 < a → a < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < tx → 0 < ty → 0 < tz →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ = 1 →
    (1 - p) * ty ≤ (1 - r₁) * tz * (1 - b) → p * tx ≤ r₀ * tz * (1 - a) →
    (1 - p) * tx < tz * (1 - r₁ * (1 - a)) → p * ty < tz * (r₀ * (1 - b) + b) → r₀ < r₁ →
    let e := c₁ • P 0 + c₂ • P 1 + c₃ • P 2
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + (1 - a) • P 2 + tx • e, b • P 0 + (1 - b) • P 2 + ty • e, p • P 0 + (1 - p) • P 1 + tz • e, 0])

/-- **Two large coefficients and a view along the edge `I Z`.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly
independent, and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and
`I J Z`. The seventh point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. Suppose that
`a, b, p, q` are less than `1`, that `p + q > 1`, `u ≥ 1` and `v > 1`, and:
* the first two inequalities say that `X` is below the face `I Y Z` and that `Y` is below the face `J X Z`;
* `q b (u - 1) ≤ (1 - p) a (v - 1)`;
* `v (1 - a) < q u`;
* `(1 - p) (u - v (1 - a)) ≤ q u b`.

Then the solid is locally Rupert, for all lengths and angles. There is no condition on the tip. The hypotheses hold for
`a, b, p, q = 2/3`, `u = 1`, `v = 6/5` and `c₁ = c₂ = c₃ = 1/4`.

Why: In the view `Z - I` the heights are `K < Y < Z < J`. These comparisons come from the outlines next to the views `I`, `K` and
`Z - Y`. The outline in the view next to `Z - I` is `J`, `T`, `K`, `Y`, `Z` or `J`, `K`, `Y`, `Z`. It has one peak. -/
def SixTipTwoLargeAndViewAlongEdgeLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    0 < a → 0 < b → 0 < p → 0 < q → a < 1 → b < 1 → p < 1 → q < 1 → 1 ≤ u → 1 < v → 1 < p + q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    a * v * (1 - p) + u * q * (1 - b) < v * q →
    v * p * (1 - a) + b * u * (1 - q) < p * u →
    q * b * (u - 1) ≤ (1 - p) * a * (v - 1) →
    v * (1 - a) < q * u →
    (1 - p) * (u - v * (1 - a)) ≤ q * u * b →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two large coefficients in one row: ten conditions.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent,
and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh
point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. The coefficients `a` and `u` of `X` are at least
`1`, the other four `b, v, p, q` are less than `1`, `b + v` and `p + q` are greater than `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face
`I Y Z`). If the solid is not locally Rupert for some lengths and angles, then all of the following hold. Each line is the failure of one
sufficient condition for being locally Rupert for all lengths and angles; it uses two views, given here by their coordinates in the basis
`I, J, K`, or by a point or a difference of points:
1. the views `(b (u - 1), a (1 - v), 0)` and `(0, -1, k)` for a suitable `k`;
2. the mirror images of the views in 1. The mirror image exchanges `J` with `K` and `Y` with `Z`, hence `a` with `u`, `b` with `p`,
   `v` with `q` and `c₂` with `c₃`;
3. the view `J` and the view `(-a b, a b j, a (1 - v) + b (u - 1) j)` for a suitable `j`;
4. the mirror images of the views in 3;
5. if `b < p` and `b (a + u - q) < p (a + u - v)`: a view edge-on to the faces `I Y Z` and `J X Z` and a view `(0, y, -1)` (or the views in 2);
6. if `p < b` and `p (u + a - v) < b (u + a - q)`: the mirror images of the views in 5;
7. if `c₁ (a + u - q) < p (1 - c₂ - c₃)` (the tip is beyond the side `J K`) and `(1 - c₁ - c₃) (1 - q) < c₂ p`: the view `X - Z` and a view
   `(i, -1, 0)` for a suitable `i`;
8. under the mirrored two conditions of 7: the mirror images of the views in 7.
9. if `u p c₂ < u (1 - q) (1 - c₁) + p (a - 1) c₃` and `a b c₃ < a (1 - v) (1 - c₁) + b (u - 1) c₂`: three rows that hold for every tip
   and a row at the view `T - I`, where the outline is `J`, `T`, `K`, `X`;
10. under the two conditions of 9: the mirror images of the rows in 9.

The hypotheses on the numbers and the ten conditions hold, for instance, at `a, u = 3/2, 13/10`, `b, v = 4/5, 1/2`, `p, q = 4/5, 4/5`,
`c₁, c₂, c₃ = 1/10, 3/5, 1/10`. -/
def SixTipLargeRowTenOrLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    (c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃)) ∧
    (c₃ * (q - a * (1 - p)) ≤ u * (1 - p) * (1 - c₁ - c₂)) ∧
    (c₁ * (a * b * v + a * (1 - v) * (b + v - 1) + b * v * (u - 1)) ≤ (1 - c₂ - c₃) * (b * (a * v + (1 - b) * (u - 1)))) ∧
    (c₁ * (u * p * q + u * (1 - q) * (p + q - 1) + p * q * (a - 1)) ≤ (1 - c₃ - c₂) * (p * (u * q + (1 - p) * (a - 1)))) ∧
    (b < p → b * (a + u - q) < p * (a + u - v) → c₁ * (p * q * u * v + (a - 1) * p * q * v - (1 - p) * (1 - q) * u * v + (1 - b) * (1 - q) * q * u)
        ≤ (1 - c₂ - c₃) * (p * (q * u * (1 - b) + v * (1 - p) * (a - 1)))) ∧
    (p < b → p * (u + a - v) < b * (u + a - q) → c₁ * (b * v * a * q + (u - 1) * b * v * q - (1 - b) * (1 - v) * a * q + (1 - p) * (1 - v) * v * a)
        ≤ (1 - c₃ - c₂) * (b * (v * a * (1 - p) + q * (1 - b) * (u - 1)))) ∧
    (c₁ * (a + u - q) < p * (1 - c₂ - c₃) → (1 - c₁ - c₃) * (1 - q) < c₂ * p → c₂ * (b - p * (1 - v)) ≤ (1 - c₁ - c₃) * (q * (1 - v))) ∧
    (c₁ * (u + a - v) < b * (1 - c₃ - c₂) → (1 - c₁ - c₂) * (1 - v) < c₃ * b → c₃ * (p - b * (1 - q)) ≤ (1 - c₁ - c₂) * (v * (1 - q))) ∧
    (u * p * c₂ < u * (1 - q) * (1 - c₁) + p * (a - 1) * c₃ → a * b * c₃ < a * (1 - v) * (1 - c₁) + b * (u - 1) * c₂ →
      (a - 1) * p * (1 - b) * (1 - c₁ - c₂ / 2 - 2 * c₃) ≤ ((a - 1) * p * v + (1 - q) * u * (b + v - 1)) * (c₁ + 3 / 2 * c₂)) ∧
    (u * p * c₂ < u * (1 - q) * (1 - c₁) + p * (a - 1) * c₃ → a * b * c₃ < a * (1 - v) * (1 - c₁) + b * (u - 1) * c₂ →
      (u - 1) * b * (1 - p) * (1 - c₁ - c₃ / 2 - 2 * c₂) ≤ ((u - 1) * b * q + (1 - v) * a * (p + q - 1)) * (c₁ + 3 / 2 * c₃))

/-- **A low tip, two large coefficients in one row.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent, and
`X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh point,
the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃`. The coefficients `a` and `u` of `X` are at least `1`, the other four
`b, v, p, q` are less than `1`, `b + v` and `p + q` are greater than `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`).

The tip is *low* if `c₁ + c₂ + c₃` is at most a third of each of `(1 - q) / p`, `(1 - v) / b`, `(1 - a (1 - p) / q) / u` and
`(1 - u (1 - b) / v) / a`: then it is near the common point of the three planes, measured against the shape of the other six points. A solid with a
low tip is locally Rupert, for all lengths and angles. The ratios of `c₁`, `c₂`, `c₃` are free, and `a = u = 1` is allowed, for instance
`a, u = 1, 1`, `b, v = 2/3, 3/4`, `p, q = 2/3, 3/4`, `c₁, c₂, c₃ = 1/10, 1/1000, 1/2000`.

Why: Suppose that the solid is not locally Rupert for some lengths and angles. Take two opposing rows at the tip: one at the view `I - σ J`, where
`σ = (1 - q) / p`, against `K - T - λ J`, and one at a view `I - σ J - z K` against `T - K`. In their sum the large terms, those with `I · I`,
cancel, and what is left bounds `J · J` by a small multiple of `K · K` and `J · K`. The mirror image (`J` and `K` exchanged) bounds `K · K` by a
small multiple of `J · J` and `J · K`. So `|J|²` and `|K|²` are compared in both directions, and the two bounds contradict each other. -/
def SixVerticesAndLowTipTwoLargeInRowLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ →
    c₁ + c₂ + c₃ ≤ min (min ((1 - q) / p) ((1 - v) / b)) (min ((1 - a * ((1 - p) / q)) / u) ((1 - u * ((1 - b) / v)) / a)) / 3 →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two large coefficients in one row: a test with one pair of opposing rows at the tip.** The points are as in
`SixVerticesAndLowTipTwoLargeInRowLocally`, with `c₁ + c₂ + c₃ < 1`. Put `s = (1 - p) / q`, `t = (1 - b) / v`, `σ = (1 - q) / p`,
`L = (a - 1) / u`, `r = c₃ / (1 - c₁ - c₂)`, `w = c₂ / (1 - c₁ - c₃)`, and define `z`, `x`, `y`, `λ`, `U`, `W`, `P₀`, `Q₀`, `H₀` as in the
statement. Suppose `λ ≥ 0` and `z < (1 - v) / b + (u - 1) x / a`, so that the two views `I - y J` and `I - x J - z K` exist. If `P₀, Q₀ > 0` and
`0 ≤ H₀ < P₀ / t + Q₀ / s`, then the solid is locally Rupert, for all lengths and angles. The hypotheses hold, for instance, at
`a, u = 1, 39/20`, `b, v = 3/4, 3/4`, `p, q = 19/20, 2/5`, `c₁, c₂, c₃ = 1/4, 1/5, 1/20`.

Why: Suppose that the solid is not locally Rupert for some lengths and angles. Then `J · K ≤ t (I · J)` and `J · K ≤ s (I · K)`. Add the two
opposing rows at the tip, at the views `I - y J` and `I - x J - z K`, and multiples of one row at the view `J - r K` and one at `K - w J`. The
terms with `I · I` cancel, and the sum says `0 ≤ -P₀ (I · J) - Q₀ (I · K) + H₀ (J · K)`. The last inequality of the statement excludes this. -/
def SixTipLargeRowOpposingRowsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ s t σ L r w x y z lam U W P₀ Q₀ H₀ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    s = (1 - p) / q → t = (1 - b) / v → σ = (1 - q) / p → L = (a - 1) / u → r = c₃ / (1 - c₁ - c₂) → w = c₂ / (1 - c₁ - c₃) →
    z = max (r * (1 - σ) / (1 + L * r)) ((w - σ) / (w + L)) → x = σ + L * z → y = max w x →
    lam = ((1 - a * s) / u * (1 - c₃) - c₁) / s - c₂ →
    U = lam * y + (y - x) * c₂ → W = z * (1 - c₃) →
    P₀ = lam * (1 - y) - (y - x) * (c₁ + c₂) + w * W → Q₀ = r * U - z * (1 - c₁ - c₃) →
    H₀ = r * U + w * W - z * c₂ - (y - x) * (1 - c₃) →
    0 ≤ lam → z < (1 - v) / b + (u - 1) / a * x → 0 < P₀ → 0 < Q₀ → 0 ≤ H₀ → H₀ < P₀ / t + Q₀ / s →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two large coefficients in one row: four rows with explicit multipliers.** The six points are `I, J, K = P 0, P 1, P 2`, linearly
independent, and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`.
The seventh point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. The coefficients `a, u` (of `X`) are
at least `1`, the other four `b, v, p, q` are less than `1`, `b + v` and `p + q` are greater than `1`, and `a v (1 - p) + u q (1 - b) < v q` (the
face `I Y Z`).

Put `σ = (1 - q) / p`, `s = (1 - p) / q`, `M = (u - 1) / a`, `r = c₃ / (1 - c₁ - c₂)`, `N = p (1 + M)`, `t = 1 + (1 - c₁ - c₂ - c₃) / c₁`,
`R = 1 + M q - p t`, `V = 1 + M q + M p t`, `α = (V + r (N - R)) / (σ u + r (a + 1 - 2 q) + u (1 - σ) / (1 - s))` and
`β = N - R - α (a + 1 - 2 q)`. Suppose `σ ≤ c₂ / (1 - c₁ - c₃)`, `p t ≥ a + u - q`, `α ≥ 1 + M`, `β ≥ 0` and
`N ≥ α ((a - q) (1 - σ) + 1 - q)`, where the inequalities `α ≥ 1 + M` and the last one are not both equalities. Then the solid is locally Rupert,
for all lengths and angles. The hypotheses hold, for instance, at `a, u = 11/10, 1`, `b, v = 4/5, 1/2`, `p, q = 9/10, 3/5`,
`c₁, c₂, c₃ = 3/10, 3/10, 1/10`, where `α = 513/481`.

Why: Suppose that the solid is not locally Rupert for some lengths and angles. Then the inner product of the two vectors of each of four rows is
not negative: `(I - J) · E` for a suitable vector `E`, `(J - r K) · (I - J)`, `(I - σ J) · (X - Z)` and `K · (s I - J)`. (The second row needs a
further condition; if it fails, the solid is locally Rupert by two other rows.) Add them with the multipliers `1 / c₁`, `β`, `α` and
`α u (1 - σ) / (1 - s)`. The products of different points cancel, as does the term with `K · K`, and the factors of `I · I` and `J · J` are not
positive and not both `0`. So the sum is negative, a contradiction. The multipliers are found by solving for this cancellation, and the
hypotheses say that they have the right signs. -/
def SixTipAndFourRowsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P → 1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 →
    1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    let σ := (1 - q) / p
    let s := (1 - p) / q
    let M := (u - 1) / a
    let r := c₃ / (1 - c₁ - c₂)
    let Pn := p * (1 + M)
    let t := 1 + (1 - c₁ - c₂ - c₃) / c₁
    let R := 1 + M * q - p * t
    let V := 1 + M * q + M * p * t
    let α := (V + r * (Pn - R)) / (σ * u + r * (a + 1 - 2 * q) + u * (1 - σ) / (1 - s))
    let β := Pn - R - α * (a + 1 - 2 * q)
    σ ≤ c₂ / (1 - c₁ - c₃) → a + u - q ≤ p * t → 1 + M ≤ α → 0 ≤ β → α * ((a - q) * (1 - σ) + 1 - q) ≤ Pn →
    1 + M < α ∨ α * ((a - q) * (1 - σ) + 1 - q) < Pn →
    IsLocallyRupert (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1,
      c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **A tip that is low against one side.** The points are as in `SixTipAndFourRowsLocally`, with `a, u ≥ 1`, `b, p < 1`
and `q < a`, but with no upper bound for `v`. The tip is *low* if `p t < a + u - q`, where `t = 1 + (1 - c₁ - c₂ - c₃) / c₁`: then its part
`1 - c₁ - c₂ - c₃` below the plane `I J K` is small against `c₁`. If the tip is low and `(1 - v) / b ≤ (1 - q) / p`, then the solid is locally
Rupert, for all lengths and angles. The hypotheses hold, for instance, at `a, u = 6/5, 1`, `b, v = 7/10, 9/10`, `p, q = 4/5, 7/10`,
`c₁, c₂, c₃ = 3/10, 3/20, 2/5`.

Why: The third statement of `ShapeRulesForATipAndTwoTriangles` compares the two other triangles `Y` and `Z` under conditions on the tip, which
here are `q < a` and `p t < a + u - q`. Its conclusion for a solid that is not locally Rupert is `(1 - q) / p < (1 - v) / b`. -/
def SixTipLowAgainstOneSideLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P → 1 ≤ a → 1 ≤ u → 0 < b → b < 1 → 0 < v → 0 < p → p < 1 →
    0 < q → q < a → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (1 - v) / b ≤ (1 - q) / p → p * (1 + (1 - c₁ - c₂ - c₃) / c₁) < a + u - q →
    IsLocallyRupert (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1,
      c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two large coefficients in a chain, six views.** The six points are `I, J, K = P 0, P 1, P 2`, linearly independent, and `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`. The seventh point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and
`c₁ + c₂ + c₃ < 1`. Here `a, v ≥ 1`, `u, b, p, q` are between `0` and `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`).
Let `α ≥ 0` and `β > 0` with `α (v - 1) ≤ β b` and `α u (1 - q) ≤ β p (a - 1)`. If
`β (1 - b) ((1 - u) a p v - (v - u (1 - b)) (a - (1 - u) q)) < α u (b + v - 1) a v`, then the solid is locally Rupert, for all lengths and
angles. The condition does not contain the tip. With `r = β / α` the conditions are `r ≥ (v - 1) / b`, `r ≥ u (1 - q) / (p (a - 1))` and one
inequality that is linear in `r`; `α = 0`, `β = 1` covers `a = 1`. The hypotheses hold, for instance, at `α, β = 1, 2`, `a, u = 6/5, 1/2`,
`b, v = 3/5, 13/10`, `p, q = 9/10, 1/2`, `c₁, c₂, c₃ = 3/10, 3/10, 3/10`.

Why: If `q ≤ a (1 - p) + u q`, this is `SixVerticesWithChainOfLargeCoeffsLocally`. Else take six rows, two at the view
`-K`, one at `J`, two at `-I` and one at `-(α I + β K)`, and suppose that all their inner products are not negative for the lengths and
angles. The two rows at `-K` show `I · K ≥ 0`. The rows at `J` and at `-(α I + β K)`, with one of the rows at `-K`, bound `I · J` from above
by a multiple of `I · K`. With one row at `-I` this bounds `I · I` from above by a multiple of `I · K`. The other row at `-I` bounds `I · K`
from above by `(1 - b) / v` times `I · I`. The last condition says that these two bounds contradict each other, as `I · I > 0`. -/
def SixTipTwoLargeInChainSixRowPieceLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ α β : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    0 ≤ α → 0 < β → α * (v - 1) ≤ β * b → α * u * (1 - q) ≤ β * p * (a - 1) →
    β * (1 - b) * ((1 - u) * a * p * v - (v - u * (1 - b)) * (a - (1 - u) * q)) < α * u * (b + v - 1) * a * v →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])

/-- **Two large coefficients in a chain: eight conditions.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent,
and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh
point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. The coefficients `a` (of `J` in `X`) and `v`
(of `K` in `Y`) are at least `1`, the other four `u, b, p, q` are less than `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`). If
the solid is not locally Rupert for some lengths and angles, then all of the following hold. Each line is the failure of one sufficient
condition for being locally Rupert for all lengths and angles. With `l = p (a - 1) (v - 1)` and `r = u b (1 - q)`, and views given by their
coordinates in the basis `I, J, K` or by a point or a difference of points:
1. `a (1 - p) + u q < q`, by `SixVerticesWithChainOfLargeCoeffsLocally`;
2. the views `I` and `(0, -1, k)` for a suitable `k`;
3. the views `K` and `J - i I` for a suitable `i`;
4. three views, with the outlines `I J X Y`, `I Y X Z` and `I Y K J` (if `r < l`);
5. a view in the plane `K X Y` and a view `I - k K`.
6. the views `T - J` and a view in the plane `T I K`, which asks for a low tip;
7. six views, by `SixTipTwoLargeInChainSixRowPieceLocally`, for every `α` and `β` that this statement allows;
8. the view `-K` and the common line `(X, -Y, Z)` of the faces `I Y Z` and `K X Y`, where `X = b ((1 - p) a v - (1 - b) (1 - u) q)`,
   `Y = a q (b + v - 1)` and `Z = v ((1 - u) q b + (1 - p) a (v - 1))`, if `X > 0` and the tip is low enough. Here `d = 1 - c₁ - c₂ - c₃`.

The hypotheses on the numbers and the eight conditions hold, for instance, at `a, u = 11/10, 1/10`, `b, v = 1/2, 13/10`, `p, q = 9/10, 3/5`,
`c₁, c₂, c₃ = 1/10, 3/10, 1/10`. -/
def SixTipChainEightOrLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    a * (1 - p) + u * q < q ∧
    c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃) ∧
    c₁ * (a - q * (1 - u)) ≤ (1 - c₂ - c₃) * ((1 - u) * p) ∧
    (p * (a - 1) * (v - 1) ≤ u * b * (1 - q) ∨
      p * (a - 1) * (v - 1) * a * v * (1 - p) ≤ u * b * (1 - q) * ((1 - u) * q * (1 - b)) ∨
      p * (a - 1) * (v - 1) * a * c₃ ≤ u * b * (1 - q) * ((1 - u) * (1 - c₁ - c₂))) ∧
    (a * (b + v - p) ≤ q * (b + v - u) ∨
      (u * b * (1 - q) ≤ p * (a - 1) * (v - 1) ∧ b * (u * (1 - c₂) + (a - 1) * c₃) < c₁ * ((a - 1) * (v - 1))) ∨
      c₂ * (p * (a + u - 1) * (b + v - 1)) ≤ ((1 - c₁ - c₃) * a - (1 - u) * c₂) * (u * b * (1 - q) - p * (a - 1) * (v - 1))) ∧
    u * (1 - p) * (1 - c₂) ≤ q * u * c₁ + (q - a * (1 - p)) * c₃ ∧
    (∀ α β : ℝ, 0 ≤ α → 0 < β → α * (v - 1) ≤ β * b → α * u * (1 - q) ≤ β * p * (a - 1) →
      α * u * (b + v - 1) * a * v ≤ β * (1 - b) * ((1 - u) * a * p * v - (v - u * (1 - b)) * (a - (1 - u) * q))) ∧
    (∀ X Y Z d : ℝ, X = b * ((1 - p) * a * v - (1 - b) * (1 - u) * q) → Y = a * q * (b + v - 1) →
      Z = v * ((1 - u) * q * b + (1 - p) * a * (v - 1)) → d = 1 - c₁ - c₂ - c₃ →
      0 < X → c₂ * (X + Z - Y) < d * Y → 0 < d * X + c₁ * (X + Z - Y) → d * Z + c₃ * (X + Z - Y) ≤ 0)

/-- **Three large coefficients: five conditions.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent, and
`X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh
point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. The coefficients `a, u` (of `X`) and `v`
(of `K` in `Y`) are at least `1`, the other three `b, p, q` are between `0` and `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face
`I Y Z`). If the solid is not locally Rupert for some lengths and angles, then all of the following hold. Each line is the failure of one
sufficient condition for being locally Rupert for all lengths and angles. With `K' = b c₃ - (v - 1) c₁` and `g = 1 - c₂`:
1. `q (b + v - u) < a (1 - p)`, by `SixVerticesWithChainOfLargeCoeffsLocally`;
2. the views `I` and `(0, -1, k)` for a suitable `k` (in the basis `I, J, K`);
3. if `p (1 - c₂ - c₃) < c₁ (a + u - q)`: three rows, at one view near the common line of two faces and twice at the view `X - Z`, where
   the tip is hidden;
4. if `c₁ (a + u - q) < p (1 - c₂ - c₃)` and `0 < K' a + (u - 1) b g`: the same three views, with the tip on the outline at `X - Z`. The
   condition says that `p (a - 1) (v - 1) < u b (1 - q)` and one inequality;
5. the view `J` and a view in the plane `K X Y`.

Not covered is the equality `p (1 - c₂ - c₃) = c₁ (a + u - q)` between the cases 3 and 4: neither of the two applies there, and this case is
open.

The hypotheses on the numbers and the five conditions hold, for instance, at `a, u = 11/10, 19/10`, `b, v = 1/2, 13/10`,
`p, q = 9/10, 3/5`, `c₁, c₂, c₃ = 1/10, 1/5, 1/10`. -/
def SixTipThreeLargeFiveOrLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → 1 ≤ v → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    q * (b + v - u) < a * (1 - p) ∧
    c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃) ∧
    (p * (1 - c₂ - c₃) < c₁ * (a + u - q) →
      c₂ * (p * (a + u - 1) * (b + v - 1)) ≤ (1 - c₁ - c₂ - c₃) * (u * b * (1 - q) - p * (a - 1) * (v - 1))) ∧
    (c₁ * (a + u - q) < p * (1 - c₂ - c₃) → 0 < (b * c₃ - (v - 1) * c₁) * a + (u - 1) * b * (1 - c₂) →
      p * (a - 1) * (v - 1) < u * b * (1 - q) ∧
      c₂ * (p * (b + v - 1) * (u * b * (1 - c₂) + (a - 1) * (b * c₃ - (v - 1) * c₁))) ≤
        (b * (1 - c₂) * (1 - c₁ - c₃) - c₂ * (b * c₃ - (v - 1) * c₁)) * (u * b * (1 - q) - p * (a - 1) * (v - 1))) ∧
    c₁ * (a + u - 1) * (b + v - 1) ≤ (b * (1 - c₂ - c₃) + (v - 1) * c₁) * (a * v + (1 - b) * (u - 1))

end TipAndTwoViews

end MinimalityExtra
