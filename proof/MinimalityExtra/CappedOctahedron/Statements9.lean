module

public import MinimalityExtra.CappedOctahedron.Statements7

/-!
# Capped octahedra: a long side of the base

Statements about octahedra with one capped face that go through their own base triangle. These passages are not local. The proofs are in
`OverItsBase` and `LongSide`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

/-- **A capped octahedron goes through its own base triangle.** Seven points: a tip `T`, a base `B 0`, `B 1`, `B 2`, and three points
`A i` with `A i - T = ∑ l, q i l • (B l - T)`. Take a side `B b B c` of the base and the third corner `B a`. Suppose that the
numbers `q i a` are between `0` and `1`, and that the foot `f` of the altitude from `B a` is on the side `B b B c`, that is, the two
angles of the base at `B b` and `B c` are not obtuse. Let `nu` be a unit normal of the plane `T B b B c`, and let `d` be a unit vector
perpendicular to `nu`. Suppose that along `d` all seven points are in an interval of length `E`, and let `W` be the distance of
`B a` from the plane `T B b B c`. If `E / |B b B c| + W / |B a f| < 1`, then the solid is Rupert. In short: the extent of the solid,
relative to the side, and the sine of the angle between the base and the face `T B b B c`, are together less than one.

The natural choice of `d` is the direction in the plane `T B b B c` perpendicular to the side. The indices `a`, `b`, `c` are
different, since otherwise the last inequality is false.

Why: All seven points are between the plane `T B b B c` and the parallel plane through `B a`, since `nu` takes the value `q i a`
times its value at `B a` on `A i`. So the shadow along the third direction is in a box `E × W`. The side and the altitude are two
perpendicular chords (`PerpendicularChordsAreRupert`). -/
def CappedOctahedronGoesThroughItsBase : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), (∀ i, A i - T = ∑ l, q i l • (B l - T)) →
    let V : Finset ℝ³ := insert T (univ.image B ∪ univ.image A)
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    ∀ a b c : Fin 3, (∀ i, 0 ≤ q i a ∧ q i a ≤ 1) →
    ∀ f ∈ segment ℝ (B b) (B c), ⟪B a - f, B c - B b⟫ = 0 →
    ∀ nu d : ℝ³, ‖nu‖ = 1 → ⟪nu, B b - T⟫ = 0 → ⟪nu, B c - T⟫ = 0 → ‖d‖ = 1 → ⟪nu, d⟫ = 0 →
    ∀ e₀ E : ℝ, (∀ v ∈ V, e₀ ≤ ⟪d, v⟫ ∧ ⟪d, v⟫ ≤ e₀ + E) →
    E * ‖B a - f‖ + |⟪nu, B a - T⟫| * ‖B c - B b‖ < ‖B c - B b‖ * ‖B a - f‖ →
    IsRupert V

/-- **A capped octahedron goes through its base along the longest side.** This is `CappedOctahedronGoesThroughItsBase` for a side
`B b B c` of the base that is at least as long as the two other sides. Then the foot of the altitude from `B a` is on this side,
so `f` only has to be the foot on the line of the side. -/
def CappedOctahedronGoesThroughItsBaseAlongTheLongestSide : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), (∀ i, A i - T = ∑ l, q i l • (B l - T)) →
    let V : Finset ℝ³ := insert T (univ.image B ∪ univ.image A)
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    ∀ a b c : Fin 3, (∀ i, 0 ≤ q i a ∧ q i a ≤ 1) →
    ‖B a - B b‖ ≤ ‖B c - B b‖ → ‖B a - B c‖ ≤ ‖B c - B b‖ →
    ∀ (f : ℝ³) (t : ℝ), f = B b + t • (B c - B b) → ⟪B a - f, B c - B b⟫ = 0 →
    ∀ nu d : ℝ³, ‖nu‖ = 1 → ⟪nu, B b - T⟫ = 0 → ⟪nu, B c - T⟫ = 0 → ‖d‖ = 1 → ⟪nu, d⟫ = 0 →
    ∀ e₀ E : ℝ, (∀ v ∈ V, e₀ ≤ ⟪d, v⟫ ∧ ⟪d, v⟫ ≤ e₀ + E) →
    E * ‖B a - f‖ + |⟪nu, B a - T⟫| * ‖B c - B b‖ < ‖B c - B b‖ * ‖B a - f‖ →
    IsRupert V

/-- **A capped octahedron goes through its base over one side.** Seven points: a tip `T`, a base `B 0`, `B 1`, `B 2`, and three points `A l` with
`A l - T = ∑ m, q l m • (B m - T)`. Let `T + u` be the foot of `T` on the plane of the base. Here `u = ∑ l, c l • (B l - T)` with `∑ l, c l = 1`. Let
`R l = ∑ m, q l m - 1`. So `A l` is `R l` times as far from the plane as `T`, on the other side. Choose a corner `B i` with `0 ≤ c i`, and suppose that
`c i * R l ≤ q l i ≤ 1` and `0 ≤ R l ≤ ρ` for all `l`. Let `f` be the foot of the altitude from `B i`, and suppose that it is on the side `B j B k`. Write
`W = ‖u‖` for the height of the tip, `h` for the altitude, `s` for the side, and `τ` for the distance of `T` from the line of the side, so
`τ ^ 2 = W ^ 2 + (c i * h) ^ 2`. If `W ^ 2 * (1 + ρ) + c i ^ 2 * h ^ 2` and `W ^ 2 * ρ + c i * h ^ 2` are less than `s * (τ - W)`, then the solid is Rupert.

No face is assumed, and the numbers `c l` are the barycentric coordinates of the foot of the tip. They need not be related to `q`.

Why: This is `CappedOctahedronGoesThroughItsBase`, where the direction `d` goes from `T` to the foot of `T` on the line of the side. Then all points are
known along `d`: The corners `B j` and `B k` are at `τ`, and the vertex `A l` is at `((1 + R l) * W ^ 2 + c i ^ 2 * h ^ 2 - c i * h ^ 2 * (q l i - c i * R l)) / τ`. -/
def CappedOctahedronGoesThroughItsBaseOverASide : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u : ℝ³), (∀ l, A l - T = ∑ m, q l m • (B m - T)) →
    ∑ l, c l = 1 → u = ∑ l, c l • (B l - T) → u ≠ 0 → (∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2) →
    let V : Finset ℝ³ := insert T (univ.image B ∪ univ.image A)
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 0 ≤ c i →
    ∀ ρ : ℝ, (∀ l, 0 ≤ ∑ m, q l m - 1 ∧ ∑ m, q l m - 1 ≤ ρ) → (∀ l, c i * (∑ m, q l m - 1) ≤ q l i ∧ q l i ≤ 1) →
    ∀ f ∈ segment ℝ (B j) (B k), ⟪B i - f, B k - B j⟫ = 0 →
    ∀ τ : ℝ, 0 ≤ τ → τ ^ 2 = ‖u‖ ^ 2 + c i ^ 2 * ‖B i - f‖ ^ 2 →
    ‖u‖ ^ 2 * (1 + ρ) + c i ^ 2 * ‖B i - f‖ ^ 2 < ‖B k - B j‖ * (τ - ‖u‖) →
    ‖u‖ ^ 2 * ρ + c i * ‖B i - f‖ ^ 2 < ‖B k - B j‖ * (τ - ‖u‖) →
    IsRupert V

end MinimalityExtra
