module

public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 14

A solid is Rupert if two perpendicular widths of one of its shadows fit into a triangle of the solid. For an octahedron with one capped face this gives a
test for each side of the base and each slope of the picture, without a bound for the coordinates of the three vertices of the cap. These passages are not
local. The proofs are in `AlongASide`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-- **A solid is Rupert if two perpendicular widths of one of its shadows fit into a triangle of the solid.** Let `P`, `Q`, `Y` be three points of the solid,
and let the foot `f` of the altitude from `Y` be on the side `P Q`. Look at the solid on a screen with the axes `e 0` and `e 1`, and suppose that the shadow
has at most the width `E` in the direction `e 0` and at most the width `w` in the direction `e 1`. If `E / |P Q| + w / |Y f| < 1`, then the solid is Rupert.

Nothing else is assumed: `V` is any finite set of points, also in a plane, and the points `P`, `Q`, `Y` need not be vertices. This is
`TriangleHoldsBoxAroundShadowIsRupert` without the condition that the hull has inner points, and with the altitude in place of the area.

Why: The rectangle with the sides `E` and `w` fits into the triangle, with the side `E` on `P Q`, and it does not reach the third side. -/
def TriangleHoldsTwoWidthsOfShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 2 → ℝ³) (P Q Y : ℝ³), Orthonormal ℝ e → P ∈ convexHull ℝ (V : Set ℝ³) → Q ∈ convexHull ℝ (V : Set ℝ³) →
    Y ∈ convexHull ℝ (V : Set ℝ³) → ∀ f ∈ segment ℝ P Q, ⟪Y - f, Q - P⟫ = 0 →
    ∀ E w : ℝ, (∀ v ∈ V, ∀ v' ∈ V, ⟪e 0, v - v'⟫ ≤ E ∧ ⟪e 1, v - v'⟫ ≤ w) →
    E * ‖Y - f‖ + w * ‖Q - P‖ < ‖Q - P‖ * ‖Y - f‖ → IsRupert V

/-- **A capped octahedron goes through its base triangle, seen along a side of the base.** Seven points: a tip `T`, a base `B 0`, `B 1`, `B 2`, and three
points `A l` with `A l - T = ∑ m, q l m • (B m - T)`. Let `T + u` be the foot of `T` on the plane of the base, with `u = ∑ l, d l • (B l - T)` and
`∑ l, d l = 1`, and let `W = ‖u‖` be the height of the tip. Take a corner `B i` of the base, and suppose that the foot `f` of the altitude `h` from `B i` is on
the side `B j B k` of length `s`.

Look along this side. Each of the seven points has two coordinates: its distance `ν` from the side, parallel to the base and in units of `h`, and its height
`z` over `T` in units of `W`. They are `d i`, `0` for `T`; `1`, `1` for `B i`; `0`, `1` for `B j` and `B k`; and `q l i - d i * (∑ m, q l m - 1)`, `∑ m, q l m` for
`A l`. Let `a` be any number, the slope of the picture, and let `τ ^ 2 = W ^ 2 + (a * h) ^ 2`. Suppose that `a * h ^ 2 * ν - W ^ 2 * z` differs by at most `E` between
two of the points, and `ν + a * z` by at most `w`. If `E + s * W * w < s * τ`, then the solid is Rupert.

No face is assumed, and there is no bound for the numbers `q l m` and `d l`. The indices `i`, `j`, `k` are different, since otherwise the last inequality is
false. With `a = d i` the two functions measure the distances along and from the face `T B j B k`, and `ν + a * z` is `q l i + d i` at `A l`.

Why: The two functions are the coordinates of the shadow along `B j B k` on a turned screen, up to the factors `1 / τ` and `h * W / τ`. So the two widths of the
shadow fit into the base triangle (`TriangleHoldsTwoWidthsOfShadowIsRupert`). -/
def CappedOctahedronGoesThroughItsBaseAlongASide : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (u : ℝ³), (∀ l, A l - T = ∑ m, q l m • (B m - T)) →
    ∑ l, d l = 1 → u = ∑ l, d l • (B l - T) → u ≠ 0 → (∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2) →
    ∀ i j k : Fin 3, ∀ f ∈ segment ℝ (B j) (B k), ⟪B i - f, B k - B j⟫ = 0 →
    let ν : Fin 6 → ℝ := ![d i, 1, 0, q 0 i - d i * (∑ m, q 0 m - 1), q 1 i - d i * (∑ m, q 1 m - 1), q 2 i - d i * (∑ m, q 2 m - 1)]
    let z : Fin 6 → ℝ := ![0, 1, 1, ∑ m, q 0 m, ∑ m, q 1 m, ∑ m, q 2 m]
    ∀ a E w τ : ℝ, 0 ≤ τ → τ ^ 2 = ‖u‖ ^ 2 + a ^ 2 * ‖B i - f‖ ^ 2 →
    (∀ v v', a * ‖B i - f‖ ^ 2 * (ν v - ν v') - ‖u‖ ^ 2 * (z v - z v') ≤ E ∧ ν v - ν v' + a * (z v - z v') ≤ w) →
    E + ‖B k - B j‖ * ‖u‖ * w < ‖B k - B j‖ * τ →
    IsRupert (insert T (univ.image B ∪ univ.image A))

end MinimalityExtra
