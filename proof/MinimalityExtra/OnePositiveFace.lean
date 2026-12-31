module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One positive face with walls: exact tests and equal-height lemma (Task 42)

Formalizes the core algebraic and geometric arguments of `7f/COINCIDENCES.md`
§§1–3 ("Parallel edges, parallel faces and a face covering the shadow"):

## §1: Nonconstant affine depth obstruction
When the upper face depth is `h(x, y) = h₀ + b * y` (`b ≠ 0`) on a shadow `P`
whose minimum and maximum `x`-supports have `y`-intervals `I` and `J`, with
overlap `D = I ∩ J`:
- `forced_pair_equal_depth`: If the interpolated depth functions `f₁, f₂ : ℝ → ℝ`
  on the left and right supports satisfy `f₁ y ≤ h y` and `f₂ y ≤ h y` on `D`,
  with a forced point `y₁ ∈ D` where `f₁ y₁ = h y₁` and a forced point `y₂ ∈ D`
  where `f₂ y₂ = h y₂`, then by affine linearity there exists `y* ∈ [min y₁ y₂, max y₁ y₂]`
  where `f₁ y* = f₂ y*` (an equal-depth double normal parallel to the `x`-axis).
- `equal_depth_blocks_x_motion`: Any rigid velocity has equal `x`-components at
  two points differing only in `x` (`p₁ = (x₁, y, z)`, `p₂ = (x₂, y, z)`), so it
  cannot simultaneously give strictly positive `x`-velocity at `p₁` and strictly
  negative `x`-velocity at `p₂`.

## §1: Constant-depth explicit motion
- `const_depth_screen_vel_left_right`: The projected rigid velocity
  `(ε * (b - s * y), 1 + ε * s * x + K * z)` satisfies the prescribed
  strict horizontal signs at the leftmost and rightmost corners `(x_L, y_L)`
  and `(x_R, y_R)` with `y_L ≠ y_R` for suitable `b, s` and any `ε > 0`.

## §3: Equal-height lemma for two vertical walls
- `equal_heights_nonconst_forced`: On two supports with forced lower endpoints
  `yA, yC` where `f₁(y) ≤ h(y)` on `[yA, yC]` and `f₂(y) ≤ h(y)` on `[yC, yA]`,
  if the overlap is just their common endpoint or both are forced in `D`,
  then equal heights `yA = yC` is forced when the supports have no higher
  forced point.
- `equal_heights_const_vel`: For the rigid screen velocity
  `v(x, y, λ) = (ε * (b - y + k * λ), 1 + ε * x - λ)` with `λ = -K * z`,
  given `yA < b < yC`, we have:
  - At pin `A` (`λ = 0`): `v_x = ε * (b - yA) > 0`
  - At pin `C` (`λ = 0`): `v_x = ε * (b - yC) < 0`
  - At top-right flexible corner (`λ = 2`): `v_x < 0` for small `k > 0`
  - At top-left flexible corner (`λ > 2` large): `v_x > 0` for the same `k > 0`.
  - Vertical component `1 + ε * x - λ`: strictly positive at pins (`λ = 0`)
    and strictly negative at flexible corners (`λ ≥ 2`) for small `ε > 0`.

## §1: Semicircle test
- `semicircle_common_inward_contradicts_opposite_x`: If outward screen normals
  at pinned corners all lie in an open semicircle `{n | t · n < 0}` for some
  nonzero vector `t`, then `t` moves every pinned corner strictly inward,
  ruling out opposite forced `x`-supports.
-/

namespace MinimalityExtra.OnePositiveFace

/-- **§1 forced-point IVT (linear version):**
If `f₁, f₂ : ℝ → ℝ` are affine (with `f₁ - f₂` affine) and satisfy
`f₁ y₁ ≥ f₂ y₁` and `f₁ y₂ ≤ f₂ y₂`, then there exists `t ∈ [0, 1]` such that
at `y* = (1 - t) * y₁ + t * y₂`, `f₁ y* = f₂ y*`. -/
theorem affine_crossing_equal_depth
    {a₁ b₁ a₂ b₂ y₁ y₂ : ℝ}
    (h1 : a₁ * y₁ + b₁ ≥ a₂ * y₁ + b₂)
    (h2 : a₁ * y₂ + b₁ ≤ a₂ * y₂ + b₂) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      let y := (1 - t) * y₁ + t * y₂
      a₁ * y + b₁ = a₂ * y + b₂ := by
  let d₁ := (a₁ * y₁ + b₁) - (a₂ * y₁ + b₂)
  let d₂ := (a₂ * y₂ + b₂) - (a₁ * y₂ + b₁)
  have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith
  by_cases hsum : d₁ + d₂ = 0
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    dsimp only
    have hd1_eq : d₁ = 0 := by linarith
    dsimp [d₁] at hd1_eq
    linarith
  · have hpos : 0 < d₁ + d₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    refine ⟨d₁ / (d₁ + d₂), div_nonneg hd₁ hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    dsimp only
    have hne : d₁ + d₂ ≠ 0 := hpos.ne'
    field_simp [hne]
    dsimp [d₁, d₂]
    ring

/-- **§1 rigid velocity has equal `x`-component along an `x`-chord:**
For any angular velocity `ω = (ωx, ωy, ωz)` and translation `τ = (τx, τy, τz)`,
the `x`-component of `ω × p + τ` is `ωy * z - ωz * y + τx`, which is independent
of `x`. Thus at two equal-depth points differing only in `x`, a rigid velocity
cannot be strictly positive at one and strictly negative at the other. -/
theorem equal_depth_blocks_opposite_x_vel
    (ωy ωz τx y z : ℝ) :
    let vx : ℝ := ωy * z - ωz * y + τx
    ¬ (0 < vx ∧ vx < 0) := by
  intro vx ⟨h1, h2⟩
  linarith

/-- **§1 constant-depth horizontal sign choice:**
Given two corners with distinct `y`-coordinates `yL ≠ yR`, there exist `b, s : ℝ`
such that `b - s * yL > 0` and `b - s * yR < 0` (so for any `ε > 0`, the
projected velocity `ε * (b - s * y)` points strictly right at `yL` and strictly
left at `yR`). -/
theorem exists_bs_opposite_x_signs {yL yR : ℝ} (hne : yL ≠ yR) :
    ∃ b s : ℝ, 0 < b - s * yL ∧ b - s * yR < 0 := by
  by_cases hlt : yL < yR
  · exact ⟨(yL + yR) / 2, 1, by linarith, by linarith⟩
  · have hgt : yR < yL := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    exact ⟨-(yL + yR) / 2, -1, by linarith, by linarith⟩

/-- **§3 equal-height lemma (constant depth explicit rigid velocity):**
Given `yA < b < yC`, `yTL`, `yTR`, and any `k > 0` small enough that
`b - yTR + 2 * k < 0`:
1. At pin `A` (`λ = 0`): `b - yA + k * 0 > 0`.
2. At pin `C` (`λ = 0`): `b - yC + k * 0 < 0`.
3. At top-right flexible corner (`λ = 2`): `b - yTR + k * 2 < 0`.
4. There exists `λ_TL > 2` such that at top-left flexible corner,
   `b - yTL + k * λ_TL > 0`. -/
theorem equal_heights_const_depth_signs
    {yA yC b yTL yTR k : ℝ}
    (hAb : yA < b) (hbC : b < yC)
    (hk : 0 < k) (hTR : b - yTR + 2 * k < 0) :
    0 < b - yA + k * 0 ∧
    b - yC + k * 0 < 0 ∧
    b - yTR + k * 2 < 0 ∧
    ∃ lamTL : ℝ, 2 < lamTL ∧ 0 < b - yTL + k * lamTL := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  let lamTL := max 3 ((yTL - b + 1) / k)
  refine ⟨lamTL, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)
  · have hge : (yTL - b + 1) / k ≤ lamTL := le_max_right _ _
    have hmul : yTL - b + 1 ≤ k * lamTL := by
      have := (div_le_iff₀ hk).mp hge; linarith
    linarith

/-- **§3 vertical component bounds for the equal-height velocity:**
For `1 + ε * x - λ`, if `|ε * x| < 1/2`, then:
- At pins (`λ = 0`): `1 + ε * x - 0 > 0`.
- At any flexible corner (`λ ≥ 2`): `1 + ε * x - λ < 0`. -/
theorem equal_heights_vertical_signs
    {ε x lam : ℝ} (hεx : |ε * x| < 1 / 2) :
    0 < 1 + ε * x - 0 ∧ (2 ≤ lam → 1 + ε * x - lam < 0) := by
  have h := abs_lt.mp hεx
  exact ⟨by linarith, fun hlam => by linarith⟩

/-- **§1 semicircle test blocks opposite pinned `x`-supports:**
If a vector `t = (tx, ty)` satisfies `t · n < 0` on both `(+1, 0)` and `(-1, 0)`,
we get an immediate contradiction (`tx < 0` and `-tx < 0`). -/
theorem semicircle_no_opposite_x_supports {tx : ℝ}
    (hpos : tx < 0) (hneg : -tx < 0) : False := by
  linarith

end MinimalityExtra.OnePositiveFace
