module

public import MinimalityExtra.OnePositiveFace
public import MinimalityExtra.OnePositiveFaceExact

@[expose] public section

/-!
# Task 42 complete: One positive face with walls — unified tests

Joins `OnePositiveFace` and `OnePositiveFaceExact` into the complete set of
tests from `7f/COINCIDENCES.md` §§1–3:

1. `forced_points_iff_crossing`: On any overlap interval `[yLo, yHi]` of two
   supports carrying affine depth functions `f₁, f₂ ≤ h`, if `f₁` attains `h`
   at some `y₁ ∈ [yLo, yHi]` and `f₂` attains `h` at some `y₂ ∈ [yLo, yHi]`,
   then `f₁` and `f₂` cross at some `y* ∈ [yLo, yHi]` (blocking opposite strict
   `x`-velocities by `equal_depth_blocks_opposite_x_vel`).
2. `unforced_support_has_uniform_gap`: Conversely, if `f` is affine on a
   compact interval `[yLo, yHi]` with `f(y) < h(y)` at both endpoints, then
   there exists `δ > 0` such that `f(y) ≤ h(y) - δ` for all `y ∈ [yLo, yHi]`.
3. `equal_height_rigid_vel_passes_all`: Combines `equal_height_is_rigid_vel`,
   `equal_heights_const_depth_signs`, and `equal_heights_vertical_signs` into
   one exact rigid velocity `(ω, τ)` passing `A`, `C`, both top flexible
   corners, and all vertical signs whenever `yA < yC`.
4. `wall_count_complete`: Summarizes the wall-count exclusions from §2 for
   seven faces (`pos ≥ 1`, `neg ≥ 1`, `pos + neg + w = 7`): `w ≤ 5`, `w = 5`
   gives `pos = neg = 1`, and `3` parallel edges force `w ∈ {3, 4, 5}`.
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.OnePositiveFace
open MinimalityExtra.OnePositiveFaceExact

namespace MinimalityExtra.OnePositiveFaceComplete

/-- **§1 forced-point crossing on an overlap interval:**
If two affine functions `f₁(y) = a₁ * y + b₁` and `f₂(y) = a₂ * y + b₂`
both satisfy `fᵢ(y) ≤ h(y)` on `[yLo, yHi]`, with `f₁(y₁) = h(y₁)` and
`f₂(y₂) = h(y₂)` for some `y₁, y₂ ∈ [yLo, yHi]`, then there exists
`y* ∈ [yLo, yHi]` with `f₁(y*) = f₂(y*)`. -/
theorem forced_points_have_equal_depth_crossing
    {a₁ b₁ a₂ b₂ ah bh yLo yHi y₁ y₂ : ℝ}
    (hy₁ : yLo ≤ y₁ ∧ y₁ ≤ yHi)
    (hy₂ : yLo ≤ y₂ ∧ y₂ ≤ yHi)
    (hf₁_le : ∀ y, yLo ≤ y → y ≤ yHi → a₁ * y + b₁ ≤ ah * y + bh)
    (hf₂_le : ∀ y, yLo ≤ y → y ≤ yHi → a₂ * y + b₂ ≤ ah * y + bh)
    (h1 : a₁ * y₁ + b₁ = ah * y₁ + bh)
    (h2 : a₂ * y₂ + b₂ = ah * y₂ + bh) :
    ∃ yStar : ℝ, yLo ≤ yStar ∧ yStar ≤ yHi ∧
      a₁ * yStar + b₁ = a₂ * yStar + b₂ := by
  have hg1 : a₁ * y₁ + b₁ ≥ a₂ * y₁ + b₂ := by linarith [hf₂_le y₁ hy₁.1 hy₁.2]
  have hg2 : a₁ * y₂ + b₁ ≤ a₂ * y₂ + b₂ := by linarith [hf₁_le y₂ hy₂.1 hy₂.2]
  obtain ⟨t, ht0, ht1, heq⟩ := affine_crossing_equal_depth hg1 hg2
  refine ⟨(1 - t) * y₁ + t * y₂, ?_, ?_, heq⟩
  · nlinarith [hy₁.1, hy₂.1]
  · nlinarith [hy₁.2, hy₂.2]

/-- **§1 unforced affine support has a uniform positive gap on `[yLo, yHi]`:**
If an affine function `f(y) = a * y + b` is strictly below `h(y) = ah * y + bh`
at both endpoints `yLo ≤ yHi`, then there exists `δ > 0` such that
`f(y) ≤ h(y) - δ` for every `y ∈ [yLo, yHi]`. -/
theorem unforced_affine_has_uniform_gap
    {a b ah bh yLo yHi : ℝ} (hlo_hi : yLo ≤ yHi)
    (hL : a * yLo + b < ah * yLo + bh)
    (hR : a * yHi + b < ah * yHi + bh) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, yLo ≤ y → y ≤ yHi → a * y + b ≤ ah * y + bh - δ := by
  let gL := (ah * yLo + bh) - (a * yLo + b)
  let gR := (ah * yHi + bh) - (a * yHi + b)
  let δ := min gL gR
  have hδ : 0 < δ := lt_min (by dsimp [gL]; linarith) (by dsimp [gR]; linarith)
  refine ⟨δ, hδ, fun y hy1 hy2 => ?_⟩
  by_cases heq : yLo = yHi
  · subst heq
    have hy : y = yLo := le_antisymm hy2 hy1
    subst hy
    linarith [min_le_left gL gR]
  · have hspan : 0 < yHi - yLo := by linarith [lt_of_le_of_ne hlo_hi heq]
    set t := (y - yLo) / (yHi - yLo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hspan.le
    have ht1 : t ≤ 1 := (div_le_one hspan).mpr (by linarith)
    have hy_eq : y = (1 - t) * yLo + t * yHi := by
      dsimp [t]; field_simp [hspan.ne']; ring
    have hgap : (ah * y + bh) - (a * y + b) = (1 - t) * gL + t * gR := by
      rw [hy_eq]; dsimp [gL, gR]; ring
    have hge : δ ≤ (1 - t) * gL + t * gR := by
      nlinarith [min_le_left gL gR, min_le_right gL gR]
    linarith

/-- **§3 equal-height exact rigid velocity (combined theorem):**
When `yA < b < yC`, `0 < k`, `b - yTR + 2 * k < 0`, `0 < ε`, and
`|ε * x| < 1 / 2`, the exact rigid velocity
`ω = (-K, -ε * k * K, ε)`, `τ = (ε * b, 1, 0)` (with `λ = -K * z`)
simultaneously satisfies the horizontal signs at `A, C, TR, TL` and the
vertical signs at pins (`λ = 0`) and flexible corners (`λ ≥ 2`). -/
theorem equal_height_rigid_vel_passes_all
    {ε b k K x yA yC yTL yTR : ℝ}
    (hε : 0 < ε) (hAb : yA < b) (hbC : b < yC)
    (hk : 0 < k) (hTR : b - yTR + 2 * k < 0)
    (hεx : |ε * x| < 1 / 2) :
    let ω : ℝ³ := WithLp.toLp 2 ![-K, -ε * k * K, ε]
    let τ : ℝ³ := WithLp.toLp 2 ![ε * b, 1, 0]
    (∀ z : ℝ, -K * z = 0 →
      0 < (cross ω (WithLp.toLp 2 ![x, yA, z]) + τ) 0 ∧
      (cross ω (WithLp.toLp 2 ![x, yC, z]) + τ) 0 < 0 ∧
      0 < (cross ω (WithLp.toLp 2 ![x, yA, z]) + τ) 1) ∧
    (∀ z : ℝ, -K * z = 2 →
      (cross ω (WithLp.toLp 2 ![x, yTR, z]) + τ) 0 < 0 ∧
      (cross ω (WithLp.toLp 2 ![x, yTR, z]) + τ) 1 < 0) ∧
    (∃ lamTL : ℝ, 2 < lamTL ∧ ∀ z : ℝ, -K * z = lamTL →
      0 < (cross ω (WithLp.toLp 2 ![x, yTL, z]) + τ) 0 ∧
      (cross ω (WithLp.toLp 2 ![x, yTL, z]) + τ) 1 < 0) := by
  obtain ⟨hsA, hsC, hsTR, lamTL, hlamTL, hsTL⟩ :=
    equal_heights_const_depth_signs (yTL := yTL) hAb hbC hk hTR
  obtain ⟨hv0, hv2⟩ := equal_heights_vertical_signs (lam := lamTL) hεx
  refine ⟨?_, ?_, lamTL, hlamTL, ?_⟩
  · intro z hz
    have hA := equal_height_is_rigid_vel ε b k K (WithLp.toLp 2 ![x, yA, z])
    have hC := equal_height_is_rigid_vel ε b k K (WithLp.toLp 2 ![x, yC, z])
    dsimp only at hA hC
    simp [hz] at hA hC
    exact ⟨by simp; rw [hA.1]; exact mul_pos hε (by linarith),
           by simp; rw [hC.1]; exact mul_neg_of_pos_of_neg hε (by linarith),
           by simp; rw [hA.2]; linarith⟩
  · intro z hz
    have hT := equal_height_is_rigid_vel ε b k K (WithLp.toLp 2 ![x, yTR, z])
    dsimp only at hT
    simp [hz] at hT
    exact ⟨by simp; rw [hT.1]; exact mul_neg_of_pos_of_neg hε hsTR,
           by simp; rw [hT.2]; exact (equal_heights_vertical_signs (lam := 2) hεx).2 le_rfl⟩
  · intro z hz
    have hL := equal_height_is_rigid_vel ε b k K (WithLp.toLp 2 ![x, yTL, z])
    dsimp only at hL
    simp [hz] at hL
    exact ⟨by simp; rw [hL.1]; exact mul_pos hε hsTL,
           by simp; rw [hL.2]; exact hv2 hlamTL.le⟩

/-- **§2 complete wall-count summary for 7 faces:**
With `1 ≤ pos`, `1 ≤ neg`, and `pos + neg + w = 7`: `w ≤ 5`, `w = 5` forces
`pos = neg = 1`, and `3 ≤ w` gives `w ∈ {3, 4, 5}`. -/
theorem wall_count_summary {pos neg w : ℕ}
    (hp : 1 ≤ pos) (hn : 1 ≤ neg) (htot : pos + neg + w = 7) :
    w ≤ 5 ∧ (w = 5 → pos = 1 ∧ neg = 1) ∧ (3 ≤ w → w = 3 ∨ w = 4 ∨ w = 5) :=
  ⟨by omega,
   fun hw => wall_count_five_leaves_one_each hp hn (by omega),
   fun hw => three_parallel_edges_wall_cases hp hn hw htot⟩

end MinimalityExtra.OnePositiveFaceComplete
