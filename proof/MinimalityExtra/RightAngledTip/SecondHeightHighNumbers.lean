module

public import Mathlib

/-!
# The second product of the view from `x k` to `x (3 + j)`, for `1 - d < t y`, and for `1 / 2 < d`: the numbers

The letters are those of `SecondHeightFirstBound`: `a = 1 - x`, `X = x + y - 1`, `f = e / Y`, `H = h / (h + Z)`, `n = 1 - d`, `J = s + h - 1`, and `K = t y`.
There is a number `M` with `n ≤ M ≤ y ≤ 2 M` and `M ≤ K`. It is `n` for `d ≤ 1 / 2`, and the smaller one of `y` and `1 / 2` for `1 / 2 < d`.

- `high_numbers_low`, `high_numbers_half`, `high_numbers_one`: the inequality that follows from a failure of this inequality has no solution. The three cases are `d ≤ 1 / 2`; `1 / 2 ≤ d` and `y ≤ 1 / 2`; `1 / 2 ≤ d` and `1 / 2 ≤ y`.

The way of the proof. The views `S2` and `P01` give a lower bound for `(1 - H) J`, linear in `K - M` (`high_height`). The bounds for `f` and `H` are replaced by those at `K = M`, and the error is at most linear in `K - M` (`high_f`). So the inequality is one at `K = M` (the base) and one for the coefficient of `K - M` (the slope), see `high_core`. Both are inequalities in at most two letters.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-! ## Inequalities in two letters -/

theorem high_one {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 1 / 8 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 ≤ -324 * d ^ 5 * f ^ 3 + 324 * d ^ 5 * f + 432 * d ^ 4 * f ^ 4 + 1476 * d ^ 4 * f ^ 3 + 360 * d ^ 4 * f ^ 2 - 540 * d ^ 4 * f - 720 * d ^ 3 * f ^ 4 - 1512 * d ^ 3 * f ^ 3 - 336 * d ^ 3 * f ^ 2 - 180 * d ^ 3 * f + 12 * d ^ 3 + 216 * d ^ 2 * f ^ 4 + 96 * d ^ 2 * f ^ 3 + 88 * d ^ 2 * f ^ 2 + 564 * d ^ 2 * f - 28 * d ^ 2 + 72 * d * f ^ 4 + 267 * d * f ^ 3 - 152 * d * f ^ 2 - 197 * d * f + 10 * d - 19 * f ^ 3 - 18 * f ^ 2 + 39 * f - 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 8 * f - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have f2 : 0 ≤ f := by linarith
  have k0 : 0 ≤ g ^ 2 * v := by positivity
  have k1 : 0 ≤ d ^ 3 * u := by positivity
  have k2 : 0 ≤ g ^ 3 * v := by positivity
  have k3 : 0 ≤ d ^ 2 * g ^ 2 * v := by positivity
  have k4 : 0 ≤ d * g ^ 4 := by positivity
  have k5 : 0 ≤ u ^ 3 * g * v := by positivity
  have k6 : 0 ≤ u ^ 2 * g ^ 2 * v := by positivity
  have k7 : 0 ≤ u * g ^ 2 * v ^ 2 := by positivity
  have k8 : 0 ≤ d ^ 3 * u * g * v := by positivity
  have k9 : 0 ≤ d ^ 2 * u ^ 2 * g ^ 3 := by positivity
  have k10 : 0 ≤ d ^ 2 * u * g ^ 4 := by positivity
  have k11 : 0 ≤ d ^ 2 * u ^ 2 * g ^ 4 := by positivity
  have k12 : 0 ≤ g * v * (4 * d - 1) ^ 2 := by positivity
  have k13 : 0 ≤ d * v ^ 2 * (4 * d - 1) ^ 2 := by positivity
  have k14 : 0 ≤ d ^ 2 * u * g ^ 3 * (4 * d - 1) ^ 2 := by positivity
  have k15 : 0 ≤ v * (3 * d - 1) ^ 2 := by positivity
  have k16 : 0 ≤ g * v * (3 * d - 1) ^ 2 := by positivity
  have k17 : 0 ≤ d * g * (5 * f - 2) ^ 2 := by positivity
  have k18 : 0 ≤ d * u * g * (5 * f - 2) ^ 2 := by positivity
  have k19 : 0 ≤ d * g ^ 2 * (5 * f - 2) ^ 2 := by positivity
  have k20 : 0 ≤ d ^ 2 * u * g * (5 * f - 2) ^ 2 := by positivity
  have k21 : 0 ≤ d * u * (2 * f - 1) ^ 2 := by positivity
  have k22 : 0 ≤ d * g * (2 * f - 1) ^ 2 := by positivity
  have k23 : 0 ≤ d ^ 2 * u ^ 2 * (2 * f - 1) ^ 2 := by positivity
  have k24 : 0 ≤ d ^ 4 * v * (2 * f - 1) ^ 2 := by positivity
  have k25 : 0 ≤ d ^ 2 * u ^ 3 * (2 * f - 1) ^ 2 := by positivity
  have k26 : 0 ≤ g * v * (10 * d * f + 10 * d + 10 * f - 9) ^ 2 := by positivity
  have k27 : 0 ≤ d ^ 3 * (10 * d * f + 10 * d + 10 * f - 9) ^ 2 := by positivity
  subst hu hg hv
  linarith

theorem high_two {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) :
    0 < (1 + 3 / 2 * d * (1 - 2 * d)) * (1 - 1 / 8) - (1 + 3 / 2 * d * (1 - 2 * d)) ^ 2 / 4 + 3 / 32 * (1 - d) ^ 2 - (1 - d) / 2 - (1 - d) * d - 3 / 2 * d * (1 - 2 * d) * (1 - d) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  have k0 : 0 ≤ d ^ 2 := by positivity
  have k1 : 0 ≤ d ^ 3 * u := by positivity
  have k2 : 0 ≤ (4 * d - 1) ^ 2 := by positivity
  have k3 : 0 ≤ u * (4 * d - 1) ^ 2 := by positivity
  have k4 : 0 ≤ u * (3 * d - 1) ^ 2 := by positivity
  subst hu
  linarith

theorem high_three {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) :
    0 < ((1 + d) / 2 + 3 / 2 * d * (1 - 2 * d)) * (1 - d / 8) - ((1 + d) / 2 + 3 / 2 * d * (1 - 2 * d)) ^ 2 / 4 - (1 + d) / 2 * (1 - d) / 2 - (1 - d) * d - 3 / 2 * d * (1 - 2 * d) * (1 - d) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  have k0 : 0 ≤ d ^ 2 := by positivity
  have k1 : 0 ≤ u ^ 2 := by positivity
  have k2 : 0 ≤ u ^ 3 := by positivity
  have k3 : 0 ≤ d ^ 3 * u := by positivity
  have k4 : 0 ≤ (4 * d - 1) ^ 2 := by positivity
  subst hu
  linarith

theorem high_four {d p : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (dp : d ≤ p) (p1 : p ≤ 1) :
    0 < (1 + d) * ((1 + p) / 2 - ((1 + p) / 2) ^ 2 / 4 - (1 - d) * d) - (1 - d) * ((1 + p) / 2 * p - 3 / 4 * (p - d) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = p - d := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - p := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ g := by positivity
  have k1 : 0 ≤ v := by positivity
  have k2 : 0 ≤ u * v := by positivity
  have k3 : 0 ≤ v ^ 2 := by positivity
  have k4 : 0 ≤ d ^ 3 := by positivity
  have k5 : 0 ≤ d ^ 2 * g := by positivity
  have k6 : 0 ≤ d * u * v := by positivity
  have k7 : 0 ≤ u ^ 2 * g := by positivity
  have k8 : 0 ≤ u * g ^ 2 := by positivity
  subst hu hg hv
  linarith

theorem high_five {d y : ℝ} (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) (y1 : y ≤ 1) :
    0 < (d * (y + (1 - d)) + y * (1 - d)) / 2 - (1 - y + 9 / 64) * (y * (y + (1 - d))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - y := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = d + y - 1 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ v := by positivity
  have k1 : 0 ≤ u ^ 2 := by positivity
  have k2 : 0 ≤ u * v := by positivity
  have k3 : 0 ≤ v ^ 2 := by positivity
  have k4 : 0 ≤ (4 * y - 3) ^ 2 := by positivity
  have k5 : 0 ≤ u * (4 * y - 3) ^ 2 := by positivity
  have k6 : 0 ≤ v * (4 * y - 3) ^ 2 := by positivity
  have k7 : 0 ≤ (10 * d - 3) ^ 2 := by positivity
  subst hu hg hv
  linarith

theorem high_six {d y : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) (y1 : y ≤ 1) :
    0 < (d * (y + (1 - d)) + y * (1 - d) - (1 - y) * (y * (y + (1 - d)))) * (y * (y + d) + 2 * d * (1 - d)) - y ^ 2 * (y + (1 - d)) * (17 / 64 + 3 * d - 15 / 4 * d ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - y := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = d + y - 1 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ v := by positivity
  have k1 : 0 ≤ v ^ 2 := by positivity
  have k2 : 0 ≤ d ^ 3 := by positivity
  have k3 : 0 ≤ d * g ^ 2 := by positivity
  have k4 : 0 ≤ d * v ^ 2 := by positivity
  have k5 : 0 ≤ d ^ 3 * u := by positivity
  have k6 : 0 ≤ d * u * g ^ 2 := by positivity
  have k7 : 0 ≤ d * u * v ^ 2 := by positivity
  have k8 : 0 ≤ g ^ 4 := by positivity
  have k9 : 0 ≤ d * u * g ^ 3 := by positivity
  have k10 : 0 ≤ u ^ 2 * (4 * d - 1) ^ 2 := by positivity
  have k11 : 0 ≤ u * (4 * y - 3) ^ 2 := by positivity
  have k12 : 0 ≤ v * (4 * y - 3) ^ 2 := by positivity
  have k13 : 0 ≤ u ^ 2 * (4 * y - 3) ^ 2 := by positivity
  have k14 : 0 ≤ g ^ 2 * (4 * y - 3) ^ 2 := by positivity
  have k15 : 0 ≤ v ^ 2 * (4 * y - 3) ^ 2 := by positivity
  have k16 : 0 ≤ u ^ 3 * (4 * y - 3) ^ 2 := by positivity
  have k17 : 0 ≤ u * g ^ 2 * (4 * y - 3) ^ 2 := by positivity
  have k18 : 0 ≤ g ^ 2 * v * (4 * y - 3) ^ 2 := by positivity
  subst hu hg hv
  linarith
theorem high_seven {y : ℝ} (y0 : 1 / 2 ≤ y) (y1 : y ≤ 1) : 0 < (4 * y + 1 - 2 * y * (1 - y) * (2 * y + 1)) * (y ^ 2 + y / 2 + 1 / 2) - 2 * y ^ 2 * (2 * y + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, y = 1 / 2 + u := ⟨y - 1 / 2, by ring⟩
  have u0 : 0 ≤ u := by linarith
  have k : 0 ≤ u ^ 2 * (1 - u) := mul_nonneg (sq_nonneg u) (by linarith)
  have k1 : 0 ≤ u ^ 3 := by positivity
  have k2 : 0 ≤ u ^ 4 := by positivity
  have k3 : 0 ≤ u ^ 5 := by positivity
  subst hu
  nlinarith [sq_nonneg (u - 1 / 4)]

theorem high_eight {d y : ℝ} (d0 : 1 / 2 ≤ d) (y0 : 1 / 2 ≤ y) :
    0 < (1 + 2 * y) / 4 * (y ^ 2 + y * d + d / 2) * ((y + d) * (y + 1 / 2)) * ((y + d) * (y + 1 / 2) + 3 * y ^ 2)
      - y / 2 * (d * ((y + d) * (y + 1 / 2) + 3 * y ^ 2) + (y + d) * (y + 1 / 2) / 3) * ((y + d) * (y + 1 / 2)) - y ^ 2 * (y ^ 2 + y * d + d / 2) * ((y + d) * (y + 1 / 2) + 3 * y ^ 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, y = 1 / 2 + u := ⟨y - 1 / 2, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, d = 1 / 2 + v := ⟨d - 1 / 2, by ring⟩
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  ring_nf
  positivity

/-! ## The height -/

/-- A quadratic polynomial in `a` for the end `ρ = n`. -/
theorem high_cubic {n y a B : ℝ} (n0 : 1 / 2 ≤ n) (n1 : n ≤ 1) (B0 : 0 ≤ B) (Bn : B ≤ 1 - n) (hy : y = n + B) (y1 : y ≤ 1) (a0 : 0 ≤ a) (ad : a ≤ 1 - n) :
    0 ≤ y ^ 2 * n * B + a * (n ^ 2 * (1 - n) - B * (n * (1 + y) + B)) + a ^ 2 * ((1 - n + B) * (2 * n + B) + y * (n + 1)) - a ^ 3 * (2 * n + B) := by
  have y0 : 1 / 2 ≤ y := by linarith
  have i1 : 0 ≤ a ^ 2 * (2 * n + B) * (1 - n - a) := mul_nonneg (by positivity) (by linarith)
  have i2 : 0 ≤ a * (n ^ 2 * (1 - n)) := mul_nonneg a0 (mul_nonneg (by positivity) (by linarith))
  have i3 : 0 ≤ a ^ 2 * (n * B) := by positivity
  have j1 : (n * (1 + y) + B) ^ 2 ≤ n * y * 9 := by
    have : n * (1 + y) + B ≤ n * 3 := by nlinarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ n * (1 + y) + B) this 2
    nlinarith [mul_nonneg (by linarith : 0 ≤ n) B0]
  have j2 : B * 9 ≤ 4 * y ^ 2 * (1 + y) := by nlinarith [sq_nonneg (y - 3 / 4), mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ y - 1 / 2)]
  have j3 : B * (B * (n * (1 + y) + B) ^ 2) ≤ B * (4 * y ^ 3 * n * (1 + y)) := by
    refine mul_le_mul_of_nonneg_left ?_ B0
    have := mul_le_mul_of_nonneg_left j1 B0
    have := mul_le_mul_of_nonneg_left j2 (by positivity : 0 ≤ n * y)
    linarith
  have q : 0 ≤ y ^ 2 * n * B - a * (B * (n * (1 + y) + B)) + a ^ 2 * (y * (1 + y)) := by
    refine nonneg_of_mul_nonneg_right (a := 4 * (y * (1 + y))) ?_ (by positivity)
    linarith [sq_nonneg (2 * (y * (1 + y)) * a - B * (n * (1 + y) + B))]
  subst hy
  linarith

/-- The end `ρ = n` for `M = n`. -/
theorem high_end {d n y a X H : ℝ} (n0 : 1 / 2 ≤ n) (n1 : n ≤ 1) (hd : d = 1 - n) (ny : n ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a) (ad : a ≤ d) (hX : X = y - a) (X0 : 0 < X) (H0 : 0 ≤ H)
    (one : H * (X + d) * (y + n) ≤ X * y) : 0 ≤ n * H * (y - n) + a * (n + a) - a * H * (n + 1) := by
  rcases le_total (a * (n + 1)) (n * (y - n)) with c | c
  · have := mul_nonneg H0 (sub_nonneg.2 c)
    have : 0 ≤ a * (n + a) := by positivity
    linarith
  have D0 : 0 < (X + d) * (y + n) := mul_pos (by linarith) (by linarith)
  refine nonneg_of_mul_nonneg_left (b := (X + d) * (y + n)) ?_ D0
  have k := high_cubic (a := a) (y := y) (B := y - n) n0 n1 (by linarith) (by linarith) (by ring) y1 a0 (by linarith)
  have i := mul_le_mul_of_nonneg_right one (sub_nonneg.2 c)
  subst hX hd
  linarith

/-- The two ends in `ρ` for `1 / 2 ≤ d`. Between them the expression is concave in `n`, so `n = 0` and `n = M` are enough. -/
theorem high_end_half {d n M y a X H : ℝ} (d0 : 1 / 2 ≤ d) (n0 : 0 ≤ n) (nM : n ≤ M) (M0 : 0 < M) (hM : M = y ∧ y ≤ 1 / 2 ∨ M = 1 / 2 ∧ 1 / 2 ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a) (hX : X = y - a) (X0 : 0 < X)
    (H0 : 0 ≤ H) (one : H * (X + d) * (y + M) ≤ X * y) : 0 ≤ (M - n) * (y - H) + n * H * (y - n) + a * (n + a) - a * H * (n + 1) := by
  have y0 : 0 < y := by linarith
  have one' : H * (X + 1 / 2) * (y + M) ≤ X * y := by linarith [mul_nonneg (mul_nonneg H0 (sub_nonneg.2 d0)) (by linarith : 0 ≤ y + M)]
  have ends : 0 ≤ M * (y - H) + a ^ 2 - a * H ∧ 0 ≤ M * H * (y - M) + a * (M + a) - a * H * (M + 1) := by
    rcases hM with ⟨rfl, c⟩ | ⟨rfl, c⟩
    · have i1 : H * (2 * X + 1) ≤ X := le_of_mul_le_mul_right (by linarith : H * (2 * X + 1) * M ≤ X * M) y0
      have i2 : H ≤ X := by linarith [mul_nonneg H0 X0.le]
      have i3 : H * (M + 1) ≤ M := by
        have : H * (2 * M + 1) ≤ M := by nlinarith
        linarith [mul_nonneg H0 y0.le]
      constructor
      · have := mul_le_mul_of_nonneg_right i2 (by linarith : 0 ≤ M + a)
        rw [hX] at this
        linarith [sq_nonneg a]
      · have := mul_le_mul_of_nonneg_left i3 a0
        linarith [sq_nonneg a]
    · have i1 : H * (y + 1 / 2) ^ 2 ≤ y ^ 2 := by
        refine le_of_mul_le_mul_left (a := X + 1 / 2) ?_ (by linarith)
        have := mul_le_mul_of_nonneg_right one' (by linarith : 0 ≤ y + 1 / 2)
        have := mul_nonneg y0.le (by linarith : 0 ≤ y - X)
        linarith
      have i2 : H ≤ y / 2 := by
        refine le_of_mul_le_mul_right (a := (y + 1 / 2) ^ 2) (i1.trans ?_) (by positivity)
        linarith [mul_nonneg y0.le (sq_nonneg (y - 1 / 2))]
      constructor
      · have i3 : H * H ≤ y / 2 * 1 := mul_le_mul i2 (by linarith) H0 (by linarith)
        linarith [sq_nonneg (a - H / 2)]
      · rcases le_total a (1 / 2) with c' | c'
        · have := high_end (d := 1 / 2) (n := 1 / 2) le_rfl (by norm_num) (by norm_num) c y1 a0 c' hX X0 H0 one'
          linarith
        · have := mul_nonneg a0 (by linarith : 0 ≤ a + 1 / 2 - 3 / 2 * H)
          have := mul_nonneg H0 (by linarith : 0 ≤ y - 1 / 2)
          linarith
  refine nonneg_of_mul_nonneg_right (a := M) ?_ M0
  have j1 := mul_nonneg (sub_nonneg.2 nM) ends.1
  have j2 := mul_nonneg n0 ends.2
  have j3 := mul_nonneg (mul_nonneg M0.le H0) (mul_nonneg n0 (sub_nonneg.2 nM))
  linarith

/-- The end `ρ = 0`. -/
theorem high_start {d M y a X H : ℝ} (M0 : 0 < M) (My : M ≤ y) (yM : y ≤ 2 * M) (a0 : 0 ≤ a) (hX : X = y - a) (X0 : 0 < X) (H0 : 0 ≤ H)
    (one : H * (X + d) * (y + M) ≤ X * y) : 0 ≤ M * y + a ^ 2 - H * d * (M + a) := by
  refine nonneg_of_mul_nonneg_left (b := y + M) ?_ (by linarith)
  have i1 : H * d * (y + M) ≤ X * y := by linarith [mul_nonneg (mul_nonneg H0 X0.le) (by linarith : 0 ≤ y + M)]
  have i2 := mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ M + a)
  have y0 : 0 ≤ y := by linarith
  have i3 := mul_nonneg (mul_nonneg a0 y0) (sub_nonneg.2 yM)
  have i4 : 0 ≤ y * (M ^ 2 - a * M + 2 * a ^ 2) := mul_nonneg y0 (by nlinarith [sq_nonneg (M - a), sq_nonneg (M + a), sq_nonneg a])
  have i5 : 0 ≤ a ^ 2 * M := by positivity
  rw [hX] at i2
  linarith

/-- **The height.** A lower bound for `(1 - H) J` from the views `S2` and `P01`. The two ends are `ρ = 0` and `ρ = n`, with `ρ = r - d`. -/
theorem high_height {d n M K y a X H J r h v W : ℝ} (n0 : 0 < n) (hn : n = 1 - d) (d0 : 0 < d) (dy : 1 ≤ y + d) (M0 : 0 < M) (My : M ≤ y) (yM : y ≤ 2 * M) (MK : M ≤ K)
    (a0 : 0 ≤ a) (hX : X = y - a) (X0 : 0 < X) (H0 : 0 < H) (H1 : H ≤ 1) (dr : d < r) (r1 : r ≤ 1) (J0 : 0 ≤ J) (hh : h = H * (r + J)) (hv : h - v = J)
    (S2 : K * (y - h) - a * (v - a) ≤ W * (r - d)) (P01 : W ≤ X - H * (X + d)) (one : H * (X + d) * (y + K) ≤ X * y)
    (fin : 0 ≤ (M - n) * (y - H) + n * H * (y - n) + a * (n + a) - a * H * (n + 1)) : (K - M) * (d / y + M / (y + M)) ≤ (1 - H) * J := by
  have y0 : 0 < y := by linarith
  have K0 : 0 < K := by linarith
  have k0 := sub_nonneg.2 MK
  have oneM : H * (X + d) * (y + M) ≤ X * y := by linarith [mul_nonneg (mul_nonneg H0.le (by linarith : 0 ≤ X + d)) k0]
  have st := high_start M0 My yM a0 hX X0 H0.le oneM
  have G : 0 ≤ (M - (r - d)) * (y - r * H) + (r - d) * H * (y - (r - d)) + a * (r - d + a - H * (2 * (r - d) + d)) := by
    refine nonneg_of_mul_nonneg_right (a := n) ?_ n0
    have i1 := mul_nonneg (by linarith : 0 ≤ n - (r - d)) st
    have i2 := mul_nonneg (sub_pos.2 dr).le fin
    subst hn
    linarith
  have i1 : (K - M) * (y - H) ≤ J * (K * H) := by
    have j1 := mul_le_mul_of_nonneg_right P01 (sub_pos.2 dr).le
    have j2 := mul_nonneg (mul_nonneg J0 a0) (sub_nonneg.2 H1)
    have j3 := mul_nonneg k0 (mul_nonneg H0.le (sub_nonneg.2 r1))
    have ev : v = h - J := by linarith
    rw [ev, hh] at S2
    subst hX
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = X / (X + d) := ⟨_, rfl⟩
  have D0 : 0 < X + d := by linarith
  have q0 : 0 < q := hq ▸ div_pos X0 D0
  have eq : q * (X + d) = X := by rw [hq]; field_simp
  have qy : q ≤ y := by
    rw [hq, div_le_iff₀ D0]
    have := mul_nonneg X0.le (by linarith : 0 ≤ y + d - 1)
    have := mul_nonneg d0.le a0
    subst hX
    linarith
  have Hq : H * (y + K) ≤ q * y := by
    refine le_of_mul_le_mul_right (a := X + d) ?_ D0
    have : q * y * (X + d) = X * y := by rw [mul_right_comm, eq]
    linarith
  -- the coefficient is at most `(1 - H) / q`
  have l1 : d / y + M / (y + M) ≤ (1 - H) / q := by
    have e1 : 1 / q = 1 + d / X := by rw [hq]; field_simp
    have e2 : M / (y + M) = 1 - y / (y + M) := by field_simp; ring
    have e3 : (1 - H) / q = 1 / q - H / q := by ring
    have j1 : d / y ≤ d / X := div_le_div_of_nonneg_left d0.le X0 (by linarith)
    have j2 : H / q ≤ y / (y + M) := by
      rw [div_le_div_iff₀ q0 (by linarith)]
      linarith [mul_nonneg H0.le k0]
    rw [e2, e3, e1]; linarith
  have l2 : K * H ≤ q * (y - H) := by linarith [mul_nonneg H0.le (sub_nonneg.2 qy)]
  have l3 : (1 - H) / q * (K * H) ≤ (1 - H) * (y - H) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ q0]
    linarith [mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 H1)]
  refine le_of_mul_le_mul_right (a := K * H) ?_ (by positivity)
  have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 (by positivity : 0 ≤ K * H)) k0
  have m2 := mul_le_mul_of_nonneg_left l3 k0
  have m3 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 H1)
  linarith

/-- One bound for `α c`, for every `S` between `p` and 1. -/
theorem high_alpha {α c p d r H A S : ℝ} (d0 : 0 ≤ d) (hp : p - d = α * (r - d)) (α0 : 0 ≤ α) (α1 : α ≤ 1) (c0 : 0 < c) (A0 : 0 ≤ A) (H0 : 0 < H) (r1 : r ≤ 1)
    (cH : c ≤ r * H - A) (pS : p < S) : α * c < S * (H - A) := by
  have i1 : 0 < H - A := by linarith [mul_nonneg H0.le (sub_nonneg.2 r1)]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right pS i1)
  rcases le_total α p with q | q
  · have := mul_le_mul_of_nonneg_right q c0.le
    have := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg H0.le (sub_nonneg.2 r1)] : c ≤ H - A) (α0.trans q)
    linarith
  · have := mul_le_mul_of_nonneg_left cH α0
    have := mul_nonneg (sub_nonneg.2 q) A0
    have := mul_nonneg H0.le (mul_nonneg d0 (sub_nonneg.2 α1))
    have e : p = d + α * (r - d) := by linarith
    have e2 : p * H = α * (r * H) + H * (d * (1 - α)) := by rw [e]; ring
    linarith

/-! ## From `K` to `M` -/

/-- The bound for `f` at `K = M`, and the error. The number `f₀` is the smaller one of `f` and the bound at `K = M`. -/
theorem high_f {d y a X M K f : ℝ} (d0 : 0 < d) (y0 : 0 < y) (M0 : 0 < M) (MK : M ≤ K) (a0 : 0 ≤ a) (hX : X = y - a) (X0 : 0 < X) (f0 : 0 < f) (two : f * (y * (X + d) + d * K) ≤ K * X) :
    ∃ f₀, 0 < f₀ ∧ f₀ ≤ f ∧ f₀ * (y * (X + d) + d * M) ≤ M * X ∧ f ≤ f₀ + (K - M) * (y ^ 2 * (y + d) / (y * (y + d) + d * M) ^ 2) := by
  have k0 := sub_nonneg.2 MK
  have Q0 : 0 < y * (X + d) + d * M := by positivity
  have Qy : 0 < y * (y + d) + d * M := by positivity
  have QK : 0 < y * (X + d) + d * K := by linarith [mul_nonneg d0.le k0]
  have σ0 : 0 ≤ y ^ 2 * (y + d) / (y * (y + d) + d * M) ^ 2 := by positivity
  rcases le_total (f * (y * (X + d) + d * M)) (M * X) with c | c
  · exact ⟨f, f0, le_rfl, c, by linarith [mul_nonneg k0 σ0]⟩
  refine ⟨M * X / (y * (X + d) + d * M), by positivity, by rwa [div_le_iff₀ Q0], by rw [div_mul_cancel₀ _ Q0.ne'], ?_⟩
  have Xy : X ≤ y := by linarith
  have i1 : X * (y * (y + d) + d * M) ≤ y * (y * (X + d) + d * M) := by linarith [mul_nonneg (by positivity : 0 ≤ d * y + d * M) (sub_nonneg.2 Xy)]
  have i2 : (X + d) * (y * (y + d) + d * M) ≤ (y + d) * (y * (X + d) + d * M) := by linarith [mul_nonneg (by positivity : 0 ≤ d * M) (sub_nonneg.2 Xy)]
  have i3 : y * X * (X + d) / (y * (X + d) + d * M) ^ 2 ≤ y ^ 2 * (y + d) / (y * (y + d) + d * M) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul i1 i2 (by positivity) (by positivity)) y0.le
    linarith
  have i4 : f ≤ K * X / (y * (X + d) + d * K) := by rwa [le_div_iff₀ QK]
  have e : K * X / (y * (X + d) + d * K) - M * X / (y * (X + d) + d * M) = (K - M) * (y * X * (X + d) / ((y * (X + d) + d * K) * (y * (X + d) + d * M))) := by
    rw [div_sub_div _ _ QK.ne' Q0.ne', ← mul_div_assoc]; congr 1; ring
  have i5 : y * X * (X + d) / ((y * (X + d) + d * K) * (y * (X + d) + d * M)) ≤ y * X * (X + d) / (y * (X + d) + d * M) ^ 2 := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith [mul_nonneg (mul_nonneg d0.le k0) Q0.le]
  have := mul_le_mul_of_nonneg_left (i5.trans i3) k0
  linarith

/-- **The reduction to `K = M`.** Here `l` and `σ` are the coefficients of `K - M`, and `b` is the bound for `1 - y`. -/
theorem high_core {a e p g H Hm f f₀ K M l σ b S G : ℝ} (MK : M ≤ K) (H0 : 0 ≤ H) (HHm : H ≤ Hm) (σ0 : 0 ≤ σ) (f0 : 0 < f₀) (ff : f₀ ≤ f) (fσ : f ≤ f₀ + (K - M) * σ) (p0 : 0 ≤ p) (S0 : 0 ≤ S) (SG : S ≤ G) (ef : e ≤ f * p)
    (Lo : 0 ≤ S * p - 3 / 4 * g ^ 2) (main : (1 - a - e) ^ 2 + 3 / 4 * g ^ 2 * f + 9 / 4 * g ^ 2 * f * (1 + f) * H < S * (H - (a + (K - M) * l)) + K * b)
    (slope : σ * (G * p - 3 / 4 * g ^ 2) ≤ S * l - b)
    (base : 0 ≤ G * (1 - f₀ * p) - G ^ 2 / 4 - (G - S) * a + 3 / 4 * g ^ 2 * f₀ - (S - 9 / 4 * g ^ 2 * f₀ * (1 + f₀)) * Hm - M * b)
    (free : 0 ≤ S * (1 - f₀ * p) - S ^ 2 / 4 + 3 / 4 * g ^ 2 * f₀ - M * b) : False := by
  have k0 := sub_nonneg.2 MK
  have sq : ∀ T, S ≤ T → T * (1 - a) - T ^ 2 / 4 - f₀ * (T * p) - (K - M) * (σ * (T * p - 3 / 4 * g ^ 2)) + 3 / 4 * g ^ 2 * f₀ ≤ (1 - a - e) ^ 2 + 3 / 4 * g ^ 2 * f := fun T ST => by
    have i1 := mul_nonneg (S0.trans ST) (sub_nonneg.2 ef)
    have i2 : 0 ≤ T * p - 3 / 4 * g ^ 2 := by linarith [mul_nonneg (sub_nonneg.2 ST) p0]
    have i3 := mul_le_mul_of_nonneg_right fσ i2
    linarith [sq_nonneg (1 - a - e - T / 2)]
  have w : 9 / 4 * g ^ 2 * f₀ * (1 + f₀) ≤ 9 / 4 * g ^ 2 * f * (1 + f) := by
    have : f₀ * (1 + f₀) ≤ f * (1 + f) := mul_le_mul ff (by linarith) (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 9 / 4 * g ^ 2)]
  rcases le_total S (9 / 4 * g ^ 2 * f * (1 + f)) with c | c
  · have i1 := mul_nonneg (sub_nonneg.2 c) H0
    have i2 := mul_le_mul_of_nonneg_left slope k0
    have i3 := mul_nonneg k0 (mul_nonneg σ0 (mul_nonneg (sub_nonneg.2 SG) p0))
    linarith [sq S le_rfl]
  · have i1 := mul_le_mul_of_nonneg_left HHm (sub_nonneg.2 c)
    have i2 := mul_le_mul_of_nonneg_left slope k0
    have i3 := mul_nonneg (sub_nonneg.2 w) (H0.trans HHm)
    linarith [sq G SG]

/-! ## The base and the slope for `d ≤ 1 / 2` -/

/-- The base, from `high_one`, `high_two`, `high_three`. The inequality is multiplied by `1 - f`. -/
theorem high_base {d p f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (dp : d ≤ p) (p1 : p ≤ 1) (f0 : 0 < f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 ≤ (1 - f) * (((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * (1 - f * p) - ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) ^ 2 / 4 + 3 / 4 * (p - d) ^ 2 * f
      - ((1 + p) / 2 - 9 / 4 * (p - d) ^ 2 * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d) - 3 / 2 * d * (1 - 2 * d) * (1 - d - (1 + d) * f) := by
  have s0 : 0 ≤ 3 / 2 * d * (1 - 2 * d) := mul_nonneg (by positivity) (by linarith)
  have f2 : f < 1 ∨ f = 1 := lt_or_eq_of_le (by linarith [mul_nonneg f0.le d0])
  rcases le_total (1 / 8) f with c | c
  · rcases f2 with f2 | rfl
    swap
    · have : d = 0 := by linarith
      subst this; norm_num
    have t := high_one d0 d1 c f1
    have A0 : 0 < -(18 * d * f ^ 2 + 18 * d * f - 18 * f ^ 2 - 22 * f + 1) / 16 := by
      have := mul_nonneg (by positivity : 0 ≤ f * (1 + f)) (by linarith : 0 ≤ 1 / 2 - d)
      linarith [sq_nonneg f]
    have F0 := sub_pos.2 f2
    refine nonneg_of_mul_nonneg_right (a := 4 * ((1 - f) * (-(18 * d * f ^ 2 + 18 * d * f - 18 * f ^ 2 - 22 * f + 1) / 16))) ?_ (by positivity)
    have t' := mul_nonneg F0.le t
    linarith [sq_nonneg (2 * ((1 - f) * (-(18 * d * f ^ 2 + 18 * d * f - 18 * f ^ 2 - 22 * f + 1) / 16)) * p + (-9 * d ^ 2 * f ^ 3 / 4 - 3 * d ^ 2 * f ^ 2 + 9 * d ^ 2 * f / 2 + 3 * d ^ 2 / 4 + 9 * d * f ^ 3 / 4 + 3 * d * f ^ 2 - 41 * d * f / 8 - d / 8 + f ^ 2 / 2 - 5 * f / 8 + 1 / 8))]
  · have t2 := high_two d0 d1
    have t3 := high_three d0 d1
    -- at `f = 1 / 8` the bound is concave in `p`
    have k : 0 ≤ ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * (1 - p / 8) - ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) ^ 2 / 4 + 3 / 32 * (p - d) ^ 2
        - (1 + p) / 2 * (1 - d) / 2 - (1 - d) * d - 3 / 2 * d * (1 - 2 * d) * (1 - d) := by
      refine nonneg_of_mul_nonneg_right (a := 1 - d) ?_ (by linarith)
      have i1 := mul_nonneg (sub_nonneg.2 dp) t2.le
      have i2 := mul_nonneg (sub_nonneg.2 p1) t3.le
      have i3 := mul_nonneg (by linarith : 0 ≤ 1 - d) (mul_nonneg (sub_nonneg.2 dp) (sub_nonneg.2 p1))
      linarith
    have L0 : 0 ≤ ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * p - 3 / 4 * (p - d) ^ 2 := by
      have := mul_nonneg s0 (d0.trans dp)
      have := mul_nonneg (d0.trans dp) (sub_nonneg.2 p1)
      nlinarith [mul_nonneg d0 (sub_nonneg.2 dp)]
    have i1 := mul_nonneg (by linarith : 0 ≤ 1 / 8 - f) L0
    have i2 : 0 ≤ 9 / 4 * (p - d) ^ 2 * f * (1 + f) * (1 - d) / 2 := by
      have : 0 ≤ 1 - d := by linarith
      positivity
    have F0 : 0 ≤ 1 - f := by linarith
    have i3 := mul_nonneg F0 (add_nonneg (add_nonneg k i1) i2)
    have i4 := mul_nonneg s0 (mul_nonneg f0.le d0)
    linarith

/-- The slope, from `high_five` and `high_six`. It is linear in `p` after one square. -/
theorem high_slope {d p y : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (p0 : 0 ≤ p) (p1 : p ≤ 1) (ny : 1 - d ≤ y) (y1 : y ≤ 1) :
    y ^ 2 * (y + d) / (y * (y + d) + d * (1 - d)) ^ 2 * (((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * p - 3 / 4 * (p - d) ^ 2) ≤ (1 + p) / 2 * (d / y + (1 - d) / (y + (1 - d))) - (1 - y) := by
  have n0 : 0 < 1 - d := by linarith
  have y0 : 0 < y := by linarith
  have D0 : 0 < y * (y + d) + 2 * d * (1 - d) := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = y ^ 2 * (y + d) / (y * (y + d) + d * (1 - d)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y / (y * (y + d) + 2 * d * (1 - d)) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = d / y + (1 - d) / (y + (1 - d)) := ⟨_, rfl⟩
  rw [← hσ, ← hl]
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have σq : σ ≤ q := by
    rw [hσ, hq, div_le_div_iff₀ (by positivity) D0]
    have : 0 ≤ y * (d * (1 - d)) ^ 2 := by positivity
    linarith
  have q1 : q ≤ 1 := by
    rw [hq, div_le_one D0]
    have := mul_nonneg y0.le (by linarith : 0 ≤ y + d - 1)
    have : 0 ≤ 2 * d * (1 - d) := by positivity
    linarith
  have el : l * (y * (y + (1 - d))) = d * (y + (1 - d)) + y * (1 - d) := by rw [hl]; field_simp
  have eq : q * (y * (y + d) + 2 * d * (1 - d)) = y := by rw [hq]; field_simp
  have z : 1 - y + 9 / 64 ≤ l / 2 := by
    refine le_of_mul_le_mul_right (a := y * (y + (1 - d))) ?_ (by positivity)
    linarith [high_five d1 ny y1]
  have o : q * (17 / 64 + 3 * d - 15 / 4 * d ^ 2) ≤ l - (1 - y) := by
    refine le_of_mul_le_mul_right (a := y * (y + (1 - d)) * (y * (y + d) + 2 * d * (1 - d))) ?_ (by positivity)
    have e1 : q * (17 / 64 + 3 * d - 15 / 4 * d ^ 2) * (y * (y + (1 - d)) * (y * (y + d) + 2 * d * (1 - d))) = q * (y * (y + d) + 2 * d * (1 - d)) * ((17 / 64 + 3 * d - 15 / 4 * d ^ 2) * (y * (y + (1 - d)))) := by ring
    have e2 : (l - (1 - y)) * (y * (y + (1 - d)) * (y * (y + d) + 2 * d * (1 - d))) = (l * (y * (y + (1 - d))) - (1 - y) * (y * (y + (1 - d)))) * (y * (y + d) + 2 * d * (1 - d)) := by ring
    rw [e1, e2, eq, el]
    linarith [high_six d0.le d1 ny y1]
  have z' : q * (9 / 64 - 3 / 4 * d ^ 2) ≤ l / 2 - (1 - y) := by
    have : 0 ≤ q * d ^ 2 := by positivity
    linarith
  have s0 : 0 ≤ 3 / 2 * d * (1 - 2 * d) := mul_nonneg (by positivity) (by linarith)
  have Lo : 0 ≤ ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * p - 3 / 4 * (p - d) ^ 2 ∨ ((1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) * p - 3 / 4 * (p - d) ^ 2 ≤ 0 := le_total _ _
  have j1 := mul_le_mul_of_nonneg_left z' (sub_nonneg.2 p1)
  have j2 := mul_le_mul_of_nonneg_left o p0
  have j3 := mul_nonneg q0 (sq_nonneg (p / 2 - 3 / 8))
  have l0 : 0 ≤ (1 + p) / 2 * l - (1 - y) := by
    have : 0 ≤ l := by rw [hl]; positivity
    linarith [mul_nonneg p0 this]
  rcases Lo with c | c
  · have := mul_le_mul_of_nonneg_right σq c
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos σ0 c).trans l0

/-- The bound for `H` at `K = 1 - d`. -/
theorem high_H {d y : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) : y ^ 2 ≤ ((1 - d) / 2 + (y - (1 - d)) * (1 + 2 * d) / 4) * ((y + d) * (y + (1 - d))) := by
  obtain ⟨m, rfl⟩ : ∃ m, y = 1 - d + m := ⟨y - (1 - d), by ring⟩
  have m0 : 0 ≤ m := by linarith
  have k : 0 ≤ m ^ 2 * ((1 + 2 * d) * m / 4 + (1 + 2 * d) * (3 - 2 * d) / 4 - (1 + d) / 2) := by
    refine mul_nonneg (sq_nonneg m) ?_
    nlinarith [mul_nonneg d0.le (by linarith : 0 ≤ 1 - 2 * d), mul_nonneg (by linarith : 0 ≤ 1 + 2 * d) m0]
  linarith

/-! ## The three cases -/

/-- What is known in all cases. `main` is what follows if the second product is not positive, and `S2`, `P01`, `one`, `two` are the views. The letter `α` is `(p - d) / (r - d)`. -/
structure HighNum (d y a X p e f h v H r α K b M W : ℝ) : Prop where
  d0 : 0 < d
  dp : d < p
  p1 : p < 1
  dr : d < r
  r1 : r ≤ 1
  dy : 1 - d ≤ y
  y1 : y ≤ 1
  a0 : 0 ≤ a
  ad : a ≤ d
  hX : X = y - a
  X0 : 0 < X
  H0 : 0 < H
  hh : h = H * (r + (h - v))
  vh : v ≤ h
  av : a < v
  f0 : 0 < f
  ef : e ≤ f * p
  hα : p - d = α * (r - d)
  α1 : α ≤ 1
  M0 : 0 < M
  MK : M ≤ K
  two : f * (y * (X + d) + d * K) ≤ K * X
  one : H * (X + d) * (y + K) ≤ X * y
  S2 : K * (y - h) - a * (v - a) ≤ W * (r - d)
  P01 : W ≤ X - H * (X + d)
  main : (1 - a - e) ^ 2 + 3 / 4 * (p - d) ^ 2 * f + 9 / 4 * (p - d) ^ 2 * f * (1 + f) * H ≤ α * (v - a) + K * b

variable {d y a X p e f h v H r α K b M W : ℝ}

theorem HighNum.H_le (N : HighNum d y a X p e f h v H r α K b M W) : H * ((y + d) * (y + M)) ≤ y ^ 2 := by
  have y0 : 0 < y := by linarith [N.a0, N.X0, N.hX]
  have D0 : 0 < X + d := add_pos N.X0 N.d0
  refine le_of_mul_le_mul_left (a := X + d) ?_ D0
  have i1 := mul_nonneg (mul_nonneg N.H0.le D0.le) (sub_nonneg.2 N.MK)
  have i2 := mul_le_mul_of_nonneg_right (by linarith [N.one] : H * (X + d) * (y + M) ≤ X * y) (add_pos y0 N.d0).le
  have i3 := mul_nonneg (mul_nonneg y0.le N.d0.le) (by linarith [N.a0, N.hX] : 0 ≤ y - X)
  linarith

/-- The main inequality with the height, for every `S` with `p < S`. -/
theorem HighNum.main_lt (N : HighNum d y a X p e f h v H r α K b M W) (My : M ≤ y) (yM : y ≤ 2 * M)
    (fin : 0 ≤ (M - (1 - d)) * (y - H) + (1 - d) * H * (y - (1 - d)) + a * (1 - d + a) - a * H * (1 - d + 1)) {S : ℝ} (pS : p < S) :
    (1 - a - e) ^ 2 + 3 / 4 * (p - d) ^ 2 * f + 9 / 4 * (p - d) ^ 2 * f * (1 + f) * H < S * (H - (a + (K - M) * (d / y + M / (y + M)))) + K * b := by
  have y0 : 0 < y := N.M0.trans_le My
  have D : y ^ 2 ≤ (y + d) * (y + M) := by linarith [mul_pos y0 N.d0, mul_pos (add_pos y0 N.d0) N.M0]
  have H1 : H ≤ 1 := le_of_mul_le_mul_right (by linarith [N.H_le] : H * ((y + d) * (y + M)) ≤ 1 * ((y + d) * (y + M))) (mul_pos (add_pos y0 N.d0) (add_pos y0 N.M0))
  have k := high_height (J := h - v) (by linarith [N.dp, N.p1] : 0 < 1 - d) rfl N.d0 (by linarith [N.dy]) N.M0 My yM N.MK N.a0 N.hX N.X0 N.H0 H1 N.dr N.r1 (sub_nonneg.2 N.vh) N.hh rfl N.S2 N.P01 N.one fin
  have l0 : 0 ≤ d / y + M / (y + M) := by have := N.d0; have := N.M0; positivity
  have cH : v - a ≤ r * H - (a + (K - M) * (d / y + M / (y + M))) := by linarith [N.hh]
  have α0 : 0 ≤ α := (pos_of_mul_pos_left (N.hα ▸ sub_pos.2 N.dp) (sub_pos.2 N.dr).le).le
  have := high_alpha N.d0.le N.hα α0 N.α1 (sub_pos.2 N.av) (add_nonneg N.a0 (mul_nonneg (sub_nonneg.2 N.MK) l0)) N.H0 N.r1 cH pS
  linarith [N.main]

/-- **The case `d ≤ 1 / 2`**, with `M = 1 - d`. -/
theorem high_numbers_low (N : HighNum d y a X p e f h v H r α K (1 - y) (1 - d) W) (d1 : d ≤ 1 / 2) : False := by
  have d0 := N.d0
  have a0 := N.a0
  have n0 := N.M0
  have ny := N.dy
  have y0 : 0 < y := by linarith
  have p0 := d0.trans N.dp
  have one : H * (X + d) * (y + (1 - d)) ≤ X * y := by linarith [N.one, mul_nonneg (mul_nonneg N.H0.le (add_pos N.X0 d0).le) (sub_nonneg.2 N.MK)]
  have fin := high_end (d := d) (n := 1 - d) (by linarith) (by linarith) (by ring) ny N.y1 a0 N.ad N.hX N.X0 N.H0.le one
  have m := N.main_lt ny (by linarith [N.y1]) (by linarith) (by linarith [N.p1] : p < (1 + p) / 2)
  obtain ⟨φ, φ0, φf, q, fσ⟩ := high_f d0 y0 n0 N.MK a0 N.hX N.X0 N.f0 N.two
  -- the two bounds for `φ`
  have q1 : φ * (1 + d) ≤ 1 - d := by
    have i2 : 0 < 1 - d - φ * y := by
      refine pos_of_mul_pos_right (a := X) ?_ N.X0.le
      have : 0 < φ * (d * y + d * (1 - d)) := by positivity
      linarith
    refine le_of_mul_le_mul_right (a := y) ?_ y0
    have j1 := mul_le_mul_of_nonneg_right (by linarith [N.hX] : X ≤ y) i2.le
    have j2 := mul_nonneg φ0.le (mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ y - d))
    linarith
  have q2 : 2 * d * φ ≤ X * (1 - φ) := by
    refine le_of_mul_le_mul_left (a := 1 - d) ?_ n0
    have := mul_nonneg φ0.le (mul_nonneg (sub_nonneg.2 ny) (add_pos N.X0 d0).le)
    linarith
  have φ1 : φ < 1 := by linarith [mul_pos φ0 d0]
  have s0 : 0 ≤ 3 / 2 * d * (1 - 2 * d) := mul_nonneg (by positivity) (by linarith)
  have B0 := sub_nonneg.2 ny
  have HHm : H ≤ (1 - d) / 2 + (y - (1 - d)) * (1 + 2 * d) / 4 := le_of_mul_le_mul_right (N.H_le.trans (high_H d0 d1 ny)) (by positivity)
  have w0 : 0 ≤ 9 / 4 * (p - d) ^ 2 * φ * (1 + φ) := by positivity
  have nb : (1 - d) * (1 - y) ≤ (1 - d) * d := mul_le_mul_of_nonneg_left (by linarith) n0.le
  refine high_core (g := p - d) (S := (1 + p) / 2) (G := (1 + p) / 2 + 3 / 2 * d * (1 - 2 * d)) N.MK N.H0.le HHm (by positivity) φ0 φf fσ p0.le (by linarith) (by linarith) N.ef ?_ m
    (high_slope d0 d1 p0.le N.p1.le ny N.y1) ?_ ?_
  · nlinarith [mul_nonneg p0.le (sub_pos.2 N.p1).le, mul_nonneg d0.le (sub_pos.2 N.dp).le]
  · have V := high_base d0.le d1 N.dp.le N.p1.le φ0 q1
    refine nonneg_of_mul_nonneg_right (a := 1 - φ) ?_ (sub_pos.2 φ1)
    have F0 := (sub_pos.2 φ1).le
    have i1 : 0 ≤ (1 - φ) * ((y - (1 - d)) * ((1 - p) / 2 * (1 + 2 * d) / 4)) := mul_nonneg F0 (mul_nonneg B0 (by have := sub_pos.2 N.p1; positivity))
    have i2 : 0 ≤ (1 - φ) * ((y - (1 - d)) * (9 / 4 * (p - d) ^ 2 * φ * (1 + φ) * ((1 + 2 * d) / 4))) := mul_nonneg F0 (mul_nonneg B0 (by positivity))
    have i3 : 0 ≤ (1 - φ) * ((y - (1 - d)) * (3 / 4 * (1 - 2 * d) * (1 - 2 * d))) := mul_nonneg F0 (mul_nonneg B0 (by linarith [sq_nonneg (1 - 2 * d)]))
    have i4 := mul_nonneg s0 (sub_nonneg.2 q2)
    rw [N.hX] at i4
    linarith
  · have t := high_four d0.le d1 N.dp.le N.p1.le
    refine nonneg_of_mul_nonneg_right (a := 1 + d) ?_ (by linarith)
    have L0 : 0 ≤ (1 + p) / 2 * p - 3 / 4 * (p - d) ^ 2 := by nlinarith [mul_nonneg p0.le (sub_pos.2 N.p1).le, mul_nonneg d0.le (sub_pos.2 N.dp).le]
    have i1 := mul_le_mul_of_nonneg_right q1 L0
    have i2 := mul_le_mul_of_nonneg_left nb (by linarith : 0 ≤ 1 + d)
    linarith

/-- The base for `1 / 2 ≤ d`, from two inequalities for the bounds `F` and `Hm`. -/
theorem high_base_half {F Hm g : ℝ} (Hm0 : 0 ≤ Hm) (d0 : 0 ≤ d) (hg : g = p - d) (φ0 : 0 ≤ f) (φF : f ≤ F) (k : F * (d + 1 / (3 * (1 + 3 * Hm))) + Hm + M * b ≤ 3 / 4) :
    0 ≤ 1 * (1 - f * p) - 1 ^ 2 / 4 - (1 - 1) * a + 3 / 4 * g ^ 2 * f - (1 - 9 / 4 * g ^ 2 * f * (1 + f)) * Hm - M * b := by
  obtain ⟨E, hE⟩ : ∃ E, E = 1 + 3 * Hm := ⟨_, rfl⟩
  rw [← hE] at k
  have E0 : 0 < E := by linarith
  have i1 : p - 3 / 4 * g ^ 2 * E ≤ d + 1 / (3 * E) := by
    have e : d + 1 / (3 * E) - (p - 3 / 4 * g ^ 2 * E) = 3 / 4 * E * (g - 2 / (3 * E)) ^ 2 := by rw [hg]; field_simp; ring
    linarith [mul_nonneg (by positivity : 0 ≤ 3 / 4 * E) (sq_nonneg (g - 2 / (3 * E)))]
  have i2 := mul_le_mul_of_nonneg_left i1 φ0
  have i3 := mul_le_mul_of_nonneg_right φF (by positivity : 0 ≤ d + 1 / (3 * E))
  have i4 : 0 ≤ 9 / 4 * g ^ 2 * f * f * Hm := by positivity
  rw [hE] at i2 i3 k
  linarith

theorem HighNum.f_le (N : HighNum d y a X p e f h v H r α K b M W) {φ : ℝ} (φ0 : 0 < φ) (q : φ * (y * (X + d) + d * M) ≤ M * X) : φ * (y * (y + d) + d * M) ≤ M * y := by
  have y0 : 0 < y := by linarith [N.a0, N.X0, N.hX]
  have := N.d0
  have := N.M0
  have i : φ * y ≤ M := by
    refine le_of_mul_le_mul_right (a := X) ?_ N.X0
    have : 0 < φ * (y * d + d * M) := by positivity
    linarith
  linarith [mul_nonneg (sub_nonneg.2 i) (by linarith [N.a0, N.hX] : 0 ≤ y - X)]

/-- **The case `1 / 2 ≤ d` and `y ≤ 1 / 2`**, with `M = y`. The bound for `1 - y` is `1 / (4 y)`. -/
theorem high_numbers_half (N : HighNum d y a X p e f h v H r α K (1 / (4 * y)) y W) (d1 : 1 / 2 ≤ d) (y2 : y ≤ 1 / 2) : False := by
  have d0 := N.d0
  have a0 := N.a0
  have y0 := N.M0
  have dy := N.dy
  have p0 := d0.trans N.dp
  have one : H * (X + d) * (y + y) ≤ X * y := by linarith [N.one, mul_nonneg (mul_nonneg N.H0.le (add_pos N.X0 d0).le) (sub_nonneg.2 N.MK)]
  have fin := high_end_half (n := 1 - d) d1 (by linarith [N.dp, N.p1]) dy y0 (Or.inl ⟨rfl, y2⟩) N.y1 a0 N.hX N.X0 N.H0.le one
  have m := N.main_lt le_rfl (by linarith) fin N.p1
  obtain ⟨φ, φ0, φf, q, fσ⟩ := high_f d0 y0 y0 N.MK a0 N.hX N.X0 N.f0 N.two
  have F : φ * (y + 2 * d) ≤ y := le_of_mul_le_mul_right (by linarith [N.f_le φ0 q] : φ * (y + 2 * d) * y ≤ y * y) y0
  have F' : φ ≤ y / (y + 2 * d) := by rwa [le_div_iff₀ (by positivity)]
  have HHm : H ≤ y / (2 * (y + d)) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith [N.H_le] : H * (2 * (y + d)) * y ≤ y * y) y0
  have eb : y * (1 / (4 * y)) = 1 / 4 := by field_simp
  have g1 : (p - d) ^ 2 ≤ p := by nlinarith [N.dp, N.p1]
  have gp : 0 ≤ 1 * p - 3 / 4 * (p - d) ^ 2 := by linarith
  refine high_core (g := p - d) (S := 1) (G := 1) N.MK N.H0.le HHm (by positivity) φ0 φf fσ p0.le zero_le_one le_rfl N.ef gp m ?_ ?_ ?_
  · have σ1 : y ^ 2 * (y + d) / (y * (y + d) + d * y) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : y + d ≤ (y + 2 * d) ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left this (sq_nonneg y)]
    have i1 := mul_le_mul σ1 (by linarith [sq_nonneg (p - d), N.p1] : 1 * p - 3 / 4 * (p - d) ^ 2 ≤ 1) gp zero_le_one
    have e1 : y / (y + y) = 1 / 2 := by field_simp; ring
    have e2 : d / y - 1 / (4 * y) = (d - 1 / 4) / y := by field_simp
    have i2 : 1 / 2 ≤ (d - 1 / 4) / y := by rw [le_div_iff₀ y0]; linarith
    rw [e1]; linarith
  · refine high_base_half (F := y / (y + 2 * d)) (by positivity) d0.le rfl φ0.le F' ?_
    rw [eb]
    have e : 3 / 4 - (y / (y + 2 * d) * (d + 1 / (3 * (1 + 3 * (y / (2 * (y + d)))))) + y / (2 * (y + d)) + 1 / 4)
        = (3 * d * (5 * y + 2 * d) * (y + 2 * d) - 6 * y * d * (y + d) * (5 * y + 2 * d) - 4 * y * (y + d) ^ 2) / (6 * (y + d) * (y + 2 * d) * (5 * y + 2 * d)) := by field_simp; ring
    refine sub_nonneg.1 (e ▸ div_nonneg ?_ (by positivity))
    have i1 := mul_nonneg (by positivity : 0 ≤ d * (y + d) * (5 * y + 2 * d)) (by linarith : 0 ≤ 1 / 2 - y)
    have yd : y ≤ d := by linarith
    nlinarith [mul_nonneg (mul_nonneg y0.le y0.le) (sub_nonneg.2 yd), mul_nonneg (mul_nonneg y0.le d0.le) (sub_nonneg.2 yd), mul_nonneg (mul_nonneg d0.le d0.le) (sub_nonneg.2 yd), pow_pos d0 3]
  · have i1 : φ ≤ 1 / 3 := le_of_mul_le_mul_right (by linarith : φ * (y + 2 * d) ≤ 1 / 3 * (y + 2 * d)) (by positivity)
    have i2 := mul_le_mul_of_nonneg_left N.p1.le φ0.le
    have i3 : 0 ≤ 3 / 4 * (p - d) ^ 2 * φ := by positivity
    rw [eb]; linarith

/-- **The case `1 / 2 ≤ d` and `1 / 2 ≤ y`**, with `M = 1 / 2`. -/
theorem high_numbers_one (N : HighNum d y a X p e f h v H r α K (1 - y) (1 / 2) W) (d1 : 1 / 2 ≤ d) (y2 : 1 / 2 ≤ y) : False := by
  have d0 := N.d0
  have a0 := N.a0
  have y0 : 0 < y := by linarith
  have p0 := d0.trans N.dp
  have one : H * (X + d) * (y + 1 / 2) ≤ X * y := by linarith [N.one, mul_nonneg (mul_nonneg N.H0.le (add_pos N.X0 d0).le) (sub_nonneg.2 N.MK)]
  have fin := high_end_half (n := 1 - d) d1 (by linarith [N.dp, N.p1]) (by linarith) N.M0 (Or.inr ⟨rfl, y2⟩) N.y1 a0 N.hX N.X0 N.H0.le one
  have m := N.main_lt y2 (by linarith [N.y1]) fin N.p1
  obtain ⟨φ, φ0, φf, q, fσ⟩ := high_f d0 y0 N.M0 N.MK a0 N.hX N.X0 N.f0 N.two
  have F := N.f_le φ0 q
  have Q0 : 0 < y ^ 2 + y * d + d / 2 := by positivity
  have F' : φ ≤ y / 2 / (y ^ 2 + y * d + d / 2) := by rw [le_div_iff₀ Q0]; linarith
  have u0 : 0 < (y + d) * (y + 1 / 2) := by positivity
  have HHm : H ≤ y ^ 2 / ((y + d) * (y + 1 / 2)) := by rw [le_div_iff₀ u0]; exact N.H_le
  have g1 : (p - d) ^ 2 ≤ p := by nlinarith [N.dp, N.p1]
  have gp : 0 ≤ 1 * p - 3 / 4 * (p - d) ^ 2 := by linarith
  refine high_core (g := p - d) (S := 1) (G := 1) N.MK N.H0.le HHm (by positivity) φ0 φf fσ p0.le zero_le_one le_rfl N.ef gp m ?_ ?_ ?_
  · have R0 : 0 < y ^ 2 + y / 2 + 1 / 2 := by positivity
    have σ1 : y ^ 2 * (y + d) / (y * (y + d) + d * (1 / 2)) ^ 2 ≤ y / (y ^ 2 + y / 2 + 1 / 2) := by
      rw [div_le_div_iff₀ (by positivity) R0]
      have i1 := mul_nonneg (by positivity : 0 ≤ y ^ 2 * (y + d)) (mul_nonneg (by linarith : 0 ≤ y + 1) (by linarith : 0 ≤ d - 1 / 2))
      have i2 : 0 ≤ y * (d / 2) ^ 2 := by positivity
      linarith
    have i1 := mul_le_mul σ1 (by linarith [sq_nonneg (p - d), N.p1] : 1 * p - 3 / 4 * (p - d) ^ 2 ≤ 1) gp (by positivity)
    have i2 : 1 / 2 / y ≤ d / y := by gcongr
    have e : 1 / 2 / y + 1 / 2 / (y + 1 / 2) - (1 - y) - y / (y ^ 2 + y / 2 + 1 / 2)
        = ((4 * y + 1 - 2 * y * (1 - y) * (2 * y + 1)) * (y ^ 2 + y / 2 + 1 / 2) - 2 * y ^ 2 * (2 * y + 1)) / (2 * y * (2 * y + 1) * (y ^ 2 + y / 2 + 1 / 2)) := by field_simp; ring
    have i3 := div_pos (high_seven y2 N.y1) (by positivity : 0 < 2 * y * (2 * y + 1) * (y ^ 2 + y / 2 + 1 / 2))
    linarith
  · refine high_base_half (F := y / 2 / (y ^ 2 + y * d + d / 2)) (by positivity) d0.le rfl φ0.le F' ?_
    have e : 3 / 4 - (y / 2 / (y ^ 2 + y * d + d / 2) * (d + 1 / (3 * (1 + 3 * (y ^ 2 / ((y + d) * (y + 1 / 2)))))) + y ^ 2 / ((y + d) * (y + 1 / 2)) + 1 / 2 * (1 - y))
        = ((1 + 2 * y) / 4 * (y ^ 2 + y * d + d / 2) * ((y + d) * (y + 1 / 2)) * ((y + d) * (y + 1 / 2) + 3 * y ^ 2)
          - y / 2 * (d * ((y + d) * (y + 1 / 2) + 3 * y ^ 2) + (y + d) * (y + 1 / 2) / 3) * ((y + d) * (y + 1 / 2)) - y ^ 2 * (y ^ 2 + y * d + d / 2) * ((y + d) * (y + 1 / 2) + 3 * y ^ 2))
          / ((y ^ 2 + y * d + d / 2) * ((y + d) * (y + 1 / 2)) * ((y + d) * (y + 1 / 2) + 3 * y ^ 2)) := by
      obtain ⟨u, hu⟩ : ∃ u, u = (y + d) * (y + 1 / 2) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = y ^ 2 + y * d + d / 2 := ⟨_, rfl⟩
      rw [← hu] at u0
      rw [← hq] at Q0
      rw [← hu, ← hq]; field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (high_eight d1 y2).le (by positivity))
  · have i1 : φ ≤ 1 / 2 := by
      refine le_of_mul_le_mul_right (a := y ^ 2 + y * d + d / 2) ?_ Q0
      nlinarith
    have i2 := mul_le_mul_of_nonneg_left N.p1.le φ0.le
    have i3 : 0 ≤ 3 / 4 * (p - d) ^ 2 * φ := by positivity
    linarith

end MinimalityExtra.NonpositiveProduct.Numbers
