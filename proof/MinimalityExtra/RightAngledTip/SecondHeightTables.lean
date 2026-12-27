module

public import Mathlib

/-!
# The second product of the view from `x k` to `x (3 + j)`, for `d ≤ 1 / 2` and `t y ≤ 1 - d`: the numbers

The letters are those of `SecondHeightFirstBound`: `a = 1 - x`, `X = x + y - 1`, `f = e / Y`, `H = h / (h + Z)`, `n = 1 - d`.

- `low_numbers`: the inequality that follows from a failure of the second product has no solution.

The proof: The number `H` occurs with one coefficient `c`. If `c ≤ 0`, then `H` is dropped (`low_third`). If `c > 0`, then the bound is concave in `t`, and `t` is between `f` and `n / y`, so the two ends are enough (`low_ends`). Each end is an inequality in three letters (`low_table_one` to `low_table_six`). These are quadratic in `p`. For each of them two values of `p` are enough. The inequalities in two letters that are left are sums of products of nonnegative factors.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-! ## Inequalities in two letters -/

private theorem low_one_zero {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 < 3 / 4 - f * d - 3 / 4 * (1 - d) ^ 2 * (1 - 13 / 20 * f) ^ 2 * f - (d + 9 / 4 * (1 - d) ^ 2 * (1 - 13 / 20 * f) ^ 2 * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ v ^ 3 := by positivity
  have k1 : 0 ≤ f * v ^ 3 := by positivity
  have k2 : 0 ≤ u ^ 2 * f ^ 3 := by positivity
  have k3 : 0 ≤ u ^ 2 * f ^ 3 * v := by positivity
  have k4 : 0 ≤ u ^ 3 * f ^ 2 := by positivity
  have k5 : 0 ≤ d * v := by positivity
  have k6 : 0 ≤ d * v ^ 2 := by positivity
  have k7 : 0 ≤ d * f * v ^ 2 := by positivity
  have k8 : 0 ≤ d * f ^ 2 * v ^ 2 := by positivity
  have k9 : 0 ≤ d * u ^ 2 * f ^ 3 := by positivity
  have k10 : 0 ≤ d * u ^ 2 * f ^ 4 := by positivity
  have k11 : 0 ≤ d ^ 2 * v := by positivity
  have k12 : 0 ≤ d ^ 2 * f * v := by positivity
  have k13 : 0 ≤ d ^ 2 * f ^ 2 * v := by positivity
  have k14 : 0 ≤ d ^ 2 * f ^ 3 * v := by positivity
  have k15 : 0 ≤ d ^ 3 := by positivity
  have k16 : 0 ≤ d ^ 3 * f := by positivity
  have k17 : 0 ≤ d ^ 3 * f ^ 2 := by positivity
  have k18 : 0 ≤ d ^ 3 * f ^ 3 := by positivity
  subst hu hv
  linarith

private theorem low_one_one {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 < 3 / 4 - f + 3 / 4 * (1 - d) ^ 2 * (1 - (13 / 20 * f) ^ 2) * f - (1 - 9 / 4 * (1 - d) ^ 2 * (1 - (13 / 20 * f) ^ 2) * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ v ^ 3 := by positivity
  have k1 : 0 ≤ f * v ^ 3 := by positivity
  have k2 : 0 ≤ u * v ^ 2 := by positivity
  have k3 : 0 ≤ u * f ^ 2 * v := by positivity
  have k4 : 0 ≤ u * f ^ 3 * v := by positivity
  have k5 : 0 ≤ u ^ 2 * f ^ 3 * v := by positivity
  have k6 : 0 ≤ d * v := by positivity
  have k7 : 0 ≤ d ^ 2 * v := by positivity
  have k8 : 0 ≤ d ^ 2 * f * v := by positivity
  have k9 : 0 ≤ d ^ 3 := by positivity
  have k10 : 0 ≤ f * (d - 9 / 20) ^ 2 := by positivity
  have k11 : 0 ≤ f * v * (d - 9 / 20) ^ 2 := by positivity
  have k12 : 0 ≤ f ^ 2 * v * (d - 9 / 20) ^ 2 := by positivity
  have k13 : 0 ≤ d * (d - 9 / 20) ^ 2 := by positivity
  have k14 : 0 ≤ d * f * (d - 9 / 20) ^ 2 := by positivity
  have k15 : 0 ≤ d * f ^ 2 * (d - 9 / 20) ^ 2 := by positivity
  have k16 : 0 ≤ d * f ^ 3 * (d - 9 / 20) ^ 2 := by positivity
  have k17 : 0 ≤ d * f ^ 4 * (d - 9 / 20) ^ 2 := by positivity
  have k18 : 0 ≤ (d - 9 / 20) ^ 2 := by positivity
  subst hu hv
  linarith

private theorem low_three_zero {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 1 / 5 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 < (3 / 4 - f * d - 3 / 4 * (1 - d) ^ 2 * (1 - 13 / 20 * f) ^ 2 * f - f * (1 - d) * d) * (1 + f) * (1 + d) - (d + 9 / 4 * (1 - d) ^ 2 * (1 - 13 / 20 * f) ^ 2 * f * (1 + f)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 5 * f - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have k0 : 0 ≤ g ^ 3 * v := by positivity
  have k1 : 0 ≤ u ^ 2 * g ^ 4 := by positivity
  have k2 : 0 ≤ d * v ^ 2 := by positivity
  have k3 : 0 ≤ d * u ^ 2 * g ^ 4 := by positivity
  have k4 : 0 ≤ d ^ 2 * v := by positivity
  have k5 : 0 ≤ d ^ 2 * g * v := by positivity
  have k6 : 0 ≤ d ^ 2 * g ^ 3 * v := by positivity
  have k7 : 0 ≤ d ^ 3 := by positivity
  have k8 : 0 ≤ g ^ 3 * (d - 1 / 4) ^ 2 := by positivity
  have k9 : 0 ≤ d * g * (d - 1 / 4) ^ 2 := by positivity
  have k10 : 0 ≤ d * g ^ 2 * (d - 1 / 4) ^ 2 := by positivity
  have k11 : 0 ≤ d * g ^ 3 * (d - 1 / 4) ^ 2 := by positivity
  have k12 : 0 ≤ d * g ^ 4 * (d - 1 / 4) ^ 2 := by positivity
  have k13 : 0 ≤ v ^ 2 * (f - 3 / 5) ^ 2 := by positivity
  have k14 : 0 ≤ g * v * (f - 3 / 5) ^ 2 := by positivity
  have k15 : 0 ≤ d * v ^ 2 * (f - 3 / 5) ^ 2 := by positivity
  have k16 : 0 ≤ d * g * (f - 3 / 5) ^ 2 := by positivity
  have k17 : 0 ≤ d ^ 2 * g ^ 2 * (f - 3 / 5) ^ 2 := by positivity
  have k18 : 0 ≤ d * (f - 3 / 5) ^ 2 * (d - 1 / 4) ^ 2 := by positivity
  subst hu hv hg
  linarith

private theorem low_three_one {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 1 / 5 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 < (3 / 4 - f + 3 / 4 * (1 - d) ^ 2 * (1 - (13 / 20 * f) ^ 2) * f - f * (1 - d) * d) * (1 + f) * (1 + d) - (1 - 9 / 4 * (1 - d) ^ 2 * (1 - (13 / 20 * f) ^ 2) * f * (1 + f)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 5 * f - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have k0 : 0 ≤ v := by positivity
  have k1 : 0 ≤ g * v := by positivity
  have k2 : 0 ≤ g * v ^ 2 := by positivity
  have k3 : 0 ≤ g * v ^ 3 := by positivity
  have k4 : 0 ≤ g ^ 2 * v ^ 2 := by positivity
  have k5 : 0 ≤ g ^ 3 * v := by positivity
  have k6 : 0 ≤ u * g * v := by positivity
  have k7 : 0 ≤ u * g ^ 2 := by positivity
  have k8 : 0 ≤ u ^ 2 * v := by positivity
  have k9 : 0 ≤ u ^ 2 * g := by positivity
  have k10 : 0 ≤ d * g ^ 3 * v := by positivity
  have k11 : 0 ≤ d * u * g * v := by positivity
  have k12 : 0 ≤ d * u * g ^ 2 := by positivity
  have k13 : 0 ≤ d * u * g ^ 3 := by positivity
  have k14 : 0 ≤ d * u * g ^ 4 := by positivity
  have k15 : 0 ≤ d * u ^ 2 := by positivity
  have k16 : 0 ≤ d ^ 2 * v := by positivity
  have k17 : 0 ≤ d ^ 2 * u * g ^ 2 := by positivity
  have k18 : 0 ≤ d ^ 2 * u * g ^ 4 := by positivity
  subst hu hv hg
  linarith

private theorem low_four_zero {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    (1 - d) / 2 * (1 - f * d) - (1 - d) ^ 2 / 16 - (1 - d) * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) / 2 - (1 - d) * d < 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ u * v := by positivity
  have k1 : 0 ≤ u * f * v := by positivity
  have k2 : 0 ≤ d * v := by positivity
  have k3 : 0 ≤ d * f * v := by positivity
  have k4 : 0 ≤ d ^ 2 := by positivity
  have k5 : 0 ≤ f * (d - 3 / 20) ^ 2 := by positivity
  have k6 : 0 ≤ f ^ 2 * (d - 3 / 20) ^ 2 := by positivity
  have k7 : 0 ≤ d * u * (f - 7 / 10) ^ 2 := by positivity
  subst hu hv
  linarith

private theorem low_four_one {d f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    0 < (1 + (1 - d - (1 + 2 * d) / 4) / 2) * (1 - f) - (1 + (1 - d - (1 + 2 * d) / 4) / 2) ^ 2 / 4 - (1 - d - (1 + 2 * d) / 4) * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) / 2 + 3 / 4 * (1 - d) ^ 2 * f - (1 - 9 / 4 * (1 - d) ^ 2 * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - d - f * (1 + d) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have k0 : 0 ≤ u ^ 2 * f := by positivity
  have k1 : 0 ≤ u ^ 2 * f ^ 2 := by positivity
  have k2 : 0 ≤ u ^ 3 := by positivity
  have k3 : 0 ≤ u ^ 4 * f := by positivity
  have k4 : 0 ≤ d * v ^ 2 := by positivity
  have k5 : 0 ≤ d * u ^ 2 * f ^ 2 := by positivity
  have k6 : 0 ≤ d * u ^ 3 := by positivity
  have k7 : 0 ≤ d ^ 2 * v := by positivity
  have k8 : 0 ≤ d ^ 2 * v ^ 2 := by positivity
  have k9 : 0 ≤ d ^ 2 * u ^ 2 * f := by positivity
  have k10 : 0 ≤ d ^ 2 * u ^ 2 * f ^ 2 := by positivity
  have k11 : 0 ≤ d ^ 3 * v := by positivity
  have k12 : 0 ≤ d ^ 3 * f * v := by positivity
  have k13 : 0 ≤ d ^ 4 := by positivity
  subst hu hv
  linarith

private theorem low_four_alt {d p : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (dp : d ≤ 2 * p - 1) (p1 : p ≤ 1) :
    0 < p ^ 2 * ((1 - d) * (p - d + ((1 - d) ^ 2 - (p - d) * (1 + 2 * d) / 4) / 2) * p - (p - d + ((1 - d) ^ 2 - (p - d) * (1 + 2 * d) / 4) / 2) ^ 2 / 4 - (1 - d) ^ 2 * ((1 - d) ^ 2 - (p - d) * (1 + 2 * d) / 4) / 2) + (1 - d) * ((1 - d) ^ 2 - (p - d) * (1 + 2 * d) / 4) * d * (1 - p) * (4 + p) / 5 + 3 / 4 * (1 - d) ^ 2 * (p - d) ^ 2 * (1 - p) * p - (1 - d) ^ 2 * ((p - d) * p ^ 2 - 9 / 4 * (1 - d) * (p - d) ^ 2 * (1 - p)) / 2 - (1 - d) ^ 3 * d * p ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 2 * p - 1 - d := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - p := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by linarith
  have k0 : 0 ≤ v ^ 2 * q ^ 2 := by positivity
  have k1 : 0 ≤ u ^ 2 * v * q := by positivity
  have k2 : 0 ≤ u ^ 2 * v ^ 2 * q := by positivity
  have k3 : 0 ≤ u ^ 2 * v ^ 3 * q := by positivity
  have k4 : 0 ≤ u ^ 3 * q := by positivity
  have k5 : 0 ≤ u ^ 3 * v * q := by positivity
  have k6 : 0 ≤ u ^ 3 * v ^ 2 * q := by positivity
  have k7 : 0 ≤ u ^ 5 := by positivity
  have k8 : 0 ≤ d * v ^ 2 := by positivity
  have k9 : 0 ≤ d * v ^ 3 := by positivity
  have k10 : 0 ≤ d * v ^ 3 * q := by positivity
  have k11 : 0 ≤ d * u * v ^ 2 := by positivity
  have k12 : 0 ≤ d * u * v ^ 3 := by positivity
  have k13 : 0 ≤ d * u ^ 2 * q ^ 2 := by positivity
  have k14 : 0 ≤ d * u ^ 3 * q := by positivity
  have k15 : 0 ≤ d * u ^ 3 * v * q := by positivity
  have k16 : 0 ≤ d ^ 2 * u * v ^ 2 := by positivity
  have k17 : 0 ≤ d ^ 2 * u ^ 3 := by positivity
  have k18 : 0 ≤ d ^ 2 * u ^ 3 * q := by positivity
  have k19 : 0 ≤ d ^ 3 * v := by positivity
  have k20 : 0 ≤ d ^ 3 * u * v := by positivity
  have k21 : 0 ≤ d ^ 4 * v * q := by positivity
  have k22 : 0 ≤ d ^ 5 := by positivity
  subst hu hv hq
  linarith

private theorem low_six_alt {d p : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (dp : d ≤ 2 * p - 1) (p1 : p ≤ 5 / 6) :
    0 < (1 + d) * ((1 - d) * (p - d) * p ^ 2 - (p - d) ^ 2 * p / 4 + 3 / 4 * (1 - d) ^ 2 * (p - d) ^ 2 * (1 - p) - (1 - d) ^ 3 * d * (1 - p)) - (1 - d) * (p - d) * p ^ 2 + 9 / 4 * (1 - d) ^ 2 * (p - d) ^ 2 * (1 - p) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 2 * p - 1 - d := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 5 - 6 * p := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by linarith
  have k0 : 0 ≤ v * q := by positivity
  have k1 : 0 ≤ u * v ^ 2 * q := by positivity
  have k2 : 0 ≤ u ^ 2 := by positivity
  have k3 : 0 ≤ u ^ 2 * q := by positivity
  have k4 : 0 ≤ u ^ 2 * v * q := by positivity
  have k5 : 0 ≤ u ^ 3 := by positivity
  have k6 : 0 ≤ u ^ 3 * q := by positivity
  have k7 : 0 ≤ u ^ 3 * v ^ 2 * q := by positivity
  have k8 : 0 ≤ u ^ 4 * v * q := by positivity
  have k9 : 0 ≤ u ^ 5 := by positivity
  have k10 : 0 ≤ d * v := by positivity
  have k11 : 0 ≤ d * v ^ 2 := by positivity
  have k12 : 0 ≤ d * v ^ 2 * q := by positivity
  have k13 : 0 ≤ d * u * v ^ 2 := by positivity
  have k14 : 0 ≤ d * u ^ 4 * q := by positivity
  have k15 : 0 ≤ d ^ 2 * u * v * q ^ 2 := by positivity
  have k16 : 0 ≤ d ^ 3 * u * v * q := by positivity
  have k17 : 0 ≤ d ^ 3 * u ^ 2 := by positivity
  have k18 : 0 ≤ d ^ 3 * u ^ 2 * q := by positivity
  have k19 : 0 ≤ d ^ 5 := by positivity
  subst hu hv hq
  linarith
/-! ## The six inequalities -/

/-- A quadratic polynomial that is at most 0 at 0 and positive at `s₀` and at 1 is positive between them. -/
private theorem quadratic_between {A B C s s₀ : ℝ} (s0 : 0 < s₀) (h0 : s₀ ≤ s) (h1 : s ≤ 1) (C0 : C ≤ 0) (l : 0 < C + B * s₀ + A * s₀ ^ 2) (r : 0 < C + B + A) :
    0 < C + B * s + A * s ^ 2 := by
  rcases h1.eq_or_lt with rfl | h1
  · linarith
  have p1 : 0 < s * (1 - s) * (C + B * s₀ + A * s₀ ^ 2) := mul_pos (mul_pos (s0.trans_le h0) (sub_pos.2 h1)) l
  have p2 := mul_nonneg (mul_nonneg (mul_nonneg s0.le (s0.le.trans h0)) (sub_nonneg.2 h0)) r.le
  have p3 := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.2 C0) (sub_nonneg.2 h0)) (sub_pos.2 h1).le) (sub_pos.2 (h0.trans_lt h1)).le
  refine pos_of_mul_pos_right (a := (1 - s₀) * s₀) ?_ (mul_pos (sub_pos.2 (h0.trans_lt h1)) s0).le
  linarith

private theorem low_table_one {d p f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) (dp : d ≤ p) (p1 : p ≤ 1) :
    0 < 3 / 4 - f * p + 3 / 4 * (p - d) ^ 2 * f - (p - 9 / 4 * (p - d) ^ 2 * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d := by
  have a := low_one_zero d0 d1 f0 f1
  have b := low_one_one d0 d1 f0 f1
  have n0 : 0 < 1 - d := by linarith
  obtain ⟨s, hs⟩ : ∃ s, p = d + (1 - d) * s := ⟨(p - d) / (1 - d), by field_simp; ring⟩
  have s0 : 0 ≤ s := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - d) * s) n0
  have s1 : s ≤ 1 := le_of_mul_le_mul_left (by linarith : (1 - d) * s ≤ (1 - d) * 1) n0
  have q : 0 ≤ (3 / 4 * f + 9 / 8 * (1 - d) * f * (1 + f)) * (1 - d) ^ 2 * (s - (1 - 13 / 20 * f)) ^ 2 := by positivity
  rcases s1.eq_or_lt with rfl | s1
  · subst hs; linarith
  have i1 := mul_pos (sub_pos.2 s1) a
  have i2 := mul_nonneg s0 b.le
  subst hs; linarith

private theorem low_table_three {d p f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 1 / 5 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) (dp : d ≤ p) (p1 : p ≤ 1) :
    p - 9 / 4 * (p - d) ^ 2 * f * (1 + f) < (3 / 4 - f * p + 3 / 4 * (p - d) ^ 2 * f - f * (1 - d) * d) * (1 + f) * (1 + d) := by
  have a := low_three_zero d0 d1 f0 f1
  have b := low_three_one d0 d1 f0 f1
  have n0 : 0 < 1 - d := by linarith
  have f0' : 0 ≤ f := by linarith
  obtain ⟨s, hs⟩ : ∃ s, p = d + (1 - d) * s := ⟨(p - d) / (1 - d), by field_simp; ring⟩
  have s0 : 0 ≤ s := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - d) * s) n0
  have s1 : s ≤ 1 := le_of_mul_le_mul_left (by linarith : (1 - d) * s ≤ (1 - d) * 1) n0
  have q : 0 ≤ (3 / 4 * f * (1 + f) * (1 + d) + 9 / 4 * f * (1 + f)) * (1 - d) ^ 2 * (s - (1 - 13 / 20 * f)) ^ 2 := by positivity
  rcases s1.eq_or_lt with rfl | s1
  · subst hs; linarith
  have i1 := mul_pos (sub_pos.2 s1) a
  have i2 := mul_nonneg s0 b.le
  subst hs; linarith

private theorem low_table_two {d p f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 < f) (f1 : f ≤ 1 / 5) (p1 : p ≤ 1) :
    p - 9 / 4 * (p - d) ^ 2 * f * (1 + f) < ((1 - d) ^ 2 + d - 2 * (1 - d) * (f * p) + 3 / 4 * (p - d) ^ 2 * f - f * (1 - d) * d) * (1 + f) * (1 + d) := by
  have k : 0 < 1 + 6 * d ^ 3 + 5 * (1 - p) + (1 + f) * (9 / 4 * (p - d) ^ 2 + (1 + d) * (3 / 4 * (p - d) ^ 2 - 2 * (1 - d) * p - (1 - d) * d)) := by
    have k0 : 0 < 1 + 6 * d ^ 3 + 5 * (1 - p) + (9 / 4 * (p - d) ^ 2 + (1 + d) * (3 / 4 * (p - d) ^ 2 - 2 * (1 - d) * p - (1 - d) * d)) := by
      nlinarith [mul_nonneg d0 (sub_nonneg.2 p1), mul_nonneg d0 (sub_nonneg.2 d1), sq_nonneg (d - 2 / 5), mul_nonneg d0 (sq_nonneg (d - 2 / 5)), mul_nonneg d0 (sq_nonneg (p - d)), sq_nonneg (p - 1)]
    have k1 : 0 < 1 + 6 * d ^ 3 + 5 * (1 - p) + 6 / 5 * (9 / 4 * (p - d) ^ 2 + (1 + d) * (3 / 4 * (p - d) ^ 2 - 2 * (1 - d) * p - (1 - d) * d)) := by
      nlinarith [mul_nonneg d0 (sub_nonneg.2 p1), mul_nonneg d0 (sub_nonneg.2 d1), sq_nonneg (d - 2 / 5), mul_nonneg d0 (sq_nonneg (d - 2 / 5)), mul_nonneg d0 (sq_nonneg (p - d)), sq_nonneg (p - 1)]
    linarith [mul_pos f0 k1, mul_nonneg (sub_nonneg.2 f1) k0.le]
  have i1 := mul_pos f0 k
  have i2 := mul_nonneg (sub_nonneg.2 f1) (by positivity : 0 ≤ d ^ 3)
  have i3 := mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 p1)
  linarith

private theorem low_table_five {d s f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 < f) (f1 : f ≤ 1 / 5) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    s - 9 / 4 * ((1 - d) * s) ^ 2 * f * (1 + f) < ((1 - d) ^ 2 + s * d - 2 * (1 - d) * (f * (d + (1 - d) * s)) + 3 / 4 * ((1 - d) * s) ^ 2 * f - f * (1 - d) * d) * (1 + f) * (1 + d) := by
  have q : 0 ≤ (1 - s) * (1 - d - d ^ 2) := mul_nonneg (sub_nonneg.2 s1) (by nlinarith)
  have k : 0 < 5 * d ^ 3 + 5 * ((1 - s) * (1 - d - d ^ 2)) + ((1 - d) ^ 2 + s * d) * (1 + d) + (1 + f) * (9 / 4 * ((1 - d) * s) ^ 2 + (1 + d) * (3 / 4 * ((1 - d) * s) ^ 2 - 2 * (1 - d) * (d + (1 - d) * s) - (1 - d) * d)) := by
    have k0 : 0 < 5 * d ^ 3 + 5 * ((1 - s) * (1 - d - d ^ 2)) + ((1 - d) ^ 2 + s * d) * (1 + d) + (9 / 4 * ((1 - d) * s) ^ 2 + (1 + d) * (3 / 4 * ((1 - d) * s) ^ 2 - 2 * (1 - d) * (d + (1 - d) * s) - (1 - d) * d)) := by
      nlinarith [mul_nonneg d0 (sub_nonneg.2 s1), mul_nonneg d0 (sub_nonneg.2 d1), sq_nonneg (d - 2 / 5), mul_nonneg d0 (sq_nonneg (d - 2 / 5)), mul_nonneg d0 (sq_nonneg ((1 - d) * s)), sq_nonneg ((1 - d) * (s - 1)), mul_nonneg d0 s0, mul_nonneg (mul_nonneg d0 (sub_nonneg.2 d1)) (sub_nonneg.2 s1)]
    have k1 : 0 < 5 * d ^ 3 + 5 * ((1 - s) * (1 - d - d ^ 2)) + ((1 - d) ^ 2 + s * d) * (1 + d) + 6 / 5 * (9 / 4 * ((1 - d) * s) ^ 2 + (1 + d) * (3 / 4 * ((1 - d) * s) ^ 2 - 2 * (1 - d) * (d + (1 - d) * s) - (1 - d) * d)) := by
      nlinarith [mul_nonneg d0 (sub_nonneg.2 s1), mul_nonneg d0 (sub_nonneg.2 d1), sq_nonneg (d - 2 / 5), mul_nonneg d0 (sq_nonneg (d - 2 / 5)), mul_nonneg d0 (sq_nonneg ((1 - d) * s)), sq_nonneg ((1 - d) * (s - 1)), mul_nonneg d0 s0, mul_nonneg (mul_nonneg d0 (sub_nonneg.2 d1)) (sub_nonneg.2 s1)]
    linarith [mul_pos f0 k1, mul_nonneg (sub_nonneg.2 f1) k0.le]
  have i1 := mul_pos f0 k
  have i2 := mul_nonneg (sub_nonneg.2 f1) (by positivity : 0 ≤ d ^ 3)
  have i3 := mul_nonneg (sub_nonneg.2 f1) q
  linarith

/-- The letters at the lower end of `s`, where `p (1 + f) = 1`. -/
private theorem low_alt {d f : ℝ} (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) :
    ∃ P s₀ : ℝ, 0 < P ∧ P ≤ 1 ∧ d ≤ 2 * P - 1 ∧ f = (1 - P) / P ∧ s₀ = (P - d) / (1 - d) ∧ 0 < P - d ∧ P * (1 + f) = 1 := by
  have F : 0 < 1 + f := by linarith
  have e : 1 / (1 + f) * (1 + f) = 1 := by field_simp
  have P0 : 0 < 1 / (1 + f) := by positivity
  have i1 : d ≤ 2 * (1 / (1 + f)) - 1 := by
    have : (1 + d) ≤ 2 / (1 + f) := by rw [le_div_iff₀ F]; linarith
    have e2 : 2 / (1 + f) = 2 * (1 / (1 + f)) := by ring
    linarith
  have i2 : 1 / (1 + f) ≤ 1 := by rw [div_le_one F]; linarith
  refine ⟨1 / (1 + f), _, P0, i2, i1, by field_simp; ring, rfl, ?_, e⟩
  rcases f0.eq_or_lt with h | h
  · rw [← h]; norm_num; linarith
  · have : 1 / (1 + f) < 1 := by rw [div_lt_one F]; linarith
    linarith

private theorem low_table_six {d s f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 1 / 5 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) (s1 : s ≤ 1) (alt : 1 ≤ (d + (1 - d) * s) * (1 + f)) :
    s - 9 / 4 * ((1 - d) * s) ^ 2 * f * (1 + f) < (s * (1 - f * (d + (1 - d) * s)) - s ^ 2 / 4 + 3 / 4 * ((1 - d) * s) ^ 2 * f - f * (1 - d) * d) * (1 + f) * (1 + d) := by
  obtain ⟨P, s₀, P0, P1, dP, hf, hs, g0, e⟩ := low_alt d1 (by linarith) f1
  have n0 : 0 < 1 - d := by linarith
  have f0' : 0 ≤ f := by linarith
  have P2 : P ≤ 5 / 6 := by nlinarith
  have s0 : 0 < s₀ := hs ▸ div_pos g0 n0
  have le : s₀ ≤ s := by
    rw [hs, div_le_iff₀ n0]
    have := le_of_mul_le_mul_right (by linarith : P * (1 + f) ≤ (d + (1 - d) * s) * (1 + f)) (by linarith)
    linarith
  have t := low_table_three d0 d1 f0 f1 (by linarith : d ≤ 1) le_rfl
  have l := low_six_alt d0 d1 dP P2
  have k := quadratic_between (A := (-f * (1 - d) - 1 / 4 + 3 / 4 * (1 - d) ^ 2 * f) * (1 + f) * (1 + d) + 9 / 4 * (1 - d) ^ 2 * f * (1 + f)) (B := (1 - f * d) * (1 + f) * (1 + d) - 1) (C := -(f * (1 - d) * d * (1 + f) * (1 + d))) s0 le s1
    (neg_nonpos.2 (by positivity)) ?_ (by linarith)
  · linarith
  · refine pos_of_mul_pos_right (a := P ^ 2 * (1 - d) ^ 2) (lt_of_lt_of_eq l ?_) (by positivity)
    rw [hf, hs]; field_simp; ring

private theorem low_table_four {d s f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f * (1 + d) ≤ 1 - d) (s1 : s ≤ 1) (alt : 1 ≤ (d + (1 - d) * s) * (1 + f)) :
    0 < (s + (1 - d - s * (1 + 2 * d) / 4) / 2) * (1 - f * (d + (1 - d) * s)) - (s + (1 - d - s * (1 + 2 * d) / 4) / 2) ^ 2 / 4 - (1 - d - s * (1 + 2 * d) / 4) * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) / 2
      + 3 / 4 * ((1 - d) * s) ^ 2 * f - (s - 9 / 4 * ((1 - d) * s) ^ 2 * f * (1 + f)) * (1 - d) / 2 - (1 - d) * d := by
  obtain ⟨P, s₀, P0, P1, dP, hf, hs, g0, e⟩ := low_alt d1 f0 f1
  have n0 : 0 < 1 - d := by linarith
  have s0 : 0 < s₀ := hs ▸ div_pos g0 n0
  have le : s₀ ≤ s := by
    rw [hs, div_le_iff₀ n0]
    have := le_of_mul_le_mul_right (by linarith : P * (1 + f) ≤ (d + (1 - d) * s) * (1 + f)) (by linarith)
    linarith
  have z := low_four_zero d0 d1 f0 f1
  have t := low_four_one d0 d1 f0 f1
  have l := low_four_alt d0 d1 dP P1
  have k := quadratic_between (A := -(7 - 2 * d) / 8 * (f * (1 - d)) - ((7 - 2 * d) / 8) ^ 2 / 4 + 3 / 4 * (1 - d) ^ 2 * f + 9 / 8 * (1 - d) ^ 3 * f * (1 + f))
    (B := (7 - 2 * d) / 8 * (1 - f * d) - (1 - d) / 2 * (f * (1 - d)) - (1 - d) * (7 - 2 * d) / 32 + (1 + 2 * d) / 8 * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) - (1 - d) / 2)
    (C := (1 - d) / 2 * (1 - f * d) - (1 - d) ^ 2 / 16 - (1 - d) * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) / 2 - (1 - d) * d) s0 le s1 z.le ?_ (by linarith)
  · linarith
  · refine pos_of_mul_pos_right (a := P ^ 2 * (1 - d) ^ 2) (lt_of_lt_of_eq l ?_) (by positivity)
    rw [hf, hs]; field_simp; ring

/-! ## The lengths -/

/-- The bound for `f`, and the bound for `X`. -/
private theorem low_f {d a b y t X f : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (a0 : 0 ≤ a) (bd : b ≤ d) (hy : y = 1 - b) (hX : X = y - a) (X0 : 0 < X) (f0 : 0 < f) (t0 : 0 < t)
    (two : f * (d + X) ≤ t * (X - d * f)) (K : t * y ≤ 1 - d) : f * (1 + d) ≤ 1 - d ∧ 2 * d * f ≤ X * (1 - f) := by
  have y0 : 0 < y := by linarith
  have ny : 1 - d ≤ y := by linarith
  have U : 0 < X - d * f := pos_of_mul_pos_right ((by positivity : 0 < f * (d + X)).trans_le two) t0.le
  have i1 : f * (y * (d + X) + d * (1 - d)) ≤ (1 - d) * X := by
    have := mul_le_mul_of_nonneg_left two y0.le
    have := mul_le_mul_of_nonneg_right K U.le
    linarith
  have i2 : 0 < (1 - d) - f * y := by
    refine pos_of_mul_pos_right (a := X) ?_ X0.le
    have : 0 < f * d * (y + (1 - d)) := by have : 0 < 1 - d := by linarith
                                           positivity
    linarith
  constructor
  · refine le_of_mul_le_mul_right (a := y) ?_ y0
    have j1 := mul_le_mul_of_nonneg_right (by linarith : X ≤ y) i2.le
    have j2 := mul_nonneg f0.le (mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ y - d))
    linarith
  · refine le_of_mul_le_mul_left (a := 1 - d) ?_ (by linarith)
    have := mul_nonneg f0.le (mul_nonneg (sub_nonneg.2 ny) (add_pos d0 X0).le)
    linarith

/-- A concave function of `t`, positive at both ends `f` and `n / y`, is positive. -/
private theorem low_concave {B β c f t n y : ℝ} (y0 : 0 < y) (β0 : 0 ≤ β) (ft : f ≤ t) (tn : t * y ≤ n) (l : c < (1 + f) * (B - f * β)) (r : c * y < (y + n) * (B - n / y * β)) :
    c < (1 + t) * (B - t * β) := by
  obtain ⟨T, hT⟩ : ∃ T, T = n / y := ⟨_, rfl⟩
  have e : n = T * y := by rw [hT]; field_simp
  rw [← hT] at r
  subst e
  have tT : t ≤ T := le_of_mul_le_mul_right tn y0
  have r' : c < (1 + T) * (B - T * β) := lt_of_mul_lt_mul_right (by linarith : c * y < (1 + T) * (B - T * β) * y) y0.le
  rcases tT.eq_or_lt with rfl | tT
  · exact r'
  refine lt_of_mul_lt_mul_left (a := T - f) ?_ (by linarith)
  have i1 := mul_pos (sub_pos.2 tT) (sub_pos.2 l)
  have i2 := mul_nonneg (sub_nonneg.2 ft) (sub_pos.2 r').le
  have i3 := mul_nonneg β0 (mul_nonneg (mul_nonneg (sub_nonneg.2 ft) (sub_pos.2 tT).le) (by linarith : 0 ≤ T - f))
  linarith

/-- The case in which the coefficient of `H` is at most 0. In the two cases `r` is `p` or 1. -/
private theorem low_third {d S r f B u : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (S0 : 0 < S) (dr : d < r) (r1 : r ≤ 1) (f0 : 0 < f) (f1 : f * (1 + d) ≤ 1 - d) (uf : u ≤ f)
    (hC : S * r ≤ 9 / 4 * (S * (r - d)) ^ 2 * f * (1 + f)) (hB : ∀ G, 0 ≤ G → G ≤ S → G * (1 - u) - G ^ 2 / 4 ≤ B) :
    (1 - d) * d < B + 3 / 4 * (S * (r - d)) ^ 2 * f := by
  have n0 : 0 < 1 - d := by linarith
  have r0 := d0.trans dr
  have F2 : (1 + f) * (1 + d) ≤ 2 := by linarith
  have F : f * (1 + f) * (1 + d) ^ 2 ≤ 2 * (1 - d) := by
    have := mul_le_mul f1 F2 (by positivity) n0.le
    linarith
  have m1 : 2 * (1 + d) ^ 2 ≤ 9 * (1 - d) ^ 3 * S := by
    have i1 : (r - d) ^ 2 ≤ r * (1 - d) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 r1) (by nlinarith : 0 ≤ r - d ^ 2)]
    have i2 : 4 * r ≤ 9 * S * (r - d) ^ 2 * (f * (1 + f)) := le_of_mul_le_mul_left (by linarith : S * (4 * r) ≤ S * (9 * S * (r - d) ^ 2 * (f * (1 + f)))) S0
    refine le_of_mul_le_mul_left (a := 2 * r) ?_ (by positivity)
    have i3 := mul_le_mul_of_nonneg_right i2 (by positivity : 0 ≤ (1 + d) ^ 2)
    have i4 := mul_le_mul_of_nonneg_left F (by positivity : 0 ≤ 9 * S * (r - d) ^ 2)
    have i5 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 18 * S * (1 - d))
    linarith
  have m2 : 2 * (1 + d) ^ 2 ≤ 9 * (1 - d) ^ 3 * (S * r) := by
    have i0 : r - d ≤ r * (1 - d) := by nlinarith
    have i1 : (r - d) ^ 2 ≤ r ^ 2 * (1 - d) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (sub_pos.2 dr).le i0 2
    have i2 : 4 * r ≤ 9 * S * (r - d) ^ 2 * (f * (1 + f)) := le_of_mul_le_mul_left (by linarith : S * (4 * r) ≤ S * (9 * S * (r - d) ^ 2 * (f * (1 + f)))) S0
    refine le_of_mul_le_mul_left (a := 2 * r) ?_ (by positivity)
    have i3 := mul_le_mul_of_nonneg_right i2 (by positivity : 0 ≤ (1 + d) ^ 2)
    have i4 := mul_le_mul_of_nonneg_left F (by positivity : 0 ≤ 9 * S * (r - d) ^ 2)
    have i5 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 18 * S * (1 - d))
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 3 / 4 * (S * (r - d)) ^ 2 * f := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have m3 : (1 + d) ^ 3 ≤ 27 * (1 - d) ^ 3 * q := by
    have i1 : S * r ≤ 3 * q * (1 + f) := by rw [hq]; linarith
    have i2 := mul_le_mul_of_nonneg_left F2 (by positivity : 0 ≤ 3 * q)
    have i3 := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ 1 + d)
    have i4 := mul_le_mul_of_nonneg_left (by linarith : S * r * (1 + d) ≤ 6 * q) (by positivity : 0 ≤ 9 * (1 - d) ^ 3)
    have i5 := mul_le_mul_of_nonneg_right m2 (by positivity : 0 ≤ 1 + d)
    linarith
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * d / (1 + d) := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have eW : W * (1 + d) = 2 * d := by rw [hW]; field_simp
  have Wu : W ≤ 1 - u := le_of_mul_le_mul_right (a := 1 + d) (by linarith [mul_le_mul_of_nonneg_right uf (by linarith : 0 ≤ 1 + d)]) (by linarith)
  rw [← hq]
  rcases le_total S (2 * W) with c | c
  · have b := hB S S0.le le_rfl
    have i1 := mul_le_mul_of_nonneg_left Wu S0.le
    have i2 := mul_nonneg S0.le (sub_nonneg.2 c)
    have i3 : S * W / 2 ≤ B := by linarith
    have i4 := mul_le_mul_of_nonneg_right m1 W0.le
    have i5 : 2 * (1 + d) * (2 * d) ≤ 18 * (1 - d) ^ 3 * B := by
      have e1 : 2 * (1 + d) ^ 2 * W = 2 * (1 + d) * (2 * d) := by rw [← eW]; ring
      have := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 18 * (1 - d) ^ 3)
      linarith
    have k : 27 * (1 - d) ^ 4 * d < (1 + d) * (1 + 8 * d + d ^ 2) := by
      nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1), sq_nonneg (d - 1 / 5), mul_nonneg d0.le (sq_nonneg (d - 1 / 5)), mul_nonneg d0.le (sq_nonneg (d * (d - 1 / 5))), mul_nonneg d0.le (mul_nonneg d0.le (sub_nonneg.2 d1)), sq_nonneg (d * (d - 1 / 5))]
    refine lt_of_mul_lt_mul_left (a := 27 * (1 - d) ^ 3) ?_ (by positivity)
    linarith
  · have b := hB (2 * W) (by linarith) c
    have i1 := mul_le_mul_of_nonneg_left Wu W0.le
    have i3 : W ^ 2 ≤ B := by linarith
    have k : 27 * (1 - d) ^ 4 * d * (1 + d) ^ 2 < 108 * d ^ 2 * (1 - d) ^ 3 + (1 + d) ^ 5 := by
      nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1), sq_nonneg (d - 1 / 10), mul_nonneg d0.le (sq_nonneg (d - 1 / 10)), mul_nonneg d0.le (sq_nonneg (d * (d - 1 / 5))), mul_nonneg d0.le (mul_nonneg d0.le (sub_nonneg.2 d1)), sq_nonneg (d * (d - 1 / 5)), sq_nonneg (d * (d - 1 / 10))]
    refine lt_of_mul_lt_mul_left (a := 27 * (1 - d) ^ 3 * (1 + d) ^ 2) ?_ (by positivity)
    have j1 := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 27 * (1 - d) ^ 3 * (1 + d) ^ 2)
    have e1 : 27 * (1 - d) ^ 3 * (1 + d) ^ 2 * W ^ 2 = 27 * (1 - d) ^ 3 * (2 * d) ^ 2 := by rw [← eW]; ring
    have j2 := mul_le_mul_of_nonneg_left m3 (by positivity : 0 ≤ (1 + d) ^ 2)
    linarith

/-- The bound for `y² / ((y + d) (y + n))`, with `m = y - n`. -/
private theorem low_H {d y : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) : y ^ 2 ≤ (y + d) * (y + (1 - d)) * ((1 - d) / 2 + (y - (1 - d)) * (1 + 2 * d) / 4) := by
  obtain ⟨m, hm⟩ : ∃ m, y = 1 - d + m := ⟨y - (1 - d), by ring⟩
  have m0 : 0 ≤ m := by linarith
  have n0 : 0 ≤ 1 - 2 * d := by linarith
  have k : 0 ≤ m ^ 2 * ((1 + 2 * d) * m / 4 + (1 + 2 * d) * (3 - 2 * d) / 4 - (1 + d) / 2) := by
    refine mul_nonneg (sq_nonneg m) ?_
    nlinarith [mul_nonneg d0.le n0, mul_nonneg (by linarith : 0 ≤ 1 + 2 * d) m0]
  rw [hm]
  linarith

/-- The two ends together: no solution if `c > 0` and both end inequalities hold. Here `B` is the part without `H` and `t`. -/
private theorem low_ends {d y t X f H c B : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) (y1 : y ≤ 1) (X0 : 0 < X) (Xy : X ≤ y) (f0 : 0 < f) (t0 : 0 < t)
    (two : f * (d + X) ≤ t * (X - d * f)) (one : H * (d + X) * (1 + t) ≤ X) (K : t * y ≤ 1 - d) (c0 : 0 < c) (main : B ≤ c * H + t * (y * (1 - y)))
    (l : c < (B - f * (1 - d) * d) * (1 + f) * (1 + d))
    (r : c * ((1 - d) / 2 + (y - (1 - d)) * (1 + 2 * d) / 4) < B - (1 - d) * (1 - y)) : False := by
  have y0 : 0 < y := by linarith
  have D0 : 0 < d + X := by linarith
  have ft : f ≤ t := by
    refine le_of_mul_le_mul_right (a := d + X) ?_ D0
    linarith [mul_nonneg t0.le (mul_nonneg d0.le f0.le), mul_nonneg t0.le d0.le]
  obtain ⟨q, hq⟩ : ∃ q, q = X / (d + X) := ⟨_, rfl⟩
  have q1 : q * (1 + d) ≤ 1 := by rw [hq, div_mul_eq_mul_div, div_le_one D0]; nlinarith
  have q2 : q * (y + d) ≤ y := by rw [hq, div_mul_eq_mul_div, div_le_iff₀ D0]; nlinarith
  have q3 : H * (1 + t) ≤ q := by rw [hq, le_div_iff₀ D0]; linarith
  have β : y * (1 - y) ≤ (1 - d) * d := by nlinarith [mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ y - d)]
  have k := low_concave (B := B) (β := y * (1 - y)) (c := c * q) (f := f) (t := t) (n := 1 - d) y0 (mul_nonneg y0.le (sub_nonneg.2 y1)) ft K ?_ ?_
  · have i1 := mul_le_mul_of_nonneg_right main (by linarith : 0 ≤ 1 + t)
    have i2 := mul_le_mul_of_nonneg_left q3 c0.le
    linarith
  · refine lt_of_mul_lt_mul_right (a := 1 + d) ?_ (by linarith)
    have i1 := mul_le_mul_of_nonneg_left q1 c0.le
    have i2 := mul_le_mul_of_nonneg_left β (by positivity : 0 ≤ f * (1 + f) * (1 + d))
    linarith
  · have e : (1 - d) / y * (y * (1 - y)) = (1 - d) * (1 - y) := by field_simp
    rw [e]
    refine lt_of_mul_lt_mul_right (a := y + d) ?_ (by linarith)
    have i1 := mul_le_mul_of_nonneg_left q2 (mul_pos c0 y0).le
    have i2 := mul_le_mul_of_nonneg_left (low_H d0 d1 ny) c0.le
    have i3 := mul_lt_mul_of_pos_left r (by nlinarith : 0 < (y + d) * (y + (1 - d)))
    linarith

/-- The end `t = n / y` in the case with the coefficients `s`, from `low_table_four`. Here `w` is the number `9 / 4 (p - d)² f (1 + f)` and `D` is `(1 - a - e)²`. -/
private theorem low_end_four {d a y X f s w u q D : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (ny : 1 - d ≤ y) (X1 : 2 * d * f ≤ X * (1 - f)) (hX : X = y - a) (X0 : 0 < X)
    (f0 : 0 < f) (f1 : f * (1 + d) ≤ 1 - d) (s0 : 0 ≤ s) (s1 : s ≤ 1) (w0 : 0 ≤ w) (sq : ∀ G, 0 ≤ G → G * (1 - u) - G ^ 2 / 4 ≤ D + G * a)
    (i1 : 0 < (s + (1 - d - s * (1 + 2 * d) / 4) / 2) * (1 - u) - (s + (1 - d - s * (1 + 2 * d) / 4) / 2) ^ 2 / 4 - (1 - d - s * (1 + 2 * d) / 4) * (1 - d - 2 * d * (f * (1 + 4 / 5 * f))) / 2
      + q - (s - w) * (1 - d) / 2 - (1 - d) * d) :
    (s - w) * ((1 - d) / 2 + (y - (1 - d)) * (1 + 2 * d) / 4) < D + s * a + q - (1 - d) * (1 - y) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - d - s * (1 + 2 * d) / 4 := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; linarith [mul_nonneg (sub_nonneg.2 s1) (by linarith : 0 ≤ 1 + 2 * d)]
  have i2 := sq (s + k / 2) (by linarith)
  have i3 := mul_nonneg w0 (mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ 1 + 2 * d))
  have f2 : f < 1 := by linarith [mul_nonneg f0.le d0.le]
  have X2 : 2 * d * (f * (1 + 4 / 5 * f)) ≤ X := by
    have j1 := mul_le_mul_of_nonneg_right X1 (by positivity : 0 ≤ 1 + 4 / 5 * f)
    have j2 := mul_nonneg X0.le (by positivity : 0 ≤ f * (1 / 5 + 4 / 5 * f))
    linarith
  have i4 := mul_nonneg k0 (sub_nonneg.2 X2)
  have i5 := mul_nonneg k0 (sub_nonneg.2 ny)
  rw [← hk] at i1
  have e2 : s * (1 + 2 * d) / 4 = 1 - d - k := by rw [hk]; ring
  have e3 : s * ((y - (1 - d)) * (1 + 2 * d) / 4) = (y - (1 - d)) * (1 - d - k) := by rw [← e2]; ring
  rw [hX] at i4
  linarith

/-- **The numbers.** The inequality `main` is what a failure of the second product gives. The letter `α` is `(p - d) / (r - d)`. -/
theorem low_numbers {d a y p e t X f H R α : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (dp : d < p) (p1 : p ≤ 1) (a0 : 0 ≤ a) (ad : a ≤ d) (ny : 1 - d ≤ y) (y1 : y ≤ 1) (hX : X = y - a) (X0 : 0 < X)
    (f0 : 0 < f) (t0 : 0 < t) (H0 : 0 < H) (ef : e ≤ f * p) (alt : 1 - p ≤ e)
    (hα : p - d = α * (R - d)) (dR : d < R) (R1 : R ≤ 1) (α1 : α ≤ 1)
    (two : f * (d + X) ≤ t * (X - d * f)) (one : H * (d + X) * (1 + t) ≤ X) (K : t * y ≤ 1 - d)
    (main : (1 - a - e) ^ 2 + 3 / 4 * (p - d) ^ 2 * f + 9 / 4 * (p - d) ^ 2 * f * (1 + f) * H ≤ α * (R * H - a) + t * (y * (1 - y))) : False := by
  obtain ⟨f1, X1⟩ := low_f (b := 1 - y) d0 d1 a0 (by linarith) (by ring) hX X0 f0 t0 two K
  have n0 : 0 < 1 - d := by linarith
  have y0 : 0 < y := by linarith
  have uf : f * p ≤ f := by linarith [mul_nonneg f0.le (sub_nonneg.2 p1)]
  have sq : ∀ G, 0 ≤ G → G * (1 - f * p) - G ^ 2 / 4 ≤ (1 - a - e) ^ 2 + G * a := fun G G0 => by
    linarith [sq_nonneg (1 - a - e - G / 2), mul_nonneg G0 (sub_nonneg.2 ef)]
  have line : ∀ S, S ≤ 1 → (1 - d) ^ 2 + S * d - 2 * (1 - d) * (f * p) ≤ (1 - a - e) ^ 2 + S * a := fun S S1 => by
    linarith [sq_nonneg (1 - a - e - (1 - d)), mul_nonneg n0.le (sub_nonneg.2 ef), mul_nonneg (by linarith : 0 ≤ 2 * (1 - d) - S) (sub_nonneg.2 ad)]
  have Ky : t * (y * (1 - y)) ≤ (1 - d) * d := by
    have i1 := mul_le_mul K (by linarith : 1 - y ≤ d) (sub_nonneg.2 y1) n0.le
    linarith
  have α0 : 0 < α := pos_of_mul_pos_left (hα ▸ sub_pos.2 dp) (sub_pos.2 dR).le
  rcases le_total a (d * H) with c | c
  · -- `a ≤ d H`: the coefficients are `p` and 1
    have m : (1 - a - e) ^ 2 + 1 * a + 3 / 4 * (p - d) ^ 2 * f ≤ (p - 9 / 4 * (p - d) ^ 2 * f * (1 + f)) * H + t * (y * (1 - y)) := by
      have e1 : α * (R * H - a) = (p - d) * H + α * (d * H - a) := by rw [hα]; ring
      linarith [mul_nonneg (sub_nonneg.2 α1) (sub_nonneg.2 c)]
    rcases le_or_gt p (9 / 4 * (p - d) ^ 2 * f * (1 + f)) with w | w
    · have k := low_third (S := 1) (r := p) (u := f * p) d0 d1 one_pos dp p1 f0 f1 uf (by linarith) (B := (1 - a - e) ^ 2 + 1 * a) fun G G0 G1 => by linarith [sq G G0, mul_nonneg (sub_nonneg.2 G1) a0]
      linarith [mul_nonneg (sub_nonneg.2 w) H0.le]
    · have c1 : p - 9 / 4 * (p - d) ^ 2 * f * (1 + f) ≤ 1 := by
        have : 0 ≤ 9 / 4 * (p - d) ^ 2 * f * (1 + f) := by positivity
        linarith
      refine low_ends d0 d1 ny y1 X0 (by linarith) f0 t0 two one K (sub_pos.2 w) m ?_ ?_
      · rcases le_total f (1 / 5) with q | q
        · refine (low_table_two d0.le d1 f0 q p1).trans_le ?_
          have := mul_le_mul_of_nonneg_right (line 1 le_rfl) (by positivity : 0 ≤ (1 + f) * (1 + d))
          linarith
        · refine (low_table_three d0.le d1 q f1 dp.le p1).trans_le ?_
          have := mul_le_mul_of_nonneg_right (sq 1 zero_le_one) (by positivity : 0 ≤ (1 + f) * (1 + d))
          linarith
      · have i1 := low_table_one d0.le d1 f0.le f1 dp.le p1
        have i2 := sq 1 zero_le_one
        have i3 := mul_nonneg (sub_nonneg.2 c1) (mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ 1 + 2 * d))
        have i4 := mul_nonneg (sub_nonneg.2 ny) (by linarith : 0 ≤ 1 - d - (1 + 2 * d) / 4)
        linarith
  · -- `d H ≤ a`: both coefficients are `s = (p - d) / (1 - d)`
    obtain ⟨s, hs⟩ : ∃ s, p = d + (1 - d) * s := ⟨(p - d) / (1 - d), by field_simp; ring⟩
    have es : p - d = (1 - d) * s := by linarith
    have s0 : 0 < s := pos_of_mul_pos_right (es ▸ sub_pos.2 dp) n0.le
    have s1 : s ≤ 1 := le_of_mul_le_mul_left (by linarith : (1 - d) * s ≤ (1 - d) * 1) n0
    have sα : s ≤ α := by
      refine le_of_mul_le_mul_left (a := 1 - d) ?_ n0
      linarith [mul_nonneg α0.le (sub_nonneg.2 R1)]
    have al : 1 ≤ (d + (1 - d) * s) * (1 + f) := by rw [← hs]; linarith
    have m : (1 - a - e) ^ 2 + s * a + 3 / 4 * (p - d) ^ 2 * f ≤ (s - 9 / 4 * (p - d) ^ 2 * f * (1 + f)) * H + t * (y * (1 - y)) := by
      have e1 : α * (R * H - a) = (1 - d) * s * H - α * (a - d * H) := by rw [← es, hα]; ring
      linarith [mul_nonneg (sub_nonneg.2 sα) (sub_nonneg.2 c)]
    rcases le_or_gt s (9 / 4 * (p - d) ^ 2 * f * (1 + f)) with w | w
    · have k := low_third (S := s) (r := 1) (u := f * p) d0 d1 s0 (by linarith) le_rfl f0 f1 uf (by rw [mul_one, mul_comm s, ← es]; exact w) (B := (1 - a - e) ^ 2 + s * a) fun G G0 G1 => by linarith [sq G G0, mul_nonneg (sub_nonneg.2 G1) a0]
      rw [show s * (1 - d) = p - d by linarith] at k
      linarith [mul_nonneg (sub_nonneg.2 w) H0.le]
    · refine low_ends d0 d1 ny y1 X0 (by linarith) f0 t0 two one K (sub_pos.2 w) m ?_ ?_
      · rcases le_total f (1 / 5) with q | q
        · have i1 := low_table_five d0.le d1 f0 q s0.le s1
          rw [← hs, ← es] at i1
          have := mul_le_mul_of_nonneg_right (line s s1) (by positivity : 0 ≤ (1 + f) * (1 + d))
          linarith
        · have i1 := low_table_six d0.le d1 q f1 s1 al
          rw [← hs, ← es] at i1
          have := mul_le_mul_of_nonneg_right (sq s s0.le) (by positivity : 0 ≤ (1 + f) * (1 + d))
          linarith
      · have i1 := low_table_four d0.le d1 f0.le f1 s1 al
        rw [← hs, ← es] at i1
        exact low_end_four d0 d1 ny X1 hX X0 f0 f1 s0.le s1 (by positivity) (fun G G0 => sq G G0) i1

end MinimalityExtra.NonpositiveProduct.Numbers
