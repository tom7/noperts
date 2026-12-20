module

public import Mathlib.Basic.Real.Basic

import Mathlib

namespace Minimality.Cell1Leaves

@[expose] public section

/-- The quadratic form of the metric. -/
def Q (g00 g11 g22 h01 h02 h12 x y z : ℝ) : ℝ :=
  g00 * x^2 + g11 * y^2 + g22 * z^2 - 2 * h01 * x * y - 2 * h02 * x * z - 2 * h12 * y * z

theorem ao3_gt_b (a b c o3 : ℝ) (ho3 : 0 < o3)
    (hchamber : b < o3 * (a + c - 1)) (h236 : b + c - 1 < a * o3) : b < a * o3 := by
  by_contra h
  push Not at h
  have h1 : 0 < o3 * (c - 1) := by nlinarith
  have h2 : 0 < c - 1 := pos_of_mul_pos_right h1 ho3.le
  linarith

theorem not_9pb (a b c o3 g00 g11 g22 h01 h02 h12 : ℝ) (ha : 0 < a) (ho3 : 0 ≤ o3)
    (hb : b < a * o3) (h236 : b + c - 1 < a * o3) (h02' : 0 ≤ h02) (h12' : 0 ≤ h12)
    (hQ : ∀ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) → 0 < Q g00 g11 g22 h01 h02 h12 x y z) :
    ¬ (0 ≤ -a * g00 - b * o3 * g11 + (b + a * o3) * h01 + (c - 1) * h02 + (c - 1) * o3 * h12 ∧
       0 ≤ -o3 * g11 + h01 - h02 - o3 * h12) := by
  rintro ⟨h1, h2⟩
  have hq := hQ 1 o3 0 (by simp)
  unfold Q at hq
  nlinarith [mul_nonneg (sub_nonneg.2 hb.le) h2, mul_pos ha hq,
    mul_nonneg (sub_nonneg.2 h236.le) (add_nonneg h02' (mul_nonneg ho3 h12'))]

theorem not_9b (d e f o3 g00 g11 g22 h01 h02 h12 : ℝ) (hd : 0 < d) (ho3 : 0 ≤ o3)
    (hf : f < d * o3) (h236 : e + f - 1 < d * o3) (h01' : 0 ≤ h01) (h12' : 0 ≤ h12)
    (hQ : ∀ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) → 0 < Q g00 g11 g22 h01 h02 h12 x y z) :
    ¬ (0 ≤ -d * g00 - f * o3 * g22 + (e - 1) * h01 + (f + d * o3) * h02 + (e - 1) * o3 * h12 ∧
       0 ≤ -o3 * g22 - h01 + h02 - o3 * h12) := by
  rintro ⟨h1, h2⟩
  have hq := hQ 1 0 o3 (by simp)
  unfold Q at hq
  nlinarith [mul_nonneg (sub_nonneg.2 hf.le) h2, mul_pos hd hq,
    mul_nonneg (sub_nonneg.2 h236.le) (add_nonneg h01' (mul_nonneg ho3 h12'))]

theorem not_L3a (p q r o3 g00 g11 g22 h01 h02 h12 : ℝ) (hp : 0 < p) (hdef : p * o3 = q + r - 1)
    (hq : q < 1) (hr : r < 1) (hqr : 1 < q + r)
    (h01' : 0 ≤ h01) (h02' : 0 ≤ h02) (h12' : 0 ≤ h12)
    (hQ : ∀ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) → 0 < Q g00 g11 g22 h01 h02 h12 x y z) :
    ¬ (0 ≤ -g00 + o3 * g11 + (o3 - 1) * h01 ∧
       0 ≤ p * g00 - q * g11 + (p - q) * h01 + (1 - r) * h02 + (r - 1) * h12 ∧
       0 ≤ -g00 + o3 * g22 + (o3 - 1) * h02 ∧
       0 ≤ p * g00 - r * g22 + (1 - q) * h01 + (p - r) * h02 + (q - 1) * h12) := by
  rintro ⟨f1a, f2a, f1b, f2b⟩
  have ho3 : 0 < o3 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  have hq0 : 0 < 1 - q := by linarith
  have hr0 : 0 < 1 - r := by linarith
  have hqp : 0 < q := by linarith
  have hrp : 0 < r := by linarith
  have hg := hQ 1 0 0 (by simp)
  unfold Q at hg
  rcases le_or_gt o3 1 with h | h
  · have key : (1-q)*q * (-g00 + o3 * g11 + (o3 - 1) * h01)
        + (1-q)*o3 * (p * g00 - q * g11 + (p - q) * h01 + (1 - r) * h02 + (r - 1) * h12)
        + (1-r)*r * (-g00 + o3 * g22 + (o3 - 1) * h02)
        + (1-r)*o3 * (p * g00 - r * g22 + (1 - q) * h01 + (p - r) * h02 + (q - 1) * h12)
        = -((1-q)*(1-r)) * (2*g00 + (1-o3)*(h01+h02) + 2*o3*h12) := by
      linear_combination ((1-q)*(g00+h01) + (1-r)*(g00+h02)) * hdef
    have hpos : 0 < (1-q)*(1-r) := mul_pos hq0 hr0
    have hb : 0 < 2*g00 + (1-o3)*(h01+h02) + 2*o3*h12 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg h01' h02'), mul_nonneg ho3.le h12']
    have hl : 0 ≤ (1-q)*q * (-g00 + o3 * g11 + (o3 - 1) * h01)
        + (1-q)*o3 * (p * g00 - q * g11 + (p - q) * h01 + (1 - r) * h02 + (r - 1) * h12)
        + (1-r)*r * (-g00 + o3 * g22 + (o3 - 1) * h02)
        + (1-r)*o3 * (p * g00 - r * g22 + (1 - q) * h01 + (p - r) * h02 + (q - 1) * h12) := by
      have := mul_nonneg (mul_pos hq0 hqp).le f1a
      have := mul_nonneg (mul_pos hq0 ho3).le f2a
      have := mul_nonneg (mul_pos hr0 hrp).le f1b
      have := mul_nonneg (mul_pos hr0 ho3).le f2b
      linarith
    rw [key] at hl
    nlinarith [mul_pos hpos hb]
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = o3^2 + 6*o3 + 1 := ⟨_, rfl⟩
    have hDp : 0 < D := by rw [hD]; nlinarith
    have m1 : 0 < (1-q)*(q*D - (1-r)*(o3-1)^2) := by
      refine mul_pos hq0 ?_
      nlinarith [mul_pos (sub_pos.2 (show 1 - r < q by linarith)) hDp, mul_pos hr0 ho3]
    have m3 : 0 < (1-r)*(r*D - (1-q)*(o3-1)^2) := by
      refine mul_pos hr0 ?_
      nlinarith [mul_pos (sub_pos.2 (show 1 - q < r by linarith)) hDp, mul_pos hq0 ho3]
    have key : (1-q)*(q*D - (1-r)*(o3-1)^2) * (-g00 + o3 * g11 + (o3 - 1) * h01)
        + (1-q)*o3*D * (p * g00 - q * g11 + (p - q) * h01 + (1 - r) * h02 + (r - 1) * h12)
        + (1-r)*(r*D - (1-q)*(o3-1)^2) * (-g00 + o3 * g22 + (o3 - 1) * h02)
        + (1-r)*o3*D * (p * g00 - r * g22 + (1 - q) * h01 + (p - r) * h02 + (q - 1) * h12)
        = -((1-q)*(1-r)*o3) * (Q g00 g11 g22 h01 h02 h12 4 (o3-1) (o3-1) + 4*(o3+1)^2*h12) := by
      unfold Q
      subst hD
      linear_combination ((1-q)*(o3^2+6*o3+1)*(g00+h01) + (1-r)*(o3^2+6*o3+1)*(g00+h02)) * hdef
    have hQ2 := hQ 4 (o3-1) (o3-1) (by intro hh; linarith [hh.1])
    have hpos : 0 < (1-q)*(1-r)*o3 := mul_pos (mul_pos hq0 hr0) ho3
    have hb : 0 < Q g00 g11 g22 h01 h02 h12 4 (o3-1) (o3-1) + 4*(o3+1)^2*h12 := by
      linarith [mul_nonneg (sq_nonneg (o3+1)) h12']
    have hl : 0 ≤ (1-q)*(q*D - (1-r)*(o3-1)^2) * (-g00 + o3 * g11 + (o3 - 1) * h01)
        + (1-q)*o3*D * (p * g00 - q * g11 + (p - q) * h01 + (1 - r) * h02 + (r - 1) * h12)
        + (1-r)*(r*D - (1-q)*(o3-1)^2) * (-g00 + o3 * g22 + (o3 - 1) * h02)
        + (1-r)*o3*D * (p * g00 - r * g22 + (1 - q) * h01 + (p - r) * h02 + (q - 1) * h12) := by
      have := mul_nonneg m1.le f1a
      have := mul_nonneg (mul_pos (mul_pos hq0 ho3) hDp).le f2a
      have := mul_nonneg m3.le f1b
      have := mul_nonneg (mul_pos (mul_pos hr0 ho3) hDp).le f2b
      linarith
    rw [key] at hl
    linarith [mul_pos hpos hb]

end
end Minimality.Cell1Leaves
