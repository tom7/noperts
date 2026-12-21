module

import Mathlib

namespace Minimality.Cell1EP

theorem not_R53_c_gt_r (s t a b c d e f o4 o5 p q r : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (ho5 : 0 < o5) (hfo : f * o5 = d + e - 1) (hbo : b * o4 = a + c - 1) (ho4 : 0 < o4)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hr1 : r < 1) (hfac : a + b - 1 < c * o5)
    (hnot : (p + q) * (1 - c) < (a + b) * (1 - r)) : r < c := by
  by_contra hcr
  push Not at hcr
  have hd : d = f * o5 - e + 1 := by linarith
  have hX : p + q - (a + b) = (s - 1) * (a + b - 1) + t * (f * o5) := by
    rw [hp, hq, hd]; ring
  have hrc : r - c = (s - 1) * c + t * f := by rw [hr]; ring
  have hc1 : 1 - c > 0 := by linarith
  have hkey : (p + q) * (1 - c) - (a + b) * (1 - r)
      = (p + q - (a + b)) * (1 - c) + (a + b) * (r - c) := by ring
  have hpos : 0 < a + b + c - 1 := by nlinarith [mul_pos hb ho4]
  rcases le_or_gt 1 s with h1 | h1
  · have e1 : (p + q) * (1 - c) - (a + b) * (1 - r)
        = t * f * ((1 - c) * o5 + a + b) + (s - 1) * (a + b + c - 1) := by
      rw [hp, hq, hr, hd]; ring
    have : 0 < t * f * ((1 - c) * o5 + a + b) := by
      have : 0 < (1 - c) * o5 + a + b := by nlinarith [mul_pos hc1 ho5]
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hpos.le]
  · have hX0 : 0 ≤ p + q - (a + b) := by
      rw [hX]
      have h2 : 0 < t * (f * o5) := by positivity
      rcases le_or_gt (a + b) 1 with h3 | h3
      · nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)]
      · have : (s - 1) * (a + b - 1) ≥ (s - 1) * (c * o5) :=
          mul_le_mul_of_nonpos_left hfac.le (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.2 hcr) ho5.le]
    nlinarith [mul_nonneg hX0 hc1.le, mul_nonneg (add_pos ha hb).le (sub_nonneg.2 hcr)]

theorem e5ep_bridge (A B g00 g11 g22 h01 h02 h12 : ℝ) :
    A * ((g00 * g22 - h02 ^ 2) + (g22 * h01 + h02 * h12))
      - B * ((g11 * g22 - h12 ^ 2) + (g22 * h01 + h02 * h12))
    = g22 * (A * (g00 + h01) - B * (g11 + h01)) - (A * h02 + B * h12) * (h02 - h12) := by
  ring

theorem e5ep_fail_lin (A B g00 g11 g22 h01 h02 h12 : ℝ)
    (hg : 0 < g22) (hA : 0 ≤ A) (hB : 0 ≤ B) (h12n : 0 ≤ h12) (hle : h12 ≤ h02)
    (h : 0 ≤ A * ((g00 * g22 - h02 ^ 2) + (g22 * h01 + h02 * h12))
      - B * ((g11 * g22 - h12 ^ 2) + (g22 * h01 + h02 * h12))) :
    0 ≤ A * (g00 + h01) - B * (g11 + h01) := by
  rw [e5ep_bridge] at h
  have h1 : 0 ≤ (A * h02 + B * h12) * (h02 - h12) :=
    mul_nonneg (by nlinarith [mul_nonneg hA (h12n.trans hle)]) (sub_nonneg.2 hle)
  have h2 : 0 ≤ g22 * (A * (g00 + h01) - B * (g11 + h01)) := by linarith
  exact nonneg_of_mul_nonneg_right h2 hg

theorem e5ep3_dead (p q r o3 g00 g11 h01 : ℝ) (hpo : p * o3 = q + r - 1)
    (hp : 0 < p) (hr : r < 1) (hg : 0 < g11) (hh : 0 ≤ h01) :
    ¬ (0 ≤ p * (g00 + h01) - q * (g11 + h01) ∧ 0 ≤ -g00 + o3 * g11 + (o3 - 1) * h01) := by
  rintro ⟨h1, h2⟩
  have : p * (g00 + h01) - q * (g11 + h01) + p * (-g00 + o3 * g11 + (o3 - 1) * h01)
      = -(1 - r) * (g11 + h01) := by linear_combination (g11 + h01) * hpo
  nlinarith [mul_nonneg hp.le h2, mul_pos (sub_pos.2 hr) (add_pos_of_pos_of_nonneg hg hh)]

theorem lc012_bridge (a b c g00 g11 h01 h02 h12 : ℝ) :
    (a + b - 1) * (g00 * g11 - h01 ^ 2)
      - c * ((h01 * h12 + g11 * h02) + (g00 * h12 + h01 * h02))
    = g00 * ((a + b - 1) * g11 - c * h12) - (a + b - 1) * h01 ^ 2
      - c * (g11 * h02 + h01 * (h02 + h12)) := by
  ring

/-- LC012 failure (cofactor form `(a+b-1) C22 - c (C02 + C12) ≥ 0`) gives two G-linear rows:
regroup the expansion around `g00` or around `g11`. -/
theorem lc012_fail_rows (a b c g00 g11 h01 h02 h12 : ℝ)
    (hc : 0 ≤ c) (hg00 : 0 < g00) (hg11 : 0 < g11) (hpd : h01 ^ 2 < g00 * g11)
    (h01n : 0 ≤ h01) (h02n : 0 ≤ h02) (h12n : 0 ≤ h12)
    (hF : 0 ≤ (a + b - 1) * (g00 * g11 - h01 ^ 2) - c * ((h01 * h12 + g11 * h02) + (g00 * h12 + h01 * h02))) :
    0 ≤ (a + b - 1) * g11 - c * h12 ∧ 0 ≤ (a + b - 1) * g00 - c * h02 := by
  have hcs : 0 ≤ c * ((h01 * h12 + g11 * h02) + (g00 * h12 + h01 * h02)) := by positivity
  have hab : 0 ≤ a + b - 1 := by
    by_contra hn
    have : (a + b - 1) * (g00 * g11 - h01 ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hn) (by linarith)
    linarith
  have k1 : g00 * ((a + b - 1) * g11 - c * h12) =
      ((a + b - 1) * (g00 * g11 - h01 ^ 2) - c * ((h01 * h12 + g11 * h02) + (g00 * h12 + h01 * h02)))
      + ((a + b - 1) * h01 ^ 2 + c * (g11 * h02 + h01 * (h02 + h12))) := by ring
  have k2 : g11 * ((a + b - 1) * g00 - c * h02) =
      ((a + b - 1) * (g00 * g11 - h01 ^ 2) - c * ((h01 * h12 + g11 * h02) + (g00 * h12 + h01 * h02)))
      + ((a + b - 1) * h01 ^ 2 + c * (g00 * h12 + h01 * (h02 + h12))) := by ring
  have r1 : 0 ≤ (a + b - 1) * h01 ^ 2 + c * (g11 * h02 + h01 * (h02 + h12)) := by positivity
  have r2 : 0 ≤ (a + b - 1) * h01 ^ 2 + c * (g00 * h12 + h01 * (h02 + h12)) := by positivity
  constructor
  · exact nonneg_of_mul_nonneg_right (by linarith) hg00
  · exact nonneg_of_mul_nonneg_right (by linarith) hg11


end Minimality.Cell1EP
