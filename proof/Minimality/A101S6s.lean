module

public import MathlibSubset

@[expose] public section

set_option autoImplicit false

namespace Minimality.A101n

/-- (17) right side, case `η ≥ 1/2` (A92 2b). -/
theorem rhs17_big_101n {p m h u η θ D : ℝ} (hp : 0 < p) (hm : 0 < m) (hη : 0 < η) (hη1 : η < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : η < u) (hh : 0 < h)
    (hη2 : 1 / 2 ≤ η) (hD1 : D ≤ m * θ) (h11 : h * u < η * (u - η))
    (h7 : m * θ * u ≤ η * (1 - η - θ)) :
    p * D < (η - h) * (p * (1 - θ) + m) := by
  have hu0 : 0 < u := by linarith
  have a1 : η * η < (η - h) * u := by nlinarith
  -- p D u ≤ p η (1-η-θ)
  have a2 : D * u ≤ η * (1 - η - θ) := by
    have := mul_le_mul_of_nonneg_right hD1 hu0.le
    linarith
  have a3 : 1 - η - θ ≤ η * (1 - θ) := by nlinarith
  have a4 : D * u ≤ η * (η * (1 - θ)) := by nlinarith
  have a5 : p * D * u ≤ p * (η * (η * (1 - θ))) := by nlinarith
  have a6 : p * (η * (η * (1 - θ))) < p * (1 - θ) * ((η - h) * u) := by
    have : 0 < p * (1 - θ) := mul_pos hp (by linarith)
    nlinarith
  have a7 : 0 < (η - h) * m := mul_pos (by nlinarith) hm
  have : p * D * u < (η - h) * (p * (1 - θ) + m) * u := by nlinarith
  exact lt_of_mul_lt_mul_right this hu0.le

/-- (17) right side, case `η < 1/2` (A92 2b; needs `p ≥ 1 - η`, (16), (13)). -/
theorem rhs17_small_101n {p m h u η θ D d0 : ℝ} (hp : 0 < p) (hm : 0 < m) (hη : 0 < η)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : η < u) (hu1 : 1 ≤ u)
    (hη2 : η < 1 / 2) (hpl : 1 - η ≤ p)
    (hD2 : D * d0 ≤ η * (h - θ * d0)) (h16 : p * (u - η) ≤ d0 * (η + m))
    (h11 : h * u < η * (u - η)) :
    p * D < (η - h) * (p * (1 - θ) + m) := by
  have hu0 : 0 < u := by linarith
  have huη : 0 < u - η := by linarith
  have hq : 0 < η + m := by linarith
  have hpσ : 0 ≤ p * (1 - θ) + m := by nlinarith
  have c0 : η * η < (η - h) * u := by nlinarith
  have hfin : η * η * (η + m) - p * η * θ * u ≤ η * η * (p * (1 - θ) + m) := by
    have hpη : η ≤ p := by linarith
    have e1 : η ≤ θ * u + η * (1 - θ) := by nlinarith [mul_nonneg hθ0.le (sub_nonneg.2 hu1), mul_pos hθ0 hη]
    have : η * η ≤ p * (θ * u + η * (1 - θ)) := mul_le_mul hpη e1 hη.le hp.le
    nlinarith [mul_pos hη hη]
  have hR : η * η * (p * (1 - θ) + m) < (η - h) * u * (p * (1 - θ) + m) := by
    have : 0 < p * (1 - θ) + m := by nlinarith
    nlinarith
  -- key: p D u < η² q - p η θ u
  have key : p * D * u < η * η * (η + m) - p * η * θ * u := by
    by_cases ht : D + η * θ ≤ 0
    · have : p * D * u ≤ -(p * η * θ * u) := by nlinarith [mul_pos hp hu0]
      nlinarith [mul_pos hη hη, mul_pos hm (mul_pos hη hη), mul_pos (mul_pos hp hη) (mul_pos hθ0 hu0)]
    · push Not at ht
      have t1 : (D + η * θ) * d0 ≤ η * h := by nlinarith
      have t2 : (D + η * θ) * (p * (u - η)) ≤ (D + η * θ) * (d0 * (η + m)) :=
        mul_le_mul_of_nonneg_left h16 ht.le
      have t3 : (D + η * θ) * (p * (u - η)) ≤ η * h * (η + m) := by
        nlinarith [mul_le_mul_of_nonneg_right t1 hq.le]
      have t4 : (D + η * θ) * p * (u - η) * u ≤ η * h * (η + m) * u := by nlinarith
      have t5 : η * h * (η + m) * u < η * (η * (u - η)) * (η + m) := by
        have := mul_lt_mul_of_pos_left h11 (mul_pos hη hq)
        nlinarith
      have t6 : (p * D * u + p * η * θ * u) * (u - η) < (η * η * (η + m)) * (u - η) := by nlinarith
      have := lt_of_mul_lt_mul_right t6 huη.le
      linarith
  have : p * D * u < (η - h) * (p * (1 - θ) + m) * u := by nlinarith
  exact lt_of_mul_lt_mul_right this hu0.le

end Minimality.A101n
