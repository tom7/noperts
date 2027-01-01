module

public import Mathlib.Tactic

/-!
# A base with a long side: the inequalities

Inequalities between real numbers, without geometry, for the altitudes of the base of an octahedron with one capped face. They are used in
`SideOfBaseNumbers`.
-/

@[expose] public section

namespace MinimalityExtra.LongSide

section

variable {p q r u v w y : ℝ}

/-- The square of an altitude is at least the distance from the nearest corner along it. -/
theorem entry_le (u0 : 0 < u) (w0 : 0 < w) (pq : 0 < p * q) (h : p * q * (u * v + v * w + w * u) ≤ u + w) : p * q * v ≤ 1 := by
  refine le_of_mul_le_mul_right ?_ (add_pos u0 w0)
  nlinarith [mul_pos pq (mul_pos w0 u0)]

theorem cube_le (p0 : 0 < p) (q0 : 0 < q) (r0 : 0 < r) (sum : p + q + r = 1) (a : p * q * v ≤ 1) (b : p * r * w ≤ 1)
    (N : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) : p ^ 3 * u ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - q by linarith)
  have h2 := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - r by linarith)
  have h3 := mul_le_mul_of_nonneg_left N p0.le
  have e : p * (q * (1 - q) * v + r * (1 - r) * w) = (1 - q) * (p * q * v) + (1 - r) * (p * r * w) := by ring
  have e' : p = 1 - q - r := by linarith
  linarith

/-- Two corners of the base, by the angle at the tip. -/
theorem sum_ge (u0 : 0 < u) (v0 : 0 < v) (N : 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v) :
    4 + 4 * (r ^ 2 * w) ≤ u + v := by
  nlinarith [mul_nonneg u0.le (sq_nonneg (p - 1 / 2)), mul_nonneg v0.le (sq_nonneg (q - 1 / 2))]

/-- The square of the altitude from above. -/
theorem alt_le (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u) : y ≤ u + (v + w) / 4 := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  rw [hy]
  nlinarith [sq_nonneg (v - w)]

theorem le_alt (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u) : u ≤ y := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  rw [hy]
  linarith [mul_pos v0 w0]

theorem squeeze (sum : p + q + r = 1) (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v) {m : ℝ} (hm : 2 * u ≤ m * (v + w)) :
    p * (1 - p) * y ≤ 1 + m := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  have e : p * (1 - p) * y * (v + w) = p * q * (u * v + v * w + w * u) + p * r * (u * v + v * w + w * u) := by
    rw [mul_assoc, hy, show 1 - p = q + r by linarith]; ring
  rw [e]
  linarith

end

end MinimalityExtra.LongSide
