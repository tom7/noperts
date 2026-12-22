import Minimality.DomSigns
import Minimality.Cell1Axle

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24
  Minimality.Cell1Wire Minimality.Cell1E5T Minimality.Cell1E9EP Minimality.Cell1E9EP3

namespace Minimality.Cell1Dual

variable {x : Fin 7 → ℝ³}

/-! ### Target 1: facets 0345 and 235 are automatic -/

theorem conv_pos {o z v0 vy vz : ℝ} (ho : 0 < o) (hz0 : 0 ≤ z) (hz1 : z ≤ o)
    (hA : 0 < v0 + o * vy) (hB : 0 < v0 + o * vz) : 0 < v0 + (o - z) * vy + z * vz := by
  have e : o * (v0 + (o - z) * vy + z * vz) = (o - z) * (v0 + o * vy) + z * (v0 + o * vz) := by ring
  have : 0 < (o - z) * (v0 + o * vy) + z * (v0 + o * vz) := by
    rcases hz0.eq_or_lt with h | h
    · rw [← h]; nlinarith [mul_pos ho hA]
    · nlinarith [mul_nonneg (sub_nonneg.2 hz1) hA.le, mul_pos h hB]
  rw [← e] at this
  exact (mul_pos_iff_of_pos_left ho).mp this

theorem alg3 {p q r o v0 vy vz : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq : q < 1) (hr0 : 0 ≤ r) (hr : r < 1)
    (hw : p * o = q + r - 1) (E : p * v0 + q * vy + r * vz = v0) (hy : vy < v0) (hz : vz < v0)
    :
    0 < v0 + o * vy ∧ 0 < v0 + o * vz := by
  have eA : p * (v0 + o * vy) = (1 - r) * (v0 - vy) + r * (v0 - vz) := by
    linear_combination E + vy * hw
  have eB : p * (v0 + o * vz) = q * (v0 - vy) + (1 - q) * (v0 - vz) := by
    linear_combination E + vz * hw
  constructor
  · have : 0 < p * (v0 + o * vy) := by
      rw [eA]; nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hy), mul_nonneg hr0 (sub_pos.2 hz).le]
    exact (mul_pos_iff_of_pos_left hp).mp this
  · have : 0 < p * (v0 + o * vz) := by
      rw [eB]; nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hz), mul_nonneg hq0 (sub_pos.2 hy).le]
    exact (mul_pos_iff_of_pos_left hp).mp this

theorem alg6 {p q r o u0 uy uz : ℝ} (hp : 0 < p) (hq : q < 1) (hr : 0 < r)
    (hw : p * o = q + r - 1) (E : p * u0 + q * uy + r * uz = uy) (hz : uz < uy) :
    0 < u0 + o * uy ∧ 0 < u0 + o * uz := by
  have eA : p * (u0 + o * uy) = r * (uy - uz) := by linear_combination E + uy * hw
  have eB : p * (u0 + o * uz) = (1 - q) * (uy - uz) := by linear_combination E + uz * hw
  constructor
  · have : 0 < p * (u0 + o * uy) := by rw [eA]; exact mul_pos hr (sub_pos.2 hz)
    exact (mul_pos_iff_of_pos_left hp).mp this
  · have : 0 < p * (u0 + o * uz) := by rw [eB]; exact mul_pos (sub_pos.2 hq) (sub_pos.2 hz)
    exact (mul_pos_iff_of_pos_left hp).mp this

/-! ### Target 2: the master identity -/

/-! ### links to inner products at the E9' view -/

/-! ### Target 3: step 4 -/

theorem step4 (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (v : Fin 7)
    (hz : ⟪x 2 - x 1, w⟫ = ⟪x 0 - x 1, w⟫) :
    ⟪x v, w⟫ - ⟪x 0, w⟫ =
      (oblX0 x v + oblX2 x v - 1) * ⟪x 0 - x 1, w⟫ + oblX6 x v * ⟪x 6 - x 1, w⟫ := by
  have T := T24.M4.type24OfFac F
  have hu : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; module
  have e1 : ⟪x v - x 1, w⟫ = oblX0 x v * ⟪x 0 - x 1, w⟫ + oblX2 x v * ⟪x 2 - x 1, w⟫ +
      oblX6 x v * ⟪x 6 - x 1, w⟫ := by
    rw [hu, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have e2 : ⟪x v, w⟫ - ⟪x 0, w⟫ = ⟪x v - x 1, w⟫ - ⟪x 0 - x 1, w⟫ := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [e2, e1, hz]; ring

/-! ### Target 4: the duality -/

end Minimality.Cell1Dual
