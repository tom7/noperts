import Minimality.Cell2Ray

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell2Apex3 Minimality.Cell2Ray

namespace Minimality.Cell2RayF3

variable {x : Fin 7 → ℝ³}

/-- the exact 0345 identity (Carbon A569): with `f = F.f 3`, `f x0 = 0`, `p = oblX0 x 3`,
`r = oblX6 x 3`: `p * <N3, ray> = (f x0 - f x6) + (r - 1 + p k) * (f x2 - f x6)`. -/
theorem ray3_id (F : S0xFac 9 s0x_S24 x) (k : ℝ) :
    oblX0 x 3 * ⟪F.N 3, capView x 1 (omega3 x + k) (-k)⟫ =
      -F.f 3 (x 6) + (oblX6 x 3 - 1 + oblX0 x 3 * k) * (F.f 3 (x 2) - F.f 3 (x 6)) := by
  have e := ray_gen F 3 k
  rw [F.zero 3 3 (by decide)] at e
  linear_combination e

/-- facet 0345 positive on the ray whenever `f3 x6 <= f3 x2` (`vz <= vy`), `r >= 1`, `k >= 0`. -/
theorem ray_f3 (F : S0xFac 9 s0x_S24 x) {k : ℝ} (hk : 0 ≤ k) (hr : 1 ≤ oblX6 x 3)
    (hvy : F.f 3 (x 6) ≤ F.f 3 (x 2)) :
    0 < ⟪F.N 3, capView x 1 (omega3 x + k) (-k)⟫ := by
  have ha3 : 0 < oblX0 x 3 := (T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h6 := F.neg 3 6 (by decide)
  have e := ray3_id F k
  have : 0 < oblX0 x 3 * ⟪F.N 3, capView x 1 (omega3 x + k) (-k)⟫ := by
    rw [e]
    nlinarith [mul_nonneg (add_nonneg (sub_nonneg.2 hr) (mul_nonneg ha3.le hk))
      (sub_nonneg.2 hvy)]
  exact (mul_pos_iff_of_pos_left ha3).1 this

/-- `Cell2Ray.cell2ray_fail` with the row-0345 hypothesis replaced by `f3 x6 <= f3 x2`
(Carbon `vz <= vy`); `r >= 1` and `k > 0` make the 0345 row automatic. -/
theorem cell2ray_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (k : ℝ) (hk : 0 < k)
    (hr : 1 ≤ oblX6 x 3)
    (hvy : F.f 3 (x 6) ≤ F.f 3 (x 2))
    (H1 : (1 - oblX0 x 3) * k < oblX6 x 3)
    (H2 : oblX0 x 4 * k + oblX6 x 4 < oblX0 x 3 * k + oblX6 x 3) :
    depC x (omega3 x + k) (-k) (0 - oblX0 x 3) (1 - oblX2 x 3) (0 - oblX6 x 3) ≤ 0 ∨
    0 ≤ depC x (omega3 x + k) (-k) (oblX0 x 4 - oblX0 x 3) (oblX2 x 4 - oblX2 x 3)
      (oblX6 x 4 - oblX6 x 3) ∨
    0 ≤ depC x (omega3 x + k) (-k) (1 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) ∨
    0 ≤ depC x (omega3 x + k) (-k) (0 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) :=
  cell2ray_fail F h k hk hr (ray_f3 F hk.le hr hvy) H1 H2

end Minimality.Cell2RayF3
