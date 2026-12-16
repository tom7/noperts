import Minimality.SideA
import Minimality.Cell1E9EP
import Minimality.Cell1E5T
import Minimality.Cell1E5T6
import Minimality.Cell1E5T6b
import Minimality.Cell1Wire

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.Cell1Wire Minimality.Cell1E9EP

namespace Minimality.SideAWire

/-- the CUT_FAIL_z row in accessor form -/
noncomputable def cutRow (x : Fin 7 → ℝ³) (z : ℝ) : ℝ :=
  -G00 x + (omega3 x - z) * G11 x + (omega3 x - 1 - z) * h01 x + z * h02 x - z * h12 x

theorem cutRow_eq (x : Fin 7 → ℝ³) (z : ℝ) : cutRow x z = F1a x - z * Dd x := by
  unfold cutRow F1a Dd; ring

/-- pure: a row `α D - s F ≤ 0` with `s > 0`, `z s = α` gives `0 ≤ F - z D`. -/
theorem cut_alg {α s D F z : ℝ} (hs : 0 < s) (hz : z * s = α) (h : α * D + (-s) * F ≤ 0) :
    0 ≤ F - z * D := by
  subst hz
  by_contra hn
  push Not at hn
  nlinarith [mul_pos hs (neg_pos.2 hn)]

theorem cut_of_crow {x : Fin 7 → ℝ³} {A B m : Fin 7} {α s z : ℝ}
    (hrow : crow x A B m = α * Dd x + (-s) * F1a x) (hs : 0 < s) (hz : z * s = α)
    (h : crow x A B m ≤ 0) : 0 ≤ cutRow x z := by
  rw [cutRow_eq]; rw [hrow] at h; exact cut_alg hs hz h

theorem z_of_div {α s : ℝ} (hs : 0 < s) : (α / s) * s = α := div_mul_cancel₀ _ hs.ne'

theorem crow_C4a (x : Fin 7 → ℝ³) : crow x 4 0 5 =
    ((-(oblX2 x 4)*(oblX6 x 5) + (oblX6 x 4)*(oblX2 x 5)) + (omega3 x)*(-(oblX6 x 4)*(oblX0 x 5) - (oblX6 x 5) + (oblX6 x 4) + (oblX0 x 4)*(oblX6 x 5))) * Dd x + (-(-((oblX6 x 4)*(oblX0 x 5) + (oblX6 x 5) - (oblX6 x 4) - (oblX0 x 4)*(oblX6 x 5) + (oblX2 x 5) - (oblX2 x 4) - (oblX0 x 4)*(oblX2 x 5) + (oblX2 x 4)*(oblX0 x 5)))) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

theorem crow_C6a (x : Fin 7 → ℝ³) : crow x 6 4 5 =
    (((oblX2 x 4)*((oblX6 x 5)-1) - ((oblX6 x 4)-1)*(oblX2 x 5)) + (omega3 x)*(((oblX6 x 4)-1)*(oblX0 x 5) - (oblX0 x 4)*((oblX6 x 5)-1))) * Dd x + (-(-(-((oblX6 x 4)-1)*(oblX0 x 5) + (oblX0 x 4)*((oblX6 x 5)-1) + (oblX0 x 4)*(oblX2 x 5) - (oblX2 x 4)*(oblX0 x 5)))) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

theorem crow_C6b (x : Fin 7 → ℝ³) : crow x 6 4 3 =
    (((oblX2 x 4)*((oblX6 x 3)-1) - ((oblX6 x 4)-1)*(oblX2 x 3)) + (omega3 x)*(((oblX6 x 4)-1)*(oblX0 x 3) - (oblX0 x 4)*((oblX6 x 3)-1))) * Dd x + (-(-(-((oblX6 x 4)-1)*(oblX0 x 3) + (oblX0 x 4)*((oblX6 x 3)-1) + (oblX0 x 4)*(oblX2 x 3) - (oblX2 x 4)*(oblX0 x 3)))) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

/-- crow 6 4 0 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_V2 (x : Fin 7 → ℝ³) (hs : 0 < ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) (h : crow x 6 4 0 ≤ 0) :
    0 ≤ cutRow x ((((omega3 x)*((oblX0 x 4)+(oblX6 x 4)-1) - (oblX2 x 4))) / ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) :=
  cut_of_crow (s := ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) (by rw [crow_V2] <;> ring) hs (z_of_div hs) h

/-- crow 0 2 4 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_T4 (x : Fin 7 → ℝ³) (hs : 0 < ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) (h : crow x 0 2 4 ≤ 0) :
    0 ≤ cutRow x ((((oblX6 x 4)*(1+(omega3 x)))) / ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) :=
  cut_of_crow (s := ((oblX0 x 4)+(oblX2 x 4)+(oblX6 x 4)-1)) (by rw [crow_T4] <;> ring) hs (z_of_div hs) h

/-- crow 0 2 5 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_T5 (x : Fin 7 → ℝ³) (hs : 0 < ((oblX0 x 5)+(oblX2 x 5)+(oblX6 x 5)-1)) (h : crow x 0 2 5 ≤ 0) :
    0 ≤ cutRow x ((((oblX6 x 5)*(1+(omega3 x)))) / ((oblX0 x 5)+(oblX2 x 5)+(oblX6 x 5)-1)) :=
  cut_of_crow (s := ((oblX0 x 5)+(oblX2 x 5)+(oblX6 x 5)-1)) (by rw [crow_T5] <;> ring) hs (z_of_div hs) h

/-- crow 4 0 5 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_C4a (x : Fin 7 → ℝ³) (hs : 0 < -((oblX6 x 4)*(oblX0 x 5) + (oblX6 x 5) - (oblX6 x 4) - (oblX0 x 4)*(oblX6 x 5) + (oblX2 x 5) - (oblX2 x 4) - (oblX0 x 4)*(oblX2 x 5) + (oblX2 x 4)*(oblX0 x 5))) (h : crow x 4 0 5 ≤ 0) :
    0 ≤ cutRow x (((-(oblX2 x 4)*(oblX6 x 5) + (oblX6 x 4)*(oblX2 x 5)) + (omega3 x)*(-(oblX6 x 4)*(oblX0 x 5) - (oblX6 x 5) + (oblX6 x 4) + (oblX0 x 4)*(oblX6 x 5))) / -((oblX6 x 4)*(oblX0 x 5) + (oblX6 x 5) - (oblX6 x 4) - (oblX0 x 4)*(oblX6 x 5) + (oblX2 x 5) - (oblX2 x 4) - (oblX0 x 4)*(oblX2 x 5) + (oblX2 x 4)*(oblX0 x 5))) :=
  cut_of_crow (s := -((oblX6 x 4)*(oblX0 x 5) + (oblX6 x 5) - (oblX6 x 4) - (oblX0 x 4)*(oblX6 x 5) + (oblX2 x 5) - (oblX2 x 4) - (oblX0 x 4)*(oblX2 x 5) + (oblX2 x 4)*(oblX0 x 5))) (by rw [crow_C4a] <;> ring) hs (z_of_div hs) h

/-- crow 6 4 5 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_C6a (x : Fin 7 → ℝ³) (hs : 0 < -(-((oblX6 x 4)-1)*(oblX0 x 5) + (oblX0 x 4)*((oblX6 x 5)-1) + (oblX0 x 4)*(oblX2 x 5) - (oblX2 x 4)*(oblX0 x 5))) (h : crow x 6 4 5 ≤ 0) :
    0 ≤ cutRow x ((((oblX2 x 4)*((oblX6 x 5)-1) - ((oblX6 x 4)-1)*(oblX2 x 5)) + (omega3 x)*(((oblX6 x 4)-1)*(oblX0 x 5) - (oblX0 x 4)*((oblX6 x 5)-1))) / -(-((oblX6 x 4)-1)*(oblX0 x 5) + (oblX0 x 4)*((oblX6 x 5)-1) + (oblX0 x 4)*(oblX2 x 5) - (oblX2 x 4)*(oblX0 x 5))) :=
  cut_of_crow (s := -(-((oblX6 x 4)-1)*(oblX0 x 5) + (oblX0 x 4)*((oblX6 x 5)-1) + (oblX0 x 4)*(oblX2 x 5) - (oblX2 x 4)*(oblX0 x 5))) (by rw [crow_C6a] <;> ring) hs (z_of_div hs) h

/-- crow 6 4 3 ≤ 0 gives the cut at `z = α/s` (needs `s > 0`; the hypothesis is the positive-slope case). -/
theorem cut_C6b (x : Fin 7 → ℝ³) (hs : 0 < -(-((oblX6 x 4)-1)*(oblX0 x 3) + (oblX0 x 4)*((oblX6 x 3)-1) + (oblX0 x 4)*(oblX2 x 3) - (oblX2 x 4)*(oblX0 x 3))) (h : crow x 6 4 3 ≤ 0) :
    0 ≤ cutRow x ((((oblX2 x 4)*((oblX6 x 3)-1) - ((oblX6 x 4)-1)*(oblX2 x 3)) + (omega3 x)*(((oblX6 x 4)-1)*(oblX0 x 3) - (oblX0 x 4)*((oblX6 x 3)-1))) / -(-((oblX6 x 4)-1)*(oblX0 x 3) + (oblX0 x 4)*((oblX6 x 3)-1) + (oblX0 x 4)*(oblX2 x 3) - (oblX2 x 4)*(oblX0 x 3))) :=
  cut_of_crow (s := -(-((oblX6 x 4)-1)*(oblX0 x 3) + (oblX0 x 4)*((oblX6 x 3)-1) + (oblX0 x 4)*(oblX2 x 3) - (oblX2 x 4)*(oblX0 x 3))) (by rw [crow_C6b] <;> ring) hs (z_of_div hs) h

/-- C6 (row `crow x 6 4 3`) never fails on `r < 1`: `α = (r-1)(b+c-1-a o3) > 0`, `β = p (a o3 - b - c + 1) > 0`.
(`c ≤ 1` is not needed.) -/
theorem C6b_pos (x : Fin 7 → ℝ³) (hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1)
    (hp : 0 < oblX0 x 3) (hr : oblX6 x 3 < 1)
    (h236 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x)
    (hD : 0 < Dd x) (hF : 0 ≤ F1a x) : 0 < crow x 6 4 3 := by
  rw [crow_C6b]
  have hα : 0 < (oblX2 x 4 * (oblX6 x 3 - 1) - (oblX6 x 4 - 1) * oblX2 x 3) +
      omega3 x * ((oblX6 x 4 - 1) * oblX0 x 3 - oblX0 x 4 * (oblX6 x 3 - 1)) := by
    have : (oblX2 x 4 * (oblX6 x 3 - 1) - (oblX6 x 4 - 1) * oblX2 x 3) +
      omega3 x * ((oblX6 x 4 - 1) * oblX0 x 3 - oblX0 x 4 * (oblX6 x 3 - 1)) =
      (oblX6 x 3 - 1) * (oblX2 x 4 + oblX6 x 4 - 1 - oblX0 x 4 * omega3 x) := by
      linear_combination (oblX6 x 4 - 1) * hw
    rw [this]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hβ : 0 ≤ -(-(-(oblX6 x 4 - 1) * oblX0 x 3 + oblX0 x 4 * (oblX6 x 3 - 1) + oblX0 x 4 * oblX2 x 3
      - oblX2 x 4 * oblX0 x 3)) := by
    have : -(-(-(oblX6 x 4 - 1) * oblX0 x 3 + oblX0 x 4 * (oblX6 x 3 - 1) + oblX0 x 4 * oblX2 x 3
      - oblX2 x 4 * oblX0 x 3)) = oblX0 x 3 * (oblX0 x 4 * omega3 x - (oblX2 x 4 + oblX6 x 4 - 1)) := by
      linear_combination (-(oblX0 x 4)) * hw
    rw [this]; exact mul_nonneg hp.le (by linarith)
  nlinarith [mul_pos hα hD, mul_nonneg hβ hF]

/-! ### E5 rows -/

/-- The tilted-E5 rows (`E5T_5`, `E5T_4`, `E5T6_46`: second disjunct of `e5t_fail`, third of `e5t6_fail`,
first of `e5t6_fail_c1`, with `(d,e,f)` the coordinates of the vertex) as the `X` row of the blocks. -/
theorem X_of_fail {g00 g11 h01 h02 h12 d e f : ℝ}
    (h : e * (g11 + h01) - d * (g00 + h01) - (1 - f) * (h02 - h12) ≤ 0) :
    0 ≤ d * g00 - e * g11 + (d - e) * h01 + (1 - f) * (h02 - h12) := by linarith

/-- E5T_2 disjunct: `G11 + h01 + h12 - h02 ≤ 0`. -/
theorem side_E5T2 (x : Fin 7 → ℝ³) (hg : 0 < G11 x) (h12n : 0 ≤ h12 x)
    (h : G11 x + h01 x + h12 x - h02 x ≤ 0) : h01 x < h02 x :=
  Minimality.SideA.E5T2_side hg h12n h

-- glue check: E5T_5 block applied to geometric rows.
example (x : Fin 7 → ℝ³) {z : ℝ}
    (he : 0 ≤ oblX2 x 5) (hz : 0 ≤ omega3 x - z) (hb : 0 ≤ oblX2 x 4) (ho3 : 0 ≤ omega3 x)
    (hcut : 0 ≤ cutRow x z)
    (hX : oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x) ≤ 0)
    (hF : 0 ≤ (oblX0 x 4 - 1) * G00 x + oblX2 x 4 * omega3 x * G11 x
      + ((1 - oblX0 x 4) * omega3 x - oblX2 x 4) * h01 x - oblX6 x 4 * h02 x
      - oblX6 x 4 * omega3 x * h12 x) :=
  Minimality.SideA.block_E5T5 he hz hb ho3 hcut (X_of_fail hX) hF

end Minimality.SideAWire
