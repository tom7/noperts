module

public import MathlibSubset
public import Minimality.M4Type24

/-!
# Type24Chamber

Type 24 OB1 chamber shape facts: six strict a3<om4 b3 style facts, ChamR real shadow, four Delta facts (nopert229 OB1-INEQ-MINING CHAMBER FACTS).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4

variable {x : Fin 7 → ℝ³}

theorem cham_omega34 (hC : CbarIn x) : 1 < omega3 x * omega4 x :=
  omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
theorem cham_omega45 (hC : CbarIn x) : 1 < omega4 x * omega5 x := by
  obtain ⟨h3, h4, h5, hΔ⟩ := hC
  refine omega_prod_gt_one h4 h5 h3 ?_
  have := hΔ; unfold Delta24 at this; linarith [this]
theorem cham_omega35 (hC : CbarIn x) : 1 < omega3 x * omega5 x := by
  obtain ⟨h3, h4, h5, hΔ⟩ := hC
  refine omega_prod_gt_one h3 h5 h4 ?_
  have := hΔ; unfold Delta24 at this; linarith [this]

/-- Real algebra of the chamber shape (a v, b v, c v = oblX0/2/6 x v). -/
private theorem cham_a3_le_alg {a3 b3 c3 o3 o4 : ℝ} (hb : 0 < b3) (h34 : 1 < o3 * o4) (ho3 : 0 < o3)
    (e3 : b3 + c3 - o3 * a3 = 1) (l : a3 + c3 - o4 * b3 < 1) : a3 < o4 * b3 := by
  have : 0 < (1 + o3) * (o4 * b3 - a3) := by
    have : (1 + o3) * (o4 * b3 - a3) = (1 + o4 * b3 - a3 - c3) + b3 * (o3 * o4 - 1) := by
      linear_combination e3
    rw [this]; nlinarith [mul_pos hb (sub_pos.mpr h34)]
  have h1 : 0 < 1 + o3 := by linarith
  nlinarith [(mul_pos_iff_of_pos_left h1).mp this]

section
variable (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
include F hC

theorem cham_a3_le_b3 : oblX0 x 3 < omega4 x * oblX2 x 3 := by
  have T := type24OfFac F
  exact cham_a3_le_alg (T.X2_pos (by decide)) (cham_omega34 hC) hC.1 T.eq3
    (T.lt046 (v := 3) (by decide))
theorem cham_a3_le_c3 : oblX0 x 3 < omega5 x * oblX6 x 3 := by
  have T := type24OfFac F
  have := cham_a3_le_alg (a3 := oblX0 x 3) (b3 := oblX6 x 3) (c3 := oblX2 x 3) (o3 := omega3 x) (o4 := omega5 x)
    (T.X6_pos (by decide)) (cham_omega35 hC) hC.1 (by linarith [T.eq3])
    (by linarith [T.lt025 (v := 3) (by decide)])
  exact this
theorem cham_b4_le_a4 : oblX2 x 4 < omega3 x * oblX0 x 4 := by
  have T := type24OfFac F
  have := cham_a3_le_alg (a3 := oblX2 x 4) (b3 := oblX0 x 4) (c3 := oblX6 x 4) (o3 := omega4 x) (o4 := omega3 x)
    (T.X0_pos (by decide)) (by linarith [cham_omega34 hC, mul_comm (omega3 x) (omega4 x)]) hC.2.1
    (by linarith [T.eq4]) (by linarith [T.lt236 (v := 4) (by decide)])
  exact this
theorem cham_b4_le_c4 : oblX2 x 4 < omega5 x * oblX6 x 4 := by
  have T := type24OfFac F
  have := cham_a3_le_alg (a3 := oblX2 x 4) (b3 := oblX6 x 4) (c3 := oblX0 x 4) (o3 := omega4 x) (o4 := omega5 x)
    (T.X6_pos (by decide)) (cham_omega45 hC) hC.2.1
    (by linarith [T.eq4]) (by linarith [T.lt025 (v := 4) (by decide)])
  exact this
theorem cham_c5_le_a5 : oblX6 x 5 < omega3 x * oblX0 x 5 := by
  have T := type24OfFac F
  have := cham_a3_le_alg (a3 := oblX6 x 5) (b3 := oblX0 x 5) (c3 := oblX2 x 5) (o3 := omega5 x) (o4 := omega3 x)
    (T.X0_pos (by decide)) (by linarith [cham_omega35 hC, mul_comm (omega3 x) (omega5 x)]) hC.2.2.1
    (by linarith [T.eq5]) (by linarith [T.lt236 (v := 5) (by decide)])
  exact this
theorem cham_c5_le_b5 : oblX6 x 5 < omega4 x * oblX2 x 5 := by
  have T := type24OfFac F
  have := cham_a3_le_alg (a3 := oblX6 x 5) (b3 := oblX2 x 5) (c3 := oblX0 x 5) (o3 := omega5 x) (o4 := omega4 x)
    (T.X2_pos (by decide)) (by linarith [cham_omega45 hC, mul_comm (omega4 x) (omega5 x)]) hC.2.2.1
    (by linarith [T.eq5]) (by linarith [T.lt046 (v := 5) (by decide)])
  exact this
end

/-- The real-algebra shadow of the chamber (see the module doc). -/
structure ChamR (a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ) : Prop where
  pa3 : 0 < a3
  pb3 : 0 < b3
  pc3 : 0 < c3
  pa4 : 0 < a4
  pb4 : 0 < b4
  pc4 : 0 < c4
  pa5 : 0 < a5
  pb5 : 0 < b5
  pc5 : 0 < c5
  ps : 0 < s
  pt : 0 < t
  po3 : 0 < o3
  po4 : 0 < o4
  po5 : 0 < o5
  hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2
  e3 : b3 + c3 - o3 * a3 = 1
  e4 : a4 + c4 - o4 * b4 = 1
  e5 : a5 + b5 - o5 * c5 = 1
  qa : a3 - 1 = s * (a4 - 1) + t * (a5 - 1)
  qb : b3 = s * b4 + t * b5
  qc : c3 = s * c4 + t * c5
  l046_3 : a3 + c3 - o4 * b3 < 1
  l046_5 : a5 + c5 - o4 * b5 < 1
  l236_4 : b4 + c4 - o3 * a4 < 1
  l236_5 : b5 + c5 - o3 * a5 < 1
  l025_3 : a3 + b3 - o5 * c3 < 1
  l025_4 : a4 + b4 - o5 * c4 < 1
  p34 : 1 < o3 * o4
  p45 : 1 < o4 * o5
  p35 : 1 < o3 * o5
  c1 : a3 < o4 * b3
  c2 : a3 < o5 * c3
  c3' : b4 < o3 * a4
  c4' : b4 < o5 * c4
  c5' : c5 < o3 * a5
  c6 : c5 < o4 * b5

section
variable (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
include F hC

end

section
variable {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ} (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5)
include h
open ChamR

end
end Minimality.T24.Cell
