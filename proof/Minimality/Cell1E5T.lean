import Minimality.Cell1Wire
import Minimality.E5AV
import Minimality.Type24SplitFamily

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire

namespace Minimality.Cell1E5T

variable {x : Fin 7 → ℝ³}

theorem fN_cap (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ε : ℝ) :
    ⟪F.N t, capView x (-1) 1 ε⟫ = (F.f t (x 2) - F.f t (x 0)) + ε * (F.f t (x 6) - F.f t (x 1)) := by
  rw [T24.Belt.inner_cap]; ring

theorem f2rel (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
  have T := T24.M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ev := T24.M4.fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev
  have hw : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  have : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - omega5 x * F.f 2 (x 1)) = 0 := by
    linear_combination -ev - F.f 2 (x 1) * hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc5.ne')

end Minimality.Cell1E5T
