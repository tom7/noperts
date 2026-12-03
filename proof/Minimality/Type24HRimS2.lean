module

public import Mathlib

/-!
# Type24HRimS2

OB1 hrim S'' (affine): a4 > 1 -> (a3 - 1)(b4 + c4) < (a4 - 1)(b3 + c3), i.e. om(p4, e2 - e6) > 0; with Thm 2(a), d0 < 0 and Thm 3 this gives region R without a Farkas certificate (HR-REVIEW-1201, S'' section).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! S'' of the OB1 hrim route (HR-REVIEW-1201, A139 referee and S'' sections): in oblique coordinates of x3, x4, if a4 > 1 then
`(a3 - 1)(b4 + c4) < (a4 - 1)(b3 + c3)`, i.e. t om(p4, e2 - e6) > 0.  Uses only positivity, HE2 (a3 < a4) and the strict
facet (2,3,6) side of x4.  Key identity: a3 G = (a3 - 1) F + (a4 - a3)(a3 + B3 - 1). -/

namespace Minimality.T24.HRim

theorem S2_om_p4_pos (a3 b3 c3 a4 b4 c4 : ℝ)
    (ha3 : 0 < a3) (hb3 : 0 < b3) (hc3 : 0 < c3) (hb4 : 0 < b4) (hc4 : 0 < c4)
    (HE2 : a3 < a4)
    (F236_4 : a3 * (b4 + c4) < a3 + a4 * (b3 + c3 - 1))
    (ha4 : 1 < a4) :
    (a3 - 1) * (b4 + c4) < (a4 - 1) * (b3 + c3) := by
  rcases le_or_gt a3 1 with h | h
  · nlinarith [mul_pos (sub_pos.mpr ha4) (add_pos hb3 hc3), mul_nonneg (sub_nonneg.mpr h) (add_pos hb4 hc4).le]
  · have hF : 0 < a3 + a4 * (b3 + c3 - 1) - a3 * (b4 + c4) := by linarith
    have hid : a3 * ((a4 - 1) * (b3 + c3) - (a3 - 1) * (b4 + c4))
        = (a3 - 1) * (a3 + a4 * (b3 + c3 - 1) - a3 * (b4 + c4)) + (a4 - a3) * (a3 + (b3 + c3) - 1) := by ring
    have hpos : 0 < (a3 - 1) * (a3 + a4 * (b3 + c3 - 1) - a3 * (b4 + c4)) + (a4 - a3) * (a3 + (b3 + c3) - 1) := by
      have := mul_pos (sub_pos.mpr h) hF
      have := mul_pos (sub_pos.mpr HE2) (show 0 < a3 + (b3 + c3) - 1 by linarith)
      linarith
    have : 0 < a3 * ((a4 - 1) * (b3 + c3) - (a3 - 1) * (b4 + c4)) := hid ▸ hpos
    have := (mul_pos_iff_of_pos_left ha3).mp this
    linarith

end Minimality.T24.HRim
