module

public import Minimality.TailWire
public import Minimality.FootView012c
public import Minimality.Type24CornerOpen
public import Minimality.G10DUWire
public import Minimality.G10Core3
public import Minimality.Type24ROff
public import Minimality.Type24SAT.K24.OnOB1

@[expose] public section

/-!
# Type 24 on `OB1`: vertex `3` outside the box `q, r ≤ 1`

In the frame with origin `1` and axes to `0`, `2`, `6`, vertex `3` is `(p, q, r)`.  If `r > 1`, the solid has an inward motion
(`H24.Obt.hasInwardMotion_of_ob1`); if `q > 1`, the mirror image does.
-/

set_option autoImplicit false

namespace Minimality.Cell3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.MidAssembly
  Minimality.T24.Sym Minimality.T24.Corner Minimality.TailK2Close

variable {x : Fin 7 → ℝ³}

/-- `r > 1`: an inward motion. -/
theorem hasInwardMotion_of_r (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hr : 1 < Yf x 3 2) : HasInwardMotion (univ.image x) := by
  refine H24.Obt.hasInwardMotion_of_ob1 F hO ?_
  have := (TailWire.facB_iff (sym24 F)).2 (by rw [← FootView012c.b3_pi24_eq_yf32 F] at hr; exact hr)
  rw [← neg_sub, inner_neg_right]; exact neg_neg_of_pos this

/-- `q > 1`: an inward motion. -/
theorem hasInwardMotion_of_q (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hq : 1 < Yf x 3 1) : HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_comp_pi24 (hasInwardMotion_of_r (sym24 F) ((T24.A19.ob1_comp_pi24 x).2 hO) ?_)
  rw [← FootView012c.b3_pi24_eq_yf32 (sym24 F), G10Core3.comp_pi24_pi24 x]; exact hq

/-- `CoreRestDomain` forces `q ≤ 1` and `r ≤ 1`. -/
theorem coreRest_qr_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) : Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 :=
  ⟨not_lt.1 fun h => hCR.2.2.2.2.2.2.2 (hasInwardMotion_of_q F hCR.1 h), not_lt.1 fun h => hCR.2.2.2.2.2.2.2 (hasInwardMotion_of_r F hCR.1 h)⟩

end Minimality.Cell3
