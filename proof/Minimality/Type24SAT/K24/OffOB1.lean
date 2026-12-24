module

public import Minimality.Type24SAT.K24.LinkALL
public import Minimality.Type24SAT.K24.Wire24

@[expose] public section

/-!
# Type 24 is closed off the obtuse corner `OB1`

`hasInwardMotion_offOB1`: if one of the three face angles at vertex `1` is acute, the solid has an inward motion.  One SAT core (`coreAll24`, for the
orientation `[0126] < 0`) and its mirror image.
-/

set_option autoImplicit false
open Finset
open Minimality Minimality.H21

namespace Minimality.T24
open Minimality.H29.SAT (mir mir_sub mir_det3 mirFac hasInwardMotion_of_mir)
open Minimality.T24.SAT (s0x_S24)

/-- **Type 24 off `OB1`**: an inward motion. -/
theorem hasInwardMotion_offOB1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) : HasInwardMotion (univ.image x) := by
  rcases lt_or_gt_of_ne (chi24_ne F) with hc | hc
  · exact H24K.SAT.coreAll24 F hc hO
  · refine hasInwardMotion_of_mir (H24K.SAT.coreAll24 (mirFac F) ?_ (H24K.SAT.ob1_mir hO))
    show det3 _ _ _ < 0
    rw [← mir_sub, ← mir_sub, ← mir_sub, mir_det3]; exact neg_neg_of_pos hc

end Minimality.T24
