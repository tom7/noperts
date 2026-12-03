module

public import Minimality.Type24OffOB1J0V53
public import Minimality.Type24OffOB1Res34

/-!
# Type24OffOB1J0II2All

J0 regime II2 chord 64 CLOSED: j0close_II2 (F, frame facts h4 h5 hc5 hB1, not FacetCellF, ResJ0bF, J0AsmRestII2 -> LexAny): not J64GL -> j0close_R43; else j0close_gl strata S1 -> j0close_S1bv (V53), k = 0 -> j0close_D1, S3 -> j0close_S3.  Discharges the chord-64 left disjunct of J0ResB (Res34); the mirror ResJ0dF disjunct J64RA52 / J0AsmRestII2 (x o pi24) t s should follow by symmetry (untested).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The J0 regime II2 chord-64 slab, closed: the residue `J0AsmRestII2` of the piece `ResJ0bF` on chord 64 gives a lex cell. -/
theorem j0close_II2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hC : ¬ Z0.FacetCellF F) (p : ResJ0bF F s) (hR : J0AsmRestII2 x s t) : Gen.LexAny F := by
  have hK : kOm x < 0 := p.1.1.1.1.1
  have hs1 : 1 < s := p.1.1.1.1.2.1
  have hD := j0w_delta_pos F hRA hd ht0 hK
  have hcor := j0asm_cor hd hs1 ht0 h4 h5 (lac_c4pos F) hc5 hB1
  obtain ⟨ht1, htb0, -, hbg, -⟩ := hR.1
  have htb := j0close_tbe F hRA hd hs ht0 hst hD ht1 htb0 p
  have hga := j0close_ga F hRA hd hs ht0 hst hD ht1 htb p
  by_cases hG : J64GL F
  · rcases j0close_gl F hRA hd hs ht0 hst h4 h5 hcor hD hs1 ht1 htb hga hbg hG with hV | hD1 | hS3
    · exact j0close_S1bv F hRA hd h5 hD hs1 ht1 htb hga hbg hV
    · exact j0close_D1 F hRA hd hs ht0 hst h4 h5 hcor hD ht1.le htb hD1
    · exact j0close_S3 F hRA hd ht0 hD htb hS3
  · exact j0close_R43 F hG hC

/-- The same, in the shape `Gen.SplitAny F ∨ Gen.LexAny F`. -/
theorem j0close_II2' (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hC : ¬ Z0.FacetCellF F) (p : ResJ0bF F s) (hR : J0AsmRestII2 x s t) :
    Gen.SplitAny F ∨ Gen.LexAny F :=
  Or.inr (j0close_II2 F hRA hd hs ht0 hst h4 h5 hc5 hB1 hC p hR)

end Minimality.T24.OSpec
