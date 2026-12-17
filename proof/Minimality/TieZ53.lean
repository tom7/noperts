module

public import Minimality.R16Gap
public import Minimality.G13Letter635

/-!
# TieZ53: the R16 tie `h12 = h02` -- `z5 < z3` is NOT forced; consumer form with the 635 letter

`z5 < z3` at `u = x0 - x2` is not implied by the G10DU piece (exact in-piece counterexamples, w727/tiez53).
In frame coordinates at the tie, `z_i = B Y_i0 - A Y_i1` (`A = G11 + h01`, `B = 1 + h01`) and
`z5 - z3 = B ((1 - t)(d - 1) + s (1 - a)) + A (q - e)` (`tie_z53_identity`): with `a ≤ 1` (hole) and `d ≈ 1`,
`e ≤ q` the right side is positive.  On the sampled residue `z5 ≥ max (z2, z3)` the 635 letter
(`LCRows F 6 3 5 2`, rims `3-5-0-6` / `3-5-0-1-6`) closes 17 of 19 exact in-piece points.
-/

@[expose] public section

namespace Minimality.TieZ53

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red Minimality.T24.ResidueRows Minimality.TailK2Close Minimality.T24.TailCerts
open Minimality.CoverOB1 Minimality.Frame

/-- Pure identity: `z5 - z3` at the tie from the facet-`0345` coordinate `p` of `x3` (`q` enters as is). -/
theorem tie_z53_identity {p q a d e s t A B : ℝ} (hp3 : p - 1 = s * (a - 1) + t * (d - 1)) :
    (B * d - A * e) - (B * p - A * q) = B * ((1 - t) * (d - 1) + s * (1 - a)) + A * (q - e) := by
  linear_combination (-B) * hp3

variable {x : Fin 7 → ℝ³}

/-- **R16 at the tie, consumer form.**  The hypotheses of `R16Gap.r16_lexAny_tie` without `hz5`, plus
`hz5 ∨ Res635 F`: Rupert (lex view `x0 - x2` in the first case, the 635 letter in the second). -/
theorem r16_tie_rupert (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 < 1) (hpr : 1 ≤ Yf x 3 0 + Yf x 3 2)
    (h12 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : R16 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5))
    (hres : (⟪x 5 - x 2, x 0 - x 2⟫ < 0 ∨ ⟪x 5 - x 3, x 0 - x 2⟫ < 0) ∨ G13Letter635.Res635 F) :
    IsRupert (univ.image x) := by
  rcases hres with h | h
  · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F)
      (R16Gap.r16_lexAny_tie F hs ht hx3 hO hC hR hq hr hpr h12 h hR16)
  · exact Minimality.T24.Kenobi.isRupert_of_LCRows F (f := 6) (by decide) (by decide) (by decide)
      (G13Letter635.lcRows635_of_res h)

end Minimality.TieZ53
