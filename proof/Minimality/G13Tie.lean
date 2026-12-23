module

public import MathlibSubset
public import Minimality.G13Assembly2
public import Minimality.G13Kill

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Tie: `g13_generic` with `1 < c` as the only use of `LC012Fail`, and the tie residuals re-posed
-/

namespace Minimality.G13Tie

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2

variable {x : Fin 7 → ℝ³}

/-- `g13_generic` with `LC012Fail`, `N7.V < 0`, `G13N8b1` replaced by `1 < c`: the ONLY place the
Fail pattern is used is to get `c > 1`; view A itself needs `N4.V > 0`, `c > 1`, weak NoAlt, NoTwoMax5. -/
theorem g13_generic_c (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hc : 1 < Yf x 4 2)
    (hW : G13WeakNoAlt x) (hM : G13NoTwoMax5Hyp x F) : IsRupert (univ.image x) := by
  have hC : CbarIn x := cbarIn_of_coreRestDomain hCR
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hF2 := g13F2_of_b1 F hf4
  have h02 : LPA x (x 2 - x 0) := by
    refine Or.inl ?_
    have : ⟪x 0 - x 2, uViewA x⟫ < 0 := hF2
    rw [inner_sub_left] at this ⊢; linarith
  exact g13_viewA_rupert_all' F hC hc hF2 (fun _ => noAlt_of_weak hW) (tieNoAlt_of_weak hW)
    (fun h => a349_noTwoMax5 ht hch.hst hx3 h02 (hM h).1 (hM h).2)

/-- **Residual (c > 1 at ties):** on `b1` (`0 < N4.V`, `N7.V < 0`) with `LC012Tie x`, `1 < c`. -/
def G13TieC : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    G13b1 x F → LC012Tie x F → 1 < Yf x 4 2

theorem here2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hc : 1 < Yf x 4 2) (hp : G13Props x F) (hR : ¬ IsRupert (univ.image x)) :
    False :=
  hR (g13_generic_c F hCR hb.1 hc hp.1 hp.2)

end Minimality.G13Tie
