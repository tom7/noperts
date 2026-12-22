module
public import Minimality.Type24OffOB1Res30
public import Minimality.Type24OffOB1K0AsmDisp

/-!
# Type24OffOB1Res32

Open statement All32: K0RestRA2 replaces K0RestRA; the chord-52 branch is now the pi24 mirror K0AsmRest (x o pi24) t s (k0asm_chord64 data via k0asm_chord64_dat on sym24 F, lexAny_sym back). k0OpenRAr_reduce2, resW_dispatch_all32, OpenSpecialAll32, open24Rupert_of_split_All32.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `k0asm_chord64` with the Hole24 consequences it uses made explicit (so it can be applied to the mirror). -/
theorem k0asm_chord64_dat (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hcell : ¬ K0Cell64 F t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hΔ : 0 ≤ Delta24 x) : Gen.LexAny F ∨ K0AsmRest x s t := by
  rcases lt_trichotomy t 1 with ht | ht | ht
  · exact k0asm_chord64_lt F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 hΔ ht
  · exact k0asm_chord64_eq F hkJ hc hRA hdec hs ht0 hst hDK hB1 hB3 h4 hΔ ht
  · exact k0asm_chord64_gt F hkJ hc hRA hdec hs ht0 hst hDK hB1 hB3 h4 hΔ h5 hcell ht

end Minimality.T24.OSpec
