module

public import MathlibSubset
public import Minimality.Type24OffOB1K0VmAC

/-!
# Type24OffOB1J0Asm4Id

J0 regime I identities (RISK-OFFOB1-1201 J0 REGIMES I AND IV TREES): LAC's hmid at s = 1 and W_tlt1's hm at s < 1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME I TREE (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, section "J0 REGIMES I AND IV TREES").
Chord-64 frame (`J64RA64w`), x2 - x4 = (alpha, beta, gamma) = (vmAl, vmBe, vmGa), m = s + t - 1, Delta_2 = alpha - m beta.
Regime I = (Delta_2 > 0, s <= 1) (cell J0a x 64; the chord-52 cell J0c x 52 is the pi24 image).
GROUP 1 (identities, land first): j0asm4_hmid_s1, j0asm4_hm_lt.
GROUP 2 (regime): def J0AsmRestI, j0asm_I. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- ID-I-2 (W's `hm` in the pocket `m <= alpha t`): `m <= alpha t < t (alpha + gamma)`. -/
theorem j0asm4_hm_lt {s t : ℝ} (ht0 : 0 < t) (hga : 0 < vmGa x) (hal : s + t - 1 ≤ vmAl x * t) :
    s + t - 1 < t * (vmAl x + vmGa x) := by
  nlinarith [mul_pos ht0 hga]

end Minimality.T24.OSpec
