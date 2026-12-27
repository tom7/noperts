module

public import Minimality.G13Corner3
public import Minimality.G10Core3

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the depth of vertex `5` in the view `V012`
-/

namespace Minimality.G10Corner

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close Minimality.FootView012 Minimality.FootView012b
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Z0 Minimality.T24.ChamberAssembly Minimality.FootView126
  Minimality.FootView025 Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails13 Minimality.ViewA
  Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.G13Generic Minimality.G13Assembly2
  Minimality.G13Tie Minimality.G13Q Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24
  Minimality.RimBridge Minimality.ViewP Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof
  Minimality.G13NoAlt Minimality.G13CornerProof Minimality.G13FinalProof Minimality.HeadAltitude
  Minimality.T24.ResidueRows Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G10DUWire
  Minimality.G10Core3

variable {x : Fin 7 → ℝ³}

/-! ### 2. Facts on the corner -/

/-- `h5 > 1` from `h3 ≥ 1` by the strict `L2` (`h2 = 1`). -/
theorem h5_gt_one_of_h3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h3 : 1 ≤ h012 x 3) : 1 < h012 x 5 := by
  have hch := chamber24_of_hole hCR
  have B := Minimality.G13TieCProof.base_of_ob1 F hCR.1
  have hfr := Minimality.G13TieCProof.fr_of_chamber hch
  rcases Minimality.G13TieProof.l2_strict F B.hMpos.ne' hch hfr with h | h
  · rw [B.hh2] at h; exact h
  · linarith

end Minimality.G10Corner
