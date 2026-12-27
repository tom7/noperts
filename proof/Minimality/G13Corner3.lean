module

public import MathlibSubset
public import Minimality.G13Corner

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the signs of the faces `046` and `236` in the view `V012`
-/

namespace Minimality.G13Corner3Proof

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close Minimality.FootView012 Minimality.FootView012b
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Z0 Minimality.T24.ChamberAssembly Minimality.FootView126
  Minimality.FootView025 Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails13 Minimality.ViewA
  Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.G13Generic Minimality.G13Assembly2
  Minimality.G13Tie Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge
  Minimality.ViewP Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13CornerProof
  Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³}

/-! ### 2. Mirror simplification -/

theorem n7_neg_of_n4_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h4 : 0 < ⟪F.N 4, V012 x⟫) : ⟪F.N 7, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n4_v012_eq' F] at h4
  rw [n7_v012 F hch]
  have a4 : 0 < (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    by_contra h; push Not at h
    linarith only [h4, mul_nonpos_of_nonneg_of_nonpos hk4.le h]
  have hp34 := hch.cham.p34
  have ho4 := hch.cham.po4
  by_contra h; push Not at h
  have a7 : 0 ≤ (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) := by
    by_contra h'; push Not at h'
    linarith only [h, mul_pos hk7 (neg_pos.2 h')]
  linarith only [a4, mul_nonneg ho4.le a7, mul_pos hA (sub_pos.2 hp34)]

end Minimality.G13Corner3Proof
