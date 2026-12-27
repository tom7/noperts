module

public import Minimality.G13Corner
public import Minimality.G13Final

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the depths of vertices `3` and `4` in the view `V012`

`h4_ge_one`, `h3_gt_one`: on `CoreRestDomain`, from `¬ LexAny`, in a view near the plane of the face `012`.
-/

namespace Minimality.BoxV012Proof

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
  Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³}

/-! ### 1. Pure unimodality lemmas -/

-- These tactics are also used by downstream rim proofs.

-- Record the direction of each edge. A peak is where an ascending edge is
-- followed by a descending one, so the finite checks need only Boolean data.

/-! ### 5. `BoxL1` -/

theorem h4_ge_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ HasInwardMotion (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ ≤ 0) (hK : K7 x F) :
    1 ≤ h012 x 4 := by
  by_contra h; push Not at h
  rcases hN4.lt_or_eq with h4 | h4
  · exact hR (corner_k7_closed F hCR h4 h hK)
  · have hN7 : ⟪F.N 7, V012 x⟫ ≤ 0 := by
      rcases hK with h' | ⟨h', _⟩
      · exact h'.le
      · exact h'.le
    exact hR (case2C F hCR h4 hN7 h)

theorem h3_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h4ge : 1 ≤ h012 x 4) : 1 < h012 x 3 := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hid := h34_pos F B ht hx3
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  by_contra h; push Not at h
  linarith only [hid, mul_nonneg hr.le (sub_nonneg.2 h4ge), mul_nonneg hc.le (sub_nonneg.2 h)]

end Minimality.BoxV012Proof
