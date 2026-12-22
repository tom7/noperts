module

public import Minimality.SeamT1Wire
public import Minimality.TailWire
public import Minimality.ResidueRows

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.TailSplit

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.Seam337 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.SeamT1Pos
  Minimality.SeamT1NegS Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1

/-- The tail: `gdet x < 0` (`g < 0`, i.e. facet E faces up at `x 2 - x 3` by `TailWire.facE_iff`). -/
def Tail (x : Fin 7 → ℝ³) : Prop := gdet x < 0

/-! ### Tail context -/

/-- Everything the tail closers (`isRupert_tailK2` etc.) need that follows from
`CoreRestDomain x F s t` and `Tail x` (`Y = frameY x 1 0 2 6`, `q = Y 3 1`, `a, c = Y 4 0, Y 4 2`). -/
structure TailCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)
  cbar : CbarIn x
  hg : gdet x < 0
  facts : Facts (frameY x 1 0 2 6) s t
  hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0
  hq1 : 1 < frameY x 1 0 2 6 3 1
  hA4 : 1 < frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2
  hnf : ¬ FacetCellF F
  hE : 0 < ⟪F.N 4, x 2 - x 3⟫
  hB : 0 < ⟪F.N 1, x 2 - x 3⟫

theorem tailCtx_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) : TailCtx x F s t := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  have hC : CbarIn x := hH.1.1
  have hq := tail_b3_of_g F hC hs ht hx3 hT.le
  exact { hs := hs, ht := ht, hx3 := hx3, cbar := hC, hg := hT
          facts := facts_of_fac F hs ht hx3
          hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO
          hq1 := hq
          hA4 := a4c4_gt_one F hC
          hnf := hH.1.2.1
          hE := (facE_iff F).2 hT
          hB := (facB_iff F).2 hq }

end Minimality.TailSplit
