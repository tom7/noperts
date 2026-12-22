module

public import Minimality.SeamT1Wire
public import Minimality.TailWire
public import Minimality.ResidueRows
public import Minimality.TailSplit
public import Minimality.MidG0SeamT1H

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.HeadOpen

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
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire Minimality.TailSplit
  Minimality.MidG0SeamT1B Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0
  Minimality.CoverOB1

theorem midR6_of_T1' (hT1R6 : SeamT1R6') : MidG0SeamR.MidG0SeamR6 := by
  refine midG0SeamR6_of_S ?_
  intro x' F' s' t' hM' hg' h5 h60 hγ hN4 ha5 ha56 h30 h40 h21 h43 h40' h1 hS
  obtain ⟨_, _, _, _, hs', ht', hx3', _⟩ := id hM'.1
  rcases eq_or_lt_of_le hγ with hγ0 | hγ_neg
  · exact hT1R6 x' F' s' t' ⟨hM', hg', h5, h60, hγ0, hN4, ha5, ha56, h30, h40, h21, h43, h40', h1, hS⟩
  · have ht1 : 1 < t' := t_gt_one_of_gamma_neg F' hs' ht' hx3' hg' h5 ha5 ha56 hγ_neg
    exact Minimality.SeamUniform.isRupert_seam_uniform F' hs' ht1 hx3' hg' h5 h60

end Minimality.HeadOpen
