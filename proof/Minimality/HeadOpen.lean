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
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull
  Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.SeamT1NegS
  Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt Minimality.MidG0SeamT1
  Minimality.MidG0SeamT1B
  Minimality.SeamT1Wire Minimality.TailSplit Minimality.MidG0SeamT1B Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1


def CornerOpenHead : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ DiagGram x → b3 x ≤ 1 → ¬ Tail x → CornerFree x

def T3OpenHead : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → DiagGram x → b3 x ≤ 1 → ¬ Tail x → RCell.SplitAny24 F

theorem midR6_of_T1' (hT1R6 : SeamT1R6') : MidG0SeamR.MidG0SeamR6 := by
  refine midG0SeamR6_of_S ?_
  intro x' F' s' t' hM' hg' h5 h60 hγ hN4 ha5 ha56 h30 h40 h21 h43 h40' h1 hS
  obtain ⟨_, _, _, _, hs', ht', hx3', _⟩ := id hM'.1
  rcases eq_or_lt_of_le hγ with hγ0 | hγ_neg
  · exact hT1R6 x' F' s' t' ⟨hM', hg', h5, h60, hγ0, hN4, ha5, ha56, h30, h40, h21, h43, h40', h1, hS⟩
  · have ht1 : 1 < t' := t_gt_one_of_gamma_neg F' hs' ht' hx3' hg' h5 ha5 ha56 hγ_neg
    exact Minimality.SeamUniform.isRupert_seam_uniform F' hs' ht1 hx3' hg' h5 h60

theorem coreRest_of_head_T1 (hR : SeamT1R6') (hT : TailRupert) (hc : CornerOpenHead)
    (ht : T3OpenHead) : Minimality.T24.ChamberAssembly.CoreRest := by
  intro x F hO hH hL hF s t hs ht0 hx3 hCarved
  have hdom : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht0, hx3, hCarved⟩
  by_cases hTl : Tail x
  · exact hT x F s t hdom hTl
  · by_cases hb : b3 x ≤ 1
    · by_cases hD : DiagGram x
      · exact RCell.splitAny24_isRupert F (ht x F s t hdom hD hb hTl)
      · rcases hc x F s t hdom hD hb hTl with ⟨p, _, v₁, v₂, σ, τ, hcert⟩
        exact Minimality.FrameMotionRows.isRupert_of_frameLexTilt_fac24 F
          (frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1) v₁ v₂ σ τ hcert
    · exact Minimality.MidG0SeamT1B.middle_rupert_8 (x := x) (F := F) (s := s) (t := t)
        ⟨hdom, lt_of_not_ge hb⟩ (not_lt.1 hTl) (midR6_of_T1' hR)

theorem coreRest_of_head (h0 : SeamT1KappaZero) (h1 : SeamT1SOne) (h2 : SeamT1GeNeg)
    (h3 : SeamT1AeqB) (hT : TailRupert) (hc : CornerOpenHead) (ht : T3OpenHead) :
    Minimality.T24.ChamberAssembly.CoreRest :=
  coreRest_of_head_T1 (seamT1R6'_of_res h0 h1 h2 h3) hT hc ht

theorem not_hole24_of_open5 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : (SeamT1KappaZero ∧ SeamT1SOne ∧ SeamT1GeNeg ∧ SeamT1AeqB) ∧
      TailRupert ∧ CornerOpenHead ∧ T3OpenHead)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  main_sorry_of_open24Rupert
    (Minimality.T24.ChamberAssembly.open24Rupert_of_coreRest
      (coreRest_of_head hopen.1.1 hopen.1.2.1 hopen.1.2.2.1 hopen.1.2.2.2 hopen.2.1
        hopen.2.2.1 hopen.2.2.2))
    hN hH

end Minimality.HeadOpen
