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
  Minimality.SeamT1Wire Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1

/-- The tail: `gdet x < 0` (`g < 0`, i.e. facet E faces up at `x 2 - x 3` by `TailWire.facE_iff`). -/
def Tail (x : Fin 7 → ℝ³) : Prop := gdet x < 0

/-- `IsRupert` on the tail inside `CoreRestDomain`. -/
def TailRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → IsRupert (univ.image x)

def CornerOpenOffSeamTail : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ DiagGram x → ¬ SeamC x → ¬ Tail x → CornerFree x

def T3OpenOffSeamTail : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → DiagGram x → ¬ SeamC x → ¬ Tail x → RCell.SplitAny24 F

theorem cornerOpenOffSeamTail_of (h : CornerOpenOffSeam) : CornerOpenOffSeamTail :=
  fun x F s t hdom hD hS _ => h x F s t hdom hD hS

theorem t3OpenOffSeamTail_of (h : T3OpenOffSeam) : T3OpenOffSeamTail :=
  fun x F s t hdom hD hS _ => h x F s t hdom hD hS

theorem coreRest_of_tail (h0 : SeamCRupert) (hT : TailRupert) (h1 : CornerOpenOffSeamTail)
    (h2 : T3OpenOffSeamTail) : Minimality.T24.ChamberAssembly.CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hdom : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hS : SeamC x
  · exact h0 x F s t hdom hS
  · by_cases hTl : Tail x
    · exact hT x F s t hdom hTl
    · by_cases hD : DiagGram x
      · exact RCell.splitAny24_isRupert F (h2 x F s t hdom hD hS hTl)
      · rcases h1 x F s t hdom hD hS hTl with ⟨p, _, v₁, v₂, σ, τ, hcert⟩
        exact Minimality.FrameMotionRows.isRupert_of_frameLexTilt_fac24 F
          (frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1) v₁ v₂ σ τ hcert

theorem coreRest_of_tail_res (h0 : SeamT1KappaZero) (h1 : SeamT1SOne) (h2 : SeamT1GeNeg)
    (h3 : SeamT1AeqB) (hT : TailRupert) (hc : CornerOpenOffSeamTail) (ht : T3OpenOffSeamTail) :
    Minimality.T24.ChamberAssembly.CoreRest :=
  coreRest_of_tail (seamCRupert_of_T1' (seamT1R6'_of_res h0 h1 h2 h3)) hT hc ht

theorem not_hole24_of_open4 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : (SeamT1KappaZero ∧ SeamT1SOne ∧ SeamT1GeNeg ∧ SeamT1AeqB) ∧
      TailRupert ∧ CornerOpenOffSeamTail ∧ T3OpenOffSeamTail)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  main_sorry_of_open24Rupert
    (Minimality.T24.ChamberAssembly.open24Rupert_of_coreRest
      (coreRest_of_tail_res hopen.1.1 hopen.1.2.1 hopen.1.2.2.1 hopen.1.2.2.2 hopen.2.1
        hopen.2.2.1 hopen.2.2.2))
    hN hH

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
