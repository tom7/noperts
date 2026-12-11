module

public import Minimality.TailSplit
public import Minimality.TailClassC2
public import Minimality.TailClassALits
public import Minimality.TailLam2Neg
public import Minimality.HeadOpen

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailAssembly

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
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner

/-- Class B: facet 0 faces down at `x3 - x6` (`r > 1`). -/
def TailClassBOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → IsRupert (univ.image x)

/-- Facet 0 edge-on at `x3 - x6` (`r = 1`). -/
def TailFacetTieOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ = 0 → IsRupert (univ.image x)

/-- Facet 0 faces up and `D = 0`. -/
def TailDclsZeroOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      IsRupert (univ.image x)

/-- Class C residue (K1 case, `p < a`, `c <= r`). -/
def TailResidueROpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → IsRupert (univ.image x)

/-- Class C with the Q45 half predicate. -/
def TailQ45Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → 0 ≤ LamD (Yf x) →
      IsRupert (univ.image x)

theorem tailRupert_of_open (hB : TailClassBOpen) (hT0 : TailFacetTieOpen)
    (hD0 : TailDclsZeroOpen) (hR : TailResidueROpen) (hQ : TailQ45Open) : TailRupert := by
  intro x F s t hdom hT
  have C := tailCtx_of hdom hT
  by_cases hL : 0 ≤ LamD (Yf x)
  · rcases lt_trichotomy ⟪F.N 0, x 3 - x 6⟫ 0 with h | h | h
    · exact hB x F s t hdom hT h
    · exact hT0 x F s t hdom hT h
    · rcases lt_trichotomy (Dcls x) 0 with hd | hd | hd
      · exact Minimality.TailClassALits.isRupert_tailA' C ⟨h, hd⟩ hL
      · exact hD0 x F s t hdom hT h hd
      · have hcl : ClassC x F := ⟨h, hd⟩
        by_cases hq : Q45HalfPred F
        · exact hQ x F s t hdom hT hcl hq hL
        · exact Minimality.TailClassC2.classC_rupert' C hcl hq
            (fun hK hL' hp hc => hR x F s t hdom hT hcl hq hK hL' hp hc)
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' F C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 hL) C.hnf

theorem not_hole24_of_open6 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : (SeamT1KappaZero ∧ SeamT1SOne ∧ SeamT1GeNeg ∧ SeamT1AeqB) ∧
      (TailClassBOpen ∧ TailFacetTieOpen ∧ TailDclsZeroOpen ∧ TailResidueROpen ∧ TailQ45Open) ∧
      Minimality.HeadOpen.CornerOpenHead ∧ Minimality.HeadOpen.T3OpenHead)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  Minimality.HeadOpen.not_hole24_of_open5
    ⟨hopen.1, tailRupert_of_open hopen.2.1.1 hopen.2.1.2.1 hopen.2.1.2.2.1 hopen.2.1.2.2.2.1
      hopen.2.1.2.2.2.2, hopen.2.2.1, hopen.2.2.2⟩ hN hH

end Minimality.TailAssembly
