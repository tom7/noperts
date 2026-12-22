module

public import Minimality.TailTies
public import Minimality.TailSplit
public import Minimality.TailK1cTies
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.SeamT1Pos
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions
public import Minimality.TailK2Closed
public import Minimality.TailLam2Neg
public import Minimality.TailClassALits
public import Minimality.HeadOpen
public import Minimality.TailAssembly

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailLam2Split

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
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner Minimality.TailAssembly Minimality.TailTies Minimality.TailFlipFacet

/-- The Lam2 quantity of `tail_lam2_neg_rupert`. -/
noncomputable def Lam2 (x : Fin 7 → ℝ³) : ℝ :=
  (1 - Yf x 3 2) * aD (Yf x) 2 + Yf x 3 2 * aD (Yf x) 6

theorem lam2_neg_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hL2 : Lam2 x < 0) : IsRupert (univ.image x) :=
  Minimality.TailLam2Neg.tail_lam2_neg_rupert F C.hs C.ht C.hx3
    (T24.TailCerts.frameE_det_ne_of_fac F) hL2 C.hnf

def TailClassBCoreOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      IsRupert (univ.image x)

theorem tailClassB_of (h : TailClassBCoreOpen) : TailClassBOpen := by
  intro x F s t hdom hT hr
  have C := tailCtx_of hdom hT
  by_cases hL2 : Lam2 x < 0
  · exact lam2_neg_close C hL2
  · exact h x F s t hdom hT hr (not_lt.1 hL2)

def TailResidueRCoreOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      IsRupert (univ.image x)

theorem tailResidueR_of (h : TailResidueRCoreOpen) : TailResidueROpen := by
  intro x F s t hdom hT hc hq hK hL hp hc2
  have C := tailCtx_of hdom hT
  by_cases hL2 : Lam2 x < 0
  · exact lam2_neg_close C hL2
  · exact h x F s t hdom hT hc hq hK hL hp hc2 (not_lt.1 hL2)

def TailQ45CoreOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → 0 ≤ LamD (Yf x) →
      0 ≤ Lam2 x → IsRupert (univ.image x)

theorem tailQ45_of (h : TailQ45CoreOpen) : TailQ45Open := by
  intro x F s t hdom hT hc hq hL
  have C := tailCtx_of hdom hT
  by_cases hL2 : Lam2 x < 0
  · exact lam2_neg_close C hL2
  · exact h x F s t hdom hT hc hq hL (not_lt.1 hL2)

def TailResidueRZeroCoreOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      IsRupert (univ.image x)

theorem tailResidueRZero_of (h : TailResidueRZeroCoreOpen) : TailResidueRZeroOpen := by
  intro x F s t hdom hT h0 hD hK hL hp
  have C := tailCtx_of hdom hT
  by_cases hL2 : Lam2 x < 0
  · exact lam2_neg_close C hL2
  · exact h x F s t hdom hT h0 hD hK hL hp (not_lt.1 hL2)

def TailDclsZeroCornerCoreOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → 0 ≤ Lam2 x → IsRupert (univ.image x)

theorem tailDclsZeroCorner_of (h : TailDclsZeroCornerCoreOpen) : TailDclsZeroCornerOpen := by
  intro x F s t hdom hT h0 hD hL hp
  have C := tailCtx_of hdom hT
  by_cases hL2 : Lam2 x < 0
  · exact lam2_neg_close C hL2
  · exact h x F s t hdom hT h0 hD hL hp (not_lt.1 hL2)

end Minimality.TailLam2Split
