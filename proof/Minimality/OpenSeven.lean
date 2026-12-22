module

public import Minimality.TailLam2Split
public import Minimality.SeamT1Strata
public import Minimality.HeadOpen
public import Minimality.MidQuad2
public import Minimality.TailSplit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OpenSeven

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
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.TailTies Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.SeamT1Strata
  Minimality.HeadOpen

/-- Class B core off the band. -/
def TailClassBOffBandOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → IsRupert (univ.image x)

/-- `SeamT1GeNeg` with `kappa <= 0`. -/
def SeamT1GeNeg' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → s < 1 →
    ¬ (frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2) →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0) → IsRupert (univ.image x)

theorem seamCells_of (h : SeamT1GeNeg') :
    SeamT1KappaZero ∧ SeamT1SOne ∧ SeamT1GeNeg ∧ SeamT1AeqB :=
  ⟨seamT1KappaZero_of (fun x F s t c h1 h2 hk => h x F s t c h1 h2 (fun B A C => (hk B A C).le)),
    seamT1SOne_proof, fun x F s t c h1 h2 hk => h x F s t c h1 h2 (fun B A C => (hk B A C).le),
    seamT1AeqB_proof⟩

end Minimality.OpenSeven
