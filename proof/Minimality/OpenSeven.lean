module

public import Minimality.TailLam2Split
public import Minimality.SeamT1Strata
public import Minimality.HeadOpen
public import Minimality.MidQuad2
public import Minimality.TailSplit
public import Minimality.TailBand

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OpenSeven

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
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner Minimality.TailAssembly Minimality.TailTies Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailBand Minimality.SeamT1Strata Minimality.HeadOpen

/-- Class B core, band, and a tie (`hs1 = 0`, `hs2 = 0`, or a `hdist` failure). -/
def TailClassBBandOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      ⟪F.N 2, x 6 - x 3⟫ < 0 →
      (det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3) = 0 ∨
       det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3) = 0 ∨
       ¬ (∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
          ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
          (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
          ⟪x i - x j, x 6 - x 3⟫ ≠ 0)) →
      IsRupert (univ.image x)

/-- Class B core off the band. -/
def TailClassBOffBandOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → IsRupert (univ.image x)

theorem tailClassBCore_of (hB : TailClassBBandOpen) (hN : TailClassBOffBandOpen) :
    TailLam2Split.TailClassBCoreOpen := by
  intro x F s t hdom hT hr hL
  by_cases hC : ⟪F.N 2, x 6 - x 3⟫ < 0
  · by_cases h1 : det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3) = 0
    · exact hB x F s t hdom hT hr hL hC (Or.inl h1)
    by_cases h2 : det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3) = 0
    · exact hB x F s t hdom hT hr hL hC (Or.inr (Or.inl h2))
    by_cases h3 : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
          ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
          (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
          ⟪x i - x j, x 6 - x 3⟫ ≠ 0
    · exact TailBand.isRupert_band_tail (tailCtx_of hdom hT) hr hC h1 h2 h3
    · exact hB x F s t hdom hT hr hL hC (Or.inr (Or.inr h3))
  · exact hN x F s t hdom hT hr hL (not_lt.1 hC)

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

theorem not_hole24_of_open7 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : SeamT1GeNeg' ∧ TailClassBBandOpen ∧ TailClassBOffBandOpen ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      Minimality.HeadOpen.CornerOpenHead ∧ Minimality.HeadOpen.T3OpenHead)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, hc, ht⟩ := hopen
  exact Minimality.TailAssembly.not_hole24_of_open6
    ⟨seamCells_of h1,
      ⟨TailLam2Split.tailClassB_of (tailClassBCore_of hB hN'), tailFacetTie_of hT,
        tailDclsZero_of (TailLam2Split.tailResidueRZero_of hR0)
          (TailLam2Split.tailDclsZeroCorner_of hC0),
        TailLam2Split.tailResidueR_of hR, TailLam2Split.tailQ45_of hQ⟩, hc, ht⟩ hN hH

end Minimality.OpenSeven
