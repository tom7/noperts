module

public import Minimality.Type29WallQ58
public import Minimality.Type29Row18
public import Minimality.Type29PerpV
public import Minimality.Type29BranchK1
public import Minimality.Type29Wall17

/-!
# Type 29: four walls from Astra A186

The F row (18) for `k < 1`; the perpendicular rows `Z.V ≤ 0`, `v ≤ b/a` (V the component of `x0`
orthogonal to `Y`); the branch `k ≥ 1, X.Y ≥ 0` closed; the scalar wall (17) for `k < 1`.
Lean by Hydrogen (HT486a).
-/

@[expose] public section

noncomputable section

open Finset
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.MoveTie Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS Minimality.H29.WallM1K Minimality.H29.WallQ58

namespace Minimality.H29.WallQ59

variable {x : Fin 7 → ℝ³}

/-- The open statement `WallQ58.StageGOpen29Q58` with the four A186 walls. -/
def StageGOpen29Q59 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → Tie356.WallH4SN N → WallUSN N → WallFarSN N → WallK2SN N → WallECSN N → WallSPSN N → Consolidate.WallSZSN N → WallH4UN N → WallH4U.WallUUN N → ¬ MoveTie.RegionMoveTieN N → ¬ WallM1.RegionPlanarM1N N → WallM1K.WallM1KN N → WallA185.WallGNN N → WallA185.WallHKCN N → WallA185.Wall14NN N → Row18.Wall18N N → PerpV.WallPerpVN N → BranchK1.WallBranchK1N N → Wall17.Wall17N N → False

/-- `(-a0 - h0) (-b2) ≤ (1 - b0) (1 + -a2 - h2)` off the 356 tie, from `WallBN`, `h4` and `u ≥ 0`. -/
theorem wallMB_of {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hWB : ChamberB.WallBN N) (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) :
    1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2) := by
  intro hs hq hJ htie
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hI hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hb := (hWB hs (by linarith) hhk hJ htie).2 (hH4U hs hq hJ) (hUU hs hq hJ)
  linarith

theorem stageGOpen29Q58_of_Q59 (hQ : StageGOpen29Q59) : WallQ58.StageGOpen29Q58 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU hMT hPM1 hM1K hGN hHKC h14
  have hD := hS.1.1.stageGDomain
  have hMB := wallMB_of hI hD hWB hH4U hUU
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU hMT hPM1 hM1K hGN hHKC h14
    (Row18.wall18_of N hI hD ht hWM hWA hWG hWOS hWC hH4U hUU)
    (PerpV.wallPerpV_of N hI hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2)
    (BranchK1.wallBranchK1_of N hI hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2 hCSZ)
    (Wall17.wall17_of N hI hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2)

end Minimality.H29.WallQ59
