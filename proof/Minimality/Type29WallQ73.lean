module

public import Minimality.Type29WallQ72
public import Minimality.Type29WallTheta

/-!
# Type 29: the theta-wall (A196/A197), the full needle wall (both sides of k = 1), F1 without b <= at
(Lean by Hydrogen HT500a, HT496a, HT497a)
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.MoveTie Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS Minimality.H29.WallM1K Minimality.H29.WallQ58 Minimality.H29.WallQ59 Minimality.H29.WallQ60 Minimality.H29.WallQ61 Minimality.H29.WallQ62 Minimality.H29.WallQ63 Minimality.H29.WallQ64 Minimality.H29.WallQ65 Minimality.H29.WallQ67 Minimality.H29.WallQ68 Minimality.H29.WallQ69 Minimality.H29.WallQ70 Minimality.H29.WallQ71 Minimality.H29.WallQ72

namespace Minimality.H29.WallQ73

variable {x : Fin 7 → ℝ³}

/-- The root hypotheses give the full `WallNeedle2N` (both sides of k = 1; `t < M e` on k >= 1 from `WallBranchK1N`). -/
theorem wallNeedle2Full_root (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) (hM : WallM.WallMN N)
    (hH4U : WallH4UN N) (hUU : WallH4U.WallUUN N) (hFS : WallFarSN N) (hK2 : WallK2SN N)
    (hSZ : Consolidate.WallSZSN N) (hBK1 : BranchK1.WallBranchK1N N) :
    WallNeedle.WallNeedle2N N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  refine WallNeedle.wallNeedle2_full_of N hN hD ht hMH hA hOS hGN hCR hBK1 ?_ ?_ hSZ ?_
  · intro hs hq hJ htcse hm1ne
    have H := cvx_of N hD.ha2 hD.hb0
    have hm := hM hs hq hJ hm1ne (hck hs hq hJ) (hH4U hs hq hJ) (hUU hs hq hJ) htcse
    have hg : 0 < 1 + -N.a2 - N.h2 := by
      have := hck hs hq hJ
      have := (hGN hs hq hJ).1
      nlinarith [H.he, H.ht]
    have e1 : (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 = (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) := by ring
    have e2 : (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) < 1 - N.b0 := by
      rw [div_lt_iff₀ hg]; linarith only [hm]
    linarith only [e1, e2]
  · intro hs hq hJ htcse hm1ne
    have r := hK2 hs hq hJ htcse hm1ne
    exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
  · intro hs hq hJ htcse hm1ne hk1
    exact (hFS hs hq hJ htcse hm1ne (hck hs hq hJ)).2 hk1

/-- The root hypotheses give `WallF1NoBT`. -/
theorem wallF1NoBT_root (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hK2 : WallK2SN N) (hBK1 : BranchK1.WallBranchK1N N)
    (hCR : CoreRows.CoreRowsN N) : WallF1.WallF1NoBT N :=
  WallF1.wallF1_noBT_of N hN hD ht hMH hA hOS hGN
    (fun hs hq hJ htcse hm1ne => let r := hK2 hs hq hJ htcse hm1ne; ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩)
    hBK1 hCR

/-- The open statement `WallQ72.StageGOpen29Q72` with `WallThetaN`, the full `WallNeedle2N`, `WallF1NoBT`. -/
def StageGOpen29Q73 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → Tie356.WallH4SN N → WallUSN N → WallFarSN N → WallK2SN N → WallECSN N → WallSPSN N → Consolidate.WallSZSN N → WallH4UN N → WallH4U.WallUUN N → ¬ MoveTie.RegionMoveTieN N → ¬ WallM1.RegionPlanarM1N N → WallM1K.WallM1KN N → WallA185.WallGNN N → WallA185.WallHKCN N → WallA185.Wall14NN N → Row18.Wall18N N → PerpV.WallPerpVN N → BranchK1.WallBranchK1N N → Wall17.Wall17N N → Wall16K.Wall16KN N → CoreRows.CoreRowsN N → WallUYT.WallUYTN N → EC.WallECN N → WallPVE.WallPVEN N → WallXLex.WallXLexN N → WallBox.WallBoxN N → WallNeedle.WallNeedleN N → WallQ68.WallNeedle2LtN N → WallF1.WallF1N N → WallF2.WallF2N N → WallAK.WallAKN N → WallA64.WallA64N N → WallA28.WallA28N N → WallTheta.WallThetaN N → WallNeedle.WallNeedle2N N → WallF1.WallF1NoBT N → False

theorem stageGOpen29Q72_of_Q73 (hQ : StageGOpen29Q73) : WallQ72.StageGOpen29Q72 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU hMT hPM1 hM1K hGN hHKC h14 h18 hPV hBK1 h17 h16 hCR hUYT hEC hPVE hXL hWBx hWNd hWN2 hF1 hF2 hAK hA64 hA28
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU hMT hPM1 hM1K hGN hHKC h14 h18 hPV hBK1 h17 h16 hCR hUYT hEC hPVE hXL hWBx hWNd hWN2 hF1 hF2 hAK hA64 hA28
    (WallTheta.wallTheta_of N hI hD ht hWM hWA hWOS hCR)
    (wallNeedle2Full_root N hI hD ht hWM hWA hWOS hGN hCR hWMm hH4U hUU hCF hCK2 hCSZ hBK1)
    (wallF1NoBT_root N hI hD ht hWM hWA hWOS hGN hCK2 hBK1 hCR)

end Minimality.H29.WallQ73
