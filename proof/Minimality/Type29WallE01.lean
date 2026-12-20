module

public import Minimality.Type29PlanarS

/-!
# Type 29: the wall of the edge cell E01

The edge cell `E01` is never live for a Nopert (`EdgeStrata.no_edge_cell_live_of_nopert`).  On the main side its facing of 234 at
`x0 - x1` is `-e (a - h) - g b < 0`, so its facing of 356 there is `≥ 0`: `(1 - t) a ≤ s (b + h)` (A180 (3), `U ≤ m`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce Minimality.H29.PlanarS

namespace Minimality.H29.WallE01

variable {x : Fin 7 → ℝ³}

/-- **Wall E01** (12-20): `(1 - t) a ≤ s (b + h)` on the main side. -/
def WallE01N (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)

theorem wallE01_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hA : ChamberHA.WallHAN N) (hCK : WallCKN N) : WallE01N N := by
  intro hs hq
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have hck := hCK hs hq
  have hE : ¬ Minimality.EdgeTie.LiveE01 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).1
  by_contra hc
  push Not at hc
  apply hE
  constructor
  · rw [Minimality.EdgeTie.facing_eq, slk_234, slk_234]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    simp
    nlinarith [mul_pos H.he (sub_pos.2 hha), mul_pos H.hb (show (0:ℝ) < 1 + -N.a2 - N.h2 by linarith)]
  · rw [Minimality.EdgeTie.facing_eq, slk_356, slk_356]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    simp
    linarith

/-- The open statement `PlanarS.StageGOpen29Q48` with one more hypothesis, the wall `WallE01N`. -/
def StageGOpen29Q49 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01N N → False

theorem stageGOpen29Q48_of_Q49 (hQ : StageGOpen29Q49) : PlanarS.StageGOpen29Q48 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ
    (wallE01_of N hI hD hWA hWC)

end Minimality.H29.WallE01
