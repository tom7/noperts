module

public import Minimality.Type29Consolidate

/-!
# Type 29: h4 and `u ≥ 0` without any tie exception

For `b ≥ 1` the class inequality `h (1 + c + e) < k (1 + a - b)` gives `h (1 + c) < k a` at once; for `b < 1`,
`WallH4.h4_or_tie` gives h4 or the 356 tie, and the 356 tie has h4 by `Tie356.tie356_h4_le`.  So the antecedent
`t c ≠ s e` of `WallH4SN` (which came only from `ChamberB`'s `b < 1`) is not needed (observation of Astra A182).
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS Minimality.H29.Consolidate

namespace Minimality.H29.WallH4U

variable {x : Fin 7 → ℝ³}

/-- **Wall h4 without exceptions** (12-20): `h (1 + c) ≤ k a` on the main side. -/
def WallH4UN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0

/-- **Wall `u ≥ 0` without exceptions** (12-20). -/
def WallUUN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))

theorem wallH4U_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hS : Tie356.WallH4SN N) : WallH4UN N := by
  intro hs hq hJ
  by_cases htie : N.t * -N.a2 ≠ N.s * -N.b2
  · exact hS hs hq hJ htie
  push Not at htie
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hV : N.h0 * (1 + -N.a2 + -N.b2) - N.h2 * (1 + -N.a0 - N.b0) < 0 := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  by_cases hb : N.b0 < 1
  · have hE : ¬ Minimality.EdgeTie.LiveE24a2 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.1
    have hE' : -N.a0 * N.h2 < N.h0 * (1 + -N.a2) → 0 < (1 - N.b0 - N.h0) * (1 + -N.a2) + -N.a0 * (N.h2 - -N.b2) →
        (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≤ N.s * N.h2 := by
      intro h4 hn
      by_contra hc
      push Not at hc
      refine hE ⟨?_, ?_, ?_⟩
      · rw [Minimality.EdgeTie.facing_eq, slk_015, slk_015]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [Minimality.EdgeTie.facing_eq, slk_035, slk_035]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [Minimality.EdgeTie.facing_eq, slk_356, slk_356]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp; linarith)
    rcases WallH4.h4_or_tie H.ha H.hh hb (hA.ha (by linarith) hhk) H.hst hV hE' (fun h => hP hs (by rw [← mul_assoc]; exact h)) with h | h
    · linarith
    · have := tie356_h4_le N (fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)) hD.hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        H.hb H.hh H.hc H.he H.hk (by nlinarith [H.x2F7, H.ht, H.he, hs]) (hA.ha (by linarith) hhk) hs H.ht ht (by linarith [H.x2F7]) (by linarith [H.x0F8]) h
      linarith
  · push Not at hb
    nlinarith [H.hh, H.he, H.hk]

theorem wallUU_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hH : WallH4UN N) : WallUUN N := by
  intro hs hq hJ
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  exact u_of_h4 (hA.ha (by linarith) hhk) H.hst (by linarith [hH hs hq hJ]) (fun h => hP hs (by rw [← mul_assoc]; exact h))

/-- The open statement `Consolidate.StageGOpen29Q53` with two more hypotheses, `WallH4UN` and `WallUUN`. -/
def StageGOpen29Q54 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → Tie356.WallH4SN N → WallUSN N → WallFarSN N → WallK2SN N → WallECSN N → WallSPSN N → Consolidate.WallSZSN N → WallH4UN N → WallUUN N → False

theorem stageGOpen29Q53_of_Q54 (hQ : StageGOpen29Q54) : Consolidate.StageGOpen29Q53 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ
  have hD := hS.1.1.stageGDomain
  have w4 := wallH4U_of N hI hD ht hP2 hWA hWH4S
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ w4 (wallUU_of N hI hD hP2 hWA w4)

end Minimality.H29.WallH4U
