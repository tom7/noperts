module

public import Minimality.Type29Tie356

/-!
# Type 29: the walls of 12-20 without the exceptions of the 356 tie and the order tie

`WallH4SN` (h4 also on the 356 tie) and `WallOrdSN` (the strict order wall) remove the antecedents
`(1 - t)(1 + c) + s e ≠ s k` and `(1 - t) K ≠ s κ` from the later walls: `u ≥ 0`, FarFails, the consequences of FarFails, `e < c`
for `k ≥ 1`, the SlidePerp reduction and `K < h s` for `k ≥ 1`.  The proofs are those of the original walls.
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS

namespace Minimality.H29.Consolidate

variable {x : Fin 7 → ℝ³}

def WallUSN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))

theorem wallUS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hH4S : Tie356.WallH4SN N) : WallUSN N := by
  intro hs hq hJ htie
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  exact u_of_h4 (hA.ha (by linarith) hhk) H.hst (by linarith [hH4S hs hq hJ htie]) (fun h => hP hs (by rw [← mul_assoc]; exact h))

def WallFarSN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 →
        FarFails (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2

theorem wallFarS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hF : ¬ FarRegion.RegionFarN N) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hM : WallMN N) (hH4S : Tie356.WallH4SN N) (hUS : WallUSN N) : WallFarSN N := by
  intro hs hq hJ htie hm1 hck
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have o' := hOS hs.le hq hJ
  have o := o'.le
  have hp := ord_pos H ht hhk o
  have h4' := hH4S hs hq hJ htie
  have hu := hUS hs hq hJ htie
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hHM := hMH hs.le (by linarith) hhk
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    exact hF ⟨⟨hs, ht, by linarith, hhk, hA.ha (by linarith) hhk, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', by linarith, hu⟩,
      hp.2, by linarith, by linarith, h1, htie, fun _ => Or.inl ⟨hk, hc⟩, fun h => absurd h (not_le.2 o')⟩
  · intro hk
    by_contra hc
    push Not at hc
    exact hF ⟨⟨hs, ht, by linarith, hhk, hA.ha (by linarith) hhk, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', by linarith, hu⟩,
      hp.2, by linarith, by linarith, h1, htie, fun _ => Or.inr ⟨hk, hc⟩, fun h => absurd h (not_le.2 o')⟩

def WallK2SN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
            N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))

theorem wallK2S_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) (hM : WallMN N) (hH4S : Tie356.WallH4SN N) (hUS : WallUSN N) (hFS : WallFarSN N) (hCK : WallCKN N) :
    WallK2SN N := by
  intro hs hq hJ htie hm1
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o' := hOS hs.le hq hJ
  have o := o'.le
  have hck := hCK hs hq
  have h4' := hH4S hs hq hJ htie
  have hu := hUS hs hq hJ htie
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have FF := hFS hs hq hJ htie hm1 hck
  have hRZ := eK_lt_geh H.x0F4 (by linarith) H.hk H.hs ht hm' o'
  refine ⟨far_h_lt_K H.hb H.hh H.he H.hk hck hhk hha hq hal h4' FF.1 FF.2, fun hk1 => ?_⟩
  obtain ⟨a1, a2⟩ := far_H_lt_K_and_c_lt_a H.hb H.hh H.hc H.he H.hk hk1 hck hha hq hal hm' h4' hRZ (FF.1 hk1)
  exact ⟨by linarith [a1, mul_comm N.b0 N.h2], a2, far_k_a_h_K_gt_h_al H.hb H.hh H.he H.hk hk1 hck hha hq hal h4' (FF.1 hk1)⟩

def WallECSN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → -N.b2 < -N.a2

theorem wallECS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hPl : ¬ PlanarRegion.RegionPlanarN N) (hP : P1456N N) (hMH : ChamberMH.WallMHN N)
    (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) (hM : WallMN N) (hH4S : Tie356.WallH4SN N) (hUS : WallUSN N) (hFS : WallFarSN N) (hCK : WallCKN N) :
    WallECSN N := by
  intro hs hq hJ htie hm1 hk1
  by_contra hec
  push Not at hec
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o' := hOS hs.le hq hJ
  have o := o'.le
  have hp := ord_pos H ht hhk o
  have hck := hCK hs hq
  have h4' := hH4S hs hq hJ htie
  have hu := hUS hs hq hJ htie
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hHM := hMH hs.le (by linarith) hhk
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have FF := hFS hs hq hJ htie hm1 hck
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  have htg : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2) := by linarith [H.x2F7]
  have hP1 : -N.a2 ≤ N.h2 * N.s → N.s * -N.b2 ≤ N.t * -N.a2 := fun h => hP hq.le hhk h
  refine hPl ⟨⟨hs, ht, by linarith, hhk, hha, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', hal, hu⟩, hp.2, hm', hq, h1, htie, hp.1,
    pos_of_kge1_ece H.hb H.hh H.hc hec hk1 hck hhk hha hs ht hal hm' h4' (FF.2 hk1) o' htg hP1,
    neg_of_kge1_ece H.hb H.hh H.hc hec hk1 hck hhk hha hs ht hal hm' h4' (FF.2 hk1) o' hu' htg hP1⟩

def WallSPSN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 + -N.a2 - N.h2) * (1 - N.b0 - N.h0) < -N.a0 * -N.b2 → SPP8 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
          ¬ SPh3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem wallSPS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hSP : ¬ RegionSlidePerp N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) (hM : WallMN N) (hH4S : Tie356.WallH4SN N) (hUS : WallUSN N)
    (hCK : WallCKN N) (hK2S : WallK2SN N) : WallSPSN N := by
  intro hs hq hJ htie hm1 hd1 hP8 h3
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o' := hOS hs.le hq hJ
  have o := o'.le
  have hck := hCK hs hq
  have h4' := hH4S hs hq hJ htie
  have hu := hUS hs hq hJ htie
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  exact hSP (slidePerp_fields_of H.ha H.hb H.hh H.he H.hk hs H.ht ht hck hhk hha h1 (hK2S hs hq hJ htie hm1).1 hq hal hm' hd1 o' hu'
    H.x2F3 H.x0F8 H.x2F7 hP8 h3)

def WallSZSN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s

theorem wallSZS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hPl : ¬ PlanarRegion.RegionPlanarN N) (hMH : ChamberMH.WallMHN N)
    (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) (hM : WallMN N) (hH4S : Tie356.WallH4SN N) (hUS : WallUSN N) (hCK : WallCKN N) (hK2S : WallK2SN N) :
    WallSZSN N := by
  intro hs hq hJ htie hm1 hk1
  by_contra hsz
  push Not at hsz
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o' := hOS hs.le hq hJ
  have o := o'.le
  have hp := ord_pos H ht hhk o
  have hck := hCK hs hq
  have h4' := hH4S hs hq hJ htie
  have hu := hUS hs hq hJ htie
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hHM := hMH hs.le (by linarith) hhk
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  have htg : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2) := by linarith [H.x2F7]
  have hZ1 := (hK2S hs hq hJ htie hm1).1
  have hsZ : N.h0 * N.s ≤ N.h2 * -N.a0 - N.h0 * -N.a2 := hsz
  refine hPl ⟨⟨hs, ht, by linarith, hhk, hha, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', hal, hu⟩, hp.2, hm', hq, h1, htie, hp.1,
    pos_of_kge1_sleZ H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ,
    neg_of_kge1_sleZ H.hb H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ⟩

/-- The open statement `Tie356.StageGOpen29Q52` with the six consolidated walls. -/
def StageGOpen29Q53 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → Tie356.WallH4SN N → WallUSN N → WallFarSN N → WallK2SN N → WallECSN N → WallSPSN N → WallSZSN N → False

theorem stageGOpen29Q52_of_Q53 (hQ : StageGOpen29Q53) : Tie356.StageGOpen29Q52 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S
  have hD := hS.1.1.stageGDomain
  have wU := wallUS_of N hI hD hP2 hWA hWH4S
  have wF := wallFarS_of N hI hD ht hFR hWM hWA hWOS hWMm hWH4S wU
  have wK := wallK2S_of N hI hD ht hWA hWOS hWMm hWH4S wU wF hWC
  have wE := wallECS_of N hI hD ht hPl hP1 hWM hWA hWOS hWMm hWH4S wU wF hWC
  have wS := wallSPS_of N hI hD ht hR hWA hWOS hWMm hWH4S wU hWC wK
  have wZ := wallSZS_of N hI hD ht hPl hWM hWA hWOS hWMm hWH4S wU hWC wK
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S wU wF wK wE wS wZ

end Minimality.H29.Consolidate
