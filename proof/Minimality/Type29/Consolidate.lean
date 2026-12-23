module

public import Minimality.Type29.Tie356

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
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS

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

/-- `WallK2SN` without the tie guard. -/
def WallK2SNT (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
            N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))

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

end Minimality.H29.Consolidate
