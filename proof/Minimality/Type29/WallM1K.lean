module

public import Minimality.Type29.WallM1

/-!
# Type 29: the wall `m = 1 → k < 1` off the tie `t c = s e`

At `m1 = 0` the region Far (now for `m1 ≥ 0`, `FarRegion.far0_false`) gives FarFails, which gives `h < K`
(`TieM1.hK_of_m1_eq_zero_kge1`, Hydrogen HT480f).  For `k ≥ 1` then either `K ≤ h s` (the region
`WallM1.RegionPlanarM1`) or `h s < K` (Planar with the `PlanarS` fields, now for `m1 ≥ 0`), both empty.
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS

namespace Minimality.H29.WallM1K

variable {x : Fin 7 → ℝ³}

/-- **Wall `m = 1 → k < 1`** on the main side, off the tie `t c = s e`. -/
def WallM1KN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2 → N.h2 < 1

theorem wallM1K_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) (hCK : WallCKN N)
    (hH4 : WallH4U.WallH4UN N) (hU : WallH4U.WallUUN N) (hGA : ChamberGA.WallGAN N) : WallM1KN N := by
  intro hs hq hJ htie hm1
  by_contra hk1
  push Not at hk1
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o' := hOS hs.le hq hJ
  have hp := ord_pos H ht hhk o'.le
  have hck := hCK hs hq
  have h4' := hH4 hs hq hJ
  have hu := hU hs hq hJ
  have hHM := hMH hs.le (by linarith) hhk
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have hm1' : (1 + -N.a2 - N.h2) * (1 - N.b0) = -N.b2 * (-N.a0 - N.h0) := by linarith
  have G : GuardT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
    ⟨hs, ht, by linarith, hhk, hha, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', hal, by linarith⟩
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfar : ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
      (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
      (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) := by
    by_contra hc
    push Not at hc
    exact FarRegion.far0_false N hN hD.hOB hD.ha2 hD.hb0 L H
      ⟨G, hp.2, by linarith, hq.le, h1, htie, fun _ => Or.inr ⟨hk1, hc⟩, fun h => absurd h (not_le.2 o')⟩
  have hZ1 := TieM1.hK_of_m1_eq_zero_kge1 H.hh H.he hk1 hhk (by linarith) hm1' hfar
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  have htg : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2) := by linarith [H.x2F7]
  rcases le_or_gt (N.h2 * -N.a0 - N.h0 * -N.a2) (N.h0 * N.s) with hKs | hsZ
  · have has := (hGA hs.le (by linarith) hhk).has
    have hhs : N.h0 * N.s < -N.a0 := by
      rcases has.lt_or_eq with h | h
      · exact h
      · exfalso
        have e1 : (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) =
            N.s * N.h0 * ((N.s - 1) * -N.b2 - N.t * (1 + -N.a2 - N.h2)) := by rw [← h]; ring
        have := mul_pos (mul_pos H.hs H.hh) (sub_pos.2 htg)
        linarith
    exact WallM1.regionPlanarM1_false N hN hD.hOB hD.ha2 hD.hb0 ⟨G, hp.2, hm1', hq, h1, htie, hp.1, hk1, hhs, hKs⟩
  · exact PlanarRegion.planar0_false N hN hD.hOB hD.ha2 hD.hb0 L H
      ⟨G, hp.2, by linarith, hq, h1, htie, hp.1,
        pos_of_kge1_sleZ H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ.le,
        neg_of_kge1_sleZ H.hb H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ.le⟩

end Minimality.H29.WallM1K
