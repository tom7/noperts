module

public import Minimality.Type29.WallK1Boot
public import Minimality.Type29.WallA28
public import Minimality.Type29.WallAK
public import Minimality.Type29.CoreRows
public import Minimality.Type29.P3PerpV
public import Minimality.Type29.BranchK1
public import Minimality.Type29.WallQuadRow
public import Minimality.Type29.P3Consolidate
public import Minimality.Type29.WallK1Wrap
public import Minimality.Type29.WallGBig
public import Minimality.Type29.TailInputsOf
public import Minimality.Type29.WallTau
public import Minimality.Type29.WallG10

/-!
# Type 29: piece P3 (the tie `t c = s e` on the main side) by the guard-free replay

The main-side chain (`WallFarS`, `WallK2S`, `WallSZS`, `PerpV`, `CoreRows`, `BranchK1`, `WallAK`, `WallA28`,
`WallTau`, `WallQuadRow`, `TailInputs`, `G10`, `GBig`, `K1Wrap`) replayed with the guard `t c ≠ s e` deleted:
every use of the guard fed either an input wall or a `Transport.endgame` call, now `EndgameTie.endgame'`.
`m1 > 0` comes from `WallM.wallMT_of`.  The case split is that of the off-tie main side in `Final`.
-/

@[expose] public section

noncomputable section

open Finset
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.PlanarRegion Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS

namespace Minimality.H29.P3R

variable {x : Fin 7 → ℝ³}

/-- On the main side `0 < δ = 1 - b - (a - h) e / g`, off the tie `m1 = 0`. -/
private def WallDeltaNT (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2

private theorem wallDelta_of (N : NF29 x) (hD : StageGDomain N) (hGN : WallA185.WallGNN N) (hM : WallM.WallMN1T N)
    (hH4U : WallH4UN N) (hUU : WallH4U.WallUUN N) : WallDeltaNT N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  intro hs hq hJ hm1ne
  have H := cvx_of N hD.ha2 hD.hb0
  have hm := hM hs hq hJ hm1ne (hck hs hq hJ) (hH4U hs hq hJ) (hUU hs hq hJ)
  have hg : 0 < 1 + -N.a2 - N.h2 := by
    have := hck hs hq hJ
    have := (hGN hs hq hJ).1
    nlinarith [H.he, H.ht]
  have e1 : (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 = (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) := by ring
  have e2 : (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) < 1 - N.b0 := by
    rw [div_lt_iff₀ hg]; linarith only [hm]
  linarith only [e1, e2]

/-- The root hypotheses give `WallA28NT` (inputs as for `WallQ68.wallNeedle2_root`, plus `WallE01N`, `WallAKNT`). -/
private theorem wallA28_rootT (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsNT N) (hM : WallM.WallMN1T N)
    (hUU : WallH4U.WallUUN N) (hFS : WallFarSNT N) (hK2 : WallK2SNT N)
    (hSZ : Consolidate.WallSZSNT N) (hE : WallE01.WallE01N N) (hAK : WallAK.WallAKNT N)
    (hBK1 : BranchK1.WallBranchK1NT N) (hδ : WallDeltaNT N) (hTau : WallTau.WallTauNT N) (hPV : PerpV.WallPerpVNT N) :
    WallA28.WallA28NT N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  refine WallA28.wallA28_ofT N hN hD ht hMH hA hOS hGN hCR hδ ?_ hSZ ?_
    (fun hs hq _ _ => hE hs hq) hAK hBK1 (WallG10T.parHyp_ofT N hN hD ht hMH hA hGN hOS hK2 hM hUU hCR hPV hTau)
  · intro hs hq hJ hm1ne
    have r := hK2 hs hq hJ hm1ne
    exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
  · intro hs hq hJ hm1ne hk1
    exact (hFS hs hq hJ hm1ne (hck hs hq hJ)).2 hk1

/-- Glue: the root walls give the explicit hypotheses of `WallK1Wrap.wallK1_ofT` (pattern of `WallQ72.wallA28_root`). -/
private theorem wallK1_rootT (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsNT N)
    (hUU : WallH4U.WallUUN N) (hFS : WallFarSNT N) (hK2 : WallK2SNT N)
    (hSZ : Consolidate.WallSZSNT N) (hPV : PerpV.WallPerpVNT N) (hBK1 : BranchK1.WallBranchK1NT N)
    (hAK : WallAK.WallAKNT N) (hA28 : WallA28.WallA28NT N) (hδ : WallDeltaNT N) :
    WallK1.WallK1NT N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  refine WallK1Wrap.wallK1_ofT N hN hD ht hMH hA hOS hGN hUU ?_ hSZ ?_ hδ hCR hPV hBK1 hAK hA28
  · intro hs hq hJ hm1ne
    have r := hK2 hs hq hJ hm1ne
    exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
  · intro hs hq hJ hm1ne hk1
    exact (hFS hs hq hJ hm1ne (hck hs hq hJ)).2 hk1

/-- **The main side** (`1 < s`, `q < 0`, `J < 0`) is impossible, given the tie-free root walls: for `k < 1` two walls put
`g` on both sides of 10, and `k < 1` is itself a wall. -/
theorem openP3_full (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hs : 1 < N.s) (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0) (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N) (hOS : OrdStrict.WallOrdSN N)
    (hWC : WallCK.WallCKN N) (hGN : WallA185.WallGNN N) (h14 : WallA185.Wall14NN N)
    (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) (hE : WallE01.WallE01N N) : False := by
  have hM := WallM.wallMT_of N hN hD ht hMH hA hOS
  have hM1 := WallM.wallMN1T_of N hM
  have hMB : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2) := by
    intro hs hq hJ
    have := hM hs hq hJ (hWC hs hq) (hH4U hs hq hJ) (hUU hs hq hJ)
    linarith
  have wF := Consolidate.wallFarS_ofT N hN hD ht (FarRegion.regionFarT_false N hN hD.hOB hD.ha2 hD.hb0) hMH hA hOS hM hH4U hUU
  have wK := Consolidate.wallK2S_ofT N hN hD ht hA hOS hM hH4U hUU wF hWC
  have wZ := Consolidate.wallSZS_ofT N hN hD ht (PlanarRegion.regionPlanarT_false N hN hD.hOB hD.ha2 hD.hb0) hMH hA hOS hM
    hH4U hUU hWC wK
  have hPV := PerpV.wallPerpV_ofT N hN hD ht hMH hA hGA hOS hWC hH4U hUU hMB wK
  have hBK1 := BranchK1.wallBranchK1_ofT N hN hD ht hMH hA hGA hOS hWC hH4U hUU hMB wK wZ
  have hCR := CoreRows.coreRows_ofT N hN hD ht hMH hA hGA hOS hWC hH4U hUU hMB wK
  have hAK := WallAK.wallAK_ofT N hN hD ht hA hOS hGN hCR hPV hBK1
  have hTau := WallTau.wallTau_ofT N hN hD ht hMH hA hOS hGN hUU wK
  have hδ := wallDelta_of N hD hGN hM1 hH4U hUU
  have hA28 := wallA28_rootT N hN hD ht hMH hA hOS hGN hCR hM1 hUU wF wK wZ hE hAK hBK1 hδ hTau hPV
  have H := cvx_of N hD.ha2 hD.hb0
  have hm1 : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 := by
    have := hM hs hq hJ (hWC hs hq) (hH4U hs hq hJ) (hUU hs hq hJ)
    intro h; linarith
  by_cases hk : N.h2 < 1
  · have hbig := WallGBig.wallGBig_ofT N hN hD ht hMH hA hOS hGN h14 wK hM1 hH4U hUU hCR hPV hTau hAK hs hq hJ hm1 hk
    have hsmall := WallG10T.wallG10_ofT N hN hD ht hMH hA hGN hOS wK hδ hCR hE
      (WallG10T.parHyp_ofT N hN hD ht hMH hA hGN hOS wK hM1 hUU hCR hPV hTau) hs hq hJ hm1 hk
    linarith only [hbig, hsmall]
  · exact hk (wallK1_rootT N hN hD ht hMH hA hOS hGN hCR hUU wF wK wZ hPV hBK1 hAK hA28 hδ hs hq hJ hm1)

end Minimality.H29.P3R
