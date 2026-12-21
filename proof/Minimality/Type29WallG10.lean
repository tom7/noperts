module

public import Minimality.Type29G10Glue
public import Minimality.Type29WallQuadRow
public import Minimality.Type29WallTau
public import Minimality.Type29CoreRows
public import Minimality.Type29PerpV
public import Minimality.Type29WallA185
public import Minimality.Type29Consolidate
public import Minimality.Type29WallM

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallG10

set_option maxHeartbeats 1600000 in
theorem wallG10_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N)
    (hOS : OrdStrict.WallOrdSN N) (hK2S : Consolidate.WallK2SN N) (hM : WallM.WallMN N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hCR : CoreRows.CoreRowsN N) (hPV : PerpV.WallPerpVN N) (hTau : WallTau.WallTauN N) :
    WallG10N N := by
  intro hs1 hq hJ htcse hm1ne hk
  have hB : Branch N := ⟨hs1, hq, hJ, htcse, hm1ne⟩
  by_contra hz
  push Not at hz
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hq]) hhk
  obtain ⟨hgn1, hgn2⟩ := hGN hs1 hq hJ
  have hck : N.h2 < -N.a2 := by
    have h1' : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs1]) H.he
    have h2' : 0 < N.t * (-N.a2 - N.h2) := by linarith only [hgn1, h1']
    linarith only [pos_of_mul_pos_right h2' H.ht.le]
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH (by linarith only [hs1]) (by linarith only [hq]) hhk
    linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS (by linarith only [hs1]) hq hJ; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 := by
    have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact WallGN.CP_nonpos N hN hD.hOB LtN H (by linarith only [hs1]) ht hhk hha hHM hordS
  have hK2S' : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0) :=
    fun a b c d e => ⟨(hK2S a b c d e).1, fun hk' => ⟨((hK2S a b c d e).2 hk').1, ((hK2S a b c d e).2 hk').2.1⟩⟩
  have hδ := fld_hδ0 N hN hD hB hA hGN hK2S hM hUU
  have hQ : WallQuadRow.WallQuadRowN N :=
    WallQuadRow.wallQuadRow_of N hN hD ht hA hGN hUU hK2S'
      (fun _ _ _ _ _ => by
        have := hδ
        rw [parOf_δ] at this
        simp only [WallQuadRow.del_of, WallQuadRow.g_of, mul_div_assoc]
        exact this)
      (fun _ _ _ _ _ => by linarith only [hhk, hk])
  have hτ := fld_hτ N hN hD ht hB hk hha hck hTau
  have hH : G10.Par.Hyp (parOf N) :=
    ⟨fld_hh0 N hD, fld_hhk N hN hD hB, fld_hk1 N hk, fld_hl0 N hN hD hB hA, fld_hg1 N hB hGN hD,
     fld_hf0 N hB hGN hD, fld_hr0 N hN hD hB hA, fld_hr1 N hN hD hB hA hGN,
     fld_hd0 N hN hD hB hA hK2S, hδ, fld_hqJ N hN hD hB hA hGN, fld_hca N hB hk hK2S hN hD hA,
     fld_hb0 N hD hN hB hA, fld_hba N hD hN hB hk hA hK2S, fld_ht1 N hN hD hB hA ht,
     fld_hden N hN hD hB hA, fld_psd N, fld_hN0 N hN hD ht hB hk hha hck,
     fld_hQZ N hN hD ht hB hk hha hck hCR, fld_hwx N hN hD ht hB hk hha hck hCR,
     fld_haZ N hN hD ht hB hk hha hck hCR, fld_hOYP N hN hD ht hB hk hha hck hCR,
     fld_hOAP N hN hD ht hB hk hha hck hCR, fld_hYQP N hN hD ht hB hk hha hck hCP,
     fld_hXQ N hN hD ht hB hk hha hck, fld_hZV N hN hD ht hB hk hha hck hCR,
     fld_hXV N hN hD ht hB hk hha hck hPV, fld_hAZOA N hN hD ht hB hk hha hck hCR,
     fld_hAXAZ N hN hD ht hB hk hha hck hCR, fld_hnuneg N hN hD ht hB hk hha hck hCR,
     fld_hnupos N hN hD ht hB hk hha hck hCR, hτ,
     fld_hDG N hN hD ht hB hk hha hck hQ hτ, fld_hW18 N hN hD ht hB hk hha hck hCR⟩
  exact LB.close_of N hN hD ht hB hk hH hz

end Minimality.H29.WallG10
