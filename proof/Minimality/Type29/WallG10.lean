module

public import Minimality.Type29.WallHKClose
public import Minimality.Type29.G10Glue
public import Minimality.Type29.WallQuadRow
public import Minimality.Type29.WallTau
public import Minimality.Type29.CoreRows
public import Minimality.Type29.PerpV
public import Minimality.Type29.WallA185
public import Minimality.Type29.Consolidate
public import Minimality.Type29.WallM
public import Minimality.Type29.WallE01
public import Minimality.Type29.NeedleClose
public import Minimality.Type29.TailFalse

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallG10T
open Minimality.H29.WallG10

set_option maxHeartbeats 1600000 in
/-- For `k < 1` the parameters of the normal form satisfy the hypotheses of the region `10 ≤ g`. -/
theorem parHyp_ofT {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N)
    (hOS : OrdStrict.WallOrdSN N) (hK2S : Consolidate.WallK2SNT N) (hM : WallM.WallMN1T N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hCR : CoreRows.CoreRowsNT N) (hPV : PerpV.WallPerpVNT N) (hTau : WallTau.WallTauNT N) :
    1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 < 1 → G10.Par.Hyp (parOf N) := by
  intro hs1 hq hJ hm1ne hk
  have hB : Branch N := ⟨hs1, hq, hJ, hm1ne⟩
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := WallHKClose.hk_lt N hN hD hq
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
    exact WallGN.CP_nonpos N hN hD.hOB LtN H (by linarith only [hs1]) hhk hha hHM hordS
  have hK2S' : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0) :=
    fun a b c e => ⟨(hK2S a b c e).1, fun hk' => ⟨((hK2S a b c e).2 hk').1, ((hK2S a b c e).2 hk').2.1⟩⟩
  have hδ := fld_hδ0 N hD hB hGN hK2S hM hUU
  have hQ : WallQuadRow.WallQuadRowNT N :=
    WallQuadRow.wallQuadRow_ofT N hN hD ht hA hGN hUU hK2S'
      (fun _ _ _ _ => by
        have := hδ
        rw [parOf_δ] at this
        simp only [WallQuadRow.del_of, WallQuadRow.g_of, mul_div_assoc]
        exact this)
      (fun _ _ _ _ => by linarith only [hhk, hk])
  have hτ := fld_hτ N hB hk hck hTau
  exact ⟨fld_hh0 N hD, fld_hhk N hN hD hB, fld_hk1 N hk, fld_hl0 N hN hD hB hA, fld_hg1 N hB hGN hD,
     fld_hf0 N hB hGN hD, fld_hr0 N hN hD hB hA, fld_hr1 N hN hD hB hA hGN,
     fld_hd0 N hN hD hB hA hK2S, hδ, fld_hqJ N hN hD hB hA hGN, fld_hca N hB hk hK2S hN hD hA,
     fld_hb0 N hD hN hB hA, fld_hba N hD hN hB hk hA hK2S, fld_ht1 N hN hD hB hA ht,
     fld_hden N hN hD hB hA, fld_psd N, fld_hN0 N hha,
     fld_hQZ N hB hha hCR, fld_hwx N hB hha hck hCR,
     fld_haZ N hB hha hCR, fld_hOYP N hB hha hCR,
     fld_hOAP N hB hha hck hCR, fld_hYQP N hha hCP,
     fld_hXQ N hD hha, fld_hZV N hB hha hCR,
     fld_hXV N hB hha hPV, fld_hAZOA N hB hha hck hCR,
     fld_hAXAZ N hB hk hha hck hCR, fld_hnuneg N hB hha hck hCR,
     fld_hnupos N hB hha hck hCR, hτ,
     fld_hDG N hB hha hck hQ hτ, fld_hW18 N hB hk hha hck hCR⟩

/-- **The main side with `k < 1` is impossible.** By `Tail.z_lt`, `g > 10`: the solid is a needle, and it has an inward motion. -/
theorem lt_one_false {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N)
    (hOS : OrdStrict.WallOrdSN N) (hK2S : Consolidate.WallK2SNT N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hCR : CoreRows.CoreRowsNT N) (hE01 : WallE01.WallE01N N)
    (hHyp : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 < 1 → G10.Par.Hyp (parOf N))
    (hs1 : 1 < N.s) (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0) (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2) (hk : N.h2 < 1) : False := by
  have hP := hHyp hs1 hq hJ hm1ne hk
  have hz : 10 ≤ 1 + -N.a2 - N.h2 := by
    have h := Tail.z_lt hP
    have hg : 1 < 1 + -N.a2 - N.h2 := hP.hg1
    rw [show (parOf N).z = 1 / (1 + -N.a2 - N.h2) from rfl, div_lt_div_iff₀ (by linarith) (by norm_num)] at h
    linarith
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := WallHKClose.hk_lt N hN hD hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hq]) hhk
  have hgn1 := (hGN hs1 hq hJ).1
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs1.le (by linarith only [hq]) hhk
    linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs1.le hq hJ; linarith
  have hR : NeedleMotion.NeedleRows N :=
    NeedleMotion.needleRows_of_core N hCR hs1 hq hJ hm1ne hha (by linarith only [hz, hk, h1, hhk, H.hh]) hhk h1 H.he
      (hK2S hs1 hq hJ hm1ne).1 (hδ_of hs1 hq hJ hm1ne) (by linarith only [hgn1, H.ht]) ht
      (WallGN.CP_nonpos N hN hD.hOB LtN H hs1 hhk hha hHM hordS) hD.hOB.2.2
  exact hN.2 (NeedleMotion.g10_needle_motion hR hP hz (hE01 hs1 hq))

end Minimality.H29.WallG10T
