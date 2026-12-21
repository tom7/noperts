module

public import Minimality.Type29WallQ75
public import Minimality.Type29WallK1Wrap
public import Minimality.Type29WallM1Low
public import Minimality.Type29WallGBig
public import Minimality.Type29WallJTie
public import Minimality.Type29WallG10

/-!
# Type 29: the final assembly of the open statement `WallQ75.StageGOpen29Q75`

A case split through the root walls:
* `q > 0` is excluded (`WallsN.hq`, `WallQ1N`); `q = 0` is piece P1 (open);
* `J >= 0`: `s < 1` is piece P2b (open); `s >= 1` leaves only the tie `t c = s e` (`WallJN`), closed by `WallJTieN`;
* `J < 0` forces `s > 1` (`WallsN.hs`); the tie `t c = s e` is piece P3 (open);
  the tie `m1 = 0` is closed by `WallM1KN` (`k >= 1`) and `WallM1LowN` (`k < 1`);
* main side, off ties: `k >= 1` by `WallK1N`; `k < 1` by `WallGBigN` (`g > 10`) against A202's wall `g < 10` (`WallG10N`).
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.MoveTie Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS Minimality.H29.WallM1K Minimality.H29.WallQ58 Minimality.H29.WallQ59 Minimality.H29.WallQ60 Minimality.H29.WallQ61 Minimality.H29.WallQ62 Minimality.H29.WallQ63 Minimality.H29.WallQ64 Minimality.H29.WallQ65 Minimality.H29.WallQ67 Minimality.H29.WallQ68 Minimality.H29.WallQ69 Minimality.H29.WallQ70 Minimality.H29.WallQ71 Minimality.H29.WallQ72 Minimality.H29.WallQ73

namespace Minimality.H29.Final

variable {x : Fin 7 → ℝ³}

/-- Glue: the root walls give the explicit hypotheses of `WallK1Wrap.wallK1_of` (pattern of `WallQ72.wallA28_root`). -/
theorem wallK1_root (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) (hM : WallM.WallMN N)
    (hH4U : WallH4UN N) (hUU : WallH4U.WallUUN N) (hFS : WallFarSN N) (hK2 : WallK2SN N)
    (hSZ : Consolidate.WallSZSN N) (hPV : PerpV.WallPerpVN N) (hBK1 : BranchK1.WallBranchK1N N)
    (hAK : WallAK.WallAKN N) (hA28 : WallA28.WallA28N N) :
    WallK1.WallK1N N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  refine WallK1Wrap.wallK1_of N hN hD ht hMH hA hOS hGN hUU ?_ hSZ ?_ ?_ hCR hPV hBK1 hAK hA28
  · intro hs hq hJ htcse hm1ne
    have r := hK2 hs hq hJ htcse hm1ne
    exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
  · intro hs hq hJ htcse hm1ne hk1
    exact (hFS hs hq hJ htcse hm1ne (hck hs hq hJ)).2 hk1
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

/-- OPEN PIECE P1: the tie `q = 0`. -/
theorem openP1 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hq : -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0)) : False := by
  sorry

/-- OPEN PIECE P2b: `s < 1` with `J >= 0`. -/
theorem openP2b (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hs : N.s < 1) (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0) (hJ : N.h0 * -N.a2 ≤ -N.a0 * (N.h2 - 1)) : False := by
  sorry

/-- OPEN PIECE P3: the tie `t c = s e` on the main side. -/
theorem openP3 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hs : 1 < N.s) (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0) (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (htie : N.t * -N.a2 = N.s * -N.b2) : False := by
  sorry

theorem stageGOpen29Q75_proof : WallQ75.StageGOpen29Q75 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU hMT hPM1 hM1K hGN hHKC h14 h18 hPV hBK1 h17 h16 hCR hUYT hEC hPVE hXL hWBx hWNd hWN2 hF1 hF2 hAK hA64 hA28 hTh hWN2f hF1b hTh2 hTau
  have hD := hS.1.1.stageGDomain
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 : N.h0 ≤ 1 := hT.h0
  -- q <= 0 everywhere
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by
    by_cases hs1 : N.s = 1
    · exact hQ1 hs1
    · exact hWs.hq hs1
  rcases hqle.lt_or_eq with hqlt | hq0
  swap
  · exact openP1 N hI hD ht hq0
  have hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 := by linarith only [hqlt]
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  by_cases hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2
  swap
  · -- J >= 0
    push Not at hJ
    by_cases hs1 : N.s < 1
    · exact openP2b N hI hD ht hs1 hq hJ
    push Not at hs1
    rcases hWJ hqle hhk hJ with htie | ⟨hs', _⟩ | hNj
    · exact WallJTie.wallJTie_of N hI hD ht hWM hs1 hJ htie
    · linarith only [hs', hs1]
    · have hK : 0 < N.h2 * -N.a0 - N.h0 * -N.a2 := H.x0F4
      have hH : 0 < N.h2 * N.b0 + N.h0 * -N.b2 := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
      have h2 : 0 ≤ (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2) := mul_nonneg (by linarith only [hs1]) hH.le
      have h3 : 0 < N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) := mul_pos H.ht hK
      linarith only [hNj, h2, h3]
  -- J < 0: then s > 1
  have hha : N.h0 < -N.a0 := hWA.ha hqle hhk
  have hMM : N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    by_cases hs1 : N.s < 1
    · exact hWA.hM hs1 hqle hhk
    · exact hWM (le_of_not_gt hs1) hqle hhk
  have hs : 1 < N.s := hWs.hs hha hMM (by linarith only [hJ]) hqle
  by_cases htie : N.t * -N.a2 = N.s * -N.b2
  · exact openP3 N hI hD ht hs hq hJ htie
  by_cases hm1 : (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2
  · by_cases hk : N.h2 < 1
    · exact WallM1Low.wallM1Low_of N hI hD ht hWM hWA hWG hWOS hWC hH4U hUU hs hq hJ htie hm1 hk
    · exact hk (hM1K hs hq hJ htie hm1)
  by_cases hk : N.h2 < 1
  · have hbig := WallGBig.wallGBig_of N hI hD ht hWM hWA hWOS hGN h14 hCK2 hWMm hH4U hUU hCR hPV hTau hAK
      hs hq hJ htie hm1 hk
    have hsmall := WallG10.wallG10_of N hI hD ht hWM hWA hGN hWOS hCK2 hWMm hUU hCR hPV hTau hs hq hJ htie hm1 hk
    linarith only [hbig, hsmall]
  · exact hk (wallK1_root N hI hD ht hWM hWA hWOS hGN hCR hWMm hH4U hUU hCF hCK2 hCSZ hPV hBK1 hAK hA28
      hs hq hJ htie hm1)

end Minimality.H29.Final
