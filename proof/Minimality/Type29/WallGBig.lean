module

public import Minimality.Type29.TailInputsOf
public import Minimality.Type29.TailFalse
public import Minimality.Type29.WallAK
public import Minimality.Type29.Consolidate

/-!
# Type 29: on the main side, off ties, `k < 1` forces `1 + c - k > 10`

Astra A203 + A204 (the theta tails and the window), from the root walls via
`TailInputsOf.tailInputs_of` and `ThetaTails.tail_false` (`z = 1/g`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace
open Minimality.H29 Minimality.H29.WallQuadRow Minimality.H29.Edge34

namespace Minimality.H29.WallGBig

variable {x : Fin 7 → ℝ³}

/-- On the main side, off both ties, `k < 1` forces `g = 1 + c - k > 10`. -/
def WallGBigN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 → 10 < 1 + -N.a2 - N.h2

/-- On the main side, off both ties, `k < 1` forces `g = 1 + c - k > 10`. -/
def WallGBigNT (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 → 10 < 1 + -N.a2 - N.h2

theorem wallGBig_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (h14 : WallA185.Wall14NN N) (hK2S : Consolidate.WallK2SNT N)
    (hWM : WallM.WallMN1T N) (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) (hCR : CoreRows.CoreRowsNT N)
    (hPV : PerpV.WallPerpVNT N) (hTau : WallTau.WallTauNT N) (hAK : WallAK.WallAKNT N) :
    WallGBigNT N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  have hg_pos : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 < 1 + -N.a2 - N.h2 := fun hs hq hJ => by linarith only [hck hs hq hJ]
  have hQR : WallQuadRowNT N := by
    refine wallQuadRow_ofT N hN hD ht hA hGN hUU ?_ ?_ ?_
    · intro hs hq hJ hm1ne
      have r := hK2S hs hq hJ hm1ne
      exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
    · intro hs hq hJ hm1ne
      have hm := hWM hs hq hJ hm1ne (hck hs hq hJ) (hH4U hs hq hJ) (hUU hs hq hJ)
      have hg := hg_pos hs hq hJ
      dsimp only [del_of, g_of]
      have e2 : (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) < 1 - N.b0 := by
        rw [div_lt_iff₀ hg]; linarith only [hm]
      linarith only [e2, show (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) =
        (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 by ring]
    · intro hs hq hJ hm1ne
      have H := cvx_of N hD.ha2 hD.hb0
      have h1 := Minimality.SlabH0.h0_le_one N hN hD
      have hhk := _root_.Minimality.H29.Edge34.hk_of H h1 hq
      by_cases hk : N.h2 < 1
      · linarith only [hhk, hk]
      · have hk' : 1 ≤ N.h2 := le_of_not_gt hk
        have hAK' := hAK hs hq hJ hm1ne hk'
        have h0 : 0 ≤ -N.a0 * (N.h2 - 1) := mul_nonneg H.ha.le (by linarith only [hk'])
        nlinarith only [hAK'.2, h0, H.hk]
  intro hs hq hJ hm1ne hk1
  by_contra hg
  push Not at hg
  have hgp := hg_pos hs hq hJ
  obtain ⟨T, v, y, ζ, r, I⟩ := TailInputsOf.tailInputs_ofT N hN hD ht hMH hA hOS hGN h14 hK2S hWM hUU hCR hPV hTau hQR
    hs hq hJ hm1ne hk1
  refine ThetaTails.tail_false I ?_
  rw [div_le_div_iff₀ (by norm_num) hgp]
  linarith only [hg]


theorem wallGBig_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (h14 : WallA185.Wall14NN N) (hK2S : Consolidate.WallK2SN N)
    (hWM : WallM.WallMN N) (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) (hCR : CoreRows.CoreRowsN N)
    (hPV : PerpV.WallPerpVN N) (hTau : WallTau.WallTauN N) (hAK : WallAK.WallAKN N) :
    WallGBigN N := by
  intro hs hq hJ htcse hm1ne hk1
  exact wallGBig_ofT N hN hD ht hMH hA hOS hGN h14 (fun a b c => hK2S a b c htcse)
    (fun a b c d e f g => hWM a b c d e f g htcse) hH4U hUU (fun a b c => hCR a b c htcse)
    (fun a b c => hPV a b c htcse) (fun a b c => hTau a b c htcse) (fun a b c => hAK a b c htcse) hs hq hJ hm1ne hk1

end Minimality.H29.WallGBig
