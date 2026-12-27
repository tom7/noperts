module

public import Minimality.Type29.Chamber
public import Minimality.Type29.ChamberGA
public import Minimality.Type29.ChamberJ
public import Minimality.Type29.OrdStrict
public import Minimality.Type29.TieHK
public import Minimality.Type29.TieS1
public import Minimality.Type29.WallCK
public import Minimality.Type29.WallE01
public import Minimality.Type29.WallH4U
public import Minimality.Type29.NeedleClose
public import Minimality.Type29.TailFalse

/-!
# Type 29: the last case split

* `q > 0` is excluded (`WallsN.hq`, `WallQ1N`);
* `J ≥ 0` is excluded (`WallJN`);
* `J < 0` forces `1 < s` (`WallsN.hs`): the main side, `MainSide`.  There the solid is a needle, and a needle has an inward motion.
-/

@[expose] public section

open Finset
open Minimality.H29.SlabT Minimality.H29.StageG Minimality.H29.Edge34

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- **The main side is impossible.** -/
theorem MainSide.false {N : NF29 x} {a b h c e k s t : ℝ} (M : MainSide N a b h c e k s t) : False := by
  obtain ⟨P, hP⟩ := M.exists_par
  refine M.hN.2 (hP.inwardMotion ?_)
  rcases lt_or_ge P.k 1 with hk | hk
  · have H := hP.hyp hk
    exact NeedleMotion.needle_of_ten_le H (le_of_one_div_le_one_div (by linarith [H.hg1]) (Tail.z_lt H).le)
  · exact NeedleMotion.needle_of_one_le (hP.hyp1 hk)

/-- **The contradiction**: the walls are inconsistent outside the cell III. -/
theorem Final.stageG_false {N : NF29 x} (hI : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (h1 : N.h0 ≤ 1) (ht : N.t < 1)
    (hWs : Chamber.WallsN N) (hWM : ChamberMH.WallMHN N) (hWA : ChamberHA.WallHAN N) (hWG : ChamberGA.WallGAN N) (hWJ : ChamberJ.WallJN N)
    (hQ1 : TieS1.WallQ1N N) (hWC : WallCK.WallCKN N) (hWE01 : WallE01.WallE01N N) (hWOS : OrdStrict.WallOrdSN N)
    (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) : False := by
  have H := cvx_of N hD.ha2 hD.hb0
  -- `q ≤ 0` everywhere
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by
    by_cases hs1 : N.s = 1
    · exact hQ1 hs1
    · exact hWs.hq hs1
  have hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 := by linarith only [hqle]
  have hhk : N.h0 < N.h2 := TieHK.hk_lt N hI hD hq
  have hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 := hWJ hqle hhk
  -- `J < 0`: then `s > 1`
  have hha : N.h0 < -N.a0 := hWA.ha hqle hhk
  have hMM : N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    by_cases hs1 : N.s < 1
    · exact hWA.hM hs1 hqle hhk
    · exact hWM (le_of_not_gt hs1) hqle hhk
  have hs : 1 < N.s := hWs.hs hha hMM (by linarith only [hJ]) hqle
  have hck := hWC hs hq
  exact MainSide.false (N := N)
    { hs := hs, ht1 := ht, hg := by linarith only [hck], hhk := hhk, hah := hha, hHM := by linarith only [hMM], hck := hck, h4 := hH4U hs hq hJ
      hal := by linarith only [hJ], h8 := hUU hs hq hJ, hN := hI, hD := hD, L := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, H := H, h1 := h1, hq := hq
      ord := hWOS hs.le hq hJ, has := (hWG hs.le hqle hhk).has, e01 := hWE01 hs hq }

end Minimality.H29
