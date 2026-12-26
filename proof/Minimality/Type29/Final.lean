module

public import MathlibSubset
public import Minimality.Type29.TieS1c
public import Minimality.Type29.WallP1b
public import Minimality.Type29.WallP3
public import Minimality.Type29.WallS1J

/-!
# Type 29: the last case split

* `q > 0` is excluded (`WallsN.hq`, `WallQ1N`), and `q = 0` by `P1A205.openP1_full`;
* `J ≥ 0`: `s < 1` is closed by `WallS1J.openP2b_of`; `1 ≤ s` leaves only the tie `t c = s e` (`WallJN`), closed by `WallJTie.wallJTie_of`;
* `J < 0` forces `1 < s` (`WallsN.hs`): the main side, `P3R.openP3_full`.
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

namespace Minimality.H29.Final

variable {x : Fin 7 → ℝ³}

/-- **The contradiction**: the root walls and the closed cells `hC` are inconsistent. -/
theorem stageG_false {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hC : ¬ StageGCells N) (h1 : N.h0 ≤ 1) (ht : N.t < 1) (hP2 : Planes.P356N N)
    (hWs : Chamber.WallsN N) (hWM : ChamberMH.WallMHN N) (hWA : ChamberHA.WallHAN N)
    (hWG : ChamberGA.WallGAN N) (hWJ : ChamberJ.WallJN N) (hQ1 : TieS1c.WallQ1N N)
    (hWC : WallCK.WallCKN N) (hWE01 : WallE01.WallE01N N)
    (hWOS : OrdStrict.WallOrdSN N)
    (hH4U : WallH4UN N) (hUU : WallH4U.WallUUN N)
    (hGN : WallA185.WallGNN N) (hHKC : WallA185.WallHKCN N) : False := by
  have H := cvx_of N hD.ha2 hD.hb0
  -- q <= 0 everywhere
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by
    by_cases hs1 : N.s = 1
    · exact hQ1 hs1
    · exact hWs.hq hs1
  rcases hqle.lt_or_eq with hqlt | hq0
  swap
  · exact P1A205.openP1_full N hI hD ht hq0 hWs hWM hWA hHKC hWG hP2 hC
  have hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 := by linarith only [hqlt]
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  by_cases hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2
  swap
  · -- J >= 0
    push Not at hJ
    by_cases hs1 : N.s < 1
    · exact WallS1J.openP2b_of N hI hD ht hs1 hq hJ hWs hWA hWJ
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
  exact P3R.openP3_full N hI hD ht hs hq hJ hWM hWA hWG hWOS hWC hGN hH4U hUU hWE01

end Minimality.H29.Final
