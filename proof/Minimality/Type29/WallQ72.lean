module

public import Minimality.Type29.WallQ59
public import Minimality.Type29.EC
public import Minimality.Type29.WallXLex
public import Minimality.Type29.WallF1
public import Minimality.Type29.WallF2
public import Minimality.Type29.WallA28

/-!
# Type 29: `WallA28N`: a < 28 on the main side (Astra A194 section 1, Lean by Hydrogen HT498a)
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS Minimality.H29.WallM1K Minimality.H29.WallQ59

namespace Minimality.H29.WallQ72

variable {x : Fin 7 → ℝ³}

/-- The root hypotheses give `WallA28N` (inputs as for `WallQ68.wallNeedle2_root`, plus `WallE01N`, `WallAKN`). -/
theorem wallA28_root (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) (hM : WallM.WallMN N)
    (hH4U : WallH4UN N) (hUU : WallH4U.WallUUN N) (hFS : WallFarSN N) (hK2 : WallK2SN N)
    (hSZ : Consolidate.WallSZSN N) (hE : WallE01.WallE01N N) (hAK : WallAK.WallAKN N) :
    WallA28.WallA28N N := by
  have hck : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.h2 ≤ -N.a2 := by
    intro hs hq hJ
    have H := cvx_of N hD.ha2 hD.hb0
    have h1 := hGN hs hq hJ
    have : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs]) H.he
    have h2 : 0 < N.t * (-N.a2 - N.h2) := by linarith only [h1.1, this]
    have := pos_of_mul_pos_right h2 H.ht.le
    linarith only [this]
  refine WallA28.wallA28_of N hN hD ht hMH hA hOS hGN hCR ?_ ?_ hSZ ?_
    (fun hs hq _ _ _ => hE hs hq) hAK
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
  · intro hs hq hJ htcse hm1ne
    have r := hK2 hs hq hJ htcse hm1ne
    exact ⟨r.1, fun hk => ⟨(r.2 hk).1, (r.2 hk).2.1⟩⟩
  · intro hs hq hJ htcse hm1ne hk1
    exact (hFS hs hq hJ htcse hm1ne (hck hs hq hJ)).2 hk1

end Minimality.H29.WallQ72
