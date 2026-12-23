module

public import Minimality.Type29.Consolidate

/-!
# Type 29: h4 and `u ≥ 0` without any tie exception

For `b ≥ 1` the class inequality `h (1 + c + e) < k (1 + a - b)` gives `h (1 + c) < k a` at once; for `b < 1`,
`WallH4.h4_or_tie` gives h4 or the 356 tie, and the 356 tie has h4 by `Tie356.tie356_h4_le`.  So the antecedent
`t c ≠ s e` of `WallH4SN` (which came only from `ChamberB`'s `b < 1`) is not needed (observation of Astra A182).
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate

namespace Minimality.H29.WallH4U

variable {x : Fin 7 → ℝ³}

/-- **Wall h4 without exceptions** (12-20): `h (1 + c) ≤ k a` on the main side. -/
def WallH4UN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0

/-- **Wall `u ≥ 0` without exceptions** (12-20). -/
def WallUUN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))

theorem wallH4U_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hS : Tie356.WallH4SN N) : WallH4UN N := by
  intro hs hq hJ
  by_cases htie : N.t * -N.a2 ≠ N.s * -N.b2
  · exact hS hs hq hJ htie
  push Not at htie
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hV : N.h0 * (1 + -N.a2 + -N.b2) - N.h2 * (1 + -N.a0 - N.b0) < 0 := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  by_cases hb : N.b0 < 1
  · have hE : ¬ Minimality.EdgeTie.LiveE24a2 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.1
    have hE' : -N.a0 * N.h2 < N.h0 * (1 + -N.a2) → 0 < (1 - N.b0 - N.h0) * (1 + -N.a2) + -N.a0 * (N.h2 - -N.b2) →
        (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≤ N.s * N.h2 := by
      intro h4 hn
      by_contra hc
      push Not at hc
      refine hE ⟨?_, ?_, ?_⟩
      · rw [Minimality.EdgeTie.facing_eq, slk_015, slk_015]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [Minimality.EdgeTie.facing_eq, slk_035, slk_035]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [Minimality.EdgeTie.facing_eq, slk_356, slk_356]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp; linarith)
    rcases WallH4.h4_or_tie H.ha H.hh hb (hA.ha (by linarith) hhk) H.hst hV hE' (fun h => hP hs (by rw [← mul_assoc]; exact h)) with h | h
    · linarith
    · have := tie356_h4_le N (fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)) hD.hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        H.hb H.hh H.hc H.he H.hk (by nlinarith [H.x2F7, H.ht, H.he, hs]) (hA.ha (by linarith) hhk) hs H.ht ht (by linarith [H.x2F7]) (by linarith [H.x0F8]) h
      linarith
  · push Not at hb
    nlinarith [H.hh, H.he, H.hk]

theorem wallUU_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hH : WallH4UN N) : WallUUN N := by
  intro hs hq hJ
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  exact u_of_h4 (hA.ha (by linarith) hhk) H.hst (by linarith [hH hs hq hJ]) (fun h => hP hs (by rw [← mul_assoc]; exact h))

end Minimality.H29.WallH4U
