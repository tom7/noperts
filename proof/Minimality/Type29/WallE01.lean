module

public import Minimality.Type29.WallCK
public import Minimality.Type29.WallFar
public import Minimality.Type29.WallHKClose
public import Minimality.Type29.PlanarS

/-!
# Type 29: the wall of the edge cell E01

The edge cell `E01` is never live for a Nopert (`EdgeStrata.no_edge_cell_live_of_nopert`).  On the main side its facing of 234 at
`x0 - x1` is `-e (a - h) - g b < 0`, so its facing of 356 there is `≥ 0`: `(1 - t) a ≤ s (b + h)`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS

namespace Minimality.H29.WallE01

variable {x : Fin 7 → ℝ³}

/-- **Wall E01**: `(1 - t) a ≤ s (b + h)` on the main side. -/
def WallE01N (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)

theorem wallE01_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hA : ChamberHA.WallHAN N) (hCK : WallCKN N) : WallE01N N := by
  intro hs hq
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := WallHKClose.hk_lt N hN hD hq
  have hha := hA.ha (by linarith) hhk
  have hck := hCK hs hq
  have hE : ¬ Minimality.EdgeTie.LiveE01 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).1
  by_contra hc
  push Not at hc
  apply hE
  constructor
  · rw [Minimality.EdgeTie.facing_eq, slk_234, slk_234]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    simp
    nlinarith [mul_pos H.he (sub_pos.2 hha), mul_pos H.hb (show (0:ℝ) < 1 + -N.a2 - N.h2 by linarith)]
  · rw [Minimality.EdgeTie.facing_eq, slk_356, slk_356]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    simp
    linarith

end Minimality.H29.WallE01
