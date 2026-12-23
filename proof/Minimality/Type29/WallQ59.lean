module

public import Minimality.Type29.WallM1K
public import Minimality.Type29.WallA185
public import Minimality.Type29.Row18
public import Minimality.Type29.PerpV
public import Minimality.Type29.BranchK1

/-!
# Type 29: four walls from Astra A186

The F row (18) for `k < 1`; the perpendicular rows `Z.V ≤ 0`, `v ≤ b/a` (V the component of `x0`
orthogonal to `Y`); the branch `k ≥ 1, X.Y ≥ 0` closed; the scalar wall (17) for `k < 1`.
Lean by Hydrogen (HT486a).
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
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.PlanarRegion Minimality.H29.WallM1 Minimality.H29.Consolidate Minimality.H29.Transport Minimality.H29.PlanarS Minimality.H29.WallM1K

namespace Minimality.H29.WallQ59

variable {x : Fin 7 → ℝ³}

/-- `(-a0 - h0) (-b2) ≤ (1 - b0) (1 + -a2 - h2)` off the 356 tie, from `WallBN`, `h4` and `u ≥ 0`. -/
theorem wallMB_of {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hWB : ChamberB.WallBN N) (hH4U : WallH4U.WallH4UN N) (hUU : WallH4U.WallUUN N) :
    1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2) := by
  intro hs hq hJ htie
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hI hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hb := (hWB hs (by linarith) hhk hJ htie).2 (hH4U hs hq hJ) (hUU hs hq hJ)
  linarith

end Minimality.H29.WallQ59
