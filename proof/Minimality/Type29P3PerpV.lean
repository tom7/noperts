module

public import Minimality.Type29PerpV
public import Minimality.Type29P3Consolidate

/-!
# Type 29, P3 replay: `PerpV` without the tie guard `t c ≠ s e`

`PerpV.WallPerpVNT`, `perpVT` and `wallPerpV_ofT` now live in `Type29PerpV`.
Here: `WallM.WallMN1T`, `WallMN` without the tie guard (proved by `WallM.wallMN_of_T`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29.WallM

variable {x : Fin 7 → ℝ³}

/-- `WallMN` without the tie guard. -/
def WallMN1T (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

theorem wallMN1T_of (N : NF29 x) (hM : WallMNT N) : WallMN1T N := wallMN_of_T N hM

end Minimality.H29.WallM

open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell
