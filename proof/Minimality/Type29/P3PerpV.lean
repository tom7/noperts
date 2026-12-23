module

public import Minimality.Type29.PerpV
public import Minimality.Type29.P3Consolidate

/-!
# Type 29, P3 replay: `PerpV` without the tie guard `t c ≠ s e`

`PerpV.WallPerpVNT`, `perpVT` and `wallPerpV_ofT` now live in `Type29.PerpV`.
Here: `WallM.wallMN1T_of` (`WallMN1T` is defined in `Type29.WallM`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29.WallM

variable {x : Fin 7 → ℝ³}

theorem wallMN1T_of (N : NF29 x) (hM : WallMNT N) : WallMN1T N := wallMN_of_T N hM

end Minimality.H29.WallM

open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell
