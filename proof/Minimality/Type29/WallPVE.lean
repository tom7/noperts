module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.PerpV
public import Minimality.Type29.WallA185

/-!
# Type 29: the perpendicular-exchange wall (Astra A189 §1)

Five core rows `Y.T ≤ 0`, `U.Y ≥ 0`, `A.X ≤ 0` (the moving row; `ν ≤ 0` follows from
`U.Y ≥ 0`, `v ≤ b/a` and `b ≤ a t`), `C.P ≤ 0` (`WallGN.CP_nonpos`) and
`(aX - bY).E ≥ 0` (the second conjunct of `WallPerpVN`, multiplied by `YY`) combine,
with weights `a s l`, `a K` and `s r` on the last three (they cancel `X.X`, `X.Z`),
then `Λ` and `g (c₂ D + h Λ)` on the slacks of `Y.T`, `U.Y` (they cancel `ν`, `v`), into
`g D · (...) - Λ (-Y.T) - M₂ (U.Y) = G₄ · YY`.  Hence `Λ ≥ 0 → G₄ ≤ 0`, letters only.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallPVE

variable {x : Fin 7 → ℝ³}

/-- Astra's `Λ` (A189 (3)), times `a s`. -/
def lam (a b h c e k s t : ℝ) : ℝ :=
  a * (k * a - h * c) * (1 - t) * (s - 1) - a * s * ((a - h) * e - (c - k) * (1 - b))
    - s * (c - k) * b * (a - h * s)

end Minimality.H29.WallPVE
