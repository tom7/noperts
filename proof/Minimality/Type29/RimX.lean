module

public import Minimality.Type29.RimV

/-!
# Type 29: the rim 12364 at `vW` for `a (k - 1) < h c`

The statements of `RimW.modesW` again, now from one row of the rim 1435: `0 ≤ ⟪x1 - x5, m⟫`, `m = F1 x F6` the line of the facets 015 and 234 (`row15`).
With `E = s B - (s - 1) C = (s + t - 1) (x1 - x5)`, `vW = u1 B + u2 C` and `Z = k a - h c`:
`u1 E = s vW + (s + t - 1) Z C`.

* `w4_G`: `z2 ≤ z3`, `z6 ≤ z3` at `vW` is impossible: `row15` and `row12_C`, the second with a multiplier proportional to `h c - a (k - 1)`.
* `w4_false`: then `z6 < z1` from `row15`, and `z2 < z1` from `z12`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.RimX
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW

/-- `vW = u1 B + u2 C` (up to the factor `s + t - 1`). -/
def u1 (a b h c e k s t : ℝ) : ℝ := s * (k * b + h * e) - (1 - t) * (k * a - h * c)
def u2 (a b h c e k s t : ℝ) : ℝ := (1 - s) * (k * b + h * e) - t * (k * a - h * c)
/-- The coordinates of `x2` on `B`, `C`. -/
def X2 (c e k s t : ℝ) : ℝ := (1 - t) * c + s * e - s * k + s
def Y2 (c e k s t : ℝ) : ℝ := t * (1 + c - k) - (s - 1) * e
/-- The coordinate of `m` on `B`; the one on `C` is `(a - h) Y2`. -/
def mB (a h c e k s t : ℝ) : ℝ := (1 - t) * a * (1 + c - k) + s * e * (a - h) - s * h * (1 + c - k)
def W (a h c e k s t : ℝ) : ℝ := (s - 1) * (Y2 c e k s t * (k * a - h * c - h) + h * (1 + c - k) * t)

section geom
variable {x : Fin 7 → ℝ³}

end geom

end Minimality.H29.RimX
