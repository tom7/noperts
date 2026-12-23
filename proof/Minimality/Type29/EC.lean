module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.BranchK1

/-!
# Type 29: Explicit elimination and endpoint wall `WallECN` (`A188`, `HT488a`)

Four lemmas from Astra `A188` §1–§3:
1. `projectRows` : from `CoreRowsN`'s rows + shape signs to `(36)` and `(41)`
   via the explicit nonnegative multipliers `(38)–(40)`.
2. `moveNegative` : (added next commit)
3. `movePositive` : (added next commit)
4. `endpointConflict` & `WallECN` / `wallEC_of` : (added next commit)

Note: we use the exact algebraic quantity `Ntrue = b + (a + B) * f = b + C * f`
(where `B = 1 - h`, `C = a + B`, `f = e / g`). In `A188` line 44 `N` was written
`b + a * f`, while `-(O - A).P = δ * p - (c - a - δ) * d - Ntrue * w`,
`O - Z = -C * F - B * P + Ntrue * Y`, and `l = λ - f = z * Ntrue / W`.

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

namespace Minimality.H29.EC

variable {x : Fin 7 → ℝ³}

/-- **`Rm` (`A188` (37))**: moving-row right side as a function of `(x_, y_)`. -/
noncomputable def Rm (c e k x_ y_ : ℝ) : ℝ :=
  let g := 1 + c - k
  let f := e / g
  if x_ ≤ f then f * (k * y_ - (c - 1) * x_ - f)
  else x_ * (k * y_ - c * x_)

/-! ## Clean named coefficients for `A188` §2–§3 -/

noncomputable def f_of (c e k : ℝ) : ℝ := e / (1 + c - k)
noncomputable def Ntrue_of (a b h c e k : ℝ) : ℝ := b + (a + (1 - h)) * f_of c e k
noncomputable def l_of (a b h c e k : ℝ) : ℝ := (1 - k) * Ntrue_of a b h c e k / (c * (1 - h) - a * (1 - k))
noncomputable def M_of (a h c k : ℝ) : ℝ :=
  let g := 1 + c - k; let z := 1 - k; let δ := k - h
  if k < 1 then (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ) else k / g
noncomputable def Δ_of (a h c k : ℝ) : ℝ := k - (c - k) * M_of a h c k

/-! ## Lemmas 2 & 3: `moveNegative` and `movePositive` (`A188` §3) -/

/-! ## Lemma 4: `EndpointConflict` & `WallECN` (`A188` §2–§3) -/

end Minimality.H29.EC
