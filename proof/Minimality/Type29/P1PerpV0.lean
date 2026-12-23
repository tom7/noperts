module

public import Minimality.Type29.PerpV

/-!
# Type 29, piece P1: `perpV0`, `PerpV.perpV` without `htcse`, `hF8`, `hKh`
(`hDQ` and `hg4` are hypotheses).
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
open Minimality.H29.PerpV

namespace Minimality.H29.PerpV0

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Core proof of equations `(4)`, `(5)`, `(7)` of Astra `A186` §1. -/
theorem perpV0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (hh1 : h ≤ 1) (hhk : h < k) (hha : h < a)
    (hg : 0 < 1 + c - k) (hHM : k * b + h * e < a * e + b * c)
    (hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h))
    (hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hg4 : h * e < k * (1 - b))
    (hGpos : 0 < t * (c - k) - (s - 1) * e)
    (hJ : a * (k - 1) - h * c < 0)
    (hahs : h * s < a)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    a * h * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (b * YY - a * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY :=
  perpV_core N hN hOB L H hs hh1 hhk hha hg hHM hordS hDQ hm1 hg4 hGpos hJ hahs hCP hYP hCY hUY hYT hQP

end Minimality.H29.PerpV0
