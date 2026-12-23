module

public import Minimality.Type29.G10Defs
public import Minimality.Type29.WallQuadRow
public import Minimality.Type29.WallNeedle
public import Minimality.Type29.WallTau

/-!
# Type 29: `WallG10N` skeleton (A202 section 2).  Lean-side glue.

`parOf N` is the real-parameter record of A202 1a read off the Lean frame:
Y = x5-x1, X = x4-x1, P = x3-x4, YY = <Y,Y>, a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2,
g = 1+c-k, l = h/(a-h), f = e/g, r = (s-1) l, J = t-(s-1) f, δ = 1-b-(a-h) f,
F = (1/l)(X + f Y), N = <F,F>/YY, M = <F,P>/YY, L = <P,P>/YY, x = <F,Y>/YY, w = <P,Y>/YY.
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

namespace Minimality.H29.WallG10

noncomputable def parOf {x : Fin 7 → ℝ³} (N : NF29 x) : G10.Par :=
  let a := -N.a0; let b := N.b0; let h := N.h0
  let c := -N.a2; let e := -N.b2; let k := N.h2; let s := N.s; let t := N.t
  let g := 1 + c - k
  let l := h / (a - h)
  let f := e / g
  let YY := ⟪x 5 - x 1, x 5 - x 1⟫
  let F : ℝ³ := (1 / l) • ((x 4 - x 1) + f • (x 5 - x 1))
  let Pv : ℝ³ := x 3 - x 4
  let Y : ℝ³ := x 5 - x 1
  { h := h, k := k, l := l, g := g, f := f, r := (s - 1) * l, J := t - (s - 1) * f,
    δ := 1 - b - (a - h) * f,
    N := ⟪F, F⟫ / YY, M := ⟪F, Pv⟫ / YY, L := ⟪Pv, Pv⟫ / YY, x := ⟪F, Y⟫ / YY, w := ⟪Pv, Y⟫ / YY }

/-- `WallG10N`: main side, off both ties, `k < 1` gives `g < 10`. -/
def WallG10N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    N.h2 < 1 → 1 + -N.a2 - N.h2 < 10

end Minimality.H29.WallG10

namespace Minimality.H29.WallG10T

/-- The branch hypotheses (A202 1a, main side, off both ties). -/
def Branch {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s ∧ -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 ∧ -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 ∧
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2

/-- `WallG10NT`: main side, off both ties, `k < 1` gives `g < 10`. -/
def WallG10NT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    N.h2 < 1 → 1 + -N.a2 - N.h2 < 10

end Minimality.H29.WallG10T
