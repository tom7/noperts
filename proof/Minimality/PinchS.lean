module

public import Minimality.PinchV2

@[expose] public section

/-!
# PinchS: the `#8` pinch hard core `sel1` (`V > 0`, `V' > 0`, `c > r`, `e > q`) by the spin quad certificate

`SpinQ.spinQuad_freeAny24` at the view `w = N + λ M` (`N = x 5 - x 0`, `M = x 4 - x 0`) in the limit `λ → 0+`:
every corner, row and hiding triangle is continuous in `λ`; at `λ = 0` all are strict except the side `5 → 0` of
the hiding triangle `1 5 4` (`x 0` projects onto `x 5`), which is `λ · J` (`J = c e - b f > 0`).  With
`ρ = -det24 x` the corners and triangles at `λ = 0` are scalar facts in the oblique coordinates
(`1 - d`, `f`, `s (c (d + e - 1) - f (a + b - 1))`, `(1 - s) (J - Z)`, `a e + b (1 - d)`, `J`); the ten rim rows
at `λ = 0` are the named input `SpinRows0 x μ T` (affine in `μ, T`, metric).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.PinchS

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.PEFree

/-! ## Limit layer -/

/-! ## Oblique layer -/

/-- The ten rim rows of `spinQuad_freeAny24` at `λ = 0` (`w = N = x 5 - x 0`, `ν = -det24 x • N`), motion
`(e × N + μ e) × (y - x 1) + T e`, `e = x 2 - x 1`.  Named input (metric; affine in `μ, T`). -/
def SpinRows0 (x : Fin 7 → ℝ³) (μ T : ℝ) : Prop :=
  (∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      ((-det24 x) • (x 5 - x 0))) ∧
  (∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (T24.SF.cB i) - x (T24.SF.cB (i - 1)))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      ((-det24 x) • (x 5 - x 0)))

/-! ## Compositions on `CoreRestDomain` -/

end Minimality.PinchS
