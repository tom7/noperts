module

public import Minimality.Type29.WallU

/-!
# Type 29: the order wall `(1 - t) K ≤ s κ`

`K = k a - h c`, `κ = h (1 + e) - k (1 - b)`.  On the main side (`1 ≤ s`, `q < 0`, `J < 0`, `h < a`, `H < M`) the inequality
`s κ < (1 - t) K` is impossible off `m = 1`: the region W5 is exactly the part with `0 ≤ (s - 1) κ + t K`, and the rest is in the cell III.
It gives `0 < κ` and `0 < L = s H - (1 - t) K`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.WallFar
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU

/-- The far pentagon fails: the negation of the inequality of `FarRegion.RegionFar.hx` (strict order side).
`W = (g H + e K) α`, `κ = h (1 + e) - k (1 - b)`. -/
def FarFails (a b h c e k : ℝ) : Prop :=
  (k < 1 → h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) ∧
  (1 ≤ k → ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))

section wall
variable {x : Fin 7 → ℝ³}

end wall

end Minimality.H29.WallFar
