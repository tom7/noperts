module

public import Minimality.Type29.WallH4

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

namespace Minimality.H29.WallU
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallH4

section scalar
variable {a b h c e k s t : ℝ}

/-- `u ≥ 0` from `h (1 + c) ≤ k a` and the plane wall `P356N` (Hydrogen, HT469b):
`h s (g + e) - a P + (a - h)(P - k (s + t - 1)) = (s + t - 1)(h (1 + c) - k a)`, `P = e s + g (1 - t)`. -/
theorem u_of_h4 (hah : h < a) (hst : 1 < s + t) (h4 : h * (1 + c) ≤ k * a)
    (hP : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) → k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t)) :
    0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := by
  by_contra hu
  push Not at hu
  have hlt : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) := by linarith
  have id : h * s * ((1 + c - k) + e) - a * (e * s + (1 + c - k) * (1 - t)) + (a - h) * (e * s + (1 + c - k) * (1 - t) - k * (s + t - 1)) =
      (s + t - 1) * (h * (1 + c) - k * a) := by ring
  nlinarith [mul_nonneg (sub_pos.2 hah).le (sub_nonneg.2 (hP hlt)), mul_nonneg (sub_pos.2 hst).le (sub_nonneg.2 h4)]

end scalar

section wall
variable {x : Fin 7 → ℝ³}

end wall

end Minimality.H29.WallU
