import Minimality.Cell1E2V
import Minimality.Cell1M3
import Minimality.M4bType24
import Minimality.ChainAssembly

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E2V

namespace Minimality.Cell1Axle

variable {x : Fin 7 → ℝ³}

/-! ### Pure real algebra (frame coordinates `a b c` of `x4`, `d e f` of `x5`) -/

/-- Identity 2: `h4 - h3 = (1 - s)(h4 - h5)` (row 3 of `e2v_fail`). -/
theorem id2 (a c d f s t p r : ℝ) (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    f * (a - p) + (1 - d) * (c - r) = (1 - s) * ((1 - d) * c - (1 - a) * f) := by
  subst hr
  have : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst this; ring

/-- Identity 3 (second form). -/
theorem id3 (a c d f : ℝ) :
    f * a - (1 - d) * (1 - c) = f * (a + c - 1) + (d + f - 1) * (1 - c) := by ring

/-- Subsumption 1 (real form): `o3 * z6 = F1b' + (1-d) g00 + e h01 + f h02`,
with `z6 = f g22 + (1-d) h02 - e h12`. -/
theorem sub1 (d e f o g0 g2 h01 h02 h12 : ℝ) :
    o * (f * g2 + (1 - d) * h02 - e * h12) =
      ((d - 1) * g0 + f * o * g2 - e * h01 - ((d - 1) * o + f) * h02 - e * o * h12)
        + (1 - d) * g0 + e * h01 + f * h02 := by ring

/-- Subsumption 2 (real form). -/
theorem sub2 (s t B P : ℝ) (hs : s < 1) (ht : 0 < t) (hst : 1 < s + t) (hB : 0 < B) (hBP : P < B) :
    0 < t * B + (s - 1) * P := by
  rcases le_or_gt 0 P with hP | hP
  · nlinarith [mul_pos ht (sub_pos.2 hBP), mul_nonneg (by linarith : (0:ℝ) ≤ s + t - 1) hP]
  · nlinarith [mul_pos ht hB, mul_pos (sub_pos.2 hs) (neg_pos.2 hP)]

/-! ### Facet `346` at `u_B` and facet `235` at `u_C` -/

/-! ### Depth identities in the tree -/

/-! ### Corollary -/

/-! ### Exclusion identities (inner-product forms) -/

end Minimality.Cell1Axle
