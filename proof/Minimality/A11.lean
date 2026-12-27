module

public import Minimality.A8
public import Minimality.Cell2Corner
public import Minimality.Cell2Up025

@[expose] public section

set_option autoImplicit false

/-!
# Type 24 on `OB1` with `r ≤ 1`: `p + q > 1` and `p + r > 1`

`pq_pr_gt`: for `CoreRestDomain` with `q, r ≤ 1`, where `(p, q, r)` is vertex `3` in the frame at `1`.
-/

namespace Minimality.A11

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.LexCell
  Minimality.T24.Sym Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close Minimality.MidAssembly

open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-! ## `p + q > 1` from `r ≤ 1`, and both on `q, r ≤ 1` -/

/-- `C ∧ r ≤ 1 ⟹ p + q > 1` (`h3 > 1` from `A8.pkg2`, `h3 = p + q - r μ`, `μ ≥ 0`). -/
private theorem pq_gt_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : 1 < Yf x 3 0 + Yf x 3 1 := by
  have h3 := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, hmu⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
  rw [h012_eq F hMpos.ne'] at h3
  rw [← mu012_eq] at hmu
  obtain ⟨-, -, y32⟩ := TailK1aClose.yf_obl F 3
  have hr0 : 0 < Yf x 3 2 := by rw [y32]; exact (T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)
  linarith only [mul_nonneg hr0.le hmu, h3, hr0, hmu]

/-- `C ∧ q, r ≤ 1 ⟹ p + q > 1 ∧ p + r > 1`. -/
theorem pq_pr_gt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : 1 < Yf x 3 0 + Yf x 3 1 ∧ 1 < Yf x 3 0 + Yf x 3 2 := by
  refine ⟨pq_gt_of_r_le hCR hr, ?_⟩
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have h := pq_gt_of_r_le hCR' (by rw [y32]; exact hq)
  rwa [y30, y31] at h

end Minimality.A11
