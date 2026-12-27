module

public import Minimality.AxM

/-!
# Type 24: `p`, `q`, `r` from `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A584

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT Minimality.AxM

/-! ### Theorem 1, pure core -/

variable {x : Fin 7 → ℝ³}

/-- Lemma M, all three oblique components. -/
theorem lemM3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  obtain ⟨m0, m1⟩ := lemM F hs ht hx3
  refine ⟨m0, m1, ?_⟩
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have h2 := congrFun H.hx3 2
  rw [H.hY0] at h2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  obtain ⟨-, -, a32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨-, -, a42⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨-, -, a52⟩ := TailK1aClose.yf_obl F 5
  simp only [TailK2Close.Yf] at a32 a42 a52
  rw [a32, a42, a52] at h2
  simpa using h2

end Minimality.A584
