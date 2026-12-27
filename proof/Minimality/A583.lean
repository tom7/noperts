module

public import Minimality.TailK2Close
public import Minimality.Type24TailCerts

/-!
# Type 24: the frame coordinates of the vertices as oblique coordinates
-/

@[expose] public section

namespace Minimality.A583

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.TailK2Close
  Minimality.T24.TailCerts Minimality.Frame Minimality.CoverOB1

variable {x : Fin 7 → ℝ³}

/-! ### Fact 1, geometric form -/

theorem a583_yf_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hob := frameY_eq_obl (frameE_det_ne_of_fac F) v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, hob]

end Minimality.A583
