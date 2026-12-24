module

public import Minimality.Type16

@[expose] public section

/-!
# Type 16: the relabelling `σ = (0 6)(1 2)`

`image_sigma16`: relabelling a point set of seven points by `sigma16` does not change the set.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### The octahedral region -/

/-! ### The case N2 of S1: the test at `02` -/

/-- `univ.image (x ∘ σ) = univ.image x`. -/
theorem image_sigma16 (x : Fin 7 → ℝ³) : univ.image (x ∘ sigma16) = univ.image x := by
  ext z
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨sigma16 i, congrArg x (by fin_cases i <;> rfl)⟩







end Minimality

end
