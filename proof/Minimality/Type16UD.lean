module

public import Minimality.Type16UB

@[expose] public section

/-!
# U1: TT leaves, `HasLexCell` / `IsRupert` forms and the σ-images
-/

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality
namespace H16U
open V2

variable {x : Fin 7 → ℝ³}

theorem image_sigma16 (x : Fin 7 → ℝ³) : univ.image (x ∘ sigma16) = univ.image x := by
  ext y
  simp only [mem_image, mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    have : ∀ i : Fin 7, ∃ j, sigma16 j = i := by decide
    obtain ⟨j, rfl⟩ := this i
    exact ⟨j, rfl⟩

end H16U
end Minimality
