module

public import Minimality.Sym24Transport

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the relabelling `pi24` is an involution
-/

namespace Minimality.G10Core3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym Minimality.RimCell

variable {x : Fin 7 → ℝ³}

/-! ### 2. The `pi24` mirror cell (second disjunct of `G10DUCore`) -/

theorem comp_pi24_pi24 (x : Fin 7 → ℝ³) : (x ∘ pi24) ∘ pi24 = x := by
  funext i; simp [Function.comp_apply]

end Minimality.G10Core3
