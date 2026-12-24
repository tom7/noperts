module

public import Minimality.Type24SAT.Facets24
public import Minimality.Type29SAT.Mir

@[expose] public section

/-!
# Type 24: the obtuse corner `OB1`

`OB1` says that all three face angles at vertex `1` (faces `012`, `016`, `126`) are non-acute.  Off `OB1` the type is closed by a
SAT core (`OffOB1`); on `OB1` by hand.  `¬OB1` is invariant under the mirror.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

namespace Minimality.H24K.SAT
open Minimality.H29.SAT

variable {x : Fin 7 → ℝ³}

/-- **The obtuse corner `OB1`**: all three face angles at vertex `1` are non-acute. -/
def OB1 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0

/-- `¬OB1` is invariant under the mirror. -/
theorem ob1_mir (hO : ¬ OB1 x) : ¬ OB1 (fun i => mir (x i)) := by
  intro h
  apply hO
  obtain ⟨z1, z2, z3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [← mir_sub, mir_inner] at z1 z2 z3 <;> assumption

end Minimality.H24K.SAT
