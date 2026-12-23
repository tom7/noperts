module

public import MathlibSubset
public import Minimality.LevelCorner
public import Minimality.RimCellClosed
public import Minimality.Type24SAT.Facets24
public import Minimality.Type29.TSAT.TRule
public import Minimality.Type29SAT.Nf

@[expose] public section

/-!
# Type 29: the obtuse corner `OB6`

`OB6` says that all three face angles at vertex `6` are non-acute (`⟪x3 - x6, x4 - x6⟫ ≤ 0` and the two others).
`¬OB6` is invariant under the symmetry `σ = (0 2)(4 5)` and under the mirror.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT

namespace Minimality.H29K1
open Minimality.H29T.SAT

variable {x : Fin 7 → ℝ³}

/-- **The obtuse corner `OB6`**: all three face angles at vertex `6` are non-acute. -/
def OB6 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 3 - x 6, x 4 - x 6⟫ ≤ 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0

theorem ob6_mir (hO : ¬ OB6 x) : ¬ OB6 (fun i => mir (x i)) := by
  intro h
  apply hO
  obtain ⟨z1, z2, z3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [← mir_sub, mir_inner] at z1 z2 z3 <;> assumption

/-- `¬OB6` is invariant under `σ = (0 2)(4 5)`, which fixes `3` and `6` and swaps `4` and `5`. -/
theorem ob6_sigma (hO : ¬ OB6 x) : ¬ OB6 (x ∘ sigma29) := by
  intro h
  apply hO
  obtain ⟨z1, z2, z3⟩ := h
  simp only [Function.comp_apply, sigma29] at z1 z2 z3
  refine ⟨?_, ?_, ?_⟩ <;> simp at z1 z2 z3
  · exact z2
  · exact z1
  · rw [real_inner_comm]; exact z3

end Minimality.H29K1
