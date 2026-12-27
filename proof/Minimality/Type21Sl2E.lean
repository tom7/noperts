module
public import MathlibSubset
public import Minimality.Type21SilA
public import Minimality.Type21SilF

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace Topology
open Finset Filter
namespace Minimality
namespace H21
variable {x : Fin 7 → ℝ³}

/-! ### Segment views -/

/-! ### Line views -/

theorem h21b_dual {n1 n2 : ℝ³} (h : cross n1 n2 ≠ 0) :
    ∃ v1 v2 : ℝ³, ⟪n1, v1⟫ < 0 ∧ ⟪n2, v1⟫ = 0 ∧ ⟪n1, v2⟫ = 0 ∧ ⟪n2, v2⟫ < 0 := by
  have hn : 0 < ⟪cross n1 n2, cross n1 n2⟫ := real_inner_self_pos.2 h
  refine ⟨-cross n2 (cross n1 n2), -cross (cross n1 n2) n1, ?_, ?_, ?_, ?_⟩
  · simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply] at hn ⊢
    linarith only [hn]
  · simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply]; ring
  · simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply]; ring
  · simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply] at hn ⊢
    linarith only [hn]

end H21
end Minimality
