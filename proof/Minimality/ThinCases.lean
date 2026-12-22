module

public import Minimality.ThinBox
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib

/-! Assembly of "thin solid => BoxApplies" (THIN-LEAN-SPEC.md 2.0, 2.1, 2.2).
L3 and L4 (exists_dir_small_dots, exists_line_fit) are in Minimality/ThinArc.lean. -/

@[expose] public section

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## Definitions of 2.0 not in ThinBox -/

/-! ## Helpers -/

/-- Lagrange's identity for the cross product. -/
theorem inner_cross_self_eq (a b : ℝ³) :
    ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-! ## Plate helpers -/

/-! ## L5 -/

/-! ## Main theorems (spec 2.1) -/

end Minimality

end
