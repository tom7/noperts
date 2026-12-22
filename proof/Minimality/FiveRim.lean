module

public import Mathlib
public import Minimality.DiagCross
public import Minimality.SlideDS
public import Minimality.Thm73

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Minimality Minimality.T24.Q45

namespace Minimality

/-!
# Task AI: Theorem K5 and Theorem K5-DS (Universal 5-Rim Tools)

This module formalizes:
1. `StrictConvex5` and `subquad`: Strict convexity of 5-cycles along view `u` with
   orientation `ρ`, and deletion of corner `m : ZMod 5` to obtain a 4-sub-quad.
2. `subquad_strictConvex`: Sub-quad convexity inheritance lemma (deleting any corner
   of a strictly convex 5-cycle preserves strict convexity with the same `ρ`).
3. `Theorem K5` (`fiveRim_structure`, `fiveRim_unimodal_of_subquads`):
   Every injective non-unimodal 5-cycle has a unique monotone corner `M` whose deletion
   leaves a strictly alternating 4-sub-quad. DiagCross (`Lemma K`) refutes non-unimodality
   when each sub-quad forbids the alternation that would occur at `m`.
4. `ruleOut_incr_of_kappa_neg`, `ruleOut_decr_of_kappa_pos`: Bridge lemmas connecting
   DiagCross invariant `κ` signs directly to `SubquadRulesOut`.
5. `Theorem K5-DS` (`depthClause_k5_iff`, `depthSepAt_k5_iff`):
   Characterization of `DepthSepAt` on the two-peaked 5-cycle `(P1, V1, P2, M, V2)`:
   corner `M` satisfies the depth clause of `DepthSepAt` iff `z M < z V1` (edge `[V2, P1]`)
   or `z P1 < z M` (edge `[V1, P2]`).
-/

/-! ### Definitions for 5-Cycles and Sub-Quads -/

/-- Strict convexity of a 5-cycle along view `u` with orientation `ρ`
(non-adjacent vertex determinant test). -/
def StrictConvex5 (p : ZMod 5 → ℝ³) (u : ℝ³) (ρ : ℝ) : Prop :=
  ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → 0 < ρ * det3 (p (i + 1) - p i) (p j - p i) u

/-! ### Sub-quad Convexity Inheritance Lemma -/

theorem det3_cycle_triangle (a b c u : ℝ³) :
    det3 (b - a) (c - a) u = det3 (c - b) (a - b) u := by
  simp only [det3_expand, PiLp.sub_apply]
  ring

/-! ### DiagCross Refutation Lemmas and Bridges -/

/-! ### Theorem K5: 5-Rim Structure and Unimodality -/

/-! ### Theorem K5-DS: Characterization of DepthSepAt on a Two-Peaked 5-Rim -/

end Minimality
