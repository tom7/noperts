module

public import MathlibSubset
public import Minimality.ManyTies
public import Minimality.Type29Faces

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality
namespace H21

variable {n k : ℕ} [NeZero k] {x : Fin n → ℝ³} {c : ZMod k → Fin n} {u₀ : ℝ³}

/-- A tilt separating the cycle points by their depth along `v`. -/
theorem exists_tilt (hx : Function.Injective x) (hc : Function.Injective c) :
    ∃ v : ℝ³, ∀ i j : ZMod k, i ≠ j → ⟪x (c i), v⟫ ≠ ⟪x (c j), v⟫ := by
  let ι := {p : ZMod k × ZMod k // p.1 ≠ p.2}
  obtain ⟨v, -, hv⟩ := exists_avoid_kernels (E := ℝ³) (ι := ι)
    (fun p => (innerSL ℝ (x (c p.1.1) - x (c p.1.2))).toLinearMap)
    (by
      intro p h
      have hne : x (c p.1.1) - x (c p.1.2) ≠ 0 := sub_ne_zero.2 fun e => p.2 (hc (hx e))
      have := LinearMap.congr_fun h (x (c p.1.1) - x (c p.1.2))
      exact hne (inner_self_eq_zero.1 this))
    isOpen_univ ⟨0, trivial⟩
  refine ⟨v, fun i j hij e => hv ⟨(i, j), hij⟩ ?_⟩
  simp [e]

end H21
end Minimality
