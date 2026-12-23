module
public import Minimality.Type21SilA
public import Minimality.Type21SilB

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality
namespace H21

variable {n k : ℕ} [NeZero k] {x : Fin n → ℝ³} {c : ZMod k → Fin n} {u₀ : ℝ³}

omit [NeZero k] in
theorem zmod_ne (hk : 3 ≤ k) : (1 : ZMod k) ≠ 0 ∧ (2 : ZMod k) ≠ 0 := by
  constructor
  · intro h
    have h' : ((1 : ℕ) : ZMod k) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd one_pos h'; omega
  · intro h
    have h' : ((2 : ℕ) : ZMod k) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd two_pos h'; omega

end H21
end Minimality
