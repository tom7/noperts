module

public import Minimality.SilS0XA

/-!
# Type29.TwoMask: abstract algebraic core of the two-mask Stage G
-/

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace

namespace Minimality
namespace H29TM

/-- The 4-cycle depth function of a list `[a0,a1,a2,a3]` on `ZMod 4`. -/
def tmZ4 (a0 a1 a2 a3 : ℝ) : ZMod 4 → ℝ := fun i => [a0, a1, a2, a3].getD i.val 0

/-- RobUni on a 4-cycle: exactly two weak-alternating-quadruple patterns. -/
theorem robUni4_iff (a0 a1 a2 a3 : ℝ) :
    H21.RobUni (tmZ4 a0 a1 a2 a3) ↔
      ¬ (a1 ≤ a0 ∧ a1 ≤ a2 ∧ a3 ≤ a0 ∧ a3 ≤ a2) ∧
      ¬ (a2 ≤ a1 ∧ a2 ≤ a3 ∧ a0 ≤ a1 ∧ a0 ≤ a3) := by
  constructor
  · intro h
    refine ⟨fun hh => h 0 1 2 3 (by omega) (by omega) (by omega) (by omega) ?_,
      fun hh => h 1 1 2 3 (by omega) (by omega) (by omega) (by omega) ?_⟩
    · exact hh
    · exact hh
  · rintro ⟨h1, h2⟩ B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
    have hb1 : b = 1 := by omega
    have hc2 : c = 2 := by omega
    have hd3 : d = 3 := by omega
    subst hb1 hc2 hd3
    generalize B = B at e1 e2 e3 e4
    fin_cases B
    · exact h1 ⟨e1, e2, e3, e4⟩
    · exact h2 ⟨e1, e2, e3, e4⟩
    · exact h1 ⟨e4, e3, e2, e1⟩
    · exact h2 ⟨e4, e3, e2, e1⟩

end H29TM
end Minimality
