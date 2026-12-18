module

public import Minimality.LeafBP0
public import Minimality.LeafBP7

/-!
# Leaf b: the parts proved so far

`PartsRest` is `LeafB.Parts` without the proved parts Part0 (`part0_proof`, `LeafBP0`), Part1 (`part1_proof`, `LeafBP0`)
and Part7 (`part7_proof`, `LeafBP7`, from Part0 and the `res` field of `PW`).  `parts_of_rest` is sorry-free.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

/-- The parts of leaf b not yet proved. -/
def PartsRest : Prop :=
  Part2_Upper ∧ Part3_JK ∧ Part4_EndRows ∧ Part5_SplitZ6Z5 ∧ Part6_J8Zero ∧
    Part8_SysI ∧ Part9_SysIIi0 ∧ Part10_SysIIipos ∧ Part11_UV

theorem parts_of_rest (h : PartsRest) : Parts := by
  obtain ⟨h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := h
  exact ⟨part0_proof, part1_proof, h2, h3, h4, h5, h6,
    part7_proof (fun _ _ _ _ hw => hw.res) part0_proof, h8, h9, h10, h11⟩

end Minimality.LeafB
