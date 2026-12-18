module

public import Minimality.LeafBP0
public import Minimality.LeafBP7
public import Minimality.LeafBP4c
public import Minimality.LeafBP3
public import Minimality.LeafBJE
public import Minimality.LeafBP6
public import Minimality.LeafBUV
public import Minimality.LeafBB2
public import Minimality.LeafBWalls
public import Minimality.LeafBP11c

/-!
# Leaf b: the parts proved so far

`PartsRest` is `LeafB.Parts` without the proved parts Part0 (`part0_proof`, `LeafBP0`), Part1 (`part1_proof`, `LeafBP0`), Part3 (`LeafBP3.part3_proof`); Part6 is reduced to the scalar comparison `LeafBP6.Z6Cmp` (z6 < z5, z6 < z3 at R) by `LeafBP6.part6_of_cmp`
(12536 split); Part11 is split by `part11_of` (`LeafBUV`) into Part11a_Double, Part11b_Walls, Part11c_Open, Part11d_Single
(Astra A136); Part10 is reduced to `JE.Part10Red` (i > 0 and j > 0) by
`JE.part10_red_proof` (Astra A135 cut (6) iD <= jE on the 126 face-circle pencil)
and Part7 (`part7_proof`, `LeafBP7`, from Part0 and the `res` field of `PW`); Part4
(`P4c.part4_of_B2` with `B2.b2pos_proof`, `LeafBB2`; end rows `LeafBP4b`, f < r and p < d `LeafBP4c`).  `parts_of_rest` is sorry-free.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

/-- The parts of leaf b not yet proved. -/
def PartsRest : Prop :=
  Part2_Upper ∧ Part5_SplitZ6Z5 ∧ Minimality.LeafBP6.Z6Cmp ∧
    Part8_SysI ∧ Part9_SysIIi0 ∧ JE.Part10Red ∧
    Part11a_Double ∧ Part11d_Single

theorem parts_of_rest (h : PartsRest) : Parts := by
  obtain ⟨h2, h5, h6, h8, h9, h10, ha, hd⟩ := h
  exact ⟨part0_proof, part1_proof, h2, Minimality.LeafBP3.part3_proof, P4c.part4_of_B2 B2.b2pos_proof, h5, Minimality.LeafBP6.part6_of_cmp h6,
    part7_proof (fun _ _ _ _ hw => hw.res) part0_proof, h8, h9, JE.part10_red_proof h10, part11_of ha part11b_proof part11c_proof hd⟩

end Minimality.LeafB
