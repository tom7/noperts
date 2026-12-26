import SeptopertFamily

/-!
# The Septopert family theorem uses only the standard axioms

In its own file so that it does not depend on the Septopert modules; see
`Tests/Axioms.lean` for the others.
-/

/--
info: 'SeptopertFamily.not_isNopert_of_familyHeight_lt_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SeptopertFamily.not_isNopert_of_familyHeight_lt_seven

/--
info: 'SeptopertFamily.not_isNopert_of_sub_le_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SeptopertFamily.not_isNopert_of_sub_le_twelve
