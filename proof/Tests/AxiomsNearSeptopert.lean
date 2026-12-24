import MinimalityExtra.M7Fits

/-!
The axioms of the theorems on the Noperts near the Septopert. They are not in `ProofOfMinimalityExtra`, since the modules of the
Septopert and of the SeptopertM18 define some of the same names and cannot be imported together.
-/

-- The Noperts near the Septopert. The hypotheses say that a fit of the Septopert into itself has nearly equal orientations, and that
-- the fits near the views of two regions are trivial.
/-- info: 'MinimalityExtra.M7Near.nopertsNearSeptopert_of_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.M7Near.nopertsNearSeptopert_of_reduction
/-- info: 'MinimalityExtra.M7Near.near_or_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.M7Near.near_or_cap
