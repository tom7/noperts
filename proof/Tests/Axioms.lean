import Septopert.Final
import SeptopertM12.Final
import SeptopertM18.Final
import SeptopertClassic.Final
import ChippedM18.Final
import SnubDodecahedron.NotIsolated
import PentagonalHexecontahedron.NotIsolated
import Nopert231.NotIsolated
import DeltoidalHexecontahedron.Final
import SnubCube.Curve
import Minimality
import ProofOfMainTheorem

/-!
# The headline theorems use only the standard axioms

This file fails to build unless each headline theorem depends on exactly
`propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool` from `native_decide`, no added axioms).
-/

open Lean Elab Command in
elab "#assert_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.qsort Name.lt == expected.qsort Name.lt do
    throwError "{name} depends on {axioms}"

#assert_standard_axioms Septopert.isNopert_septopert
#assert_standard_axioms SeptopertM12.isNopert_septopertM12
#assert_standard_axioms SeptopertM18.isNopert_septopertM18
#assert_standard_axioms SeptopertClassic.isNopert_septopertClassic
#assert_standard_axioms ChippedM18.isNopert_chippedM18
#assert_standard_axioms DeltoidalHexecontahedron.isNopert
#assert_standard_axioms PentagonalHexecontahedron.isNopert
#assert_standard_axioms SnubDodecahedron.isNopert
#assert_standard_axioms SnubCube.isNopert
#assert_standard_axioms SnubCube.curve_of_noperts
#assert_standard_axioms Nopert231.isNopert
#assert_standard_axioms Nopert231.isNopert_nopert231
#assert_standard_axioms seven_le_card_of_isNopert
#assert_standard_axioms anySevenVertexNopertIsSimplicial
#assert_standard_axioms minimalNopert
#assert_standard_axioms nypertsIn3DPlus
