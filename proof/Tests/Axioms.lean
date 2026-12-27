import CompactSeptopert.Bridge
import CompactSeptopertM12.Bridge
import CompactSeptopertM18.Bridge
import CompactSeptopertClassic.Bridge
import CompactChippedM18.Bridge
import CompactSnubDodecahedron.NotIsolated
import CompactPentagonalHexecontahedron.NotIsolated
import CompactNopert231.NotIsolated
import CompactDeltoidalHexecontahedron.Final
import CompactSnubCube.Curve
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

#assert_standard_axioms CompactSeptopert.isNopert_septopert_compact
#assert_standard_axioms CompactSeptopertM12.isNopert_septopertM12_compact
#assert_standard_axioms CompactSeptopertM18.isNopert_septopertM18_compact
#assert_standard_axioms CompactSeptopertClassic.isNopert_septopertClassic_compact
#assert_standard_axioms CompactChippedM18.isNopert_chippedM18_compact
#assert_standard_axioms CompactDeltoidalHexecontahedron.isNopert
#assert_standard_axioms CompactPentagonalHexecontahedron.isNopert
#assert_standard_axioms CompactSnubDodecahedron.isNopert
#assert_standard_axioms CompactSnubCube.isNopert
#assert_standard_axioms CompactSnubCube.curve_of_noperts
#assert_standard_axioms CompactNopert231.isNopert
#assert_standard_axioms CompactNopert231.isNopert_nopert231
#assert_standard_axioms seven_le_card_of_isNopert
#assert_standard_axioms anySevenVertexNopertIsSimplicial
#assert_standard_axioms minimalNopert
#assert_standard_axioms nypertsIn3DPlus
