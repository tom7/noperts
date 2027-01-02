module

public import MinimalityExtra
public import EightFaces.Final
public import MinimalityExtra.ClosingMoves
public import MinimalityExtra.ClosingRotations
public import MinimalityExtra.CurveSelection
public import MinimalityExtra.EightFacesRigid
public import MinimalityExtra.LocallyRupert
public import MinimalityExtra.LocallyRupertSeven
public import MinimalityExtra.NearNonSimplicial
public import MinimalityExtra.NearSeptopert
public import MinimalityExtra.NearSeptopertM18
public import MinimalityExtra.NineFacesRigid
public import MinimalityExtra.OddMove
public import MinimalityExtra.OnlyGlobal
public import MinimalityExtra.OnlyLocal
public import MinimalityExtra.OppositeVertices
public import MinimalityExtra.Rhombicosidodecahedron
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.RobustMargin
public import MinimalityExtra.RobustNopertsExist
public import MinimalityExtra.SingularCurve
public import MinimalityExtra.SingularNoperts
public import MinimalityExtra.SingularStretch
public import MinimalityExtra.SixFaces
public import MinimalityExtra.StrictSeptOnlyGlobal
public import MinimalityExtra.SymmetryLimit
public import MinimalityExtra.TarskiSeidenberg
public import MinimalityExtra.ThreefoldEdge
public import MinimalityExtra.ThreefoldFace
public import MinimalityExtra.ThreefoldShapeNear
public import MinimalityExtra.VertexSplitting
public import NineFaces.Final
public import Septopert.Family
public import SeptopertM12.Family
public import SevenFaces.Final
public import Small14.Final
public import Small8.Final
public import Small9.Final

/-!
# Proofs and axiom checks: locally Rupert solids, isolated and robust Noperts

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.locallyRupertIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.locallyRupertIsRupert

/--
info: 'MinimalityExtra.nonSimplicialSevenVerticesLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nonSimplicialSevenVerticesLocallyRupert

/--
info: 'MinimalityExtra.nearNonSimplicialLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nearNonSimplicialLocallyRupert

/--
info: 'MinimalityExtra.rigidIsNotLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidIsNotLocallyRupert

/--
info: 'MinimalityExtra.symmetricRigidHasOnlyGlobalNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.symmetricRigidHasOnlyGlobalNeighbors

/--
info: 'MinimalityExtra.strict7SeptIsRigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.strict7SeptIsRigid

/--
info: 'MinimalityExtra.strict7SeptHasOnlyGlobalPassages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.strict7SeptHasOnlyGlobalPassages

/--
info: 'MinimalityExtra.symmetricIsLimitOfRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.symmetricIsLimitOfRupert

/--
info: 'MinimalityExtra.robustNopertSymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.robustNopertSymmetry

/--
info: 'MinimalityExtra.robustOddNopertHasNoSymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.robustOddNopertHasNoSymmetry

/--
info: 'MinimalityExtra.rigidNopertIsRobust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidNopertIsRobust

/--
info: 'MinimalityExtra.rigidNopertVerticesCanBeSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidNopertVerticesCanBeSplit

/--
info: 'MinimalityExtra.rigidNopertGivesAllLargerNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidNopertGivesAllLargerNumbers

/--
info: 'MinimalityExtra.marginOfNearbySolid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.marginOfNearbySolid

/--
info: 'MinimalityExtra.inscribedPolytopesHaveMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.inscribedPolytopesHaveMargin

/--
info: 'MinimalityExtra.marginImpliesRigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.marginImpliesRigid

/--
info: 'MinimalityExtra.robustNopertsFromMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.robustNopertsFromMargin

/--
info: 'MinimalityExtra.bodyWithMarginExists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.bodyWithMarginExists

/--
info: 'MinimalityExtra.robustNopertsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.robustNopertsExist

/--
info: 'MinimalityExtra.centralRigidNopertIsRobust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.centralRigidNopertIsRobust

/--
info: 'MinimalityExtra.rigidNopertIsRobustInClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidNopertIsRobustInClass

/--
info: 'MinimalityExtra.rigidHasNoMirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidHasNoMirror

/--
info: 'MinimalityExtra.rigidNopertWithAxisIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rigidNopertWithAxisIsNotIsolated

/--
info: 'MinimalityExtra.fitsNearSymmetryBoundPassages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.fitsNearSymmetryBoundPassages

/--
info: 'MinimalityExtra.fitsNearSymmetryIsStable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.fitsNearSymmetryIsStable

/--
info: 'MinimalityExtra.pulledSeptopertLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.pulledSeptopertLocally

/--
info: 'MinimalityExtra.pulledSeptopertM18Locally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.pulledSeptopertM18Locally

/--
info: 'MinimalityExtra.pulledSeptopertHasOnlyLocalPassages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.pulledSeptopertHasOnlyLocalPassages

/--
info: 'MinimalityExtra.pulledSeptopertM18HasOnlyLocalPassages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.pulledSeptopertM18HasOnlyLocalPassages

/--
info: 'MinimalityExtra.nineFacesNotLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nineFacesNotLocallyRupert

/--
info: 'MinimalityExtra.eightFacesNotLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.eightFacesNotLocallyRupert

/-- info: 'MinimalityExtra.nopertsNearSeptopertM18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.nopertsNearSeptopertM18

/-- info: 'MinimalityExtra.septopertM18FamilyOfNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.septopertM18FamilyOfNoperts

/-- info: 'MinimalityExtra.passagesOfPulledSeptopertM18Shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.passagesOfPulledSeptopertM18Shrink

-- A robust Nopert with 14 vertices.
/-- info: 'Small14.small14IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small14.small14IsRobustNopert

-- Robust Noperts with every number of vertices from 14 on.
/-- info: 'Small14.robustNopertsFrom14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small14.robustNopertsFrom14

-- The Noperts near the Septopert, and its fits into itself.
/-- info: 'Septopert.nopertsNearSeptopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Septopert.nopertsNearSeptopert

/-- info: 'Septopert.shadowFitsOnlyNearSymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Septopert.shadowFitsOnlyNearSymmetry

-- A robust Nopert with 9 vertices.
/-- info: 'Small9.small9IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small9.small9IsRobustNopert

-- Robust Noperts with every number of vertices from 9 on.
/-- info: 'Small9.robustNopertsFrom_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small9.robustNopertsFrom_nine

/-- info: 'ThreefoldNear.isLocallyRupert_cap_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ThreefoldNear.isLocallyRupert_cap_edge

/-- info: 'ThreefoldNear.isLocallyRupert_cap_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ThreefoldNear.isLocallyRupert_cap_face

-- Noperts with nine faces.
/-- info: 'NineFaces.nineFacesIsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms NineFaces.nineFacesIsRobustNopert

/-- info: 'NineFaces.nopertsWithNineFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms NineFaces.nopertsWithNineFaces

/-- info: 'NineFaces.existsNopertWithNineFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms NineFaces.existsNopertWithNineFaces

-- The passages of the solids near the Septopert and the SeptopertM18.
/-- info: 'Septopert.passagesOfPulledSeptopertShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Septopert.passagesOfPulledSeptopertShrink

/-- info: 'Septopert.passagesNearSeptopertAreLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Septopert.passagesNearSeptopertAreLocal

/-- info: 'ThreefoldNear.Base.eventually_not_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ThreefoldNear.Base.eventually_not_isRupert

-- Centrally symmetric noperts with an odd move are not isolated; the rhombicosidodecahedron; the Septopert.
/-- info: 'MinimalityExtra.nopertWithOddMoveIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopertWithOddMoveIsNotIsolated

/-- info: 'MinimalityExtra.isolatedNopertHasOnlyVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isolatedNopertHasOnlyVertices

/-- info: 'MinimalityExtra.isolatedNopertWithOppositeVerticesIsCentral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isolatedNopertWithOppositeVerticesIsCentral

/-- info: 'MinimalityExtra.oddMoveIffAsymmetricSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oddMoveIffAsymmetricSummand

/-- info: 'MinimalityExtra.rhombicosidodecahedronIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rhombicosidodecahedronIsNotIsolated

/-- info: 'Septopert.hasNopertsNearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Septopert.hasNopertsNearby

-- The Noperts near the SeptopertM12. The second theorem is one direction, without the fits of the solid. The last one is the general theorem, for any solid
-- of this kind.
/-- info: 'SeptopertM12.nopertsNearSeptopertM12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM12.nopertsNearSeptopertM12

/-- info: 'SeptopertM12.passagesNearSeptopertM12AreLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM12.passagesNearSeptopertM12AreLocal

/-- info: 'ThreefoldNear.Base.exists_radius_walls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ThreefoldNear.Base.exists_radius_walls

-- Noperts with eight faces.
/-- info: 'EightFaces.eightFacesIsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EightFaces.eightFacesIsRobustNopert

/-- info: 'EightFaces.nopertsWithEightFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EightFaces.nopertsWithEightFaces

-- A robust Nopert with 8 vertices.
/-- info: 'Small8.small8IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small8.small8IsRobustNopert

-- Robust Noperts with every number of vertices from 8 on.
/-- info: 'Small8.robustNopertsFrom_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small8.robustNopertsFrom_eight

/-- info: 'MinimalityExtra.countablyManyIsolatedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.countablyManyIsolatedNoperts

/-- info: 'MinimalityExtra.finitelyManyIsolatedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.finitelyManyIsolatedNoperts

/-- info: 'IsSemialgebraic.image_removeNth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsSemialgebraic.image_removeNth

/-- info: 'IsSemialgebraic.finite_union_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsSemialgebraic.finite_union_intervals

/-- info: 'MinimalityExtra.nonIsolatedNopertsCanBeDeformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nonIsolatedNopertsCanBeDeformed

/-- info: 'MinimalityExtra.isolatedIffNoDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isolatedIffNoDeformation

/-- info: 'IsSemialgebraic.exists_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsSemialgebraic.exists_curve

/-- info: 'SevenFaces.sevenFacesWithSymmetryOfOrderThreeIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SevenFaces.sevenFacesWithSymmetryOfOrderThreeIsLocallyRupert

/--
info: 'MinimalityExtra.solidsWithAtMostSixFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.solidsWithAtMostSixFacesLocally

/--
info: 'MinimalityExtra.nopertsHaveAtLeastSevenFaces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.nopertsHaveAtLeastSevenFaces

/-- info: 'MinimalityExtra.stretchedNopertIsNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.stretchedNopertIsNopert

/-- info: 'MinimalityExtra.oneExceptionalRotationIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oneExceptionalRotationIsNotIsolated

-- Moves of the vertices that close all contacts.
/-- info: 'MinimalityExtra.closingMoveKeepsNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.closingMoveKeepsNopert

/-- info: 'MinimalityExtra.closingMoveKeepsNopertWithFreeMotions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.closingMoveKeepsNopertWithFreeMotions

/-- info: 'MinimalityExtra.closableNopertIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.closableNopertIsNotIsolated

/-- info: 'MinimalityExtra.independentWallsDoNotIsolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.independentWallsDoNotIsolate
