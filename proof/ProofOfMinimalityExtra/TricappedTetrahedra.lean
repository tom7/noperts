module

public import MinimalityExtra
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.BoxCertificate
public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.FaceParallelToABaseEdge
public import MinimalityExtra.FourViews
public import MinimalityExtra.HubInFront
public import MinimalityExtra.LevelOfACorner
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.LinearMotionInACell
public import MinimalityExtra.LinearMotionSlopes
public import MinimalityExtra.NextToAHubEdge
public import MinimalityExtra.NineInequalities
public import MinimalityExtra.OneCloseOuterFace
public import MinimalityExtra.OuterFaceOrder
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.PentagonLevelSide
public import MinimalityExtra.SliceMirror
public import MinimalityExtra.SliceMirrorType34
public import MinimalityExtra.SmallWeightInACap
public import MinimalityExtra.SymmetricTricapped
public import MinimalityExtra.ThreefoldBoxes
public import MinimalityExtra.ThreefoldHexagon
public import MinimalityExtra.ThreefoldOneFront
public import MinimalityExtra.TrianglePassage
public import MinimalityExtra.TricappedBaseLevelViews
public import MinimalityExtra.TricappedChordRow
public import MinimalityExtra.TricappedCornerHighOrLow
public import MinimalityExtra.TricappedEdgeViewPencil
public import MinimalityExtra.TricappedHubEdgeTwoProducts
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2
public import MinimalityExtra.TricappedLongerSweep
public import MinimalityExtra.TricappedMiddleRange.Solved
public import MinimalityExtra.TricappedNoperts
public import MinimalityExtra.TricappedOneCloseFace
public import MinimalityExtra.TricappedParallelFaceClosed
public import MinimalityExtra.TricappedReverseSweep
public import MinimalityExtra.TricappedRowsAlongTheBase
public import MinimalityExtra.TricappedSideTurn
public import MinimalityExtra.TricappedSignsAlongAHubEdge
public import MinimalityExtra.TricappedSweepAtTheLevelOfTwoCorners
public import MinimalityExtra.TricappedSweepThroughTheBands
public import MinimalityExtra.TricappedThreeCapRows
public import MinimalityExtra.TricappedTieOfTwoFacesClosed
public import MinimalityExtra.TricappedViewThroughTheHub
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.TricappedWithACapBelowASlope
public import MinimalityExtra.TricappedWithOneDeterminant
public import MinimalityExtra.TwoCloseOuterFaces
public import MinimalityExtra.TwoLargeCaps
public import MinimalityExtra.ViewsAlongAHubFace

/-!
# Proofs and axiom checks: tetrahedra with three caps

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.symmetricTricappedTetrahedronLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.symmetricTricappedTetrahedronLocally

-- A tetrahedron with three caps that is not locally Rupert.
/-- info: 'MinimalityExtra.fartherCapHasTriangularShadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.fartherCapHasTriangularShadow

-- Three points of a plane and two chords perpendicular to it: two views that open the solid.
/-- info: 'MinimalityExtra.SliceMirror.isLocallyRupert_of_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SliceMirror.isLocallyRupert_of_chords

/-- info: 'MinimalityExtra.SliceMirror.isLocallyRupert_mirror_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SliceMirror.isLocallyRupert_mirror_hidden

-- A solid of type 34 with a mirror: its section is a convex pentagon, and what follows if no small motion opens it.
/-- info: 'MinimalityExtra.SliceMirror.pentagon_of_type34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SliceMirror.pentagon_of_type34

/-- info: 'MinimalityExtra.SliceMirror.not_locallyRupert_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SliceMirror.not_locallyRupert_of_mirror

/-- info: 'MinimalityExtra.outlinesOfTricappedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outlinesOfTricappedNoperts

/-- info: 'MinimalityExtra.tricappedNopertsHaveAWideAngleAtASide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedNopertsHaveAWideAngleAtASide

/-- info: 'MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_witnesses

/-- info: 'MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_oneFrontFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_oneFrontFace

/-- info: 'MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_neg

/-- info: 'MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_steep'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldBoxes.isLocallyRupert_of_steep'

/-- info: 'MinimalityExtra.ThreefoldHexagon.isLocallyRupert_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldHexagon.isLocallyRupert_of_witnesses

/-- info: 'MinimalityExtra.ThreefoldHexagon.exists_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreefoldHexagon.exists_vertices

/-- info: 'MinimalityExtra.tricappedWithAcuteAnglesAtSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithAcuteAnglesAtSideLocally

/-- info: 'MinimalityExtra.tricappedWithPerpendicularFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithPerpendicularFacesLocally

-- The outer faces of a tetrahedron with three caps.
/-- info: 'MinimalityExtra.outerFacesOfTricappedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outerFacesOfTricappedNoperts

-- Views of a tetrahedron with three caps in which the hub is in front.
/-- info: 'MinimalityExtra.heightsNextToALowCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsNextToALowCap

/-- info: 'MinimalityExtra.threeHeightsOfAHexagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.threeHeightsOfAHexagon

/-- info: 'MinimalityExtra.twoCornersKeepTheirOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoCornersKeepTheirOrder

/-- info: 'MinimalityExtra.viewAlongAHubFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.viewAlongAHubFaceLocally

-- A tetrahedron with three caps: Two of the caps must be large, and views along an outer face.
/-- info: 'MinimalityExtra.tricappedNopertsHaveTwoLargeCaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedNopertsHaveTwoLargeCaps

/-- info: 'MinimalityExtra.tricappedWithHubNearOuterFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithHubNearOuterFacesLocally

/-- info: 'MinimalityExtra.viewAlongAnOuterFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.viewAlongAnOuterFaceLocally

-- Views of a tetrahedron with three caps next to an edge at the hub.
example : MinimalityExtra.HeightsInTheViewAlongAHubEdge := MinimalityExtra.heightsInTheViewAlongAHubEdge

/-- info: 'MinimalityExtra.heightsInTheViewAlongAHubEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInTheViewAlongAHubEdge

example : MinimalityExtra.TwoComparisonsNextToAHubEdge := MinimalityExtra.twoComparisonsNextToAHubEdge

/-- info: 'MinimalityExtra.twoComparisonsNextToAHubEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoComparisonsNextToAHubEdge

example : MinimalityExtra.TricappedWithTwoSimilarCapsLocally := MinimalityExtra.tricappedWithTwoSimilarCapsLocally

/-- info: 'MinimalityExtra.tricappedWithTwoSimilarCapsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithTwoSimilarCapsLocally

example : MinimalityExtra.TricappedWithViewNextToHubEdgeLocally := MinimalityExtra.tricappedWithViewNextToHubEdgeLocally

/-- info: 'MinimalityExtra.tricappedWithViewNextToHubEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithViewNextToHubEdgeLocally

/-- info: 'Minimality.NextToAHubEdge.ex1_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NextToAHubEdge.ex1_isLocallyRupert

/-- info: 'Minimality.NextToAHubEdge.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NextToAHubEdge.ex2_isLocallyRupert

-- The angles at a vertex of a bipyramid, and bipyramids that are locally Rupert for every choice of the lengths and angles.
example : MinimalityExtra.TwoAnglesFromThreeProducts := MinimalityExtra.twoAnglesFromThreeProducts

/-- info: 'MinimalityExtra.twoAnglesFromThreeProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoAnglesFromThreeProducts

-- A tetrahedron with three caps, with a face at the hub that is parallel to an edge of the base.
example : MinimalityExtra.TricappedFaceParallelToBaseEdgeLocally := MinimalityExtra.tricappedFaceParallelToBaseEdgeLocally

/-- info: 'MinimalityExtra.tricappedFaceParallelToBaseEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedFaceParallelToBaseEdgeLocally

-- A tetrahedron with three caps: the level of a corner of the base.
example : MinimalityExtra.HeightsInTheViewAlongTheEdgeToACap := MinimalityExtra.heightsInTheViewAlongTheEdgeToACap

/-- info: 'MinimalityExtra.heightsInTheViewAlongTheEdgeToACap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInTheViewAlongTheEdgeToACap

example : MinimalityExtra.TricappedUnimodalAtCornerLevelLocally := MinimalityExtra.tricappedUnimodalAtCornerLevelLocally

/-- info: 'MinimalityExtra.tricappedUnimodalAtCornerLevelLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedUnimodalAtCornerLevelLocally

example : MinimalityExtra.TricappedWithAnAcuteAngleLocally := MinimalityExtra.tricappedWithAnAcuteAngleLocally

/-- info: 'MinimalityExtra.tricappedWithAnAcuteAngleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithAnAcuteAngleLocally

example : MinimalityExtra.TricappedWithTwoCloseOuterFacesLocally := MinimalityExtra.tricappedWithTwoCloseOuterFacesLocally

/-- info: 'MinimalityExtra.tricappedWithTwoCloseOuterFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithTwoCloseOuterFacesLocally

/-- info: 'Minimality.LevelOfACorner.ex1_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LevelOfACorner.ex1_isLocallyRupert

/-- info: 'Minimality.LevelOfACorner.ex1_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LevelOfACorner.ex1_isLocallyRupert'

/-- info: 'Minimality.LevelOfACorner.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LevelOfACorner.ex2_isLocallyRupert

-- A tetrahedron with three caps, seen in a direction in the plane of the base.
example : MinimalityExtra.TricappedWithCornerAtLevelOfHubLocally := MinimalityExtra.tricappedWithCornerAtLevelOfHubLocally

/-- info: 'MinimalityExtra.tricappedWithCornerAtLevelOfHubLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithCornerAtLevelOfHubLocally

example : MinimalityExtra.TricappedWithTwoCornersAtOneLevelLocally := MinimalityExtra.tricappedWithTwoCornersAtOneLevelLocally

/-- info: 'MinimalityExtra.tricappedWithTwoCornersAtOneLevelLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithTwoCornersAtOneLevelLocally

example : MinimalityExtra.LevelsInTheBasePlaneOfTricappedNoperts := MinimalityExtra.levelsInTheBasePlaneOfTricappedNoperts

/-- info: 'MinimalityExtra.levelsInTheBasePlaneOfTricappedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelsInTheBasePlaneOfTricappedNoperts

/-- info: 'Minimality.PathInTheBasePlane.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.PathInTheBasePlane.ex_isLocallyRupert

/-- info: 'Minimality.PathInTheBasePlane.ex_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.PathInTheBasePlane.ex_isLocallyRupert'

/-- info: 'Minimality.PathInTheBasePlane.level_hub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.PathInTheBasePlane.level_hub

-- A tetrahedron with three caps, seen in a direction in the plane of a face at the hub.
example : MinimalityExtra.TricappedNopertOrderedProducts := MinimalityExtra.tricappedNopertOrderedProducts

/-- info: 'MinimalityExtra.tricappedNopertOrderedProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedNopertOrderedProducts

example : MinimalityExtra.TricappedWithViewsAlongHubFaceLocally := MinimalityExtra.tricappedWithViewsAlongHubFaceLocally

/-- info: 'MinimalityExtra.tricappedWithViewsAlongHubFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithViewsAlongHubFaceLocally

/-- info: 'Minimality.ViewsAlongAHubFace.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.ViewsAlongAHubFace.ex_isLocallyRupert

/-- info: 'Minimality.ViewsAlongAHubFace.near_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.ViewsAlongAHubFace.near_line

-- A tetrahedron with three caps, two of the outer faces are close to the hub.
example : MinimalityExtra.TricappedTwoOuterFacesCloserToHubLocally := MinimalityExtra.tricappedTwoOuterFacesCloserToHubLocally

/-- info: 'MinimalityExtra.tricappedTwoOuterFacesCloserToHubLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedTwoOuterFacesCloserToHubLocally

example : MinimalityExtra.TricappedTwoCloseFacesAnyOrderLocally := MinimalityExtra.tricappedTwoCloseFacesAnyOrderLocally

/-- info: 'MinimalityExtra.tricappedTwoCloseFacesAnyOrderLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedTwoCloseFacesAnyOrderLocally

/-- info: 'Minimality.TwoCloseOuterFaces.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TwoCloseOuterFaces.ex_isLocallyRupert

/-- info: 'Minimality.TwoCloseOuterFaces.ex_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TwoCloseOuterFaces.ex_isLocallyRupert'

/-- info: 'Minimality.TwoCloseOuterFaces.ex_isLocallyRupert''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TwoCloseOuterFaces.ex_isLocallyRupert''

-- Four views of a tetrahedron with three caps, with two free coefficients.
example : MinimalityExtra.TricappedHubBetweenCornerAndCapLocally := MinimalityExtra.tricappedHubBetweenCornerAndCapLocally

/-- info: 'MinimalityExtra.tricappedHubBetweenCornerAndCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedHubBetweenCornerAndCapLocally

example : MinimalityExtra.TricappedWithLevelOfCornerLocally := MinimalityExtra.tricappedWithLevelOfCornerLocally

/-- info: 'MinimalityExtra.tricappedWithLevelOfCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithLevelOfCornerLocally

example : MinimalityExtra.TricappedWithFourFallingHeightsLocally := MinimalityExtra.tricappedWithFourFallingHeightsLocally

/-- info: 'MinimalityExtra.tricappedWithFourFallingHeightsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithFourFallingHeightsLocally

example : MinimalityExtra.TricappedWithLevelOfACapLocally := MinimalityExtra.tricappedWithLevelOfACapLocally

/-- info: 'MinimalityExtra.tricappedWithLevelOfACapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithLevelOfACapLocally

/-- info: 'Minimality.FourViews.ex1_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FourViews.ex1_isLocallyRupert

/-- info: 'Minimality.FourViews.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FourViews.ex2_isLocallyRupert

/-- info: 'Minimality.FourViews.ex3_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FourViews.ex3_isLocallyRupert

/-- info: 'Minimality.FourViews.ex4_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FourViews.ex4_isLocallyRupert

/-- info: 'MinimalityExtra.BoxCertificate.Cover.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.BoxCertificate.Cover.sound

-- A tetrahedron with three caps and one outer face close to the hub.
example : MinimalityExtra.HeightsInFiveViewsOfTricappedNoperts := MinimalityExtra.heightsInFiveViewsOfTricappedNoperts

/-- info: 'MinimalityExtra.heightsInFiveViewsOfTricappedNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInFiveViewsOfTricappedNoperts

example : MinimalityExtra.TricappedAcuteAngleBetweenTwoCapsLocally := MinimalityExtra.tricappedAcuteAngleBetweenTwoCapsLocally

/-- info: 'MinimalityExtra.tricappedAcuteAngleBetweenTwoCapsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedAcuteAngleBetweenTwoCapsLocally

example : MinimalityExtra.TricappedWithImpossibleProductsLocally := MinimalityExtra.tricappedWithImpossibleProductsLocally

/-- info: 'MinimalityExtra.tricappedWithImpossibleProductsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithImpossibleProductsLocally

example : MinimalityExtra.TricappedWithHiddenHubLocally := MinimalityExtra.tricappedWithHiddenHubLocally

/-- info: 'MinimalityExtra.tricappedWithHiddenHubLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithHiddenHubLocally

/-- info: 'Minimality.OneCloseOuterFace.exA_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.OneCloseOuterFace.exA_isLocallyRupert

/-- info: 'Minimality.OneCloseOuterFace.exW_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.OneCloseOuterFace.exW_isLocallyRupert

/-- info: 'Minimality.OneCloseOuterFace.exB_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.OneCloseOuterFace.exB_isLocallyRupert

/-- info: 'Minimality.OneCloseOuterFace.exH_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.OneCloseOuterFace.exH_isLocallyRupert

-- Tricapped tetrahedra with a close outer face: a linear motion.
example : MinimalityExtra.TricappedWithCapsInOtherOrderLocally := MinimalityExtra.tricappedWithCapsInOtherOrderLocally

/-- info: 'MinimalityExtra.tricappedWithCapsInOtherOrderLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithCapsInOtherOrderLocally

-- Tricapped tetrahedra: the middle corner high or low in the view along an edge at the hub.
example : MinimalityExtra.TricappedMiddleCornerHighOrLowLocally := MinimalityExtra.tricappedMiddleCornerHighOrLowLocally

/-- info: 'MinimalityExtra.tricappedMiddleCornerHighOrLowLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedMiddleCornerHighOrLowLocally

example : MinimalityExtra.TricappedLevelCornersCloseFaceLocally := MinimalityExtra.tricappedLevelCornersCloseFaceLocally

/-- info: 'MinimalityExtra.tricappedLevelCornersCloseFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedLevelCornersCloseFaceLocally

example : MinimalityExtra.OutlineBeyondABaseEdgeOfTricapped := MinimalityExtra.outlineBeyondABaseEdgeOfTricapped

/-- info: 'MinimalityExtra.outlineBeyondABaseEdgeOfTricapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outlineBeyondABaseEdgeOfTricapped

example : MinimalityExtra.TricappedWithLinearMotionLocally := MinimalityExtra.tricappedWithLinearMotionLocally

/-- info: 'MinimalityExtra.tricappedWithLinearMotionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithLinearMotionLocally

-- The linear motion with the slopes of the sides.
example : MinimalityExtra.TricappedLinearMotionAndSlopesLocally := MinimalityExtra.tricappedLinearMotionAndSlopesLocally

/-- info: 'MinimalityExtra.tricappedLinearMotionAndSlopesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedLinearMotionAndSlopesLocally

/-- info: 'Minimality.LinearMotion.isLocallyRupert_of_slopes'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.isLocallyRupert_of_slopes'

/-- info: 'Minimality.LinearMotion.exT_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.exT_isLocallyRupert'

example : MinimalityExtra.TricappedWithLinearMotionInCellLocally := MinimalityExtra.tricappedWithLinearMotionInCellLocally

/-- info: 'MinimalityExtra.tricappedWithLinearMotionInCellLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithLinearMotionInCellLocally

example : MinimalityExtra.TricappedWithASlidingCapLocally := MinimalityExtra.tricappedWithASlidingCapLocally

/-- info: 'MinimalityExtra.tricappedWithASlidingCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithASlidingCapLocally

example : MinimalityExtra.TricappedWithSeventeenBoundsLocally := MinimalityExtra.tricappedWithSeventeenBoundsLocally

/-- info: 'MinimalityExtra.tricappedWithSeventeenBoundsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithSeventeenBoundsLocally

/-- info: 'Minimality.LinearMotionInACell.tricappedWithLinearMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.tricappedWithLinearMotion

/-- info: 'Minimality.LinearMotionInACell.isLocallyRupert_of_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.isLocallyRupert_of_seventeen

/-- info: 'Minimality.LinearMotionInACell.slopeB_add_slopeE_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.slopeB_add_slopeE_neg

/-- info: 'Minimality.LinearMotionInACell.exS_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.exS_tests

/-- info: 'Minimality.LinearMotionInACell.exS_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.exS_speed

/-- info: 'Minimality.LinearMotionInACell.exS_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotionInACell.exS_seventeen

-- A tetrahedron with three caps and one close outer face: a rule for the numbers, and nine inequalities for the linear motion.
example : MinimalityExtra.TricappedCapBehindParallelPlaneLocally := MinimalityExtra.tricappedCapBehindParallelPlaneLocally

/-- info: 'MinimalityExtra.tricappedCapBehindParallelPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedCapBehindParallelPlaneLocally

example : MinimalityExtra.TricappedWithNineBoundsLocally := MinimalityExtra.tricappedWithNineBoundsLocally

/-- info: 'MinimalityExtra.tricappedWithNineBoundsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithNineBoundsLocally

/-- info: 'Minimality.NineInequalities.exW_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.exW_plane

/-- info: 'Minimality.NineInequalities.exW_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.exW_nine

/-- info: 'Minimality.NineInequalities.exP_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.exP_isLocallyRupert

/-- info: 'Minimality.NineInequalities.exS_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.exS_nine

/-- info: 'Minimality.NineInequalities.isLocallyRupert_of_nine'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.isLocallyRupert_of_nine'

/-- info: 'Minimality.NineInequalities.isLocallyRupert_of_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.NineInequalities.isLocallyRupert_of_thirteen

example : MinimalityExtra.TricappedCapNotBeyondMiddleCornerLocally := MinimalityExtra.tricappedCapNotBeyondMiddleCornerLocally

/-- info: 'MinimalityExtra.tricappedCapNotBeyondMiddleCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedCapNotBeyondMiddleCornerLocally

example : MinimalityExtra.TricappedWithSteepCapLocally := MinimalityExtra.tricappedWithSteepCapLocally

/-- info: 'MinimalityExtra.tricappedWithSteepCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithSteepCapLocally

/-- info: 'Minimality.CapNotBeyondTheMiddleCorner.exT_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.CapNotBeyondTheMiddleCorner.exT_isLocallyRupert

/-- info: 'Minimality.CapNotBeyondTheMiddleCorner.exS_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.CapNotBeyondTheMiddleCorner.exS_isLocallyRupert

/-- info: 'MinimalityExtra.tricappedWithSmallWeightInCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithSmallWeightInCapLocally

/-- info: 'MinimalityExtra.tricappedWithCapBelowSlopeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithCapBelowSlopeLocally

/-- info: 'MinimalityExtra.tricappedWithOneDeterminantLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithOneDeterminantLocally

-- `TricappedWithQuadViewThroughHubLocally`.
example : MinimalityExtra.TricappedWithQuadViewThroughHubLocally := MinimalityExtra.tricappedWithQuadViewThroughHubLocally

/-- info: 'MinimalityExtra.tricappedWithQuadViewThroughHubLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithQuadViewThroughHubLocally

-- `TricappedHighCornerOrLowCapLocally`.
example : MinimalityExtra.TricappedHighCornerOrLowCapLocally := MinimalityExtra.tricappedHighCornerOrLowCapLocally

/-- info: 'MinimalityExtra.tricappedHighCornerOrLowCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedHighCornerOrLowCapLocally

-- `TricappedWithTwoParallelFacesLocally`.
example : MinimalityExtra.TricappedWithTwoParallelFacesLocally :=
  MinimalityExtra.tricappedWithTwoParallelFacesLocally

/-- info: 'MinimalityExtra.tricappedWithTwoParallelFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithTwoParallelFacesLocally

-- `TricappedWithRowsAlongBaseLocally`.
example : MinimalityExtra.TricappedWithRowsAlongBaseLocally := MinimalityExtra.tricappedWithRowsAlongBaseLocally

/-- info: 'MinimalityExtra.tricappedWithRowsAlongBaseLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithRowsAlongBaseLocally

-- `TricappedSweepAtLevelOfTwoCornersLocally`.
example : MinimalityExtra.TricappedSweepAtLevelOfTwoCornersLocally := MinimalityExtra.tricappedSweepAtLevelOfTwoCornersLocally

/-- info: 'MinimalityExtra.tricappedSweepAtLevelOfTwoCornersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedSweepAtLevelOfTwoCornersLocally

-- `TricappedLongerLevelSweepLocally`.
example : MinimalityExtra.TricappedLongerLevelSweepLocally := MinimalityExtra.tricappedLongerLevelSweepLocally

/-- info: 'MinimalityExtra.tricappedLongerLevelSweepLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedLongerLevelSweepLocally

-- `TricappedWithLongerSweepPastWallLocally`.
example : MinimalityExtra.TricappedWithLongerSweepPastWallLocally := MinimalityExtra.tricappedWithLongerSweepPastWallLocally

/-- info: 'MinimalityExtra.tricappedWithLongerSweepPastWallLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithLongerSweepPastWallLocally

-- `TricappedWithShortChordBoundsIsRupert`.
example : MinimalityExtra.TricappedWithShortChordBoundsIsRupert := MinimalityExtra.tricappedWithShortChordBoundsIsRupert

/-- info: 'MinimalityExtra.tricappedWithShortChordBoundsIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithShortChordBoundsIsRupert

-- `TricappedWithHigherFirstChordLocally`.
example : MinimalityExtra.TricappedWithHigherFirstChordLocally := MinimalityExtra.tricappedWithHigherFirstChordLocally

/-- info: 'MinimalityExtra.tricappedWithHigherFirstChordLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithHigherFirstChordLocally

-- `TricappedWithShapeCertificateLocally`.
example : MinimalityExtra.TricappedWithShapeCertificateLocally := MinimalityExtra.tricappedWithShapeCertificateLocally

/-- info: 'MinimalityExtra.tricappedWithShapeCertificateLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedWithShapeCertificateLocally

-- `TricappedFace2CloseFace3NotLocally`.
example : MinimalityExtra.TricappedFace2CloseFace3NotLocally :=
  MinimalityExtra.tricappedFace2CloseFace3NotLocally

/-- info: 'MinimalityExtra.tricappedFace2CloseFace3NotLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedFace2CloseFace3NotLocally

-- `TricappedFace2ParallelNoCloseLocally`.
example : MinimalityExtra.TricappedFace2ParallelNoCloseLocally :=
  MinimalityExtra.tricappedFace2ParallelNoCloseLocally

/-- info: 'MinimalityExtra.tricappedFace2ParallelNoCloseLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedFace2ParallelNoCloseLocally

-- `TricappedSmallFirstLargeThirdLocally`.
example : MinimalityExtra.TricappedSmallFirstLargeThirdLocally :=
  MinimalityExtra.tricappedSmallFirstLargeThirdLocally

/-- info: 'MinimalityExtra.tricappedSmallFirstLargeThirdLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedSmallFirstLargeThirdLocally

-- `TricappedThatFailsRowsTestLocally`.
example : MinimalityExtra.TricappedThatFailsRowsTestLocally :=
  MinimalityExtra.tricappedThatFailsRowsTestLocally

/-- info: 'MinimalityExtra.tricappedThatFailsRowsTestLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedThatFailsRowsTestLocally

-- `TricappedPositiveProductHubEdgeLocally`.
example : MinimalityExtra.TricappedPositiveProductHubEdgeLocally :=
  MinimalityExtra.tricappedPositiveProductHubEdgeLocally

/-- info: 'MinimalityExtra.tricappedPositiveProductHubEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedPositiveProductHubEdgeLocally

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TricappedEdgeViewPencil.locallyRupert_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TricappedEdgeViewPencil.locallyRupert_of_view

-- `TricappedMixedSignsHubEdge2Locally`.
example : MinimalityExtra.TricappedMixedSignsHubEdge2Locally :=
  MinimalityExtra.tricappedMixedSignsHubEdge2Locally

/-- info: 'MinimalityExtra.tricappedMixedSignsHubEdge2Locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedMixedSignsHubEdge2Locally

-- `TricappedMixedSignsHubEdge3Locally`.
example : MinimalityExtra.TricappedMixedSignsHubEdge3Locally :=
  MinimalityExtra.tricappedMixedSignsHubEdge3Locally

/-- info: 'MinimalityExtra.tricappedMixedSignsHubEdge3Locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedMixedSignsHubEdge3Locally

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TricappedHubEdgeTwoProducts.locallyRupert_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TricappedHubEdgeTwoProducts.locallyRupert_of_high

-- `TricappedTwoSignsHubEdge3`.
example : MinimalityExtra.TricappedTwoSignsHubEdge3 :=
  MinimalityExtra.tricappedTwoSignsHubEdge3

/-- info: 'MinimalityExtra.tricappedTwoSignsHubEdge3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedTwoSignsHubEdge3

-- `TricappedTriangleLargerThanViewRupert`.
example : MinimalityExtra.TricappedTriangleLargerThanViewRupert :=
  MinimalityExtra.tricappedTriangleLargerThanViewRupert

/-- info: 'MinimalityExtra.tricappedTriangleLargerThanViewRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tricappedTriangleLargerThanViewRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TricappedSignsAlongAHubEdge.inner_altitude_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TricappedSignsAlongAHubEdge.inner_altitude_pos

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TricappedSignsAlongAHubEdge.inner_altitude_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TricappedSignsAlongAHubEdge.inner_altitude_neg

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TricappedSignsAlongAHubEdge.signs_along_the_third_hub_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TricappedSignsAlongAHubEdge.signs_along_the_third_hub_edge

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TrianglePassage.isRupert_of_view_along_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TrianglePassage.isRupert_of_view_along_line

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TrianglePassage.Caps.isRupert_of_triangle_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TrianglePassage.Caps.isRupert_of_triangle_maps
