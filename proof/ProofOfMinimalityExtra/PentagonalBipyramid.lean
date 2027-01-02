module

public import MinimalityExtra
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.BipyramidShortEdgeSharp
public import MinimalityExtra.BipyramidSqueezedByTwoLabels
public import MinimalityExtra.BipyramidSweep
public import MinimalityExtra.BipyramidSweepFaces
public import MinimalityExtra.BipyramidWithABoundedApexEdge
public import MinimalityExtra.BipyramidWithAFacePlaneSlope
public import MinimalityExtra.BipyramidWithAFarViewAlongAnApexEdge
public import MinimalityExtra.BipyramidWithAHiddenFace
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.BipyramidWithAPlaneQuadrilateralOutline
public import MinimalityExtra.BipyramidWithAPositivePolynomialAtAnApexEdge
public import MinimalityExtra.BipyramidWithASecondPentagonView
public import MinimalityExtra.BipyramidWithAShortPentagonCancellation
public import MinimalityExtra.BipyramidWithATranslatedView
public import MinimalityExtra.BipyramidWithApexEdgeHeights
public import MinimalityExtra.BipyramidWithFourRows
public import MinimalityExtra.BipyramidWithHeightsAtBothApexEdges
public import MinimalityExtra.BipyramidWithOutlinesAndAShortEdgeAtOneMetric
public import MinimalityExtra.BipyramidWithTheApexEdgeHeightsAndTwoViews
public import MinimalityExtra.BipyramidWithTwoHeightTestsAtAShortEdge
public import MinimalityExtra.BipyramidWithTwoLimitViewsAndASquare
public import MinimalityExtra.BipyramidWithTwoOrThreeQuadrilateralOutlines
public import MinimalityExtra.BipyramidWithTwoQuadrilateralViewsAtANearApex
public import MinimalityExtra.BipyramidWithTwoRowsAtAFaceView
public import MinimalityExtra.BipyramidWithTwoScalarTests
public import MinimalityExtra.BipyramidWithViewsInAFacePlane
public import MinimalityExtra.BipyramidWithViewsOnAnApexFace
public import MinimalityExtra.CentersOfABipyramid
public import MinimalityExtra.CommonDiagonal
public import MinimalityExtra.CrossingOnASegment
public import MinimalityExtra.EarlyWall
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.FiveWrongOrders
public import MinimalityExtra.FourWalls
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.InFrontOfAVertex
public import MinimalityExtra.LabelWithoutThreeQuadrilaterals
public import MinimalityExtra.LevelSideInAFacePlane
public import MinimalityExtra.OneBalancedVertex
public import MinimalityExtra.OneLabel
public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.OutlineWithOneApex
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.PairsOfQuadrilateralViews
public import MinimalityExtra.ParallelFacesReduction
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.PentagonalBipyramid.EveryBipyramidIsRupert
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexAndUnseenFaces
public import MinimalityExtra.PentagonalBipyramid.NonpositiveHeight
public import MinimalityExtra.PentagonalBipyramid.RingViewAndQuadrilateral
public import MinimalityExtra.PentagonalBipyramid.Statements1
public import MinimalityExtra.PentagonalBipyramid.Statements2
public import MinimalityExtra.PentagonalBipyramid.Statements3
public import MinimalityExtra.PentagonalBipyramid.Statements4
public import MinimalityExtra.PentagonalBipyramid.TwoUpperFacesEdgeOn
public import MinimalityExtra.PentagonalBipyramid.ViewNextToARingVertex
public import MinimalityExtra.PentagonalBipyramid.ViewNextToAnApexEdge
public import MinimalityExtra.PentagonalBipyramid.ViewNextToTheApexVertex
public import MinimalityExtra.PentagonalBipyramid.ViewsAlongADiagonalAndTwoFaces
public import MinimalityExtra.PentagonalBipyramid.ViewsAlongTwoEdges
public import MinimalityExtra.PerpendicularSide
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.RadiiWall
public import MinimalityExtra.RingAgainstAQuadrilateral
public import MinimalityExtra.SectionOfABipyramid
public import MinimalityExtra.SelectedLabelSmall
public import MinimalityExtra.SideParallelToTwoFaces
public import MinimalityExtra.SideParallelToTwoFacesSmall
public import MinimalityExtra.SmallCoefficientAtAnApexEdge
public import MinimalityExtra.SolidTypes.Type33
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.StoppedWallShape
public import MinimalityExtra.ThreeSlidesAlongABaseEdge
public import MinimalityExtra.ThreeViewsBeyondABound
public import MinimalityExtra.ThreeViewsOfABipyramid
public import MinimalityExtra.ThreeWalls
public import MinimalityExtra.TiedSides
public import MinimalityExtra.TiltedViews
public import MinimalityExtra.TreeAtAnApexEdge
public import MinimalityExtra.TripleOfOutlines
public import MinimalityExtra.TwoComparisonsAtABaseEdge
public import MinimalityExtra.TwoEdgeViews
public import MinimalityExtra.TwoFacesAtAPole
public import MinimalityExtra.TwoMirrorLabels
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.TwoParallelFacesSeenAlongAWall
public import MinimalityExtra.TwoQuadrilateralsAtALabel
public import MinimalityExtra.TwoViewsAtAVertex
public import MinimalityExtra.TwoViewsOnALine
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.TwoWideAngles
public import MinimalityExtra.ViewAlongAnApexEdge
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex
public import MinimalityExtra.ViewPushedAlongTheApexDirection
public import MinimalityExtra.WallsInTheOtherOrder
public import MinimalityExtra.WidestPair
public import MinimalityExtra.WrongOrders
public import Rupert.LocallyRupert

/-!
# Proofs and axiom checks: pentagonal bipyramids

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.straightBipyramidLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.straightBipyramidLocally

/--
info: 'MinimalityExtra.bipyramidWithRisingFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.bipyramidWithRisingFacesLocally

/-- info: 'MinimalityExtra.bipyramidHasQuadrilateralShadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidHasQuadrilateralShadows

/-- info: 'MinimalityExtra.bipyramidWithSplitRadiiLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithSplitRadiiLocally

/-- info: 'MinimalityExtra.boxOfPentagonalBipyramidsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.boxOfPentagonalBipyramidsLocally

/-- info: 'MinimalityExtra.bipyramidOverFoldedPentagonLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidOverFoldedPentagonLocally

open scoped RealInnerProductSpace in
/-- One of the solids `foldedBipyramid`. It has the ten faces of a bipyramid over a pentagon, the pentagon is not flat, and all linear images are locally Rupert. -/
example : let x := MinimalityExtra.foldedBipyramid (1 / 2) (1 / 4) 2 2 (1 / 2)
    (∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m) ∧
    MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 ∧
    ∀ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3), IsLocallyRupert (Finset.univ.image fun i => A (x i)) :=
  ⟨MinimalityExtra.PairOfOutlines.member_faces, MinimalityExtra.PairOfOutlines.member_not_flat,
    MinimalityExtra.bipyramidOverFoldedPentagonLocally _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- info: 'MinimalityExtra.bipyramidWithThreeOutlinesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithThreeOutlinesLocally

/-- info: 'MinimalityExtra.aBipyramidWithACrossingLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.aBipyramidWithACrossingLocally

/-- info: 'MinimalityExtra.bipyramidSeenAlongAFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidSeenAlongAFaceLocally

-- A bipyramid with two walls.
example : MinimalityExtra.BipyramidWithTwoWallsHasAnAcuteAngle := MinimalityExtra.bipyramidWithTwoWallsHasAnAcuteAngle

/-- info: 'MinimalityExtra.bipyramidWithTwoWallsHasAnAcuteAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoWallsHasAnAcuteAngle

-- The view along an edge of a bipyramid.
example : MinimalityExtra.HeightsInTheViewAlongAnEdgeOfABipyramid := MinimalityExtra.heightsInTheViewAlongAnEdgeOfABipyramid

/-- info: 'MinimalityExtra.heightsInTheViewAlongAnEdgeOfABipyramid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInTheViewAlongAnEdgeOfABipyramid

example : MinimalityExtra.ProductsAtAnEdgeOfABipyramid := MinimalityExtra.productsAtAnEdgeOfABipyramid

/-- info: 'MinimalityExtra.productsAtAnEdgeOfABipyramid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.productsAtAnEdgeOfABipyramid

example : MinimalityExtra.TwoAnglesAtAVertexOfABipyramid := MinimalityExtra.twoAnglesAtAVertexOfABipyramid

/-- info: 'MinimalityExtra.twoAnglesAtAVertexOfABipyramid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoAnglesAtAVertexOfABipyramid

example : MinimalityExtra.BipyramidWithTwoWallsLocally := MinimalityExtra.bipyramidWithTwoWallsLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoWallsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoWallsLocally

example : MinimalityExtra.BipyramidWithTwoWallsAndLowCornerLocally := MinimalityExtra.bipyramidWithTwoWallsAndLowCornerLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoWallsAndLowCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoWallsAndLowCornerLocally

-- A bipyramid with two walls in the other order.
example : MinimalityExtra.BipyTwoWallsInOtherOrderHasLargeAngle := MinimalityExtra.bipyTwoWallsInOtherOrderHasLargeAngle

/-- info: 'MinimalityExtra.bipyTwoWallsInOtherOrderHasLargeAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyTwoWallsInOtherOrderHasLargeAngle

-- A side of a bipyramid that is perpendicular to a plane.
example : MinimalityExtra.SideOfABipyramidIsPerpendicularToAPlane := MinimalityExtra.sideOfABipyramidIsPerpendicularToAPlane

/-- info: 'MinimalityExtra.sideOfABipyramidIsPerpendicularToAPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sideOfABipyramidIsPerpendicularToAPlane

-- A bipyramid with three walls.
example : MinimalityExtra.BipyramidWithThreeWallsLocally := MinimalityExtra.bipyramidWithThreeWallsLocally

/-- info: 'MinimalityExtra.bipyramidWithThreeWallsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithThreeWallsLocally

-- A pentagonal bipyramid, seen along two edges.
example : MinimalityExtra.BipyramidWithTwoEdgeViewsLocally := MinimalityExtra.bipyramidWithTwoEdgeViewsLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoEdgeViewsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoEdgeViewsLocally

-- A bipyramid with four walls.
example : MinimalityExtra.BipyramidWithFourWallsLocally := MinimalityExtra.bipyramidWithFourWallsLocally

/-- info: 'MinimalityExtra.bipyramidWithFourWallsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithFourWallsLocally

-- Bipyramids over a pentagon: a side that crosses a plane, the regular bipyramid, two views at a vertex.
example : MinimalityExtra.BipyramidWithSideAcrossPlaneLocally := MinimalityExtra.bipyramidWithSideAcrossPlaneLocally

/-- info: 'MinimalityExtra.bipyramidWithSideAcrossPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithSideAcrossPlaneLocally

example : MinimalityExtra.BipyramidWithTwoViewsAtVertexLocally := MinimalityExtra.bipyramidWithTwoViewsAtVertexLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoViewsAtVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoViewsAtVertexLocally

-- Bipyramids over a pentagon: a view along an edge at an apex, three views at a side, quadrilateral outlines around two neighbors.
example : MinimalityExtra.BipyramidWithViewAlongApexEdgeLocally := MinimalityExtra.bipyramidWithViewAlongApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithViewAlongApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewAlongApexEdgeLocally

example : MinimalityExtra.BipyramidWithThreeViewsAtSideLocally := MinimalityExtra.bipyramidWithThreeViewsAtSideLocally

/-- info: 'MinimalityExtra.bipyramidWithThreeViewsAtSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithThreeViewsAtSideLocally

example : MinimalityExtra.OutlinesOnBothSidesOfAVertexGiveAView := MinimalityExtra.outlinesOnBothSidesOfAVertexGiveAView

/-- info: 'MinimalityExtra.outlinesOnBothSidesOfAVertexGiveAView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outlinesOnBothSidesOfAVertexGiveAView

example : MinimalityExtra.BipyramidHasTwoNeighboringQuadOutlines := MinimalityExtra.bipyramidHasTwoNeighboringQuadOutlines

/-- info: 'MinimalityExtra.bipyramidHasTwoNeighboringQuadOutlines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidHasTwoNeighboringQuadOutlines

-- Bipyramids over a pentagon with one balanced vertex: two quadrilateral outlines with a common diagonal, an outline next to a wide angle.
example : MinimalityExtra.TwoQuadrilateralsCommonDiagonalLocally := MinimalityExtra.twoQuadrilateralsCommonDiagonalLocally

/-- info: 'MinimalityExtra.twoQuadrilateralsCommonDiagonalLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoQuadrilateralsCommonDiagonalLocally

example : MinimalityExtra.BipyramidHasQuadOutlineNextToWideAngle := MinimalityExtra.bipyramidHasQuadOutlineNextToWideAngle

/-- info: 'MinimalityExtra.bipyramidHasQuadOutlineNextToWideAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidHasQuadOutlineNextToWideAngle

example : MinimalityExtra.BipyramidWithEdgeAtWideAngleLocally := MinimalityExtra.bipyramidWithEdgeAtWideAngleLocally

/-- info: 'MinimalityExtra.bipyramidWithEdgeAtWideAngleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithEdgeAtWideAngleLocally

/-- info: 'MinimalityExtra.TwoWideAngles.exE_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoWideAngles.exE_isLocallyRupert

/-- info: 'MinimalityExtra.TwoWideAngles.ex_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoWideAngles.ex_isLocallyRupert'

example : MinimalityExtra.BipyramidWithWrongOrdersLocally := MinimalityExtra.bipyramidWithWrongOrdersLocally

/-- info: 'MinimalityExtra.bipyramidWithWrongOrdersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithWrongOrdersLocally

example : MinimalityExtra.BipyramidTwoNeighboringOutlinesLocally := MinimalityExtra.bipyramidTwoNeighboringOutlinesLocally

/-- info: 'MinimalityExtra.bipyramidTwoNeighboringOutlinesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoNeighboringOutlinesLocally

example : MinimalityExtra.BipyramidOutlineAndTwoMissingOnesLocally := MinimalityExtra.bipyramidOutlineAndTwoMissingOnesLocally

/-- info: 'MinimalityExtra.bipyramidOutlineAndTwoMissingOnesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidOutlineAndTwoMissingOnesLocally

example : MinimalityExtra.HeightsInTheViewAlongAnApexEdge := MinimalityExtra.heightsInTheViewAlongAnApexEdge

/-- info: 'MinimalityExtra.heightsInTheViewAlongAnApexEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInTheViewAlongAnApexEdge

example : MinimalityExtra.HeightsInTheViewsInAFacePlane := MinimalityExtra.heightsInTheViewsInAFacePlane

/-- info: 'MinimalityExtra.heightsInTheViewsInAFacePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heightsInTheViewsInAFacePlane

example : MinimalityExtra.BipyramidWithViewsToBothApexesLocally := MinimalityExtra.bipyramidWithViewsToBothApexesLocally

example : MinimalityExtra.BipyramidWithOutlineAroundSideLocally := MinimalityExtra.bipyramidWithOutlineAroundSideLocally

example : MinimalityExtra.BipyramidTwoOutlinesAroundSideLocally := MinimalityExtra.bipyramidTwoOutlinesAroundSideLocally

example : MinimalityExtra.BipyramidWithTwoWideAnglesLocally := MinimalityExtra.bipyramidWithTwoWideAnglesLocally

/-- info: 'MinimalityExtra.bipyramidWithViewsToBothApexesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewsToBothApexesLocally

/-- info: 'MinimalityExtra.bipyramidWithOutlineAroundSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithOutlineAroundSideLocally

/-- info: 'MinimalityExtra.bipyramidTwoOutlinesAroundSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoOutlinesAroundSideLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoWideAnglesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoWideAnglesLocally

example : MinimalityExtra.BipyramidWithOutlineWithOneApexLocally := MinimalityExtra.bipyramidWithOutlineWithOneApexLocally

example : MinimalityExtra.BipyViewsFromNeighborsToApexesLocally := MinimalityExtra.bipyViewsFromNeighborsToApexesLocally

example : MinimalityExtra.TwoOutlinesWithCommonViewLocally := MinimalityExtra.twoOutlinesWithCommonViewLocally

/-- info: 'MinimalityExtra.bipyramidWithOutlineWithOneApexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithOutlineWithOneApexLocally

/-- info: 'MinimalityExtra.bipyViewsFromNeighborsToApexesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyViewsFromNeighborsToApexesLocally

/-- info: 'MinimalityExtra.twoOutlinesWithCommonViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoOutlinesWithCommonViewLocally

example : MinimalityExtra.BipyramidApexEdgeAtNarrowVertexLocally := MinimalityExtra.bipyramidApexEdgeAtNarrowVertexLocally

/-- info: 'MinimalityExtra.bipyramidApexEdgeAtNarrowVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidApexEdgeAtNarrowVertexLocally

-- A bipyramid with a view in a face plane and a view behind a vertex.
example : MinimalityExtra.BipyramidWithViewBehindVertexLocally := MinimalityExtra.bipyramidWithViewBehindVertexLocally

/-- info: 'MinimalityExtra.bipyramidWithViewBehindVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewBehindVertexLocally

example : MinimalityExtra.BipyramidWithAnEarlyWallLocally := MinimalityExtra.bipyramidWithAnEarlyWallLocally

/-- info: 'MinimalityExtra.bipyramidWithAnEarlyWallLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithAnEarlyWallLocally

example : MinimalityExtra.BipyramidWithViewInFrontOfVertexLocally := MinimalityExtra.bipyramidWithViewInFrontOfVertexLocally

/-- info: 'MinimalityExtra.bipyramidWithViewInFrontOfVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewInFrontOfVertexLocally

example : MinimalityExtra.BipyViewInFrontVertexHiddenFaceLocally := MinimalityExtra.bipyViewInFrontVertexHiddenFaceLocally

/-- info: 'MinimalityExtra.bipyViewInFrontVertexHiddenFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyViewInFrontVertexHiddenFaceLocally

example : MinimalityExtra.BipyPentagonShadowAlongApexEdgeLocally := MinimalityExtra.bipyPentagonShadowAlongApexEdgeLocally

example : MinimalityExtra.BipyPentagonAlongApexEdgeSignsLocally := MinimalityExtra.bipyPentagonAlongApexEdgeSignsLocally

/-- info: 'MinimalityExtra.bipyPentagonShadowAlongApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyPentagonShadowAlongApexEdgeLocally

/-- info: 'MinimalityExtra.bipyPentagonAlongApexEdgeSignsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyPentagonAlongApexEdgeSignsLocally

example : MinimalityExtra.BipyramidOutlineNextToApexEdge35Locally := MinimalityExtra.bipyramidOutlineNextToApexEdge35Locally

example : MinimalityExtra.BipyramidOutlineNextToApexEdge51Locally := MinimalityExtra.bipyramidOutlineNextToApexEdge51Locally

/-- info: 'MinimalityExtra.bipyramidOutlineNextToApexEdge35Locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidOutlineNextToApexEdge35Locally

/-- info: 'MinimalityExtra.bipyramidOutlineNextToApexEdge51Locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidOutlineNextToApexEdge51Locally

example : MinimalityExtra.BipyramidQuadrilateralAtRingEdgeLocally := MinimalityExtra.bipyramidQuadrilateralAtRingEdgeLocally

example : MinimalityExtra.BipyramidWithRingAndQuadrilateralLocally := MinimalityExtra.bipyramidWithRingAndQuadrilateralLocally

example : MinimalityExtra.BipyWithRingAndOutlineAtTwoApexesLocally := MinimalityExtra.bipyWithRingAndOutlineAtTwoApexesLocally

example : MinimalityExtra.BipyramidShortFourthCoordinateLocally := MinimalityExtra.bipyramidShortFourthCoordinateLocally

/-- info: 'MinimalityExtra.bipyramidQuadrilateralAtRingEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidQuadrilateralAtRingEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithRingAndQuadrilateralLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithRingAndQuadrilateralLocally

/-- info: 'MinimalityExtra.bipyWithRingAndOutlineAtTwoApexesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyWithRingAndOutlineAtTwoApexesLocally

/-- info: 'MinimalityExtra.bipyramidShortFourthCoordinateLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidShortFourthCoordinateLocally

example : MinimalityExtra.BipyramidRingRowsFromTheApices := MinimalityExtra.bipyramidRingRowsFromTheApices

example : MinimalityExtra.BipyramidStoppedWallRow := MinimalityExtra.bipyramidStoppedWallRow

example : MinimalityExtra.BipyramidWithAStoppedWallLocally := MinimalityExtra.bipyramidWithAStoppedWallLocally

/-- info: 'MinimalityExtra.bipyramidRingRowsFromTheApices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidRingRowsFromTheApices

/-- info: 'MinimalityExtra.bipyramidStoppedWallRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidStoppedWallRow

/-- info: 'MinimalityExtra.bipyramidWithAStoppedWallLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithAStoppedWallLocally

/-- info: 'MinimalityExtra.bipyramidStoppedWallOfGoodShapeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidStoppedWallOfGoodShapeLocally

/-- info: 'MinimalityExtra.StoppedWallShape.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.StoppedWallShape.ex_isLocallyRupert

/-- info: 'MinimalityExtra.bipyramidWithSweepThroughFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithSweepThroughFaceLocally

/-- info: 'MinimalityExtra.bipyramidWithShortEdgeTestLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithShortEdgeTestLocally

/-- info: 'MinimalityExtra.bipyramidWithSharperShortEdgeTestLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithSharperShortEdgeTestLocally

/-- info: 'MinimalityExtra.bipyramidOneLabelAndShapeBoundLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidOneLabelAndShapeBoundLocally

theorem MinimalityExtra.threeSlidesAlongABaseEdge : MinimalityExtra.ThreeSlidesAlongABaseEdge := by
  intro x q i j k ij jk ik hq hd P Q R X Z a bc l st y z A m h a0 st0 bc1 stbc al turn s0 s1 s2 s3 s4 cases
  have D : MinimalityExtra.ThreeSlides.Data x q i j k P Q R := ⟨ij, jk, ik, hq, hd, rfl, rfl, rfl, ⟨a0, st0, bc1, stbc, al, turn⟩, ⟨s0, s1, s2, s3, s4⟩⟩
  rcases cases with ⟨c1, c2, c3, c4, c5⟩ | ⟨c1, c2, c3, c4, c5⟩ | ⟨c1, c3, c4, c5, c6⟩ | ⟨c1, c2, c3, c4, c5, c6⟩ | ⟨c1, c2, c3, c4, c5, c6⟩
  · exact MinimalityExtra.ThreeSlides.case_A D c1 c2 c3 c4 c5
  · exact MinimalityExtra.ThreeSlides.case_B D c1 c2 c3 c4 c5
  · exact MinimalityExtra.ThreeSlides.case_C D c1 c3 c4 c5 c6
  · exact MinimalityExtra.ThreeSlides.case_B0 D c1 c2 c3 c4 c5 c6
  · exact MinimalityExtra.ThreeSlides.case_A0 D c1 c2 c3 c4 c5 c6

/-- info: 'MinimalityExtra.threeSlidesAlongABaseEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.threeSlidesAlongABaseEdge

theorem MinimalityExtra.twoComparisonsAtABaseEdge : MinimalityExtra.TwoComparisonsAtABaseEdge := by
  intro x q i j k ij jk ik hq hd P Q R X Z a bc l st y z m lam F h H a0 st0 bc1 stbc al turn s0 s1 s2 s3 s4 t0 faces l1 p0 z0 xz zq HZ cT cP
  have D : MinimalityExtra.ThreeSlides.Data x q i j k P Q R := ⟨ij, jk, ik, hq, hd, rfl, rfl, rfl, ⟨a0, st0, bc1, stbc, al, turn⟩, ⟨s0, s1, s2, s3, s4⟩⟩
  exact MinimalityExtra.TwoComparisons.two_comparisons D rfl rfl rfl rfl rfl t0 faces l1 p0 z0 xz zq HZ cT cP

/-- info: 'MinimalityExtra.twoComparisonsAtABaseEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoComparisonsAtABaseEdge

theorem MinimalityExtra.bipyramidFaceHiddenAlongApexEdgeLocally :
    MinimalityExtra.BipyramidFaceHiddenAlongApexEdgeLocally :=
  MinimalityExtra.hiddenFace_isLocallyRupert

/-- info: 'MinimalityExtra.bipyramidFaceHiddenAlongApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidFaceHiddenAlongApexEdgeLocally

theorem MinimalityExtra.bipyramidWithFourConstantRowsLocally : MinimalityExtra.BipyramidWithFourConstantRowsLocally := by
  intro x U V a b m i d f J c k s1 R H s0 n w I ν κ l pp τ c0 cx cD a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0' d0 iJ J1 es s10 n0 K hR last f1 f2 hI I0 hn
      hw hν hκ w0 h3 hS hF hl hpp hτ pp0 τ0 ω0 E1 h0 hx hD E2 E3 E4 A
  have W : MinimalityExtra.SweepThroughAFace.Core x U V a b m i d f J c k s1 R :=
    { toRing := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0', d0, iJ, J1⟩, es := es, K := K, hR := hR, last := last }
  exact MinimalityExtra.FourRows.linear_of_four_rows W s10 n0 hI I0 hn hw hν hκ w0 h3 f1 f2 hS hF hl hpp hτ pp0 τ0 ω0 E1 h0 hx hD E2 E3 E4 A

/-- info: 'MinimalityExtra.bipyramidWithFourConstantRowsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithFourConstantRowsLocally

theorem MinimalityExtra.bipyramidWithFiveConstantRowsLocally : MinimalityExtra.BipyramidWithFiveConstantRowsLocally := by
  intro x U V a b m i d f J c k s1 R H s0 n w I ν κ l N v pp τ σ lam c0 cx cD a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0' d0 iJ J1 es s10 n0 K hR last f1
      f2 hI I0 hn hw hν hκ w0 h3 hS hF f3 f4 l0 l1 l2 pp0 τ0 sig0 ω0 e1 e2 four h0 hx hD E1 E2 E3 E4 A
  have W : MinimalityExtra.SweepThroughAFace.Core x U V a b m i d f J c k s1 R :=
    { toRing := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0', d0, iJ, J1⟩, es := es, K := K, hR := hR, last := last }
  subst hn hw
  exact MinimalityExtra.FourRows.linear_of_rows W s10 n0 hI I0 hν hκ w0 h3 f1 f2 f3 f4 hS hF l0 l1 l2 pp0 τ0 sig0 ω0 e1 e2 four h0 hx hD E1 E2 E3 E4 A

/-- info: 'MinimalityExtra.bipyramidWithFiveConstantRowsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithFiveConstantRowsLocally

example : MinimalityExtra.BipyramidSideParallelToTwoFacesLocally :=
  MinimalityExtra.bipyramidSideParallelToTwoFacesLocally

/-- info: 'MinimalityExtra.bipyramidSideParallelToTwoFacesLocally'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidSideParallelToTwoFacesLocally

theorem MinimalityExtra.bipyramidWithViewsInFacePlaneLocally :
    MinimalityExtra.BipyramidWithViewsInFacePlaneLocally :=
  MinimalityExtra.viewsInAFacePlane_isLocallyRupert

/-- info: 'MinimalityExtra.bipyramidWithViewsInFacePlaneLocally'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithViewsInFacePlaneLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoMirrorLabelsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoMirrorLabelsLocally

/-- info: 'MinimalityExtra.bipyramidWithSmallCoeffAtApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithSmallCoeffAtApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidSideParallelToOneFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidSideParallelToOneFaceLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoParallelRingSidesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithTwoParallelRingSidesLocally

/-- info: 'MinimalityExtra.bipySideParToTwoFacesSmallCoeffsLocally' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipySideParToTwoFacesSmallCoeffsLocally

/-- info: 'MinimalityExtra.bipyramidRingAgainstQuadrilateralLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidRingAgainstQuadrilateralLocally

/-- info: 'MinimalityExtra.bipyramidWithRingRowAgainstQuadLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithRingRowAgainstQuadLocally

/-- info: 'MinimalityExtra.bipyramidRoomForTwoQuadrilateralsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidRoomForTwoQuadrilateralsLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoFarParallelFacesLocally' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithTwoFarParallelFacesLocally

/-- info: 'MinimalityExtra.bipyramidWithParallelFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidWithParallelFacesLocally

/-- info: 'MinimalityExtra.bipyViewPushedAlongApexDirectionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyViewPushedAlongApexDirectionLocally

/-- info: 'MinimalityExtra.bipyramidStrictViewPushedApexwardLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.bipyramidStrictViewPushedApexwardLocally

-- A bipyramid with five balanced vertices and two parallel faces.
theorem MinimalityExtra.bipyFiveBalancedVertsTwoParFacesLocally :
    MinimalityExtra.BipyFiveBalancedVertsTwoParFacesLocally :=
  fun _ _ _ hU hV bal n2 n3 n4 s3 s2 w par =>
    MinimalityExtra.ParallelFacesReduction.parallel_faces ⟨hU, hV, fun k => (bal k).1, fun k => (bal k).2⟩ n2 n3 n4 ⟨s3, s2⟩ w par

/-- info: 'MinimalityExtra.bipyFiveBalancedVertsTwoParFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyFiveBalancedVertsTwoParFacesLocally

-- A bipyramid with a selected label and `b J + c ≤ 1`.
theorem MinimalityExtra.bipyramidSelectedLabelAndSmallSumLocally :
    MinimalityExtra.BipyramidSelectedLabelAndSmallSumLocally :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 s01 s11 mb v1 K wide bal
      Jc bc high h4 =>
    MinimalityExtra.SelectedLabelSmall.selected_label_small_isLocallyRupert
      ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩ e1 e2 es s10 s01 s11 mb v1 K wide bal Jc bc high
      fun ⟨w, C⟩ => h4 ⟨w, Minimality.QuadOutline.outline4 C.u0 C.bp C.dp.symm C.dq C.bq.symm⟩

/-- info: 'MinimalityExtra.bipyramidSelectedLabelAndSmallSumLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidSelectedLabelAndSmallSumLocally

-- Two quadrilateral views of a bipyramid over a pentagon.
example : MinimalityExtra.BipyApicesAreAboveInViewsAlongRingEdge := MinimalityExtra.bipyApicesAreAboveInViewsAlongRingEdge

/-- info: 'MinimalityExtra.bipyApicesAreAboveInViewsAlongRingEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyApicesAreAboveInViewsAlongRingEdge

example : MinimalityExtra.BipyramidWithQuadViewInFacePlaneLocally := MinimalityExtra.bipyramidWithQuadViewInFacePlaneLocally

/-- info: 'MinimalityExtra.bipyramidWithQuadViewInFacePlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithQuadViewInFacePlaneLocally

example : MinimalityExtra.BipyramidViewTiltedFromRingEdgeLocally := MinimalityExtra.bipyramidViewTiltedFromRingEdgeLocally

/-- info: 'MinimalityExtra.bipyramidViewTiltedFromRingEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidViewTiltedFromRingEdgeLocally

-- A view of a bipyramid over a pentagon along the edge from a base vertex to the other apex.
theorem MinimalityExtra.bipyramidLabelAndEdgeToOtherApexLocally :
    MinimalityExtra.BipyramidLabelAndEdgeToOtherApexLocally := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 s01 s11 R1 mb v1 M1 F0 G0 bb mb' am u0Q K0 side
  have R : MinimalityExtra.StoppedWall.Ring x U V a b m i d f J c k :=
    { a0 := a0, a1 := a1, a2 := a2, a3 := a3, a4 := a4, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, hm := hm, hA := hA, hB := hB, c0 := c0, d0 := d0, iJ := iJ, J1 := J1 }
  obtain ⟨ha, hb, hm0, hk, hi, hdi, -, -⟩ := R.pos
  exact MinimalityExtra.EdgeToTheOtherApex.isLocallyRupert_of_shape R
    { a0 := ha, b0 := hb, m0 := hm0, i0 := hi, d0 := d0, c0 := c0, k0 := hk, iJ := iJ, J1 := J1, e1 := e1, e2 := e2, es := es, s10 := s10, s01 := s01,
      s11 := s11, R1 := R1, mb := mb, v1 := v1, di := hdi, M1 := M1, F0 := F0, G0 := G0, b1 := bb, mb' := mb', am := am, u0Q := u0Q, K0 := K0, side := side }

/-- info: 'MinimalityExtra.bipyramidLabelAndEdgeToOtherApexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidLabelAndEdgeToOtherApexLocally

-- A bipyramid over a pentagon with a label and without three quadrilateral outlines.
theorem MinimalityExtra.bipyLabelAndThreeMissingOutlinesLocally :
    MinimalityExtra.BipyLabelAndThreeMissingOutlinesLocally :=
  fun _ _ _ hU hV b0 b1 b2 n2 n3 n4 l0 l1 =>
    MinimalityExtra.LabelWithoutThreeQuadrilaterals.isLocallyRupert_of_label hU hV b0.1 b0.2 b1.1 b1.2 b2 n2 n3 n4 ⟨l0, l1⟩

/-- info: 'MinimalityExtra.bipyLabelAndThreeMissingOutlinesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyLabelAndThreeMissingOutlinesLocally

-- Three views that cancel, for a bipyramid over a pentagon.
theorem MinimalityExtra.bipyramidWithThreeViewsThatCancelLocally :
    MinimalityExtra.BipyramidWithThreeViewsThatCancelLocally := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es ha hb Jc s10 s01 s0' H1 mb v1 K u fim wide bal Zr h A
  have R : MinimalityExtra.StoppedWall.Ring x U V a b m i d f J c k :=
    { a0 := a0, a1 := a1, a2 := a2, a3 := a3, a4 := a4, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, hm := hm, hA := hA, hB := hB, c0 := c0, d0 := d0, iJ := iJ, J1 := J1 }
  exact MinimalityExtra.ThreeViews.isLocallyRupert_of_cancel (R.map A)
    ⟨⟨e1, e2, es, s10, mb, v1, K⟩, ha, u, fim, wide, bal, Jc, s01, s0', H1⟩ hb Zr h

/-- info: 'MinimalityExtra.bipyramidWithThreeViewsThatCancelLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithThreeViewsThatCancelLocally

-- Views of a bipyramid over a pentagon next to a quadrilateral view, tilted.
example : MinimalityExtra.BipyramidWithThreeTiltedViewsLocally := MinimalityExtra.bipyramidWithThreeTiltedViewsLocally

/-- info: 'MinimalityExtra.bipyramidWithThreeTiltedViewsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithThreeTiltedViewsLocally

example : MinimalityExtra.BipyramidWithTwoTiltedViewsLocally := MinimalityExtra.bipyramidWithTwoTiltedViewsLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoTiltedViewsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoTiltedViewsLocally

example : MinimalityExtra.BipyramidWithCrossingDiagonalsLocally := MinimalityExtra.bipyramidWithCrossingDiagonalsLocally

/-- info: 'MinimalityExtra.bipyramidWithCrossingDiagonalsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithCrossingDiagonalsLocally

-- Two quadrilateral views of a bipyramid over a pentagon on one line of views.
example : MinimalityExtra.BipyramidWithTwoViewsOnLineLocally := MinimalityExtra.bipyramidWithTwoViewsOnLineLocally

/-- info: 'MinimalityExtra.bipyramidWithTwoViewsOnLineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoViewsOnLineLocally

-- Three views that cancel, one of them far out.
example : MinimalityExtra.BipyramidWithViewBeyondBoundLocally := MinimalityExtra.bipyramidWithViewBeyondBoundLocally

/-- info: 'MinimalityExtra.bipyramidWithViewBeyondBoundLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewBeyondBoundLocally

-- One pentagonal view and three quadrilateral views of a bipyramid over a pentagon.
example : MinimalityExtra.BipyramidWithPentagonViewLocally := MinimalityExtra.bipyramidWithPentagonViewLocally

/-- info: 'MinimalityExtra.bipyramidWithPentagonViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithPentagonViewLocally

-- One pentagonal view and four quadrilateral ones.
example : MinimalityExtra.BipyramidWithSecondPentagonViewLocally := MinimalityExtra.bipyramidWithSecondPentagonViewLocally

/-- info: 'MinimalityExtra.bipyramidWithSecondPentagonViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithSecondPentagonViewLocally

-- One pentagonal view and three quadrilateral ones: a shorter cancellation without a tilt.
example : MinimalityExtra.BipyWithShortPentagonCancellationLocally := MinimalityExtra.bipyWithShortPentagonCancellationLocally

/-- info: 'MinimalityExtra.bipyWithShortPentagonCancellationLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyWithShortPentagonCancellationLocally

-- A bipyramid over a pentagon: two labels and one pentagonal view.
example : MinimalityExtra.BipyramidTwoLabelsAndViewBCDEQLocally := MinimalityExtra.bipyramidTwoLabelsAndViewBCDEQLocally

/-- info: 'MinimalityExtra.bipyramidTwoLabelsAndViewBCDEQLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoLabelsAndViewBCDEQLocally

-- The same with the other pentagonal view.
example : MinimalityExtra.BipyramidWithTwoLabelsAndViewQCDELocally := MinimalityExtra.bipyramidWithTwoLabelsAndViewQCDELocally

/-- info: 'MinimalityExtra.bipyramidWithTwoLabelsAndViewQCDELocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoLabelsAndViewQCDELocally

-- A bipyramid over a pentagon: two slopes along a face plane.
example : MinimalityExtra.BipyramidWithFacePlaneSlopeLocally := MinimalityExtra.bipyramidWithFacePlaneSlopeLocally

/-- info: 'MinimalityExtra.bipyramidWithFacePlaneSlopeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithFacePlaneSlopeLocally

-- The same with two outlines.
example : MinimalityExtra.BipyramidTwoSlopesAlongFacePlaneLocally := MinimalityExtra.bipyramidTwoSlopesAlongFacePlaneLocally

/-- info: 'MinimalityExtra.bipyramidTwoSlopesAlongFacePlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoSlopesAlongFacePlaneLocally

-- The heights along an apex edge and two views.
example : MinimalityExtra.BipyApexEdgeHeightsAndTwoViewsLocally := MinimalityExtra.bipyApexEdgeHeightsAndTwoViewsLocally

/-- info: 'MinimalityExtra.bipyApexEdgeHeightsAndTwoViewsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyApexEdgeHeightsAndTwoViewsLocally

-- A low ceiling at an apex edge.
example : MinimalityExtra.BipyramidWithLowCeilingAtApexEdgeLocally := MinimalityExtra.bipyramidWithLowCeilingAtApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithLowCeilingAtApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithLowCeilingAtApexEdgeLocally

-- The heights of both apex edges.
example : MinimalityExtra.BipyramidHeightsOfBothApexEdgesLocally := MinimalityExtra.bipyramidHeightsOfBothApexEdgesLocally

/-- info: 'MinimalityExtra.bipyramidHeightsOfBothApexEdgesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidHeightsOfBothApexEdgesLocally

-- A height at an apex edge and a view tilted from a ring edge.
example : MinimalityExtra.BipyramidApexEdgeHeightTiltedViewLocally := MinimalityExtra.bipyramidApexEdgeHeightTiltedViewLocally

/-- info: 'MinimalityExtra.bipyramidApexEdgeHeightTiltedViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidApexEdgeHeightTiltedViewLocally

-- A bounded apex edge.
example : MinimalityExtra.BipyramidWithBoundedApexEdgeLocally := MinimalityExtra.bipyramidWithBoundedApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithBoundedApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithBoundedApexEdgeLocally

-- The heights at both apex edges of one vertex.
example : MinimalityExtra.BipyHeightsAtBothApexEdgesVertexLocally := MinimalityExtra.bipyHeightsAtBothApexEdgesVertexLocally

/-- info: 'MinimalityExtra.bipyHeightsAtBothApexEdgesVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyHeightsAtBothApexEdgesVertexLocally

-- The same with `c + k = 1` allowed.
example : MinimalityExtra.BipyTwoApexEdgeHeightsFaceInViewLocally := MinimalityExtra.bipyTwoApexEdgeHeightsFaceInViewLocally

/-- info: 'MinimalityExtra.bipyTwoApexEdgeHeightsFaceInViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyTwoApexEdgeHeightsFaceInViewLocally

-- A bipyramid over a pentagon: A translated view.
example : MinimalityExtra.BipyramidWithTranslatedViewLocally := MinimalityExtra.bipyramidWithTranslatedViewLocally

/-- info: 'MinimalityExtra.bipyramidWithTranslatedViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTranslatedViewLocally

-- Two limit views and a square.
example : MinimalityExtra.BipyramidTwoLimitViewsAndSquareLocally := MinimalityExtra.bipyramidTwoLimitViewsAndSquareLocally

/-- info: 'MinimalityExtra.bipyramidTwoLimitViewsAndSquareLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoLimitViewsAndSquareLocally

-- A far view along an apex edge.
example : MinimalityExtra.BipyramidWithFarViewAlongApexEdgeLocally := MinimalityExtra.bipyramidWithFarViewAlongApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithFarViewAlongApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithFarViewAlongApexEdgeLocally

-- `BipyramidTwoViewsInPlaneOfFaceLocally`.
example : MinimalityExtra.BipyramidTwoViewsInPlaneOfFaceLocally := MinimalityExtra.bipyramidTwoViewsInPlaneOfFaceLocally

/-- info: 'MinimalityExtra.bipyramidTwoViewsInPlaneOfFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoViewsInPlaneOfFaceLocally

-- `BipyramidTwoViewsOfOneQuadOutlineLocally`.
example : MinimalityExtra.BipyramidTwoViewsOfOneQuadOutlineLocally := MinimalityExtra.bipyramidTwoViewsOfOneQuadOutlineLocally

/-- info: 'MinimalityExtra.bipyramidTwoViewsOfOneQuadOutlineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoViewsOfOneQuadOutlineLocally

-- `BipyramidHeightTestAtShortEdgeLocally`.
example : MinimalityExtra.BipyramidHeightTestAtShortEdgeLocally := MinimalityExtra.bipyramidHeightTestAtShortEdgeLocally

/-- info: 'MinimalityExtra.bipyramidHeightTestAtShortEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidHeightTestAtShortEdgeLocally

-- `BipyTwoHeightTestsViewAtShortEdgeLocally`.
example : MinimalityExtra.BipyTwoHeightTestsViewAtShortEdgeLocally := MinimalityExtra.bipyTwoHeightTestsViewAtShortEdgeLocally

/-- info: 'MinimalityExtra.bipyTwoHeightTestsViewAtShortEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyTwoHeightTestsViewAtShortEdgeLocally

-- `BipyOppositeParallelFacesWallViewLocally`.
example : MinimalityExtra.BipyOppositeParallelFacesWallViewLocally := MinimalityExtra.bipyOppositeParallelFacesWallViewLocally

/-- info: 'MinimalityExtra.bipyOppositeParallelFacesWallViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyOppositeParallelFacesWallViewLocally

-- `BipyWithRingVertexInPlaneOfApexesLocally`.
example : MinimalityExtra.BipyWithRingVertexInPlaneOfApexesLocally := MinimalityExtra.bipyWithRingVertexInPlaneOfApexesLocally

/-- info: 'MinimalityExtra.bipyWithRingVertexInPlaneOfApexesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyWithRingVertexInPlaneOfApexesLocally

-- `BipyTwoQuadOutlsNearlyFlatVertexLocally`.
example : MinimalityExtra.BipyTwoQuadOutlsNearlyFlatVertexLocally := MinimalityExtra.bipyTwoQuadOutlsNearlyFlatVertexLocally

/-- info: 'MinimalityExtra.bipyTwoQuadOutlsNearlyFlatVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyTwoQuadOutlsNearlyFlatVertexLocally

-- `BipyramidThreeQuadOutlinesNonnegLocally`.
example : MinimalityExtra.BipyramidThreeQuadOutlinesNonnegLocally := MinimalityExtra.bipyramidThreeQuadOutlinesNonnegLocally

/-- info: 'MinimalityExtra.bipyramidThreeQuadOutlinesNonnegLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidThreeQuadOutlinesNonnegLocally

-- `BipyramidTwoQuadViewsAtNearApexLocally`.
example : MinimalityExtra.BipyramidTwoQuadViewsAtNearApexLocally := MinimalityExtra.bipyramidTwoQuadViewsAtNearApexLocally

/-- info: 'MinimalityExtra.bipyramidTwoQuadViewsAtNearApexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidTwoQuadViewsAtNearApexLocally

-- `BipyPositivePolynomialAtApexEdgeLocally`.
example : MinimalityExtra.BipyPositivePolynomialAtApexEdgeLocally := MinimalityExtra.bipyPositivePolynomialAtApexEdgeLocally

/-- info: 'MinimalityExtra.bipyPositivePolynomialAtApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyPositivePolynomialAtApexEdgeLocally

-- `BipyTwoQuadraticBoundsAtApexEdgeLocally`.
example : MinimalityExtra.BipyTwoQuadraticBoundsAtApexEdgeLocally := MinimalityExtra.bipyTwoQuadraticBoundsAtApexEdgeLocally

/-- info: 'MinimalityExtra.bipyTwoQuadraticBoundsAtApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyTwoQuadraticBoundsAtApexEdgeLocally

-- `BipyNegativeQuadraticAtShortEdgeLocally`.
example : MinimalityExtra.BipyNegativeQuadraticAtShortEdgeLocally := MinimalityExtra.bipyNegativeQuadraticAtShortEdgeLocally

/-- info: 'MinimalityExtra.bipyNegativeQuadraticAtShortEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyNegativeQuadraticAtShortEdgeLocally

-- `BipyNoMetricShortEdgeFaceRowsLocally`.
example : MinimalityExtra.BipyNoMetricShortEdgeFaceRowsLocally := MinimalityExtra.bipyNoMetricShortEdgeFaceRowsLocally

/-- info: 'MinimalityExtra.bipyNoMetricShortEdgeFaceRowsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyNoMetricShortEdgeFaceRowsLocally

-- `BipyramidQuadraticBeyondBoundLocally`.
example : MinimalityExtra.BipyramidQuadraticBeyondBoundLocally := MinimalityExtra.bipyramidQuadraticBeyondBoundLocally

/-- info: 'MinimalityExtra.bipyramidQuadraticBeyondBoundLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidQuadraticBeyondBoundLocally

-- `BipyramidViewsInPlaneOfApexFaceLocally`.
example : MinimalityExtra.BipyramidViewsInPlaneOfApexFaceLocally := MinimalityExtra.bipyramidViewsInPlaneOfApexFaceLocally

/-- info: 'MinimalityExtra.bipyramidViewsInPlaneOfApexFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidViewsInPlaneOfApexFaceLocally

-- `BipyramidWithApexOnFarSideOfFaceLocally`.
example : MinimalityExtra.BipyramidWithApexOnFarSideOfFaceLocally := MinimalityExtra.bipyramidWithApexOnFarSideOfFaceLocally

/-- info: 'MinimalityExtra.bipyramidWithApexOnFarSideOfFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithApexOnFarSideOfFaceLocally

-- `BipyramidWithRingViewAndQuadViewLocally`.
example : MinimalityExtra.BipyramidWithRingViewAndQuadViewLocally := MinimalityExtra.bipyramidWithRingViewAndQuadViewLocally

/-- info: 'MinimalityExtra.bipyramidWithRingViewAndQuadViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithRingViewAndQuadViewLocally

-- `BipyramidRingViewAndLimitQuadViewLocally`.
example : MinimalityExtra.BipyramidRingViewAndLimitQuadViewLocally := MinimalityExtra.bipyramidRingViewAndLimitQuadViewLocally

/-- info: 'MinimalityExtra.bipyramidRingViewAndLimitQuadViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidRingViewAndLimitQuadViewLocally

-- `BipyramidVisibleFaceAtApexVertexLocally`.
example : MinimalityExtra.BipyramidVisibleFaceAtApexVertexLocally := MinimalityExtra.bipyramidVisibleFaceAtApexVertexLocally

/-- info: 'MinimalityExtra.bipyramidVisibleFaceAtApexVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidVisibleFaceAtApexVertexLocally

-- `BipyramidWithViewNextToRingVertexLocally`.
example : MinimalityExtra.BipyramidWithViewNextToRingVertexLocally := MinimalityExtra.bipyramidWithViewNextToRingVertexLocally

/-- info: 'MinimalityExtra.bipyramidWithViewNextToRingVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewNextToRingVertexLocally

-- `BipyramidWithViewNextToApexEdgeLocally`.
example : MinimalityExtra.BipyramidWithViewNextToApexEdgeLocally := MinimalityExtra.bipyramidWithViewNextToApexEdgeLocally

/-- info: 'MinimalityExtra.bipyramidWithViewNextToApexEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithViewNextToApexEdgeLocally

-- `BipyramidViewAlongTwoFacesAtApexLocally`.
example : MinimalityExtra.BipyramidViewAlongTwoFacesAtApexLocally := MinimalityExtra.bipyramidViewAlongTwoFacesAtApexLocally

/-- info: 'MinimalityExtra.bipyramidViewAlongTwoFacesAtApexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidViewAlongTwoFacesAtApexLocally

-- `BipyramidApexEdgeRingDiagonalLocally`.
example : MinimalityExtra.BipyramidApexEdgeRingDiagonalLocally := MinimalityExtra.bipyramidApexEdgeRingDiagonalLocally

/-- info: 'MinimalityExtra.bipyramidApexEdgeRingDiagonalLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidApexEdgeRingDiagonalLocally

-- `BipyramidRingDiagonalApexFacesLocally`.
example : MinimalityExtra.BipyramidRingDiagonalApexFacesLocally := MinimalityExtra.bipyramidRingDiagonalApexFacesLocally

/-- info: 'MinimalityExtra.bipyramidRingDiagonalApexFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidRingDiagonalApexFacesLocally

-- `BipyNarrowVertexAndTwoUnseenFacesLocally`.
example : MinimalityExtra.BipyNarrowVertexAndTwoUnseenFacesLocally := MinimalityExtra.bipyNarrowVertexAndTwoUnseenFacesLocally

/-- info: 'MinimalityExtra.bipyNarrowVertexAndTwoUnseenFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyNarrowVertexAndTwoUnseenFacesLocally

-- `BipyramidNumbersOutsideOneRegionLocally`.
example : MinimalityExtra.BipyramidNumbersOutsideOneRegionLocally :=
  MinimalityExtra.bipyramidNumbersOutsideOneRegionLocally

/-- info: 'MinimalityExtra.bipyramidNumbersOutsideOneRegionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidNumbersOutsideOneRegionLocally
