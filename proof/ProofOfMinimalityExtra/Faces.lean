module

public import MinimalityExtra
public import ProofOfMinimalityExtra.CappedOctahedron
public import ProofOfMinimalityExtra.Septopert
public import MinimalityExtra.AcuteBase
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.AcuteEdge
public import MinimalityExtra.AltitudeFeet
public import MinimalityExtra.AltitudeOrder
public import MinimalityExtra.AltitudeSigns
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.ApexEdgeView
public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.CapOrder
public import MinimalityExtra.CloseView
public import MinimalityExtra.CommonDepth
public import MinimalityExtra.CornerSlide
public import MinimalityExtra.CoveringFaces
public import MinimalityExtra.CoveringPair
public import MinimalityExtra.CrossingOnASegment
public import MinimalityExtra.EarlyWall
public import MinimalityExtra.EdgeQuadShadow
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.EdgeShadowOneFace
public import MinimalityExtra.EdgeShadowOneOver
public import MinimalityExtra.EdgeShadowSides
public import MinimalityExtra.EdgeShadowTree
public import MinimalityExtra.EdgeShadowTwoEdges
public import MinimalityExtra.EdgeShadowVertex
public import MinimalityExtra.EdgeSlab
public import MinimalityExtra.EdgeToTheCap
public import MinimalityExtra.EdgeVote
public import MinimalityExtra.EdgeWall
public import MinimalityExtra.ExchangedAxes
public import MinimalityExtra.FacePairWall
public import MinimalityExtra.FaceParallelToABaseEdge
public import MinimalityExtra.FacePlane
public import MinimalityExtra.FacesFromAbove
public import MinimalityExtra.FlatSolids
public import MinimalityExtra.FourWalls
public import MinimalityExtra.FreeCorners
public import MinimalityExtra.FrontFaceMarks
public import MinimalityExtra.Hinge
public import MinimalityExtra.HubEdge
public import MinimalityExtra.InFrontOfAVertex
public import MinimalityExtra.LargestRatio
public import MinimalityExtra.LevelCorner
public import MinimalityExtra.LevelPosition
public import MinimalityExtra.LevelTriangle
public import MinimalityExtra.LeverInAnyDirection
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.LinearDepth
public import MinimalityExtra.OneBalancedVertex
public import MinimalityExtra.OneWrongSign
public import MinimalityExtra.OneWrongSignCorners
public import MinimalityExtra.OneWrongSignRows
public import MinimalityExtra.OnlyLocal
public import MinimalityExtra.OuterFaceOrder
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.PerpendicularSide
public import MinimalityExtra.PlaneThroughTwoEdges
public import MinimalityExtra.PlaneView
public import MinimalityExtra.PlanesAtCap
public import MinimalityExtra.QuadrilateralTwoSides
public import MinimalityExtra.RightAngledTip
public import MinimalityExtra.RightAngledTipBounds
public import MinimalityExtra.RisingFaces
public import MinimalityExtra.ScreenAxis
public import MinimalityExtra.SegmentView
public import MinimalityExtra.SelfPolarApex
public import MinimalityExtra.SidePlane
public import MinimalityExtra.SidePlanes
public import MinimalityExtra.Slide
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.ThreeRightAngledCaps
public import MinimalityExtra.ThreeWalls
public import MinimalityExtra.TipBelow
public import MinimalityExtra.TipPiercing
public import MinimalityExtra.TouchingChords
public import MinimalityExtra.TricappedInterval
public import MinimalityExtra.TripleOfOutlines
public import MinimalityExtra.TwoFacesAtAPole
public import MinimalityExtra.TwoViewsAtAVertex
public import MinimalityExtra.TwoViewsOnALine
public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.ViewAlongAnApexEdge
public import MinimalityExtra.ViewFromVertex
public import MinimalityExtra.WallsInTheOtherOrder
public import MinimalityExtra.WidestPair
public import MinimalityExtra.WrongOrders
public import Rupert.LocallyRupert

/-!
# Proofs and axiom checks: local passages from faces and edges

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

namespace MinimalityExtra

/--
info: 'MinimalityExtra.acuteEdgeLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms acuteEdgeLemma

/--
info: 'MinimalityExtra.slideLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms slideLemma

/--
info: 'MinimalityExtra.slideLemmaTriangularWalls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms slideLemmaTriangularWalls

/--
info: 'MinimalityExtra.cornerSlideLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cornerSlideLemma

/--
info: 'MinimalityExtra.levelCornerSlideLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms levelCornerSlideLemma

end MinimalityExtra

/--
info: 'MinimalityExtra.acuteCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.acuteCornerLocally

/--
info: 'MinimalityExtra.triangularCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.triangularCornerLocally

/--
info: 'MinimalityExtra.hingeLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.hingeLocally

/--
info: 'MinimalityExtra.screenAxisLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.screenAxisLocally

/--
info: 'MinimalityExtra.faceAxisLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.faceAxisLocally

/--
info: 'MinimalityExtra.quadrilateralEdgeShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.quadrilateralEdgeShadowLocally

/--
info: 'MinimalityExtra.triangularEdgeShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.triangularEdgeShadowLocally

/--
info: 'MinimalityExtra.twoFacesWithAllVerticesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoFacesWithAllVerticesLocally

/--
info: 'MinimalityExtra.twoEdgesOfAFaceLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoEdgesOfAFaceLocally

/--
info: 'MinimalityExtra.twoFacesWithAllVerticesButOneLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoFacesWithAllVerticesButOneLocally

/--
info: 'MinimalityExtra.twoFacesWithACommonVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoFacesWithACommonVertexLocally

/--
info: 'MinimalityExtra.threeFacesWithAllVerticesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.threeFacesWithAllVerticesLocally

/--
info: 'MinimalityExtra.twoDisjointFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoDisjointFacesLocally

/--
info: 'MinimalityExtra.twoSidesOfQuadrilateralShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoSidesOfQuadrilateralShadowLocally

/--
info: 'MinimalityExtra.depthsLikeALinearFunctionLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.depthsLikeALinearFunctionLocally

/--
info: 'MinimalityExtra.edgeDepthsLikeLinearFunctionLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.edgeDepthsLikeLinearFunctionLocally

/--
info: 'MinimalityExtra.edgesRiseTogetherLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.edgesRiseTogetherLocally

/--
info: 'MinimalityExtra.smallAnglesWithAPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.smallAnglesWithAPlaneLocally

/--
info: 'MinimalityExtra.flatSolidLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.flatSolidLocally

/--
info: 'MinimalityExtra.twoParallelFacesAtAnAngleLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoParallelFacesAtAnAngleLocally

/--
info: 'MinimalityExtra.faceThatHidesTheRestLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.faceThatHidesTheRestLocally

/--
info: 'MinimalityExtra.freeViewOfSomeVerticesIsEnough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.freeViewOfSomeVerticesIsEnough

/--
info: 'MinimalityExtra.threeParallelFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.threeParallelFacesLocally

/--
info: 'MinimalityExtra.threeFacesWithSidesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.threeFacesWithSidesLocally

/--
info: 'MinimalityExtra.faceAndFarthestVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.faceAndFarthestVertexLocally

/--
info: 'MinimalityExtra.oneFaceWithNeighborsLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.oneFaceWithNeighborsLocally

/--
info: 'MinimalityExtra.oneFaceAndDegreeThreeLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.oneFaceAndDegreeThreeLocally

/--
info: 'MinimalityExtra.treeOfFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.treeOfFacesLocally

/--
info: 'MinimalityExtra.edgesAreSidesOfFaces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.edgesAreSidesOfFaces

/--
info: 'MinimalityExtra.planeViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.planeViewLocally

/--
info: 'MinimalityExtra.rightHubEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.rightHubEdgeLocally

/--
info: 'MinimalityExtra.faceSidePlanesMeetHasTriangularShadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.faceSidePlanesMeetHasTriangularShadow

/--
info: 'MinimalityExtra.capSidePlanesMeetHasTriangularShadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.capSidePlanesMeetHasTriangularShadow

/--
info: 'MinimalityExtra.capIsHidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.capIsHidden

/--
info: 'MinimalityExtra.nopertFaceSidePlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nopertFaceSidePlanes

/--
info: 'MinimalityExtra.nopertDegreeThreeVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nopertDegreeThreeVertex

/--
info: 'MinimalityExtra.newVertexInFreeZoneLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.newVertexInFreeZoneLocally

/--
info: 'MinimalityExtra.pushOutwardStaysOutOfFreeZone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.pushOutwardStaysOutOfFreeZone

/--
info: 'MinimalityExtra.widestPairLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.widestPairLocally

/--
info: 'MinimalityExtra.edgeWithTwoRisingFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.edgeWithTwoRisingFacesLocally

/--
info: 'MinimalityExtra.edgeWithQuadrilateralShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.edgeWithQuadrilateralShadowLocally

/--
info: 'MinimalityExtra.unimodalOutlineNextToViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.unimodalOutlineNextToViewLocally

/-- info: 'MinimalityExtra.planesAtCapMeetHasTriangularShadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.planesAtCapMeetHasTriangularShadow

/-- info: 'MinimalityExtra.chordsOnTwoSidesOfAPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.chordsOnTwoSidesOfAPlaneLocally

/-- info: 'MinimalityExtra.twoParallelFacesWithLargestRatioLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.twoParallelFacesWithLargestRatioLocally

/-- info: 'MinimalityExtra.genericParallelFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.genericParallelFacesLocally

/-- info: 'ApexEdgeView.fit_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ApexEdgeView.fit_trivial

/-- info: 'MinimalityExtra.endsOnTwoSidesOfAPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.endsOnTwoSidesOfAPlaneLocally

/-- info: 'MinimalityExtra.endsOnAPlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.endsOnAPlaneLocally

/-- info: 'MinimalityExtra.parallelTangentsAtCommonDepthLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelTangentsAtCommonDepthLocally

/-- info: 'MinimalityExtra.touchingChordsWithHiddenVerticesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.touchingChordsWithHiddenVerticesLocally

/-- info: 'MinimalityExtra.touchingChordsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.touchingChordsLocally

/-- info: 'MinimalityExtra.twoParallelFacesAtLargestRatioLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelFacesAtLargestRatioLocally

/-- info: 'MinimalityExtra.twoParallelFacesFromAboveLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelFacesFromAboveLocally

/-- info: 'MinimalityExtra.twoBridgesFromAboveLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoBridgesFromAboveLocally

/-- info: 'MinimalityExtra.edgeWithParallelSupportLineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeWithParallelSupportLineLocally

/-- info: 'MinimalityExtra.twoParallelFacesInLevelPositionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelFacesInLevelPositionLocally

/-- info: 'MinimalityExtra.twoParallelFacesNotLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelFacesNotLocallyRupert

-- Unimodal near the plane of a face; five radii of a bipyramid over a pentagon; two faces that contain all vertices.
/-- info: 'MinimalityExtra.unimodalOutlineReachesAFacePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.unimodalOutlineReachesAFacePlane

/-- info: 'MinimalityExtra.twoFacesAtAnObtuseAngleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoFacesAtAnObtuseAngleLocally

/-- info: 'MinimalityExtra.twoParallelFacesCommonEdgeNormalsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelFacesCommonEdgeNormalsLocally

/-- info: 'MinimalityExtra.valleyIffLowestOnFrontFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.valleyIffLowestOnFrontFaces

/-- info: 'MinimalityExtra.atMostOneValleyPerFrontFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.atMostOneValleyPerFrontFace

/-- info: 'MinimalityExtra.twoFacesSeenAlongOneOfThemLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoFacesSeenAlongOneOfThemLocally

/-- info: 'MinimalityExtra.wallForTwoFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.wallForTwoFacesLocally

/-- info: 'MinimalityExtra.levelSlopesForTwoFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelSlopesForTwoFacesLocally

/-- info: 'MinimalityExtra.unimodalOutlineForTwoFacesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.unimodalOutlineForTwoFacesLocally

/-- info: 'MinimalityExtra.twoFacesHoldAllVerticesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoFacesHoldAllVerticesLocally

/-- info: 'MinimalityExtra.twoDisjointFacesFarFromTheirLineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoDisjointFacesFarFromTheirLineLocally

/-- info: 'MinimalityExtra.twoDisjointFacesAtRightAngleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoDisjointFacesAtRightAngleLocally

/-- info: 'MinimalityExtra.leverAtAVertexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.leverAtAVertexLocally

/-- info: 'MinimalityExtra.selfPolarApexLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.selfPolarApexLocally

-- An axis parallel to the screen with at most two lowest and at most two highest vertices, and double normals.
theorem MinimalityExtra.edgeSlabLocally : MinimalityExtra.EdgeSlabLocally :=
  fun _ _ _ _ _ _ _ _ hflat hturn hlow htop =>
    Minimality.EdgeSlab.isLocallyRupert hflat hturn (fun v => Set.ext_iff.1 hlow v) fun v => Set.ext_iff.1 htop v

theorem MinimalityExtra.doubleNormalLocally : MinimalityExtra.DoubleNormalLocally :=
  fun _ _ _ _ _ p q _ hu hoff hlow htop hp hq hquad =>
    Minimality.EdgeSlab.isLocallyRupert_of_doubleNormal (n := q - p) (by rw [real_inner_comm]; exact hu) hoff
      (fun v => Set.ext_iff.1 hlow v) (fun v => Set.ext_iff.1 htop v) hp (by rwa [add_sub_cancel]) hquad

/-- info: 'MinimalityExtra.edgeSlabLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeSlabLocally

/-- info: 'MinimalityExtra.doubleNormalLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.doubleNormalLocally

-- The interval lemma, and an example of the type.
/-- info: 'Minimality.TricappedInterval.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedInterval.interval

/-- info: 'Minimality.TricappedInterval.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedInterval.folds

/-- info: 'Minimality.TricappedInterval.example30_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedInterval.example30_isLocallyRupert

-- The pentagon lemma for tetrahedra with three caps, and the difference of the scalar products.
/-- info: 'Minimality.TricappedInterval.caps_above_hub_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedInterval.caps_above_hub_closed

/-- info: 'Minimality.TricappedInterval.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedInterval.gap

/-- info: 'MinimalityExtra.leverInAnyDirectionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.leverInAnyDirectionLocally

/-- info: 'MinimalityExtra.edgeToTheCapLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeToTheCapLocally

-- Two faces at a pole: a quadrilateral and a pentagon.
/-- info: 'MinimalityExtra.twoFacesAtAPoleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoFacesAtAPoleLocally

/-- info: 'MinimalityExtra.twoFacesAtPoleWithIntervalLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoFacesAtPoleWithIntervalLocally

section PiercingPoints

open scoped RealInnerProductSpace

/-- The solid with the coordinates of the Septopert and right angles at the tip satisfies the hypotheses on the faces and on the normals, and the inequalities for the coordinates. -/
example : ∃ (q : Fin 3 → Fin 3 → ℝ) (t f g : Fin 3 → ℝ³), MinimalityExtra.TipPiercing.Solid MinimalityExtra.TipPiercing.example34 q t f g ∧ MinimalityExtra.TipPiercing.Pos MinimalityExtra.TipPiercing.example34 g ∧
    (∃ m, MinimalityExtra.IsOuterNormal MinimalityExtra.TipPiercing.example34 {3, 4, 5} m) ∧
    ∑ i, q i i / (∑ j, q i j - 1) ≤ 1 ∧ ∀ i j, i ≠ j → 1 ≤ q i i + q i j ∧ q i j / (∑ j, q i j - 1) ≤ 1 := by
  refine ⟨_, _, _, _, MinimalityExtra.TipPiercing.example_solid, MinimalityExtra.TipPiercing.example_pos, ⟨_, MinimalityExtra.TipPiercing.example_top⟩, ?_, fun i j hij => ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] at hij ⊢ <;> norm_num

end PiercingPoints

-- Right angles at the tip.
/-- info: 'MinimalityExtra.pointsOnThreeDiagonalsOfBoxLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pointsOnThreeDiagonalsOfBoxLocally

section CyclicTriangle

open scoped RealInnerProductSpace

/-- The Septopert satisfies the conditions of `PiercingSumOneGivesEqualHeights` for the faces and the piercing numbers. -/
example : ∃ t f g, MinimalityExtra.TipPiercing.Solid MinimalityExtra.TipPiercing.example34 (fun i j => if i = j then 2 / 7 else 11 / 14) t f g ∧
    ∑ i : Fin 3, (2 / 7 : ℝ) / (∑ j : Fin 3, (if i = j then 2 / 7 else 11 / 14) - 1) = 1 :=
  ⟨_, _, _, MinimalityExtra.TipPiercing.example_solid, by simp [Fin.sum_univ_three]; norm_num⟩

end CyclicTriangle

-- An edge decides where the angles of its two faces are.
/-- info: 'MinimalityExtra.edgeWithAQuadrilateralShadowOfANopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeWithAQuadrilateralShadowOfANopert

/-- info: 'MinimalityExtra.twoEdgesThatDisagreeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoEdgesThatDisagreeLocally

/-- The Septopert, with its tip at the origin. Along an edge at the tip the shadow is a quadrilateral, and `t` is negative. So the theorem demands angles of at least 90 degrees at the tip. They are right angles. -/
example : MinimalityExtra.HasQuadrilateralShadowAlong
    ({!₂[0, 0, 0], !₂[14, 0, 0], !₂[0, 14, 0], !₂[0, 0, 14], !₂[4, 11, 11], !₂[11, 4, 11], !₂[11, 11, 4]} : Finset ℝ³)
    !₂[0, 0, 0] !₂[14, 0, 0] !₂[0, 14, 0] !₂[0, 0, 14] !₂[4, 11, 11] (7 / 11) (-2 / 11) := by
  refine ⟨by simp, ?_, by norm_num, by norm_num, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4)), Fintype.linearIndependent_iff]
    intro g h
    have h0 := congrArg (fun v : ℝ³ => v 0) h
    have h1 := congrArg (fun v : ℝ³ => v 1) h
    have h2 := congrArg (fun v : ℝ³ => v 2) h
    simp [Fin.sum_univ_three, finSuccAboveEquiv] at h0 h1 h2
    intro i; fin_cases i <;> simp <;> assumption
  · ext i; fin_cases i <;> simp <;> norm_num
  · intro v hv n1 n2 n3 n4 n5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n1
    · exact absurd rfl n2
    · exact absurd rfl n3
    · exact absurd rfl n4
    · exact absurd rfl n5
    · refine ⟨-7 / 10, ?_⟩
      convert MinimalityExtra.mem_intrinsicInterior_four (c := !₂[0, 0, 0]) (p := !₂[0, 14, 0]) (q := !₂[4, 11, 11]) (r := !₂[0, 0, 14])
        (show (0 : ℝ) < 1 / 10 by norm_num) (show (0 : ℝ) < 1 / 20 by norm_num) (show (0 : ℝ) < 3 / 10 by norm_num) (show (0 : ℝ) < 11 / 20 by norm_num) (by norm_num) using 1
      ext i; fin_cases i <;> simp <;> norm_num
    · refine ⟨-7 / 10, ?_⟩
      convert MinimalityExtra.mem_intrinsicInterior_four (c := !₂[0, 0, 0]) (p := !₂[0, 14, 0]) (q := !₂[4, 11, 11]) (r := !₂[0, 0, 14])
        (show (0 : ℝ) < 1 / 10 by norm_num) (show (0 : ℝ) < 11 / 20 by norm_num) (show (0 : ℝ) < 3 / 10 by norm_num) (show (0 : ℝ) < 1 / 20 by norm_num) (by norm_num) using 1
      ext i; fin_cases i <;> simp <;> norm_num

/-- The SeptopertM18 satisfies the conditions of the last two theorems. -/
example : ¬ IsLocallyRupert (Finset.univ.image MinimalityExtra.RightAngledTipBounds.exampleM18) :=
  MinimalityExtra.RightAngledTipBounds.exampleM18_not_isLocallyRupert MinimalityExtra.rightSolidsAroundSeptM18AreNotLocally

open MinimalityExtra MinimalityExtra.RightAngledTipBounds in
open scoped RealInnerProductSpace in
/-- The SeptopertM18 satisfies all conditions of the three theorems: nine faces, positive products, and it is not locally Rupert. Its angles at the tip are right angles. In the first theorem, `r` can be any number from `0` to `17 / 86`. -/
example : (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleM18 t m) ∧
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal exampleM18 t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, exampleM18 i - exampleM18 6⟫) ∧
    ¬ IsLocallyRupert (Finset.univ.image exampleM18) ∧ ⟪exampleM18 0 - exampleM18 6, exampleM18 1 - exampleM18 6⟫ = 0 :=
  ⟨fun t ht => exampleM18_conditions.1 t (by simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto), exampleM18_conditions.2.1,
    exampleM18_not_isLocallyRupert rightSolidsAroundSeptM18AreNotLocally, exampleM18_conditions.2.2.1 0 1 (by decide)⟩

open MinimalityExtra.EdgeWall in
open scoped RealInnerProductSpace in
/-- A solid without symmetry (all 21 distances of its vertices are different) and with obtuse angles at the tip. `OppositeEdgesAtAcuteAngleLocally` says that it is locally Rupert. -/
example : (⟪ex 0 - ex 6, ex 1 - ex 6⟫ < 0 ∧ ⟪ex 0 - ex 6, ex 2 - ex 6⟫ < 0 ∧ ⟪ex 1 - ex 6, ex 2 - ex 6⟫ < 0) ∧ IsLocallyRupert (Finset.univ.image ex) :=
  ⟨ex_obtuse, ex_isLocallyRupert⟩

/-- A tip away from the axis of the six other vertices. -/
example : IsLocallyRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[3 / 10, 21 / 25, 21 / 25], !₂[21 / 25, 3 / 10, 21 / 25], !₂[21 / 25, 21 / 25, 3 / 10], !₂[1 / 10, 1 / 20, 1 / 5]} :=
  MinimalityExtra.everyTipBeyondTheEdgeWallLocally (3 / 10) (21 / 25) _ (by norm_num) (by norm_num) (by norm_num) (fun i => by fin_cases i <;> simp) (by simp; norm_num)

/-- The caps `(8,8,4)`, `(4,8,8)`, `(8,4,8)` on the tetrahedron with the corners `(0,0,0)`, `(9,6,6)`, `(6,9,6)`, `(6,6,9)`. -/
example : IsLocallyRupert (Finset.univ.image Minimality.TricappedInterval.exampleBoxes) :=
  Minimality.TricappedInterval.exampleBoxes_isLocallyRupert

/-- info: 'MinimalityExtra.Below.exampleView_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleView_isLocallyRupert

/-- info: 'MinimalityExtra.Below.exampleView_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleView_negative

/-- info: 'MinimalityExtra.Below.exampleSecond_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleSecond_isLocallyRupert

/-- info: 'MinimalityExtra.Below.two_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.two_signs

/-- info: 'MinimalityExtra.Below.exampleClose_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleClose_isLocallyRupert

/-- info: 'MinimalityExtra.Below.exampleClose_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleClose_negative

/-- info: 'MinimalityExtra.Below.exampleAltitude_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleAltitude_isLocallyRupert

/-- info: 'MinimalityExtra.Below.exampleBelow_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleBelow_isLocallyRupert

open scoped RealInnerProductSpace in
/-- A solid with an acute angle at the tip and a negative product of a normal. It satisfies the hypotheses on the faces and the coordinates, so it is locally Rupert. -/
example : (∃ m, MinimalityExtra.IsOuterNormal MinimalityExtra.TipPiercing.acuteTip {1, 3, 5} m ∧ ⟪m, MinimalityExtra.TipPiercing.acuteTip 2 - MinimalityExtra.TipPiercing.acuteTip 6⟫ < 0) ∧
    IsLocallyRupert (Finset.univ.image MinimalityExtra.TipPiercing.acuteTip) :=
  ⟨MinimalityExtra.TipPiercing.acuteTip_negative, by_contra fun hN => not_le.2 MinimalityExtra.TipPiercing.acuteTip_acute (MinimalityExtra.noAcuteAngleAtTipOfNotLocally _ _
    MinimalityExtra.TipPiercing.acuteTip_faces MinimalityExtra.TipPiercing.acuteTip_coordinates MinimalityExtra.TipPiercing.acuteTip_lt_one hN 0 1 (by decide))⟩

open scoped RealInnerProductSpace in
/-- The same for a solid that needs the second view. -/
example : (∃ m, MinimalityExtra.IsOuterNormal MinimalityExtra.TipPiercing.valleyTip {1, 3, 5} m ∧ ⟪m, MinimalityExtra.TipPiercing.valleyTip 0 - MinimalityExtra.TipPiercing.valleyTip 6⟫ < 0) ∧
    IsLocallyRupert (Finset.univ.image MinimalityExtra.TipPiercing.valleyTip) :=
  ⟨MinimalityExtra.TipPiercing.valleyTip_negative, by_contra fun hN => not_le.2 MinimalityExtra.TipPiercing.valleyTip_acute (MinimalityExtra.noAcuteAngleAtTipOfNotLocally _ _
    MinimalityExtra.TipPiercing.valleyTip_faces MinimalityExtra.TipPiercing.valleyTip_coordinates MinimalityExtra.TipPiercing.valleyTip_lt_one hN 0 1 (by decide))⟩

/-- info: 'MinimalityExtra.AcuteBase.old_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AcuteBase.old_base

/-- info: 'MinimalityExtra.AcuteBase.exampleObtuse_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AcuteBase.exampleObtuse_isLocallyRupert

/-- info: 'MinimalityExtra.AcuteBase.exampleObtuse_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AcuteBase.exampleObtuse_negative

open scoped RealInnerProductSpace in
/-- A solid with a negative product of a normal and an obtuse angle of the base. It satisfies the hypotheses on the faces and the coordinates, so it is locally Rupert. So it does not show that all hypotheses can hold with a negative product.
All hypotheses together hold for the SeptopertM18, with positive products: `MinimalityExtra.AcuteBase.exampleM18_conditions_below`. -/
example : (∃ m, MinimalityExtra.IsOuterNormal MinimalityExtra.AcuteBase.exampleObtuse {1, 3, 5} m ∧ ⟪m, MinimalityExtra.AcuteBase.exampleObtuse 2 - MinimalityExtra.AcuteBase.exampleObtuse 6⟫ < 0) ∧
    IsLocallyRupert (Finset.univ.image MinimalityExtra.AcuteBase.exampleObtuse) :=
  ⟨MinimalityExtra.AcuteBase.exampleObtuse_negative, MinimalityExtra.AcuteBase.exampleObtuse_isLocallyRupert⟩

/-- info: 'MinimalityExtra.TripleOfOutlines.faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TripleOfOutlines.faces

/-- info: 'MinimalityExtra.CrossingOnASegment.faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.CrossingOnASegment.faces

-- The plane through the apexes and one vertex of a pentagonal bipyramid makes small angles with four faces.
/-- info: 'MinimalityExtra.planeThroughTwoEdgesAtSmallAnglesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.planeThroughTwoEdgesAtSmallAnglesLocally

/-- info: 'MinimalityExtra.PlaneThroughTwoEdges.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PlaneThroughTwoEdges.ex_isLocallyRupert

/-- info: 'MinimalityExtra.AnglesOfABipyramid.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AnglesOfABipyramid.ex_isLocallyRupert

/-- info: 'MinimalityExtra.AnglesOfABipyramid.ex₂_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AnglesOfABipyramid.ex₂_isLocallyRupert

/-- info: 'MinimalityExtra.AnglesOfABipyramid.ex₃_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AnglesOfABipyramid.ex₃_isLocallyRupert

/-- info: 'Minimality.FaceParallelToABaseEdge.ex1_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FaceParallelToABaseEdge.ex1_isLocallyRupert

/-- info: 'Minimality.FaceParallelToABaseEdge.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.FaceParallelToABaseEdge.ex2_isLocallyRupert

/-- info: 'MinimalityExtra.WallsInTheOtherOrder.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.WallsInTheOtherOrder.ex_isLocallyRupert

/-- info: 'MinimalityExtra.PerpendicularSide.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PerpendicularSide.ex_isLocallyRupert

/-- info: 'MinimalityExtra.PerpendicularSide.ex'_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PerpendicularSide.ex'_isLocallyRupert

/-- info: 'MinimalityExtra.Below.exampleSigns_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.Below.exampleSigns_isLocallyRupert

/-- info: 'MinimalityExtra.ThreeWalls.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeWalls.ex_isLocallyRupert

/-- info: 'MinimalityExtra.AltitudeFeet.exampleCorners_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeet.exampleCorners_isLocallyRupert

/-- info: 'MinimalityExtra.AltitudeFeet.exampleCorners_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeet.exampleCorners_isLocallyRupert'

/-- info: 'MinimalityExtra.AltitudeFeet.exampleFeet_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeet.exampleFeet_isLocallyRupert

/-- info: 'MinimalityExtra.AltitudeFeet.exampleFeet_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeet.exampleFeet_isLocallyRupert'

/-- info: 'MinimalityExtra.FourWalls.Early.foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.Early.foot

/-- info: 'MinimalityExtra.FourWalls.three_walls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.three_walls

/-- info: 'MinimalityExtra.FourWalls.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.ex_isLocallyRupert

/-- info: 'MinimalityExtra.FourWalls.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.ex2_isLocallyRupert

/-- info: 'MinimalityExtra.FourWalls.ex3_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.ex3_isLocallyRupert

/-- info: 'MinimalityExtra.FourWalls.ex_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.ex_hidden

/-- info: 'MinimalityExtra.FourWalls.ex3_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.ex3_hidden

/-- info: 'MinimalityExtra.TwoViewsAtAVertex.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoViewsAtAVertex.ex_isLocallyRupert

/-- info: 'MinimalityExtra.ViewAlongAnApexEdge.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ViewAlongAnApexEdge.ex_isLocallyRupert

/-- info: 'MinimalityExtra.ViewAlongAnApexEdge.ex'_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ViewAlongAnApexEdge.ex'_isLocallyRupert

/-- info: 'MinimalityExtra.OneBalancedVertex.ex_isLocallyRupert''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneBalancedVertex.ex_isLocallyRupert''

/-- info: 'MinimalityExtra.WrongOrders.ex1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.WrongOrders.ex1

/-- info: 'MinimalityExtra.WrongOrders.ex3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.WrongOrders.ex3

/-- info: 'MinimalityExtra.WrongOrders.ex5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.WrongOrders.ex5

/-- info: 'MinimalityExtra.WrongOrders.exP_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.WrongOrders.exP_isLocallyRupert

/-- info: 'MinimalityExtra.EarlyWall.no_room_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EarlyWall.no_room_vectors

/-- info: 'MinimalityExtra.EarlyWall.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EarlyWall.compare

/-- info: 'MinimalityExtra.EarlyWall.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EarlyWall.ex_isLocallyRupert

/-- info: 'MinimalityExtra.EarlyWall.ex'_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EarlyWall.ex'_isLocallyRupert

/-- info: 'MinimalityExtra.EarlyWall.ex'_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EarlyWall.ex'_visible

/-- info: 'MinimalityExtra.FourWalls.Early.row_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.Early.row_side

/-- info: 'MinimalityExtra.InFrontOfAVertex.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.InFrontOfAVertex.identity

/-- info: 'MinimalityExtra.InFrontOfAVertex.no_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.InFrontOfAVertex.no_room

/-- info: 'MinimalityExtra.InFrontOfAVertex.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.InFrontOfAVertex.ex_isLocallyRupert

/-- info: 'MinimalityExtra.InFrontOfAVertex.ex'_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.InFrontOfAVertex.ex'_isLocallyRupert

/-- info: 'MinimalityExtra.PentagonAlongAnApexEdge.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonAlongAnApexEdge.ex_isLocallyRupert

/-- info: 'MinimalityExtra.PentagonAlongAnApexEdge.ex2_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonAlongAnApexEdge.ex2_isLocallyRupert

-- A solid with one normal that has a negative product, to which `oneSplit_edge` applies.
example : IsLocallyRupert (Finset.univ.image MinimalityExtra.OneWrongSign.example34) := MinimalityExtra.OneWrongSign.example34_isLocallyRupert

/-- info: 'MinimalityExtra.StoppedWall.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.StoppedWall.ex_isLocallyRupert

/-- info: 'MinimalityExtra.OneWrongSign.oneQuadrilateralExample_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneWrongSign.oneQuadrilateralExample_isLocallyRupert

/-- info: 'MinimalityExtra.OneWrongSign.oneQuadrilateralExample_isLocallyRupert_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneWrongSign.oneQuadrilateralExample_isLocallyRupert_second

/-- info: 'MinimalityExtra.OneWrongSign.tenRowsExample_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneWrongSign.tenRowsExample_isLocallyRupert

/-- info: 'MinimalityExtra.OneWrongSign.cornerExample_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneWrongSign.cornerExample_second

/-- info: 'MinimalityExtra.OneWrongSign.cornerExample_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneWrongSign.cornerExample_third

/-- info: 'ExchangedAxes.Example.isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ExchangedAxes.Example.isRupert

/-- info: 'MinimalityExtra.unimodalLevelTriangleLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.unimodalLevelTriangleLocally

/-- info: 'MinimalityExtra.levelTriangleAtMostFiveCornersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.levelTriangleAtMostFiveCornersLocally

-- The hypotheses of the two statements can hold together: the SeptopertM7 with right angles at the tip `x 6`.
open MinimalityExtra in
open scoped RealInnerProductSpace in
example : ∃ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) ∧
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) ∧ (∀ i l, i ≠ l → q i l < 1) ∧ ¬ IsLocallyRupert (Finset.univ.image x) := by
  let x : Fin 7 → ℝ³ := ![!₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[-2/7, -11/14, -11/14], !₂[-11/14, -2/7, -11/14], !₂[-11/14, -11/14, -2/7], 0]
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (v : ℝ), (∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) → ∃ m, IsOuterNormal x t m :=
    fun t n v h => ⟨n, fun i hi j => by rw [(h i).1 hi]; exact h j⟩
  refine ⟨x, !![2/7, 11/14, 11/14; 11/14, 2/7, 11/14; 11/14, 11/14, 2/7], ?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact face _ !₂[1, 0, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[0, 1, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[0, 0, 1] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[1, -1/2, -1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1/2, 1, -1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1/2, -1/2, 1] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1, -1/5, -1/5] (1) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1/5, -1, -1/5] (1) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1/5, -1/5, -1] (1) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact face _ !₂[-1, -1, -1] (13/7) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro i
    ext l
    fin_cases i <;> fin_cases l <;> simp [x, Fin.sum_univ_three] <;> norm_num
  · intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num
  · have S := solidsFacesParallelToAxisAreNotLocally.1 (11 / 14) (2 / 7) 0 solidsFacesParallelToAxisAreNotLocally.2
    have e : x = (![0, !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[2 * 0 * (11 / 14) - 2 / 7, 0 * (11 / 14) + 0 * (2 / 7) - 11 / 14, 0 * (11 / 14) + 0 * (2 / 7) - 11 / 14],
        !₂[0 * (11 / 14) + 0 * (2 / 7) - 11 / 14, 2 * 0 * (11 / 14) - 2 / 7, 0 * (11 / 14) + 0 * (2 / 7) - 11 / 14],
        !₂[0 * (11 / 14) + 0 * (2 / 7) - 11 / 14, 0 * (11 / 14) + 0 * (2 / 7) - 11 / 14, 2 * 0 * (11 / 14) - 2 / 7]] : Fin 7 → ℝ³) ∘ ![1, 2, 3, 4, 5, 6, 0] := by
      funext i
      fin_cases i <;> ext l <;> fin_cases l <;> norm_num [x]
    have σ : Function.Surjective (![1, 2, 3, 4, 5, 6, 0] : Fin 7 → Fin 7) := by decide
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective σ]
    exact S

-- The hypotheses of `BipyramidWithThreeViewsThatCancelLocally` can hold together, with `δ < 0`.
open MinimalityExtra in
open scoped RealInnerProductSpace in
example : ∃ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) ∧ IsOuterNormal x {1, 2, 5} (U 1) ∧ IsOuterNormal x {2, 3, 5} (U 2) ∧ IsOuterNormal x {3, 4, 5} (U 3) ∧ IsOuterNormal x {0, 4, 5} (U 4) ∧
    IsOuterNormal x {0, 1, 6} (V 0) ∧ IsOuterNormal x {1, 2, 6} (V 1) ∧ IsOuterNormal x {2, 3, 6} (V 2) ∧ IsOuterNormal x {3, 4, 6} (V 3) ∧ IsOuterNormal x {0, 4, 6} (V 4) ∧
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧ x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧ 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧
    1 < a ∧ 1 < b ∧ 1 ≤ J + c ∧ 0 < s1 ∧ s1 < s0 ∧ s0 < 1 ∧ H < 1 ∧ b * s1 < m ∧ 1 - f - i * (a - m) < (i * b - d) * s1 ∧
    0 < b * (1 - i) - d * (a - 1) ∧ f * (a - 1) < m * (1 - i) ∧ i * m ≤ f ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ m ≤ b * s0 - H ∧
    J + k + c * ((m - a + 1) / b) - 1 < 0 := by
  let x : Fin 7 → ℝ³ := ![!₂[1/2, 1, 1/4], !₂[1/4, -1/4, 5/4], !₂[2/5, -21/10, 11/10], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (v : ℝ), (∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) → IsOuterNormal x t n :=
    fun t n v h i hi j => by rw [(h i).1 hi]; exact h j
  refine ⟨x, ![!₂[21/16, 7/16, 7/8], !₂[47/20, 3/40, 57/40], !₂[0, -11/10, -21/10], !₂[0, 0, -1], !₂[1/4, 1/4, -1/2]], ![!₂[-1/16, 5/16, 3/8], !₂[-1/2, -3/40, 17/40], !₂[-21/10, -2/5, 0], !₂[-1, 0, 0], !₂[-1/4, 1/2, 1/2]],
    5/2, 21/4, 11/4, 1/4, 1/4, 5/4, 1/2, 1, 1/4, -1/6, 5/6, 1/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact face _ !₂[21/16, 7/16, 7/8] (21/16) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[47/20, 3/40, 57/40] (47/20) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, -11/10, -21/10] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, 0, -1] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[1/4, 1/4, -1/2] (1/4) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1/16, 5/16, 3/8] (3/8) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1/2, -3/40, 17/40] (17/40) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-21/10, -2/5, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1, 0, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[-1/4, 1/2, 1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  all_goals
    ext l
    fin_cases l <;> simp [x] <;> norm_num

-- The hypotheses of `BipyramidWithThreeViewsThatCancelLocally` can hold together, with `δ = 0`.
open MinimalityExtra in
open scoped RealInnerProductSpace in
example : ∃ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) ∧ IsOuterNormal x {1, 2, 5} (U 1) ∧ IsOuterNormal x {2, 3, 5} (U 2) ∧ IsOuterNormal x {3, 4, 5} (U 3) ∧ IsOuterNormal x {0, 4, 5} (U 4) ∧
    IsOuterNormal x {0, 1, 6} (V 0) ∧ IsOuterNormal x {1, 2, 6} (V 1) ∧ IsOuterNormal x {2, 3, 6} (V 2) ∧ IsOuterNormal x {3, 4, 6} (V 3) ∧ IsOuterNormal x {0, 4, 6} (V 4) ∧
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧ x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧ 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧
    1 < a ∧ 1 < b ∧ 1 ≤ J + c ∧ 0 < s1 ∧ s1 < s0 ∧ s0 < 1 ∧ H < 1 ∧ b * s1 < m ∧ 1 - f - i * (a - m) < (i * b - d) * s1 ∧
    0 < b * (1 - i) - d * (a - 1) ∧ f * (a - 1) < m * (1 - i) ∧ i * m ≤ f ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ m ≤ b * s0 - H ∧
    J + k + c * ((m - a + 1) / b) - 1 = 0 := by
  let x : Fin 7 → ℝ³ := ![!₂[1/2, 3/2, 1/6], !₂[1/4, -1/4, 5/4], !₂[1/3, -9/4, 7/6], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (v : ℝ), (∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) → IsOuterNormal x t n :=
    fun t n v h i hi j => by rw [(h i).1 hi]; exact h j
  refine ⟨x, ![!₂[23/12, 1/2, 5/4], !₂[121/48, 1/24, 73/48], !₂[0, -7/6, -9/4], !₂[0, 0, -1], !₂[1/6, 1/6, -1]], ![!₂[-1/6, 1/3, 1/2], !₂[-25/48, -1/24, 23/48], !₂[-9/4, -1/3, 0], !₂[-1, 0, 0], !₂[-2/3, 1/2, 1/2]],
    3, 27/4, 7/2, 1/4, 1/4, 5/4, 1/2, 3/2, 1/6, -1/3, 2/3, 2/5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact face _ !₂[23/12, 1/2, 5/4] (23/12) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[121/48, 1/24, 73/48] (121/48) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, -7/6, -9/4] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, 0, -1] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[1/6, 1/6, -1] (1/6) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1/6, 1/3, 1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-25/48, -1/24, 23/48] (23/48) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-9/4, -1/3, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1, 0, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[-2/3, 1/2, 1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  all_goals
    ext l
    fin_cases l <;> simp [x] <;> norm_num

-- The hypotheses of `BipyramidWithThreeViewsThatCancelLocally` can hold together, with `δ > 0`.
open MinimalityExtra in
open scoped RealInnerProductSpace in
example : ∃ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) ∧ IsOuterNormal x {1, 2, 5} (U 1) ∧ IsOuterNormal x {2, 3, 5} (U 2) ∧ IsOuterNormal x {3, 4, 5} (U 3) ∧ IsOuterNormal x {0, 4, 5} (U 4) ∧
    IsOuterNormal x {0, 1, 6} (V 0) ∧ IsOuterNormal x {1, 2, 6} (V 1) ∧ IsOuterNormal x {2, 3, 6} (V 2) ∧ IsOuterNormal x {3, 4, 6} (V 3) ∧ IsOuterNormal x {0, 4, 6} (V 4) ∧
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧ x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧ 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧
    1 < a ∧ 1 < b ∧ 1 ≤ J + c ∧ 0 < s1 ∧ s1 < s0 ∧ s0 < 1 ∧ H < 1 ∧ b * s1 < m ∧ 1 - f - i * (a - m) < (i * b - d) * s1 ∧
    0 < b * (1 - i) - d * (a - 1) ∧ f * (a - 1) < m * (1 - i) ∧ i * m ≤ f ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ m ≤ b * s0 - H ∧
    0 < J + k + c * ((m - a + 1) / b) - 1 ∧ a * f < m ∧
    d * (1 - J) * (b * (s0 - s1) + 1 - H) * (b - a * d) < b * c * (1 - i) * (s1 * (b - a * d) - (1 - a * i + (m - a * f))) := by
  let x : Fin 7 → ℝ³ := ![!₂[1/2, 1, 1/4], !₂[1/4, -1/4, 5/4], !₂[1/2, -3, 7/4], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (v : ℝ), (∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) → IsOuterNormal x t n :=
    fun t n v h i hi j => by rw [(h i).1 hi]; exact h j
  refine ⟨x, ![!₂[21/16, 7/16, 7/8], !₂[53/16, 11/16, 17/8], !₂[0, -7/4, -3], !₂[0, 0, -1], !₂[1/4, 1/4, -1/2]], ![!₂[-1/16, 5/16, 3/8], !₂[-9/16, 1/16, 5/8], !₂[-3, -1/2, 0], !₂[-1, 0, 0], !₂[-1/4, 1/2, 1/2]],
    2, 6, 7/2, 1/4, 1/4, 5/4, 1/2, 1, 1/4, -1/6, 5/6, 1/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact face _ !₂[21/16, 7/16, 7/8] (21/16) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[53/16, 11/16, 17/8] (53/16) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, -7/4, -3] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[0, 0, -1] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[1/4, 1/4, -1/2] (1/4) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1/16, 5/16, 3/8] (3/8) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-9/16, 1/16, 5/8] (5/8) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-3, -1/2, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact face _ !₂[-1, 0, 0] (0) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three]
  · exact face _ !₂[-1/4, 1/2, 1/2] (1/2) fun j => by fin_cases j <;> simp +decide [x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  all_goals
    ext l
    fin_cases l <;> simp [x] <;> norm_num

/-- info: 'MinimalityExtra.bipyramidWithTwoViewsOnLineLocally_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.bipyramidWithTwoViewsOnLineLocally_of_nonneg
