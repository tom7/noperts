module

public import MinimalityExtra
public import Minimality.OctaTools
public import Minimality.Tilt
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.AltitudeWall
public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.BipyramidWithAPlaneQuadrilateralOutline
public import MinimalityExtra.CentersOfABipyramid
public import MinimalityExtra.ChordWallsMirror
public import MinimalityExtra.CrossingOnASegment
public import MinimalityExtra.EdgeMeetsPlane
public import MinimalityExtra.EdgePerpendicular
public import MinimalityExtra.FiveWrongOrdersExamples
public import MinimalityExtra.FoldedRoof
public import MinimalityExtra.FreePentagon
public import MinimalityExtra.HexagonContactLine
public import MinimalityExtra.HexagonMotionAtLimitViews
public import MinimalityExtra.HexagonParallelSides
public import MinimalityExtra.LevelLine
public import MinimalityExtra.LevelOnAPath
public import MinimalityExtra.LevelSide
public import MinimalityExtra.LevelSideConverging
public import MinimalityExtra.LevelSideInAFacePlane
public import MinimalityExtra.LevelWideAngle
public import MinimalityExtra.LeverAlongAnEdge
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.MirrorTip
public import MinimalityExtra.OneBalancedVertex
public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.OutlineSeparation
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.PentagonLevelSide
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.PerpendicularChords
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.QuadrilateralShadow
public import MinimalityExtra.ReciprocalViews
public import MinimalityExtra.RoofTiltedBack
public import MinimalityExtra.ShadowLevelChord
public import MinimalityExtra.SlidingSides
public import MinimalityExtra.ThreeLargeFirstPiece
public import MinimalityExtra.ThreeViewsOfQuadrilaterals
public import MinimalityExtra.TiltedRoof
public import MinimalityExtra.TiltedRoofCorner
public import MinimalityExtra.TipGoesDown
public import MinimalityExtra.TricappedInwardMotion
public import MinimalityExtra.TricappedNoperts
public import MinimalityExtra.TricappedShearAndRotation
public import MinimalityExtra.TricappedWideAngle
public import MinimalityExtra.TripleOfOutlines
public import MinimalityExtra.TurningBlock
public import MinimalityExtra.TwoRowStar

/-!
# Proofs and axiom checks: local passages read off the outline

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.quadrilateralShadowAlternates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.quadrilateralShadowAlternates

/--
info: 'MinimalityExtra.quadrilateralShadowWithTwoSides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.quadrilateralShadowWithTwoSides

/--
info: 'MinimalityExtra.quadrilateralCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.quadrilateralCornerLocally

/--
info: 'MinimalityExtra.levelLineLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.levelLineLocally

/--
info: 'MinimalityExtra.levelLineOfRimLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.levelLineOfRimLocally

/--
info: 'MinimalityExtra.fiveSidedShadowWithSlidingSidesIsFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.fiveSidedShadowWithSlidingSidesIsFree

/--
info: 'MinimalityExtra.slidingSidesNextToAViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.slidingSidesNextToAViewLocally

/--
info: 'MinimalityExtra.shadowWithSlidingSidesIsFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.shadowWithSlidingSidesIsFree

/--
info: 'MinimalityExtra.anySlidingSidesNextToViewLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.anySlidingSidesNextToViewLocally

/--
info: 'MinimalityExtra.viewWithStationaryAreaIsNotFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.viewWithStationaryAreaIsNotFree

/--
info: 'MinimalityExtra.zigzagShadowIsNotFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.zigzagShadowIsNotFree

/--
info: 'MinimalityExtra.slidingSideWithVerticesOverItLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.slidingSideWithVerticesOverItLocally

-- A level side of the shadow, and the view along an altitude of a face.
/--
info: 'MinimalityExtra.quadrilateralShadowWithLevelSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.quadrilateralShadowWithLevelSideLocally

/--
info: 'MinimalityExtra.altitudeViewQuadrilateralShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.altitudeViewQuadrilateralShadowLocally

/--
info: 'MinimalityExtra.levelSideWithHigherNeighborLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.levelSideWithHigherNeighborLocally

/-- info: 'MinimalityExtra.degreeThreeTipQuadrilateralLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.degreeThreeTipQuadrilateralLocally

/-- info: 'MinimalityExtra.isRupert_of_perpendicular_shadow_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_perpendicular_shadow_chords

/-- info: 'MinimalityExtra.isRupert_of_perpendicular_chords_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_perpendicular_chords_poly

/-- info: 'MinimalityExtra.pentagonWithLevelSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonWithLevelSideLocally

/-- info: 'MinimalityExtra.shadowWithLevelChordLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.shadowWithLevelChordLocally

/-- info: 'MinimalityExtra.quadrilateralOutlineAlternates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.quadrilateralOutlineAlternates

/-- info: 'MinimalityExtra.oppositeQuadrantsAtDiagonalLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oppositeQuadrantsAtDiagonalLocally

/-- info: 'MinimalityExtra.pentagonLevelSideAndAcuteAnglesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonLevelSideAndAcuteAnglesLocally

-- Two chords perpendicular to the plane of three other points.
theorem MinimalityExtra.chordsPerpendicularToPentagonLocally :
    MinimalityExtra.ChordsPerpendicularToPentagonLocally :=
  MinimalityExtra.ChordWalls.isLocallyRupert_of_perpendicular_chords

theorem MinimalityExtra.pentagonWithEqualChordsLocally :
    MinimalityExtra.PentagonWithEqualChordsLocally :=
  MinimalityExtra.ChordWalls.isLocallyRupert_of_nested_chords

/-- info: 'MinimalityExtra.chordsPerpendicularToPentagonLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.chordsPerpendicularToPentagonLocally

/-- info: 'MinimalityExtra.pentagonWithEqualChordsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonWithEqualChordsLocally

-- Half a turn of the outline in a block of deep corners; two disjoint faces that contain all vertices.
/-- info: 'MinimalityExtra.turningBlockLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.turningBlockLocally

-- Two chords perpendicular to a plane, seen along a line of the plane.
theorem MinimalityExtra.highChordLocally : MinimalityExtra.HighChordLocally :=
  fun _ _ _ _ _ _ _ _ _ _ hn he hf hef hen hfn hb₁ hb₂ ha₁ ha₂ hA hF hkF hkA hl =>
    MinimalityExtra.AltitudeWall.isLocallyRupert_of_high_chord
      ⟨hn, he, hf, hef, hen, hfn, hb₁, hb₂, ha₁, ha₂, hA, hF, hkA, hkF⟩ fun q hq => Or.inl (hl q hq)

theorem MinimalityExtra.altitudeWallLocally : MinimalityExtra.AltitudeWallLocally := by
  intro F B A Y n f e b a h d hh hd hn he hf hef hen hfn hb ha hA hF hkF hkA hY hmax hc
  simp only [hh, hd] at hkF hkA hmax hc
  exact MinimalityExtra.AltitudeWall.isLocallyRupert_of_altitudes
    ⟨hn, he, hf, hef, hen, hfn, hb, hb, ha, ha, hA, hF, hkA, hkF⟩ hY hmax hc

/-- info: 'MinimalityExtra.highChordLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.highChordLocally

/-- info: 'MinimalityExtra.altitudeWallLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.altitudeWallLocally

-- A pentagon as the outline: four paths, and a condition on the shape at a vertex of degree 5.
/-- info: 'MinimalityExtra.pentagonWithTriangleInFrontLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonWithTriangleInFrontLocally

-- What a pentagonal outline tells about the heights of its corners.
/-- info: 'MinimalityExtra.pentagonalOutlineInequalities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonalOutlineInequalities

-- Every pentagonal outline with corners that are not coplanar has the numbering that this needs.
/-- info: 'MinimalityExtra.pentagonalOutlineHasNumbering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonalOutlineHasNumbering

-- Coplanar corners of the outline, for any number of corners.
/-- info: 'MinimalityExtra.flatOutlineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.flatOutlineLocally

-- A level side of the shadow with a wide angle.
/-- info: 'MinimalityExtra.levelSideWithWideAngleIsFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelSideWithWideAngleIsFree

/-- info: 'MinimalityExtra.levelSideBetweenParallelSidesIsFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelSideBetweenParallelSidesIsFree

-- A level side of the shadow whose neighbors come together.
/-- info: 'MinimalityExtra.levelSideWithConvergingNeighborsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelSideWithConvergingNeighborsLocally

-- Two chords perpendicular to a pentagon: open sides, or an obtuse corner.
theorem MinimalityExtra.chordsAtOpenSidesLocally : MinimalityExtra.ChordsAtOpenSidesLocally :=
  MinimalityExtra.MirrorTip.isLocallyRupert_of_open_sides

theorem MinimalityExtra.chordsAtAnObtuseCornerLocally : MinimalityExtra.ChordsAtAnObtuseCornerLocally :=
  MinimalityExtra.MirrorTip.isLocallyRupert_of_obtuse_corner

/-- info: 'MinimalityExtra.chordsAtOpenSidesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.chordsAtOpenSidesLocally

/-- info: 'MinimalityExtra.chordsAtAnObtuseCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.chordsAtAnObtuseCornerLocally

-- A lever along an edge, and folded roofs.
/-- info: 'MinimalityExtra.leverAlongAnEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.leverAlongAnEdgeLocally

/-- info: 'MinimalityExtra.foldedRoofLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.foldedRoofLocally

/-- info: 'MinimalityExtra.tiltedRoofLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tiltedRoofLocally

-- Two views that talk back to each other, and the middle pair of a capped octahedron.
/-- info: 'MinimalityExtra.viewsWithoutMetricLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.viewsWithoutMetricLocally

/-- info: 'MinimalityExtra.reciprocalViewsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.reciprocalViewsLocally

/-- info: 'MinimalityExtra.middlePairLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.middlePairLocally

/-- info: 'MinimalityExtra.cyclic_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cyclic_isLocallyRupert

theorem MinimalityExtra.freePentagonLocally : MinimalityExtra.FreePentagonLocally := by
  intro V u r hr ho y0 y1 y2 z0 z1 z2 z3 hB
  have e : ∀ x y : ℝ³, MinimalityExtra.det3 x y u = Minimality.det3 x y u := fun x y => by simp only [MinimalityExtra.det3, Minimality.det3_expand]
  simp only [e] at ho y0 y1 y2
  exact (Minimality.FreePentagon.hasInwardMotion_of_pentagon (hr 0) (hr 1) (hr 2) (hr 3) (hr 4) (ho 0) (ho 1) (ho 2) (ho 3) (ho 4) y0 y1 y2 z0 z1 z2 z3 hB).isLocallyRupert

/-- info: 'MinimalityExtra.freePentagonLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.freePentagonLocally

-- Roofs that are tilted against the fold.
/-- info: 'MinimalityExtra.twoSlopesOfAPentagonGiveAThird' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoSlopesOfAPentagonGiveAThird

/-- info: 'MinimalityExtra.tiltedBackRoofLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tiltedBackRoofLocally

-- Two corners that become level on a path of views, and roofs with a small tilt.
/-- info: 'MinimalityExtra.twoCornersBecomeLevelOnAPathOfViews' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoCornersBecomeLevelOnAPathOfViews

/-- info: 'MinimalityExtra.pentagonOrQuadrilateralOnAPathOfViews' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonOrQuadrilateralOnAPathOfViews

/-- info: 'MinimalityExtra.roofWithSmallTiltLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.roofWithSmallTiltLocally

/-- info: 'MinimalityExtra.nearlyFlatTiltedRoofLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nearlyFlatTiltedRoofLocally

-- One edge of a solid and one more view.
/-- info: 'MinimalityExtra.quadrilateralAtAnEdgeIsPerpendicular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.quadrilateralAtAnEdgeIsPerpendicular

/-- info: 'MinimalityExtra.quadrilateralAtEdgeWithRowLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.quadrilateralAtEdgeWithRowLocally

example : MinimalityExtra.EdgeThroughPlaneOfItsShadowLocally := MinimalityExtra.edgeThroughPlaneOfItsShadowLocally

example : MinimalityExtra.EdgeThroughPlaneItsShadowByDeterminants := MinimalityExtra.edgeThroughPlaneItsShadowByDeterminants

/-- info: 'MinimalityExtra.edgeThroughPlaneOfItsShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeThroughPlaneOfItsShadowLocally

/-- info: 'MinimalityExtra.edgeThroughPlaneItsShadowByDeterminants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeThroughPlaneItsShadowByDeterminants

/-- info: 'MinimalityExtra.pentagonAtAnEdgeLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonAtAnEdgeLocally

/-- info: 'MinimalityExtra.pentagonAtAnEdgeWithARowLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonAtAnEdgeWithARowLocally

-- Two outlines whose turns are opposite: a test that is the same for all linear images of the solid.
/-- info: 'MinimalityExtra.consecutiveCornersOfAnOutline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.consecutiveCornersOfAnOutline

/-- info: 'MinimalityExtra.twoOutlinesWithOppositeTurnsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoOutlinesWithOppositeTurnsLocally

-- Three outlines whose turns are balanced: a test that is the same for all linear images of the solid.
/-- info: 'MinimalityExtra.severalOutlinesWithBalancedTurnsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.severalOutlinesWithBalancedTurnsLocally

-- A corner of the outline passes between two others along a segment of views. With sums of rows this is a test for all linear images of the solid.
/-- info: 'MinimalityExtra.cornerThatPassesBetweenTwoOthersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cornerThatPassesBetweenTwoOthersLocally

/-- info: 'MinimalityExtra.sumsOfRowsAreNonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sumsOfRowsAreNonnegative

/-- info: 'MinimalityExtra.crossingFromRowsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.crossingFromRowsLocally

-- A level side of the outline in the plane of a face.
/-- info: 'MinimalityExtra.levelSideInAFacePlaneLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.levelSideInAFacePlaneLocally

/-- info: 'MinimalityExtra.LevelSideInAFacePlane.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LevelSideInAFacePlane.ex_isLocallyRupert

/-- info: 'MinimalityExtra.TipGoesDown.square4_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.square4_isLocallyRupert

/-- info: 'MinimalityExtra.TipGoesDown.square3_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.square3_isLocallyRupert

/-- info: 'MinimalityExtra.TipGoesDown.corner4_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.corner4_isLocallyRupert

/-- info: 'MinimalityExtra.TipGoesDown.threeLarge_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.threeLarge_low

/-- info: 'MinimalityExtra.TipGoesDown.sixLarge_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.sixLarge_low

/-- info: 'MinimalityExtra.TipGoesDown.sixLarge_low'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.sixLarge_low'

/-- info: 'MinimalityExtra.TipGoesDown.sixLarge_low_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipGoesDown.sixLarge_low_view

/-- info: 'MinimalityExtra.CentersOfABipyramid.ex_outlines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.CentersOfABipyramid.ex_outlines

/-- info: 'MinimalityExtra.OneBalancedVertex.ex'_outline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneBalancedVertex.ex'_outline

/-- info: 'MinimalityExtra.FiveWrongOrders.exA_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FiveWrongOrders.exA_isLocallyRupert

/-- info: 'MinimalityExtra.FiveWrongOrders.exC_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FiveWrongOrders.exC_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineOverASide.exW_no4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineOverASide.exW_no4

/-- info: 'MinimalityExtra.PentagonAlongAnApexEdge.never_two_peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonAlongAnApexEdge.never_two_peaks

-- Three views that cancel, for any finite set of points.
theorem MinimalityExtra.threeViewsThatCancelLocally :
    MinimalityExtra.ThreeViewsThatCancelLocally :=
  fun _ _ _ _ _ h0 h1 h2 ne => MinimalityExtra.ThreeViews.three h0 h1 h2 ne

/-- info: 'MinimalityExtra.threeViewsThatCancelLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.threeViewsThatCancelLocally

-- `SolidPlaneQuadrilateralOutlineLocally`.
example : MinimalityExtra.SolidPlaneQuadrilateralOutlineLocally := MinimalityExtra.solidPlaneQuadrilateralOutlineLocally

/-- info: 'MinimalityExtra.solidPlaneQuadrilateralOutlineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidPlaneQuadrilateralOutlineLocally

-- `ShearAndRotationThatOpenOutlineLocally`.
theorem MinimalityExtra.shearAndRotationThatOpenOutlineLocally : MinimalityExtra.ShearAndRotationThatOpenOutlineLocally :=
  fun _ _ _ _ _ _ _ o X Y Z h c H₀ ω p hk hr hO hS hh turn hin pX pY V0 V1 =>
    MinimalityExtra.ShearAndRotation.shearAndRotation hk hr hO o X Y Z h c H₀ ω hS hh turn p hin pX pY V0 V1

/-- info: 'MinimalityExtra.shearAndRotationThatOpenOutlineLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.shearAndRotationThatOpenOutlineLocally

-- `DiagonalSwapEdgePerpendicularOrLocally`.
example : MinimalityExtra.DiagonalSwapEdgePerpendicularOrLocally :=
  fun _ _ _ _ _ _ _ i1 i2 h1 h2 _ _ _ s0 s1 t1 l0 lt h hL =>
    MinimalityExtra.EdgePerpendicular.edge_perpendicular hL i1 i2 h1 h2 s0 s1 t1 l0 lt h

/-- info: 'MinimalityExtra.EdgePerpendicular.edge_perpendicular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgePerpendicular.edge_perpendicular

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.locallyRupert_of_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.locallyRupert_of_two_rows

-- `HexagonsWithFourContactsLocally`.
example : MinimalityExtra.HexagonsWithFourContactsLocally :=
  MinimalityExtra.hexagonsWithFourContactsLocally

/-- info: 'MinimalityExtra.hexagonsWithFourContactsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonsWithFourContactsLocally

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.ThreeCapMotion.inwardMotion_of_outline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeCapMotion.inwardMotion_of_outline

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.ThreeCapMotion.inwardMotion_of_covectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeCapMotion.inwardMotion_of_covectors

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.ThreeCapMotion.isLocallyRupert_of_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeCapMotion.isLocallyRupert_of_contacts

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'Minimality.TricappedRows.outline_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedRows.outline_pencil

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.ThreeCapMotion.isLocallyRupert_of_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeCapMotion.isLocallyRupert_of_shear

-- `HexagonalThreeLevelCornersLocally`.
example : MinimalityExtra.HexagonalThreeLevelCornersLocally :=
  MinimalityExtra.hexagonalThreeLevelCornersLocally

/-- info: 'MinimalityExtra.hexagonalThreeLevelCornersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonalThreeLevelCornersLocally

-- `HexagonsWithTwoParallelSidesLocally`.
example : MinimalityExtra.HexagonsWithTwoParallelSidesLocally :=
  MinimalityExtra.hexagonsWithTwoParallelSidesLocally

/-- info: 'MinimalityExtra.hexagonsWithTwoParallelSidesLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonsWithTwoParallelSidesLocally

-- `HexagonsWithTwoContactsOnASideLocally`.
example : MinimalityExtra.HexagonsWithTwoContactsOnASideLocally :=
  MinimalityExtra.hexagonsWithTwoContactsOnASideLocally

/-- info: 'MinimalityExtra.hexagonsWithTwoContactsOnASideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonsWithTwoContactsOnASideLocally

-- `HexagonalSideContactsTwoCornersLocally`.
example : MinimalityExtra.HexagonalSideContactsTwoCornersLocally :=
  MinimalityExtra.hexagonalSideContactsTwoCornersLocally

/-- info: 'MinimalityExtra.hexagonalSideContactsTwoCornersLocally'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonalSideContactsTwoCornersLocally

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'Minimality.TricappedRows.outline_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedRows.outline_cell

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'Minimality.TricappedRows.isLocallyRupert_of_contacts_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedRows.isLocallyRupert_of_contacts_cell

-- `HexagonalParallelSidesUnequalArcsLocally`.
example : MinimalityExtra.HexagonalParallelSidesUnequalArcsLocally :=
  MinimalityExtra.hexagonalParallelSidesUnequalArcsLocally

/-- info: 'MinimalityExtra.hexagonalParallelSidesUnequalArcsLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonalParallelSidesUnequalArcsLocally

-- `HexagonalSeparatingFarthestCornerLocally`.
example : MinimalityExtra.HexagonalSeparatingFarthestCornerLocally :=
  MinimalityExtra.hexagonalSeparatingFarthestCornerLocally

/-- info: 'MinimalityExtra.hexagonalSeparatingFarthestCornerLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hexagonalSeparatingFarthestCornerLocally

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.ThreeLarge.locallyRupert_of_rows_with_a_common_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeLarge.locallyRupert_of_rows_with_a_common_view

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.SeparatedHeights.isLocallyRupert_of_farthest_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SeparatedHeights.isLocallyRupert_of_farthest_vertex

-- `FarthestCornerAtSeparatingHeightLocally`.
example : MinimalityExtra.FarthestCornerAtSeparatingHeightLocally :=
  MinimalityExtra.farthestCornerAtSeparatingHeightLocally

/-- info: 'MinimalityExtra.farthestCornerAtSeparatingHeightLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.farthestCornerAtSeparatingHeightLocally

-- `ParallelSidesAndArcsApartLocally`.
example : MinimalityExtra.ParallelSidesAndArcsApartLocally :=
  MinimalityExtra.parallelSidesAndArcsApartLocally

/-- info: 'MinimalityExtra.parallelSidesAndArcsApartLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelSidesAndArcsApartLocally
