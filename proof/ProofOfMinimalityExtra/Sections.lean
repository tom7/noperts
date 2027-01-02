module

public import MinimalityExtra
public import MinimalityExtra.BoxNearLocallyRupert
public import MinimalityExtra.ContactMirror
public import MinimalityExtra.ContactPassage
public import MinimalityExtra.ContactScreen
public import MinimalityExtra.EdgeOnSection
public import MinimalityExtra.EdgeTest
public import MinimalityExtra.FoldedRoof
public import MinimalityExtra.MidpointPolygon
public import MinimalityExtra.ObliqueBox
public import MinimalityExtra.OppositeTilts
public import MinimalityExtra.ParallelogramSection
public import MinimalityExtra.ParallelogramShadow
public import MinimalityExtra.RightPrismSection
public import MinimalityExtra.RoofSection
public import MinimalityExtra.SectionShadow
public import MinimalityExtra.SkewAxes
public import MinimalityExtra.TrianglePassage
public import MinimalityExtra.UprightRectangle

/-!
# Proofs and axiom checks: global passages by sections, widths and contacts

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

-- A plane section that holds an enlarged shadow; affine maps into the solid; solids near boxes.
/-- info: 'MinimalityExtra.sectionHoldsShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sectionHoldsShadowIsRupert

/-- info: 'MinimalityExtra.affineSelfMapIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.affineSelfMapIsRupert

/-- info: 'MinimalityExtra.solidNearBoxIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearBoxIsRupert

/-- info: 'MinimalityExtra.solidNearCubeIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearCubeIsRupert

/-- info: 'MinimalityExtra.inwardAffineFieldLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.inwardAffineFieldLocally

-- A parallelogram as a shadow: Rupert near the half-turn, or a double normal through the axis.
/-- info: 'MinimalityExtra.parallelogramShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelogramShadowIsRupert

-- Boxes without a corner, right and oblique.
/-- info: 'MinimalityExtra.boxWithoutCornerHasLargeSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.boxWithoutCornerHasLargeSection

/-- info: 'MinimalityExtra.solidWithBoxWithoutCornerIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidWithBoxWithoutCornerIsRupert

/-- info: 'MinimalityExtra.solidNearObliqueBoxWithoutCornerIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearObliqueBoxWithoutCornerIsRupert

/-- info: 'MinimalityExtra.obliqueBoxWithoutCornerIsUnimodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.obliqueBoxWithoutCornerIsUnimodal

/-- info: 'MinimalityExtra.sevenPointsNearObliqueBoxAreRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenPointsNearObliqueBoxAreRupert

-- A shadow laid along an edge, in a plane section through this edge.
/-- info: 'MinimalityExtra.shadowInQuadrilateralSectionIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.shadowInQuadrilateralSectionIsRupert

/-- info: 'MinimalityExtra.edgeLongerThanShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeLongerThanShadowIsRupert

/-- info: 'MinimalityExtra.isRupert_of_edge_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_edge_two_bounds

/-- info: 'EdgeOnSection.edgeMap_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EdgeOnSection.edgeMap_example

-- A shadow in a parallelogram section, tested by two widths, and roofs over a tetragon.
/-- info: 'MinimalityExtra.parallelogramSectionIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelogramSectionIsRupert

/-- info: 'MinimalityExtra.roofIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.roofIsRupert

-- Passages with a copy that has two or three points in common with the solid.
theorem MinimalityExtra.copyWithContactsInATriangleIsRupert : MinimalityExtra.CopyWithContactsInATriangleIsRupert :=
  fun _ hV _ hg _ _ _ _ h₀ h₁ h₂ hc h => MinimalityExtra.ContactPassage.isRupert_of_triangle hg h₀ h₁ h₂ hV
    (MinimalityExtra.ContactPassage.cross_ne_zero_of_not_collinear hc) h

theorem MinimalityExtra.chordAndTwoVerticesIsRupert : MinimalityExtra.ChordAndTwoVerticesIsRupert :=
  fun _ _ _ _ _ _ _ hli hr hd hNt hNa ht ha hC hC' h => MinimalityExtra.ContactMirror.isRupert_of_chord hli hr hd hNt hNa ht ha hC hC' h

theorem MinimalityExtra.movedVertexInSeptopertFamilyIsRupert : MinimalityExtra.MovedVertexInSeptopertFamilyIsRupert :=
  fun _ _ _ _ _ hli hn hi h1 h2 hz hzx hZ hZX hX hne => MinimalityExtra.ContactMirror.isRupert_of_moved_vertex hli hn hi h1 h2 hz hzx hZ hZX hX hne

/-- info: 'MinimalityExtra.copyWithContactsInATriangleIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.copyWithContactsInATriangleIsRupert

/-- info: 'MinimalityExtra.chordAndTwoVerticesIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.chordAndTwoVerticesIsRupert

/-- info: 'MinimalityExtra.movedVertexInSeptopertFamilyIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.movedVertexInSeptopertFamilyIsRupert

/-- info: 'MinimalityExtra.roof_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.roof_isLocallyRupert

-- A wide upright rectangle in a slab.
theorem MinimalityExtra.wideRectangleInSlabIsRupert : MinimalityExtra.WideRectangleInSlabIsRupert :=
  fun _ _ _ _ _ _ _ _ _ _ hu hn hn2 hz hw h00 h10 h01 h11 hb ht hy =>
    MinimalityExtra.UprightRectangle.isRupert_of_rectangle hu hn hn2 hz hw h00 h10 h01 h11 hb ht hy

theorem MinimalityExtra.solidNearWideRectangleInSlabIsRupert : MinimalityExtra.SolidNearWideRectangleInSlabIsRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hn hn2 hz hw h00 h10 h01 h11 hb ht h1 h2 h3 h4 hD hb0 hy hr hVW hWV =>
    MinimalityExtra.UprightRectangle.isRupert_of_near hu hn hn2 hz hw h00 h10 h01 h11 hb ht h1 h2 h3 h4 hD hb0 hy hr hVW hWV

theorem MinimalityExtra.rightPrismWithoutCornersIsRupert : MinimalityExtra.RightPrismWithoutCornersIsRupert := by
  classical
  intro B T p q r hr h1 h2 h3 h4 h5 h6 h7
  convert MinimalityExtra.UprightRectangle.isRupert_of_prism hr h1 h2 h3 h4 (by convert h5) (by convert h6) (by convert h7)

theorem MinimalityExtra.rightPrismWithoutCornerIsRupert : MinimalityExtra.RightPrismWithoutCornerIsRupert := by
  classical
  intro p k q r hli hr h1 h2 h3 h4 h5 h6 h7
  convert MinimalityExtra.UprightRectangle.isRupert_of_tetragon hr h1 h2 h3 hli h4 h5 h6 h7

theorem MinimalityExtra.solidNearKitePrismWithoutCornerIsRupert : MinimalityExtra.SolidNearKitePrismWithoutCornerIsRupert := by
  classical
  intro p q r f b ρ V W hf0 hf1 hp hq hpq hr hrp hrq hb hρ hV hVW hWV
  subst hV
  exact MinimalityExtra.UprightRectangle.isRupert_near_kite hf0 hf1 hp hq hpq hr hrp hrq hb hρ (by convert hVW) (by convert hWV)

/-- info: 'MinimalityExtra.wideRectangleInSlabIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.wideRectangleInSlabIsRupert

/-- info: 'MinimalityExtra.solidNearWideRectangleInSlabIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearWideRectangleInSlabIsRupert

/-- info: 'MinimalityExtra.rightPrismWithoutCornersIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rightPrismWithoutCornersIsRupert

/-- info: 'MinimalityExtra.rightPrismWithoutCornerIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rightPrismWithoutCornerIsRupert

/-- info: 'MinimalityExtra.solidNearKitePrismWithoutCornerIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearKitePrismWithoutCornerIsRupert

-- Three contacts that agree only on the screen.
theorem MinimalityExtra.copyWithContactsOnTheScreenIsRupert : MinimalityExtra.CopyWithContactsOnTheScreenIsRupert :=
  fun _ hV _ hT _ _ _ _ _ _ _ _ hw h0 h1 h2 h11 h12 h22 hD h => MinimalityExtra.ContactScreen.isRupert_of_screen_contacts_image hT hV hw h0 h1 h2 h11 h12 h22 hD h

/-- info: 'MinimalityExtra.copyWithContactsOnTheScreenIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.copyWithContactsOnTheScreenIsRupert

-- A passage certificate without square roots.
/-- info: 'MinimalityExtra.passageWithSkewAxesIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.passageWithSkewAxesIsRupert

/-- info: 'MinimalityExtra.passageInCoordinatesIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.passageInCoordinatesIsRupert

/-- info: 'MinimalityExtra.SkewAxes.Example.cube_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SkewAxes.Example.cube_isRupert

-- The polygon of the midpoints.
/-- info: 'MinimalityExtra.endsInsideTheMidpointsAreInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.endsInsideTheMidpointsAreInside

/-- info: 'MinimalityExtra.passageWithMidpointsIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.passageWithMidpointsIsRupert

/-- info: 'MinimalityExtra.edgeTestForOneMovingVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeTestForOneMovingVertex

/-- info: 'MinimalityExtra.edgeTestForOneMovingVertexRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.edgeTestForOneMovingVertexRupert

-- A rectangular box is locally Rupert along one view, for all proportions.
example : MinimalityExtra.BoxesLocallyAlongOneView := MinimalityExtra.boxesLocallyAlongOneView

/-- info: 'MinimalityExtra.boxesLocallyAlongOneView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.boxesLocallyAlongOneView

-- Seven points near an oblique box without a corner are locally Rupert.
example : MinimalityExtra.SevenPointsNearObliqueBoxLocally := MinimalityExtra.sevenPointsNearObliqueBoxLocally

/-- info: 'MinimalityExtra.sevenPointsNearObliqueBoxLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenPointsNearObliqueBoxLocally

-- `TwoScreensWithOneContactPointGivePassage`.
example : MinimalityExtra.TwoScreensWithOneContactPointGivePassage := MinimalityExtra.twoScreensWithOneContactPointGivePassage

/-- info: 'MinimalityExtra.twoScreensWithOneContactPointGivePassage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoScreensWithOneContactPointGivePassage

-- `OppositeTiltsOneContactPassage`.
example : MinimalityExtra.OppositeTiltsOneContactPassage := MinimalityExtra.oppositeTiltsOneContactPassage

/-- info: 'MinimalityExtra.oppositeTiltsOneContactPassage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oppositeTiltsOneContactPassage

-- `SolidsWithTriangleLargerThanViewRupert`.
example : MinimalityExtra.SolidsWithTriangleLargerThanViewRupert :=
  MinimalityExtra.solidsWithTriangleLargerThanViewRupert

/-- info: 'MinimalityExtra.solidsWithTriangleLargerThanViewRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidsWithTriangleLargerThanViewRupert
