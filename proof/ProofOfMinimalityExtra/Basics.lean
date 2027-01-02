module

public import MinimalityExtra
public import MainTheorem
public import Minimality.OctaTools
public import Minimality.Planes
public import Minimality.Thm73
public import Minimality.Tilt
public import MinimalityExtra.AffineFamilySkew
public import MinimalityExtra.AltitudeFeetKite
public import MinimalityExtra.ChordWallsMirror
public import MinimalityExtra.CloseVertices
public import MinimalityExtra.ContactMirror
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.EdgeSlab
public import MinimalityExtra.EdgeViewFan
public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.FourWalls
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.HeldVertices
public import MinimalityExtra.HexagonParallelSides
public import MinimalityExtra.LargeEntriesAlongAnEdge
public import MinimalityExtra.LargeEntryStar
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.LowerTipTests
public import MinimalityExtra.MirrorTip
public import MinimalityExtra.NearbyPassages
public import MinimalityExtra.NineFacesNear
public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.OutlineWithOneApex
public import MinimalityExtra.ParallelogramShadow
public import MinimalityExtra.PentagonNextToACopy
public import MinimalityExtra.PlateSolids
public import MinimalityExtra.RobustNopertsFrom
public import MinimalityExtra.SameQuadrilateral
public import MinimalityExtra.SingularFlex
public import MinimalityExtra.Small14Near
public import MinimalityExtra.Small8Robust
public import MinimalityExtra.Small9Near
public import MinimalityExtra.SmallNoperts
public import MinimalityExtra.ThreeLargeEntries
public import MinimalityExtra.ThreeLargeFirstPiece
public import MinimalityExtra.ThreeLargeFiveConditions
public import MinimalityExtra.TipArcRow
public import MinimalityExtra.TipPairEightRows
public import MinimalityExtra.TipPairRows
public import MinimalityExtra.TipPairTests
public import MinimalityExtra.TreeAtAnApexEdge
public import MinimalityExtra.TricappedInwardMotion
public import MinimalityExtra.TwoEdgeViews
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.TwoRowChain
public import MinimalityExtra.TwoRowChainSixRows
public import MinimalityExtra.TwoRowFaces
public import MinimalityExtra.TwoRowSameRow
public import MinimalityExtra.TwoRowSameRowNeedle
public import MinimalityExtra.TwoRowStarTip
public import MinimalityExtra.TwoWalls

/-!
# Proofs and axiom checks: basic notions: views, unimodality and shared predicates

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

namespace MinimalityExtra

theorem cross_eq (a b : EuclideanSpace ℝ (Fin 3)) : MinimalityExtra.cross a b = Minimality.cross a b := rfl

theorem det3_eq (a b c : EuclideanSpace ℝ (Fin 3)) : MinimalityExtra.det3 a b c = Minimality.det3 a b c := by
  rw [Minimality.det3_expand]; rfl

theorem tiltCert_iff (V : Finset (EuclideanSpace ℝ (Fin 3))) (w ω τ x : EuclideanSpace ℝ (Fin 3)) :
    MinimalityExtra.TiltCert V w ω τ x ↔ Minimality.TiltCert V w ω τ x := by
  simp only [MinimalityExtra.TiltCert, Minimality.TiltCert, det3_eq, cross_eq]

theorem isCyclicUnimodal_iff {k : ℕ} [NeZero k] (z : ZMod k → ℝ) :
    MinimalityExtra.IsCyclicUnimodal z ↔ Minimality.IsCyclicUnimodal z := Iff.rfl

theorem HasFirstOrderPassage.isRupert {V : Finset (EuclideanSpace ℝ (Fin 3))} (h : HasFirstOrderPassage V) :
    IsRupert V := by
  obtain ⟨w, ω, τ, hw, hc⟩ := h
  exact (Minimality.hasInwardMotion_of_tiltCert V w hw ω τ fun y hy =>
    (tiltCert_iff V w ω τ y).1 (hc y hy)).isRupert

end MinimalityExtra

/--
info: 'MinimalityExtra.HasFirstOrderPassage.isRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.HasFirstOrderPassage.isRupert

/-- info: 'MinimalityExtra.small14_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.small14_near

/-- info: 'MinimalityExtra.rigid_small14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.rigid_small14

/-- info: 'MinimalityExtra.nineFaces_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.nineFaces_near

/-- info: 'MinimalityExtra.small14IsRobustNopert_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.small14IsRobustNopert_of_far

/-- info: 'MinimalityExtra.nineFacesIsRobustNopert_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.nineFacesIsRobustNopert_of_far

/-- info: 'MinimalityExtra.small9_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.small9_near

/-- info: 'MinimalityExtra.rigid_small9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.rigid_small9

-- From one solid with `n` vertices to robust Noperts with every number of vertices from `n` on.
/--
info: 'MinimalityExtra.robustNopertsFrom_of_far_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.robustNopertsFrom_of_far_near

-- Passages of all solids near a given solid.
/-- info: 'MinimalityExtra.fitsOfNearbySolids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.fitsOfNearbySolids

/-- info: 'MinimalityExtra.passagesNearSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.passagesNearSymmetries

/-- info: 'MinimalityExtra.fitsNearSymmetryBoundNearbySolids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.fitsNearSymmetryBoundNearbySolids

/-- info: 'MinimalityExtra.sameQuadrilateralInTwoViewsIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sameQuadrilateralInTwoViewsIsRupert

/--
info: 'MinimalityExtra.small8_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.small8_near

/--
info: 'MinimalityExtra.rigid_small8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.rigid_small8

-- Solids with two vertices close together, or with clusters of vertices.
/-- info: 'MinimalityExtra.hasInwardMotion_of_close_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hasInwardMotion_of_close_points

/-- info: 'MinimalityExtra.hasInwardMotion_of_short_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hasInwardMotion_of_short_edge

/-- info: 'MinimalityExtra.hasInwardMotion_of_close_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hasInwardMotion_of_close_families

/-- info: 'MinimalityExtra.exists_motion_with_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.exists_motion_with_depth

/-- info: 'MinimalityExtra.exists_split_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.exists_split_radius

-- Flat solids are Rupert, with a usable size.
/-- info: 'MinimalityExtra.isRupert_of_two_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_two_triangles

/-- info: 'MinimalityExtra.isRupert_of_plate_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_plate_pair

/-- info: 'MinimalityExtra.isRupert_of_plate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_plate

/-- info: 'MinimalityExtra.isRupert_of_mirror_pillar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_mirror_pillar

/-- info: 'MinimalityExtra.isRupert_of_flat_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_flat_shadow

/-- info: 'MinimalityExtra.isRupert_of_flat_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_flat_seven

/-- info: 'MinimalityExtra.isRupert_of_flat_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.isRupert_of_flat_five

-- A solid of type 34 with a mirror that is not locally Rupert is behind one of two walls, and its two chords are not equal.
/-- info: 'MinimalityExtra.ChordWalls.chordWalls_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ChordWalls.chordWalls_of_mirror

-- Isolated noperts: moves that are always possible.
/-- info: 'MinimalityExtra.criticalLengthsKeepNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.criticalLengthsKeepNopert

/-- info: 'MinimalityExtra.flexibleNopertIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.flexibleNopertIsNotIsolated

/-- info: 'MinimalityExtra.separatedNopertIsNotIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.separatedNopertIsNotIsolated

/-- info: 'MinimalityExtra.hiddenVertexCanMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.hiddenVertexCanMove

-- Held vertices: what stops a vertex of a nopert that cannot move into the solid, or out of it.
/-- info: 'MinimalityExtra.vertexIsHeldFromInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.vertexIsHeldFromInside

/-- info: 'MinimalityExtra.vertexIsHeldFromOutside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.vertexIsHeldFromOutside

/-- info: 'MinimalityExtra.heldCornerDoesNotMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.heldCornerDoesNotMove

/-- info: 'MinimalityExtra.symmetryHoldsAllVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.symmetryHoldsAllVertices

-- An extremal nopert has many held vertices.
/-- info: 'MinimalityExtra.compactKindHasHeldNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.compactKindHasHeldNopert

/-- info: 'MinimalityExtra.simplicialTypeIsCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.simplicialTypeIsCompact

/-- info: 'MinimalityExtra.sevenVertexTypeHasHeldNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenVertexTypeHasHeldNopert

/-- info: 'MinimalityExtra.nopert_parallelogramShadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopert_parallelogramShadow

/-- info: 'SameShadow.parallelogramShadow_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SameShadow.parallelogramShadow_example

-- The faces of the Septopert, a mirror, and an obtuse corner at the tip.
/-- info: 'MinimalityExtra.MirrorTip.obtuseTip_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.MirrorTip.obtuseTip_of_mirror

-- A view along the line through two vertices: three vertices around a corner of the shadow.
/-- info: 'Minimality.EdgeViewFan.fan_of_edgeView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.EdgeViewFan.fan_of_edgeView

-- An example with crossing edges, where `ScreenAxisLocally` does not apply at the same view.
/-- info: 'Minimality.EdgeSlab.isLocallyRupert_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.EdgeSlab.isLocallyRupert_crossing

/-- info: 'Minimality.EdgeSlab.not_separated_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.EdgeSlab.not_separated_crossing

/-- info: 'MinimalityExtra.ContactMirror.isRupert_of_moved_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ContactMirror.isRupert_of_moved_tip

/-- info: 'MinimalityExtra.ContactMirror.example_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ContactMirror.example_chord

/-- info: 'MinimalityExtra.ContactMirror.example_moved_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ContactMirror.example_moved_vertex

/-- info: 'MinimalityExtra.SkewFamily.example_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SkewFamily.example_long

/-- info: 'MinimalityExtra.TwoWalls.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoWalls.ex_isLocallyRupert

/-- info: 'MinimalityExtra.TwoWalls.lower_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoWalls.lower_example

/-- info: 'MinimalityExtra.TwoWalls.Walls.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoWalls.Walls.between

/-- info: 'MinimalityExtra.EdgeViewOfABipyramid.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgeViewOfABipyramid.ex_isLocallyRupert

/-- info: 'MinimalityExtra.EdgeViewOfABipyramid.ex_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgeViewOfABipyramid.ex_front

/-- info: 'MinimalityExtra.LowerTips.seven_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.seven_lower

/-- info: 'MinimalityExtra.LowerTips.seven_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.seven_next

/-- info: 'MinimalityExtra.LowerTips.nine_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.nine_lower

/-- info: 'MinimalityExtra.LowerTips.nine_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.nine_next

/-- info: 'MinimalityExtra.LowerTips.cyclic_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.cyclic_lower

/-- info: 'MinimalityExtra.TwoEdgeViews.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoEdgeViews.ex_isLocallyRupert

/-- info: 'MinimalityExtra.AltitudeFeetKite.example_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeetKite.example_isRupert

/-- info: 'MinimalityExtra.AltitudeFeetKite.example_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeetKite.example_old

/-- info: 'MinimalityExtra.AltitudeFeetKite.exampleKite_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.AltitudeFeetKite.exampleKite_isRupert

/-- info: 'MinimalityExtra.PentagonNextToACopy.farExample_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonNextToACopy.farExample_isRupert

/-- info: 'MinimalityExtra.PentagonNextToACopy.unevenExample_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonNextToACopy.unevenExample_isRupert

/-- info: 'MinimalityExtra.PentagonNextToACopy.screens_isRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PentagonNextToACopy.screens_isRupert

/-- info: 'MinimalityExtra.FourWalls.large_of_walls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FourWalls.large_of_walls

/-- info: 'Minimality.LinearMotion.isLocallyRupert_of_tests'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.isLocallyRupert_of_tests'

/-- info: 'Minimality.LinearMotion.Tests.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.Tests.add

/-- info: 'Minimality.LinearMotion.Tests.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.Tests.smul

/-- info: 'Minimality.LinearMotion.exT_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.exT_isLocallyRupert

/-- info: 'Minimality.LinearMotion.exC_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.exC_isLocallyRupert

/-- info: 'Minimality.LinearMotion.ex_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.LinearMotion.ex_level

/-- info: 'MinimalityExtra.HeightsInAFacePlane.row_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.HeightsInAFacePlane.row_wall

/-- info: 'MinimalityExtra.HeightsInAFacePlane.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.HeightsInAFacePlane.visible

/-- info: 'MinimalityExtra.HeightsInAFacePlane.hidden_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.HeightsInAFacePlane.hidden_of_order

/-- info: 'MinimalityExtra.HeightsInAFacePlane.ex_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.HeightsInAFacePlane.ex_isLocallyRupert

/-- info: 'MinimalityExtra.HeightsInAFacePlane.ex'_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.HeightsInAFacePlane.ex'_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineOverASide.exS_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineOverASide.exS_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineOverASide.exO_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineOverASide.exO_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineOverASide.exW_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineOverASide.exW_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineOverASide.exW_isLocallyRupert'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineOverASide.exW_isLocallyRupert'

/-- info: 'MinimalityExtra.OutlineWithOneApex.exA_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineWithOneApex.exA_isLocallyRupert

/-- info: 'MinimalityExtra.OutlineWithOneApex.exB_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineWithOneApex.exB_hidden

/-- info: 'MinimalityExtra.OutlineWithOneApex.exB_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OutlineWithOneApex.exB_isLocallyRupert

/-- info: 'MinimalityExtra.EdgeShadowRules.top_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgeShadowRules.top_exists

/-- info: 'MinimalityExtra.EdgeShadowRules.exC_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgeShadowRules.exC_all

/-- info: 'MinimalityExtra.ThreeLargeEntries.answered_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeLargeEntries.answered_all

/-- info: 'MinimalityExtra.ThreeLargeEntries.four_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeLargeEntries.four_large

/-- info: 'MinimalityExtra.ThreeLargeEntries.three_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ThreeLargeEntries.three_ones

/-- info: 'MinimalityExtra.TwoOutlinesAtAnEdge.ex35_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoOutlinesAtAnEdge.ex35_isLocallyRupert

/-- info: 'MinimalityExtra.TwoOutlinesAtAnEdge.ex51_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoOutlinesAtAnEdge.ex51_isLocallyRupert

/-- info: 'MinimalityExtra.TreeAtAnApexEdge.exampleAtRingEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TreeAtAnApexEdge.exampleAtRingEdge

/-- info: 'MinimalityExtra.TreeAtAnApexEdge.exampleRingAndQuad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TreeAtAnApexEdge.exampleRingAndQuad

/-- info: 'MinimalityExtra.TreeAtAnApexEdge.exampleTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TreeAtAnApexEdge.exampleTree

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.LargeEntryStar.large_entries_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntryStar.large_entries_star

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.star_edge_KY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.star_edge_KY

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.star_line_IKY_IJT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.star_line_IKY_IJT

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.star_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.star_J

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.star_minusK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.star_minusK

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.views_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TwoRowStar.views_J

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'Minimality.TricappedRows.isLocallyRupert_of_contacts_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Minimality.TricappedRows.isLocallyRupert_of_contacts_pencil

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeCoefficientsCompareTwoCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeCoefficientsCompareTwoCorners

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredFirstPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredFirstPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowSecondPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowSecondPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredSecondPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredSecondPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowThirdPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowThirdPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredThirdPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredThirdPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowFourthPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowFourthPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredFourthPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredFourthPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainSecondPieceIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainSecondPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainThreeRowPieceIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainThreeRowPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainFourthPieceIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainFourthPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithThreeLargeSecondThreeRowPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithThreeLargeSecondThreeRowPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithThreeLargeTwoRowPieceIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sixVerticesAndATipWithThreeLargeTwoRowPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.SeparatedHeights.isLocallyRupert_of_parallel_sides_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SeparatedHeights.isLocallyRupert_of_parallel_sides_cell

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.SeparatedHeights.isLocallyRupert_of_farthest_corner_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SeparatedHeights.isLocallyRupert_of_farthest_corner_cell

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainCommonLinePieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainCommonLinePieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainLowTipPieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInAChainLowTipPieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredNeedlePieceIsLocallyRupert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixVerticesAndATipWithTwoLargeInARowMirroredNeedlePieceIsLocallyRupert

/-- info: 'MinimalityExtra.sixVerticesAndLowTipTwoLargeInRowLocally'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixVerticesAndLowTipTwoLargeInRowLocally

/-- info: 'MinimalityExtra.sixTipLargeRowOpposingRowsLocally'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixTipLargeRowOpposingRowsLocally

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.sameRow_low_tip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.sameRow_low_tip

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.twoLarge_test'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.twoLarge_test

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.sameRow_test_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.sameRow_test_two

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.side_of_faces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.side_of_faces

/-- info: 'MinimalityExtra.sixTipAndFourRowsLocally'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixTipAndFourRowsLocally

/-- info: 'MinimalityExtra.sixTipLowAgainstOneSideLocally'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sixTipLowAgainstOneSideLocally

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.eight_rows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.eight_rows

-- A theorem without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TwoRowStar.eight_rows_mirror'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.TwoRowStar.eight_rows_mirror

-- `TipArcRowLocally`.
example : MinimalityExtra.TipArcRowLocally :=
  MinimalityExtra.tipArcRowLocally

/-- info: 'MinimalityExtra.tipArcRowLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tipArcRowLocally
