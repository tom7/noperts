module

public import MinimalityExtra
public import ProofOfMinimalityExtra.CappedOctahedron
public import MinimalityExtra.ChordRoom
public import MinimalityExtra.CoefficientEqualOne
public import MinimalityExtra.CombinatorialCube
public import MinimalityExtra.CompactFamily
public import MinimalityExtra.ConstantWidth
public import MinimalityExtra.ContactMirror
public import MinimalityExtra.DifferenceBody
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.FlatNoperts
public import MinimalityExtra.FlatRupert
public import MinimalityExtra.FullLargeRow
public import MinimalityExtra.LargeChain
public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.LargeCycleMotion
public import MinimalityExtra.LargeCycleWeights
public import MinimalityExtra.LargeDiagonal
public import MinimalityExtra.LargeEntry
public import MinimalityExtra.LowerTipTests
public import MinimalityExtra.MinkowskiSum
public import MinimalityExtra.NearSix
public import MinimalityExtra.NopertWidth
public import MinimalityExtra.OffAxisTip
public import MinimalityExtra.OneLargeCoefficient
public import MinimalityExtra.ParallelTriangles
public import MinimalityExtra.ParallelTrianglesProducts
public import MinimalityExtra.ParallelTrianglesRows
public import MinimalityExtra.PerpendicularChords
public import MinimalityExtra.PolarChain
public import MinimalityExtra.ReciprocalPair
public import MinimalityExtra.Revolution
public import MinimalityExtra.RightAngledSolidCycles
public import MinimalityExtra.SixVertices
public import MinimalityExtra.SkewSymmetry
public import MinimalityExtra.SmallDiagonal
public import MinimalityExtra.SolidTypes
public import MinimalityExtra.TetrahedronChain
public import MinimalityExtra.TieInAPairClosed
public import MinimalityExtra.TriakisTetrahedron
public import MinimalityExtra.TriakisTetrahedronHalf
public import MinimalityExtra.TriakisTetrahedronRigid
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.TripodEqualEdges
public import MinimalityExtra.UnlevelTypes
public import MinimalityExtra.VisibleFace
public import Rupert.Basic
public import Rupert.LocallyRupert
public import Triakis.Family

/-!
# Proofs and axiom checks: special, flat and thin solids

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.triangularShadowLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.triangularShadowLocally

/--
info: 'MinimalityExtra.tetrahedronChainHasTriangularShadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.tetrahedronChainHasTriangularShadow

/--
info: 'MinimalityExtra.tetrahedronChainLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.tetrahedronChainLocally

/--
info: 'MinimalityExtra.tetrahedronChainsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.tetrahedronChainsExist

/--
info: 'MinimalityExtra.combinatorialCubeLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.combinatorialCubeLocally

/--
info: 'MinimalityExtra.constantWidthIsNotRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.constantWidthIsNotRupert

/--
info: 'MinimalityExtra.differenceBodyIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.differenceBodyIsRupert

/--
info: 'MinimalityExtra.constantWidthShadowsFitOnlyIfEqual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.constantWidthShadowsFitOnlyIfEqual

/--
info: 'MinimalityExtra.fiveTypesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.fiveTypesLocally

/--
info: 'MinimalityExtra.twoUnlevelTypesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twoUnlevelTypesLocally

/--
info: 'MinimalityExtra.flatSolidIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.flatSolidIsRupert

/--
info: 'MinimalityExtra.limitOfNopertsIsSolid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.limitOfNopertsIsSolid

/--
info: 'MinimalityExtra.revolutionIsNotRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.revolutionIsNotRupert

/--
info: 'MinimalityExtra.coinIsNotRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.coinIsNotRupert

/--
info: 'MinimalityExtra.nopertsAreCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.nopertsAreCompact

/--
info: 'MinimalityExtra.sevenVertexNopertVerticesStayApart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.sevenVertexNopertVerticesStayApart

/--
info: 'MinimalityExtra.sevenVertexNopertFacesStayApart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.sevenVertexNopertFacesStayApart

/--
info: 'MinimalityExtra.flatNopertsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.flatNopertsExist

/--
info: 'MinimalityExtra.noFlatnessConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.noFlatnessConstant

/--
info: 'MinimalityExtra.widestInPlaneIsNotRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.widestInPlaneIsNotRupert

/--
info: 'MinimalityExtra.greatCircleIsNotRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.greatCircleIsNotRupert

/--
info: 'MinimalityExtra.minkowskiSumIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.minkowskiSumIsRupert

theorem MinimalityExtra.triakisTetrahedronLocallyIff : MinimalityExtra.TriakisTetrahedronLocallyIff := by
  intro a h0 h1
  have h3 : (0 : ℝ) < √3 := by positivity
  have h4 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.1.eq_or_lt with rfl | g0
    · exact TriakisTetrahedron.not_isLocallyRupert_half h
    have g1 : a * √3 ≤ 1 := (le_div_iff₀ h3).1 hc.2
    refine TriakisTetrahedron.not_isLocallyRupert_of_mem g0 ?_ h
    nlinarith [mul_pos (show (0 : ℝ) < a by linarith) h3]
  · rintro (h | h)
    · exact TriakisTetrahedron.isLocallyRupert_of_lt h0 h
    · have h2 : 1 < a * √3 := (div_lt_iff₀ h3).1 h
      have ha : 0 < a := (by positivity : (0 : ℝ) < 1 / √3).trans h
      exact TriakisTetrahedron.isLocallyRupert_of_gt ha (by nlinarith) h1

/-- info: 'MinimalityExtra.triakisTetrahedronLocallyIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.triakisTetrahedronLocallyIff

-- All triakis tetrahedra close to the one with `a = 11/20` are Noperts.
/-- info: 'Triakis.triakisTetrahedraAreNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Triakis.triakisTetrahedraAreNoperts

-- One vertex close to the hull of the other six.
theorem MinimalityExtra.vertexCloseToTheOthersLocally :
    MinimalityExtra.VertexCloseToTheOthersLocally :=
  MinimalityExtra.NearSix.exists_dist_isLocallyRupert_near_six

/-- info: 'MinimalityExtra.vertexCloseToTheOthersLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.vertexCloseToTheOthersLocally

-- Two perpendicular chords.
theorem MinimalityExtra.perpendicularChordsAreRupert :
    MinimalityExtra.PerpendicularChordsAreRupert := by
  intro V hsol p hp q hq y hy z hz hperp e e' he he' hee' a b E W hbox h
  exact MinimalityExtra.isRupert_of_perpendicular_chords V hsol p q y z hp hq hy hz hperp e e'
    (by rw [real_inner_self_eq_norm_sq, he, one_pow])
    (by rw [real_inner_self_eq_norm_sq, he', one_pow]) hee' a b E W hbox h

/-- info: 'MinimalityExtra.perpendicularChordsAreRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.perpendicularChordsAreRupert

-- Points close to the midpoint of a chord, with an explicit distance.
theorem MinimalityExtra.pointsCloseToChordMidpointLocally :
    MinimalityExtra.PointsCloseToChordMidpointLocally := by
  intro K A B S R e a b w he ha hb hw hA hS hR hx O hdiam hwidth hOK hK
  have hfin : O.Finite := Set.toFinite _
  exact (MinimalityExtra.ChordRoom.hasInwardMotion_of_close_to_chord_midpoint (O := hfin.toFinset) he ha hb hw hA hS hR hx
    (by simp [O]) (by simpa using hdiam) (by simpa using hwidth) (by simpa using hOK) (by simpa using hK)).isLocallyRupert

/-- info: 'MinimalityExtra.pointsCloseToChordMidpointLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pointsCloseToChordMidpointLocally

theorem MinimalityExtra.twoParallelTrianglesReflectionIsRupert : MinimalityExtra.TwoParallelTrianglesReflectionIsRupert :=
  fun p _ _ hli hm h h0 h2 hc hab hne hD => MinimalityExtra.ParallelTriangles.isRupert_of_reflection
    (MinimalityExtra.ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)) hc hab hm (h 0) (h 1) (h 2) h0 h2 hD hne

theorem MinimalityExtra.parallelTrianglesNopertEqualProducts : MinimalityExtra.ParallelTrianglesNopertEqualProducts := by
  intro p h m hli hm hh hN
  obtain ⟨h1, t, ht, h2, h3, h4⟩ := MinimalityExtra.ParallelTriangles.equal_products
    (MinimalityExtra.ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)) hm (hh 0).1 (hh 1).1 (hh 2).1 (hh 0).2 (hh 1).2 (hh 2).2 hN
  exact ⟨h1, by linarith, by linarith, by linarith⟩

/-- info: 'MinimalityExtra.twoParallelTrianglesReflectionIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelTrianglesReflectionIsRupert

/-- info: 'MinimalityExtra.parallelTrianglesNopertEqualProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelTrianglesNopertEqualProducts

theorem MinimalityExtra.twoParallelTrianglesNopertInequalities : MinimalityExtra.TwoParallelTrianglesNopertInequalities := by
  intro p h m t hli hm hh hR ht hN i j k hij hjk hik
  obtain ⟨t', h1, h2, h3, H⟩ := MinimalityExtra.ParallelTriangles.rows_of_not_isRupert
    (MinimalityExtra.ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)) hm (hh 0).1 (hh 1).1 (hh 2).1 (hh 0).2 (hh 1).2 (hh 2).2 hR hN
  obtain rfl : t = t' := by linarith
  have key : ∀ {x y z X Y Z : ℝ}, MinimalityExtra.ParallelTriangles.OrderedRows x y z m t X Y Z → x + y + z = h 0 + h 1 + h 2 →
      (y - m) * Y ≤ (x + m - 1) * X ∧ t * (h 0 + h 1 + h 2 - m - 1) * (X + Y) ≤ (x + y - m - 1) * (X * Y) ∧
      x * (x - m) * X ≤ (1 - y) * (y - m) * Y + z * (1 - z) * Z + t * (h 0 + h 1 + h 2 - m - 1) ^ 2 := by
    intro x y z X Y Z O e
    rw [← e]; exact ⟨O.q, O.k, O.e⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | exact key H.r012 (show h 0 + h 1 + h 2 = _ by ring)
    | exact key H.r021 (show h 0 + h 2 + h 1 = _ by ring)
    | exact key H.r102 (show h 1 + h 0 + h 2 = _ by ring)
    | exact key H.r120 (show h 1 + h 2 + h 0 = _ by ring)
    | exact key H.r201 (show h 2 + h 0 + h 1 = _ by ring)
    | exact key H.r210 (show h 2 + h 1 + h 0 = _ by ring)

theorem MinimalityExtra.parallelTrianglesNopertTipAboveCenter : MinimalityExtra.ParallelTrianglesNopertTipAboveCenter := by
  intro p h m hli hm hh hR hN
  have hd := MinimalityExtra.ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)
  obtain ⟨h1, t, ht, h2, h3, h4⟩ := MinimalityExtra.ParallelTriangles.equal_products hd hm (hh 0).1 (hh 1).1 (hh 2).1 (hh 0).2 (hh 1).2 (hh 2).2 hN
  obtain ⟨e1, e2⟩ := MinimalityExtra.ParallelTriangles.weights_eq hd h2 h3 h4 ht h1 (hh 0).1 (hh 1).1 (hh 2).1 (hh 0).2 (hh 2).2 hR fun h => hN h.isRupert
  replace h2 : inner ℝ (p 0) (p 1) = -t := h2
  replace h3 : inner ℝ (p 1) (p 2) = -t := h3
  replace h4 : inner ℝ (p 0) (p 2) = -t := h4
  replace e1 : h 0 * (‖p 0‖ ^ 2 + t) = h 1 * (‖p 1‖ ^ 2 + t) := e1
  replace e2 : h 1 * (‖p 1‖ ^ 2 + t) = h 2 * (‖p 2‖ ^ 2 + t) := e2
  have key : ∀ i : Fin 3, inner ℝ (h 0 • p 0 + h 1 • p 1 + h 2 • p 2) (p i) = h 0 * (‖p 0‖ ^ 2 + t) - t * (h 0 + h 1 + h 2) := by
    have s1 := (real_inner_comm (p 0) (p 1)).trans h2
    have s2 := (real_inner_comm (p 1) (p 2)).trans h3
    have s3 := (real_inner_comm (p 0) (p 2)).trans h4
    intro i
    simp only [inner_add_left, real_inner_smul_left]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h2, h3, h4, s1, s2, s3, real_inner_self_eq_norm_sq] <;> linarith
  intro i j
  rw [inner_sub_right, key, key, sub_self]

/-- info: 'MinimalityExtra.parallelTrianglesNopertTipAboveCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.parallelTrianglesNopertTipAboveCenter

theorem MinimalityExtra.twoParallelTrianglesAreRupertOrSymmetric : MinimalityExtra.TwoParallelTrianglesAreRupertOrSymmetric :=
  fun p _ _ hli hm h hR hN => MinimalityExtra.ParallelTriangles.symmetric_of_not_isRupert
    (MinimalityExtra.ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)) hm (h 0).1 (h 1).1 (h 2).1 (h 0).2 (h 1).2 (h 2).2 hR hN

/-- info: 'MinimalityExtra.twoParallelTrianglesNopertInequalities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelTrianglesNopertInequalities

/-- info: 'MinimalityExtra.twoParallelTrianglesAreRupertOrSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoParallelTrianglesAreRupertOrSymmetric

-- A nopert is not thin.
theorem MinimalityExtra.nopertIsNotThin : MinimalityExtra.NopertIsNotThin :=
  fun _ hN _ hx _ hy _ hn =>
    MinimalityExtra.NopertWidth.le_width_of_not_isRupert hN.interior_nonempty hN.2 hx hy hn

theorem MinimalityExtra.sevenVertexNopertIsNotThin : MinimalityExtra.SevenVertexNopertIsNotThin :=
  fun _ hV hN _ hx _ hy _ hn =>
    MinimalityExtra.NopertWidth.seven_le_width_of_not_isRupert hV hN.interior_nonempty hN.2 hx hy hn

/-- info: 'MinimalityExtra.nopertIsNotThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopertIsNotThin

/-- info: 'MinimalityExtra.sevenVertexNopertIsNotThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenVertexNopertIsNotThin

section CyclicTriangle

open scoped RealInnerProductSpace

/-- The conditions of `TipAndCyclicTriangleLocally` can be satisfied. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (MinimalityExtra.tipAndTwoTriangles p ![![1 / 3, 2 / 3, 1], ![1, 1 / 3, 2 / 3], ![2 / 3, 1, 1 / 3]]) :=
  MinimalityExtra.tipAndCyclicTriangleLocally p (1 / 3) (2 / 3) 1 hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conditions of `TwoViewsWithSameQuadrilateralLocally` can be satisfied, also with a coefficient larger than `1`. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (MinimalityExtra.tipAndTwoTriangles p ![![1 / 4, 3 / 4, 3 / 4], ![5 / 4, 1 / 4, 7 / 8], ![3 / 4, 7 / 8, 1 / 4]]) := by
  refine MinimalityExtra.twoViewsWithSameQuadrilateralLocally p _ ![![1, 2 / 5, -(2 / 5)], ![1 / 16, 1, 5 / 16], ![1 / 28, 9 / 28, 1]] ![1 / 3, 2 / 11, 2 / 7] ![4 / 13, 48 / 65, 32 / 65] 0 1 2
    (11 / 10) 4 (3 / 5) (11 / 40) (13 / 40) hp ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (by decide) (by decide) (by decide) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  · norm_num
  · norm_num
  · rintro z (rfl | rfl) <;> norm_num
  · norm_num
  · norm_num
  · norm_num

end CyclicTriangle

/-- info: 'MinimalityExtra.nopertWithSymmetricBaseIsSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopertWithSymmetricBaseIsSymmetric

/-- info: 'MinimalityExtra.LargeCoordinates.sixLarge_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCoordinates.sixLarge_isLocallyRupert

/-- info: 'MinimalityExtra.LargeCoordinates.sixLarge_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCoordinates.sixLarge_view

/-- The conditions of `TipAndTurnedCyclicTriangleLocally` can be satisfied. -/
example (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hp : LinearIndependent ℝ p) : IsLocallyRupert (MinimalityExtra.tipAndTwoTriangles p ![![1 / 4, 1 / 2, 7 / 8], ![7 / 8, 1 / 4, 1 / 2], ![1 / 2, 7 / 8, 1 / 4]]) :=
  MinimalityExtra.tipAndTurnedCyclicTriangleLocally p (1 / 4) (1 / 2) (7 / 8) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conditions of `TipAndCyclicTriangleLargeCoeffLocally` can be satisfied. -/
example (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hp : LinearIndependent ℝ p) : IsLocallyRupert (MinimalityExtra.tipAndTwoTriangles p ![![1 / 2, 5 / 4, 5 / 4], ![5 / 4, 1 / 2, 5 / 4], ![5 / 4, 5 / 4, 1 / 2]]) :=
  MinimalityExtra.tipAndCyclicTriangleLargeCoeffLocally p (1 / 2) (5 / 4) (5 / 4) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conditions of `RightAngledTipAndCyclicTriangleLocally` can be satisfied. -/
example (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → inner ℝ (p l) (p m) = 0) :
    IsLocallyRupert (MinimalityExtra.tipAndTwoTriangles p ![![1 / 2, 1, 1], ![1, 1 / 2, 1], ![1, 1, 1 / 2]]) :=
  MinimalityExtra.rightAngledTipAndCyclicTriangleLocally p (1 / 2) 1 1 hp hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- info: 'MinimalityExtra.FullLargeRow.outwardRow_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FullLargeRow.outwardRow_isLocallyRupert

/-- info: 'MinimalityExtra.FullLargeRow.inwardRow_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FullLargeRow.inwardRow_isLocallyRupert

/-- info: 'MinimalityExtra.FullLargeRow.tipView_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.FullLargeRow.tipView_isLocallyRupert

/-- info: 'MinimalityExtra.LowerTips.wide_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LowerTips.wide_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.large_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.large_simple

/-- info: 'MinimalityExtra.LargeEntry.low_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.low_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.high_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.high_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.small_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.small_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.second_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.second_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.second_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.second_view

/-- info: 'MinimalityExtra.LargeEntry.third_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.third_isLocallyRupert

/-- info: 'MinimalityExtra.LargeEntry.low_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.low_long

/-- info: 'MinimalityExtra.LargeEntry.sixLarge_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeEntry.sixLarge_long

/-- info: 'MinimalityExtra.OneLargeCoefficient.larger_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.larger_isLocallyRupert

/-- info: 'MinimalityExtra.OneLargeCoefficient.larger_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.larger_heights

/-- info: 'MinimalityExtra.OneLargeCoefficient.equal_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.equal_conditions

/-- info: 'MinimalityExtra.OneLargeCoefficient.hidden_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.hidden_isLocallyRupert

/-- info: 'MinimalityExtra.CoefficientEqualOne.equal_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.CoefficientEqualOne.equal_view

/-- info: 'MinimalityExtra.CoefficientEqualOne.equal_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.CoefficientEqualOne.equal_isLocallyRupert

/-- info: 'MinimalityExtra.OneLargeCoefficient.tall_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.tall_isLocallyRupert

/-- info: 'MinimalityExtra.OneLargeCoefficient.flat_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.flat_isLocallyRupert

/-- info: 'MinimalityExtra.OneLargeCoefficient.diagonal_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.OneLargeCoefficient.diagonal_lt

/-- info: 'MinimalityExtra.SixVertices.threeRows_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SixVertices.threeRows_all

/-- info: 'MinimalityExtra.LargeCycle.closeRows_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCycle.closeRows_long

/-- info: 'MinimalityExtra.LargeCycle.closeRows_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCycle.closeRows_all

/-- info: 'MinimalityExtra.LargeCycle.closeRows_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCycle.closeRows_motion

/-- info: 'MinimalityExtra.LargeCycle.motion_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeCycle.motion_ratio

/-- info: 'MinimalityExtra.EdgeShadowRules.ruleRows_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.EdgeShadowRules.ruleRows_all

/-- info: 'MinimalityExtra.ReciprocalPair.two_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ReciprocalPair.two_large

/-- info: 'MinimalityExtra.ReciprocalPair.pair_and_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ReciprocalPair.pair_and_ones

/-- info: 'MinimalityExtra.LargeChain.three_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeChain.three_large

/-- info: 'MinimalityExtra.LargeChain.three_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeChain.three_ones

/-- info: 'MinimalityExtra.LargeChain.same_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeChain.same_distance

/-- info: 'MinimalityExtra.LargeChain.short_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.LargeChain.short_all

theorem MinimalityExtra.polarOfATetrahedronChainLocally :
    MinimalityExtra.PolarOfATetrahedronChainLocally :=
  fun n x T h c hc V hV hD =>
    Minimality.PolarChain.polarOfATetrahedronChain_isLocallyRupert n x T h c hc V hV hD

/--
info: 'MinimalityExtra.polarOfATetrahedronChainLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.polarOfATetrahedronChainLocally

-- `EqualLengthSolidIsNotRupertHasNestedRows`.
example : MinimalityExtra.EqualLengthSolidIsNotRupertHasNestedRows := MinimalityExtra.equalLengthSolidIsNotRupertHasNestedRows

/-- info: 'MinimalityExtra.equalLengthSolidIsNotRupertHasNestedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.equalLengthSolidIsNotRupertHasNestedRows

-- `CyclicRightNopertIsSymmetric`.
example : MinimalityExtra.CyclicRightNopertIsSymmetric := MinimalityExtra.cyclicRightNopertIsSymmetric

/-- info: 'MinimalityExtra.cyclicRightNopertIsSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cyclicRightNopertIsSymmetric

-- `PermutedTripodCopyInQuadrilateralRupert`.
example : MinimalityExtra.PermutedTripodCopyInQuadrilateralRupert := MinimalityExtra.permutedTripodCopyInQuadrilateralRupert

/-- info: 'MinimalityExtra.permutedTripodCopyInQuadrilateralRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.permutedTripodCopyInQuadrilateralRupert

-- `TripodWithPointsInATriangleIsRupert`.
example : MinimalityExtra.TripodWithPointsInATriangleIsRupert := MinimalityExtra.tripodWithPointsInATriangleIsRupert

/-- info: 'MinimalityExtra.tripodWithPointsInATriangleIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tripodWithPointsInATriangleIsRupert

-- `TripodWithOneCommonCoordinateIsRupert`.
example : MinimalityExtra.TripodWithOneCommonCoordinateIsRupert := MinimalityExtra.tripodWithOneCommonCoordinateIsRupert

/-- info: 'MinimalityExtra.tripodWithOneCommonCoordinateIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.tripodWithOneCommonCoordinateIsRupert

-- A lemma without a statement in `MinimalityExtra.lean`.
/-- info: 'MinimalityExtra.TiePair.tie_in_a_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TiePair.tie_in_a_pair

-- `SolidWithASkewSymmetryIsRupert`.
example : MinimalityExtra.SolidWithASkewSymmetryIsRupert :=
  MinimalityExtra.solidWithASkewSymmetryIsRupert

/-- info: 'MinimalityExtra.solidWithASkewSymmetryIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.solidWithASkewSymmetryIsRupert

-- `TipAndTwoTrianglesWithASkewTurnIsRupert`.
example : MinimalityExtra.TipAndTwoTrianglesWithASkewTurnIsRupert :=
  MinimalityExtra.tipAndTwoTrianglesWithASkewTurnIsRupert

/-- info: 'MinimalityExtra.tipAndTwoTrianglesWithASkewTurnIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.tipAndTwoTrianglesWithASkewTurnIsRupert
