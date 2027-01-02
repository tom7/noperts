module

public import MinimalityExtra
public import MinimalityExtra.CappedOctahedraWithOnlyGlobalPassages
public import MinimalityExtra.HalfTurnBipyramid
public import MinimalityExtra.MirrorSolid
public import MinimalityExtra.NearSix
public import MinimalityExtra.PentagonalBipyramid.EveryBipyramidIsRupert
public import MinimalityExtra.SectionOfABipyramid
public import MinimalityExtra.SevenVertex.Statements1
public import MinimalityExtra.SevenVertexSymmetries
public import MinimalityExtra.SevenVertexTypes
public import MinimalityExtra.SymmetricBipyramid
public import MinimalityExtra.ThirdTurn
public import MinimalityExtra.TipQuadrilateralRows
public import MinimalityExtra.TricappedInequalities.Theorem
public import MinimalityExtra.TricappedSideTurn
public import Rupert.LocallyRupert

/-!
# Proofs and axiom checks: solids with seven vertices

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.sevenVertexNopertTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.sevenVertexNopertTypes

/--
info: 'MinimalityExtra.sevenVertexLocalNopertTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.sevenVertexLocalNopertTypes

/--
info: 'MinimalityExtra.mirrorWithThreeVerticesLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.mirrorWithThreeVerticesLocally

/--
info: 'MinimalityExtra.thirdTurnLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.thirdTurnLocally

/--
info: 'MinimalityExtra.bipyramidWithHalfTurnLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.bipyramidWithHalfTurnLocally

/--
info: 'MinimalityExtra.symmetricBipyramidLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.symmetricBipyramidLocally

/-- info: 'MinimalityExtra.sevenVertexNopertSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sevenVertexNopertSymmetries

/-- info: 'MinimalityExtra.NearSix.exists_dist_isLocallyRupert_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.NearSix.exists_dist_isLocallyRupert_seven

-- A tetrahedron with three caps: a turn about a side of the base, and all four outlines.
/-- info: 'MinimalityExtra.oneOfTwoCapsIsHigher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oneOfTwoCapsIsHigher

example : MinimalityExtra.RegularPentagonalBipyramidLocally := MinimalityExtra.regularPentagonalBipyramidLocally

/-- info: 'MinimalityExtra.regularPentagonalBipyramidLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.regularPentagonalBipyramidLocally

namespace MinimalityExtra.TipRows

/-- All six sums are at least `1`, and `n 0 1 < 0`. -/
noncomputable def exampleRows : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 4, 17 / 20, 4 / 5], !₂[37 / 50, 2 / 5, 16 / 25], !₂[49 / 50, 4 / 5, 1 / 5], !₂[0, 0, 0]]

noncomputable def exampleRowsQ : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 17 / 20, 4 / 5], ![37 / 50, 2 / 5, 16 / 25], ![49 / 50, 4 / 5, 1 / 5]]

noncomputable def exampleRowsN : Fin 3 → Fin 3 → ℝ := ![![1, -49 / 540, 25 / 54], ![65 / 367, 1, 97 / 734], ![226 / 529, 58 / 529, 1]]

theorem exampleRows_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleRows) := by
  refine MinimalityExtra.locallyForThreeQuadrilateralRowsAtTip exampleRows exampleRowsQ exampleRowsN ?_ ?_ ?_ ?_ ?_
    0 1 2 (by decide) (by decide) (by decide) (by simp [exampleRowsN]) (by simp [exampleRowsN]) (by simp [exampleRowsN]) (by simp [exampleRowsN])
    (by simp [exampleRowsN]; norm_num) (by simp [exampleRowsN]; norm_num) _ _ _ _ rfl rfl rfl rfl ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three])⟩
    · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three])⟩
    · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three])⟩
    · exact ⟨!₂[-13 / 5, 1, 1], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[1, -19 / 20, 1], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[1, 1, -39 / 10], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[1, -49 / 540, 25 / 54], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[65 / 367, 1, 97 / 734], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[226 / 529, 58 / 529, 1], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
    · exact ⟨!₂[6550 / 11483, 4430 / 11483, 7600 / 11483], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · intro i
    fin_cases i <;> (ext m; fin_cases m <;> simp [exampleRows, exampleRowsQ, Fin.sum_univ_three])
  · intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleRowsQ]; norm_num)
  · intro l
    fin_cases l <;> simp [exampleRowsN]
  · intro l j h
    fin_cases l <;> fin_cases j <;> first | exact absurd rfl h | (simp [exampleRowsQ, exampleRowsN, Fin.sum_univ_three]; norm_num)
  · simp [exampleRowsQ, exampleRowsN]; norm_num

end MinimalityExtra.TipRows

/-- info: 'MinimalityExtra.TipRows.exampleRows_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.TipRows.exampleRows_isLocallyRupert

-- Octahedra with one cap with only global passages, outside the threefold family.
example : MinimalityExtra.OnlyGlobalCappedOctahedraNotThreefold := MinimalityExtra.onlyGlobalCappedOctahedraNotThreefold

/-- info: 'MinimalityExtra.onlyGlobalCappedOctahedraNotThreefold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.onlyGlobalCappedOctahedraNotThreefold

-- So "locally Rupert or in the family" is false for them.
example : MinimalityExtra.NotAllCappedLocallyOrThreefold := MinimalityExtra.notAllCappedLocallyOrThreefold

/-- info: 'MinimalityExtra.notAllCappedLocallyOrThreefold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.notAllCappedLocallyOrThreefold

-- `PentagonalBipyramidIsRupert`.
example : MinimalityExtra.PentagonalBipyramidIsRupert :=
  MinimalityExtra.pentagonalBipyramidIsRupert

/-- info: 'MinimalityExtra.pentagonalBipyramidIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonalBipyramidIsRupert

example : MinimalityExtra.SevenVertexNopertHasOneOfTwoTypes := MinimalityExtra.sevenVertexNopertHasOneOfTwoTypes

/-- info: 'MinimalityExtra.sevenVertexNopertHasOneOfTwoTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenVertexNopertHasOneOfTwoTypes

-- `TricappedTetrahedronLocally`.
example : MinimalityExtra.TricappedTetrahedronLocally :=
  MinimalityExtra.tricappedTetrahedronLocally

/-- info: 'MinimalityExtra.tricappedTetrahedronLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.tricappedTetrahedronLocally

-- `SevenVertexNopertIsACappedOctahedron`.
example : MinimalityExtra.SevenVertexNopertIsACappedOctahedron :=
  MinimalityExtra.sevenVertexNopertIsACappedOctahedron

/-- info: 'MinimalityExtra.sevenVertexNopertIsACappedOctahedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.sevenVertexNopertIsACappedOctahedron
