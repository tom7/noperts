module

public import MinimalityExtra
public import Minimality.SevenTypes
public import MinimalityExtra.DeterminantCover
public import MinimalityExtra.PentagonalCone
public import MinimalityExtra.SilhouetteCodes
public import MinimalityExtra.Stieltjes

/-!
# Proofs and axiom checks: facts from combinatorics and linear algebra, and counterexamples

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

namespace MinimalityExtra

/-- The face lists of `SilhouetteCodeCounts` have the same vertex sets (in the same order) as
`Minimality.sevenTypeFaces` for types 24 and 29. -/
theorem type24Faces_agree :
    List.ofFn (fun f => (type24Faces f).toFinset) = Minimality.sevenTypeFaces 23 := by
  decide +kernel

theorem type29Faces_agree :
    List.ofFn (fun f => (type29Faces f).toFinset) = Minimality.sevenTypeFaces 28 := by
  decide +kernel

/--
info: 'MinimalityExtra.silhouetteCodeCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms silhouetteCodeCounts

/--
info: 'MinimalityExtra.type24Faces_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms type24Faces_agree

/--
info: 'MinimalityExtra.type29Faces_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms type29Faces_agree

end MinimalityExtra

/--
info: 'MinimalityExtra.stieltjesDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.stieltjesDecomposition

-- Every pentagonal cone is self-polar for exactly one inner product.
/-- info: 'MinimalityExtra.pentagonalConeIsSelfPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonalConeIsSelfPolar

/-- info: 'MinimalityExtra.pentagonalConeHasSelfPolarImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.pentagonalConeHasSelfPolarImage

theorem MinimalityExtra.determinantCoveringCriterion :
    MinimalityExtra.DeterminantCoveringCriterion :=
  fun _ L => DeterminantCover.covers_iff L

theorem MinimalityExtra.fewerThanDimensionConesDoNotCover :
    MinimalityExtra.FewerThanDimensionConesDoNotCover := by
  intro m n L hmn hL
  have h := DeterminantCover.not_covers (K := ℝ) L hL (by simpa using hmn)
  unfold DeterminantCover.Covers at h
  push Not at h
  obtain ⟨d, hd, hf⟩ := h
  refine ⟨d, hd, fun j => ⟨fun hp => ?_, fun hn => ?_⟩⟩
  · obtain ⟨l, hl, hle⟩ := (hf j).1
    exact (hp l hl).not_ge hle
  · obtain ⟨l, hl, hge⟩ := (hf j).2
    exact (hn l hl).not_ge hge

/-- info: 'MinimalityExtra.determinantCoveringCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.determinantCoveringCriterion

/-- info: 'MinimalityExtra.fewerThanDimensionConesDoNotCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.fewerThanDimensionConesDoNotCover
