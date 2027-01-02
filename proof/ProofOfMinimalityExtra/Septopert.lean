module

public import MinimalityExtra
public import ChippedM18.Family
public import ChippedM18.Final
public import MinimalityExtra.AffineFamily
public import MinimalityExtra.AffineFamilySkew
public import MinimalityExtra.ArcCap
public import MinimalityExtra.BelowFifthPlane
public import MinimalityExtra.ChippedMirror
public import MinimalityExtra.ChippedNopertsOfFits
public import MinimalityExtra.ChippedRigid
public import MinimalityExtra.ChippedRupert
public import MinimalityExtra.ClassicUnique
public import MinimalityExtra.ClosedFitBelow
public import MinimalityExtra.ClosedFitBelowRegion
public import MinimalityExtra.ExchangedAxes
public import MinimalityExtra.FamilyDomain
public import MinimalityExtra.LongerAxis
public import MinimalityExtra.M12Unique
public import MinimalityExtra.M18Unique
public import MinimalityExtra.MirrorCap
public import MinimalityExtra.MirrorSlideSymmetry
public import MinimalityExtra.NearSeptopert
public import MinimalityExtra.NearSeptopertM12
public import MinimalityExtra.NearSeptopertM18
public import MinimalityExtra.PiercingSumGuards
public import MinimalityExtra.PiercingSumLarge
public import MinimalityExtra.PiercingSumLower
public import MinimalityExtra.RightAngledSolidNearTheSeptopert
public import MinimalityExtra.SameFacesBelowOne
public import MinimalityExtra.SeptopertClassicRigid
public import MinimalityExtra.SeptopertIsland
public import MinimalityExtra.SeptopertM12Rigid
public import MinimalityExtra.SeptopertM18Rigid
public import MinimalityExtra.SeptopertMirror
public import MinimalityExtra.SeptopertRegion
public import MinimalityExtra.SeptopertRegionBox
public import MinimalityExtra.SeptopertRigid
public import MinimalityExtra.SeptopertSmallTriangle
public import MinimalityExtra.SeptopertsNeedSymmetry
public import MinimalityExtra.SevenVertexSymmetries
public import MinimalityExtra.SkewMirror
public import MinimalityExtra.SymmetricNoperts
public import MinimalityExtra.SymmetryLimit
public import MinimalityExtra.ThirdTurnMirrors
public import MinimalityExtra.ThreefoldForcesWide
public import MinimalityExtra.ThreefoldNotLocallyRupert
public import MinimalityExtra.ThreefoldSideWall
public import MinimalityExtra.TwistedSeptopert
public import MinimalityExtra.TwistedSeptopertSlide
public import MinimalityExtra.TwistedSymmetricFamily
public import SeptopertClassic.Family
public import SeptopertFamilyWithin.Theorem
public import SeptopertM18.Family

/-!
# Proofs and axiom checks: the Septopert and its family

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/--
info: 'MinimalityExtra.septopertIsLimitOfRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertIsLimitOfRupert

/--
info: 'MinimalityExtra.septopertNeedsItsSymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertNeedsItsSymmetry

/--
info: 'MinimalityExtra.septopertClassicNeedsItsSymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertClassicNeedsItsSymmetry

/--
info: 'MinimalityExtra.septopertIsLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertIsLocallyUnique

/--
info: 'MinimalityExtra.turnedSeptopertLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.turnedSeptopertLocally

/--
info: 'MinimalityExtra.twistedSeptopertLocally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.twistedSeptopertLocally

/--
info: 'MinimalityExtra.septopertClassicIsLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertClassicIsLocallyUnique

/--
info: 'MinimalityExtra.septopertM18IsLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertM18IsLocallyUnique

namespace MinimalityExtra

theorem threefoldArcIsRigid : ThreefoldArcIsRigid := by
  intro x₀ z₀ h1 h2 h3 h4 h5 h6
  obtain ⟨δ, hδ, H⟩ := ArcCap.arc_cap h1 h2 h3 h4 h5 h6
  exact ⟨δ, hδ, fun x z g t b a1 a2 a3 a4 a5 a6 a7 p hp hg Ri hRi Ro hRo hU hd o hf =>
    H x z g t b a1 a2 a3 a4 a5 a6 a7 (p 0) (p 1) (p 2)
      ⟨hp 0, hp 1, hp 2, hg 0 1 (by decide), hg 0 2 (by decide), hg 1 2 (by decide)⟩ Ri hRi Ro hRo hU hd o hf⟩

theorem threefoldMirrorNormalIsRigid : ThreefoldMirrorNormalIsRigid := by
  intro x₀ z₀ h1 h2 h3 h4
  obtain ⟨δ, hδ, H⟩ := MirrorCap.mirror_cap (g₀ := 0) h1 h2 h3 h4 (by norm_num) (Or.inl rfl)
  exact ⟨δ, hδ, fun x z g a1 a2 a3 p hp hg Ri hRi Ro hRo hU hd o hf =>
    H x z g a1 a2 (by rwa [sub_zero]) (p 0) (p 1) (p 2)
      ⟨hp 0, hp 1, hp 2, hg 0 1 (by decide), hg 0 2 (by decide), hg 1 2 (by decide)⟩ Ri hRi Ro hRo hU hd o hf⟩

theorem solidsNearClassicAreNotLocally : SolidsNearClassicAreNotLocally := by
  refine ⟨fun x z c h => ?_, 253036491799 / 318920147073, 88035437539 / 318920147073, 841858 / 426431,
    Or.inl (ThreefoldRigid.inT0_iff.1 ThreefoldRigid.inT0_classic), fun i => ?_⟩
  · exact ThreefoldRigid.not_isLocallyRupert_solidC (h.imp ThreefoldRigid.inT0_iff.2 ThreefoldRigid.inT1_iff.2)
  · refine Eq.trans ?_ (ThreefoldRigid.classic_eq_solidC i)
    fin_cases i <;> rfl

/-- info: 'MinimalityExtra.solidsNearClassicAreNotLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solidsNearClassicAreNotLocally

theorem solidsFacesParallelToAxisAreNotLocally : SolidsFacesParallelToAxisAreNotLocally :=
  ⟨fun _ _ _ h => ThreefoldRigid.not_isLocallyRupert_solidC_side h, by norm_num⟩

/-- info: 'MinimalityExtra.solidsFacesParallelToAxisAreNotLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solidsFacesParallelToAxisAreNotLocally

end MinimalityExtra

/-- info: 'MinimalityExtra.threefoldArcIsRigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.threefoldArcIsRigid

/-- info: 'MinimalityExtra.threefoldMirrorNormalIsRigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.threefoldMirrorNormalIsRigid

/-- info: 'MinimalityExtra.acuteSolidsNearSeptopertM18Locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.acuteSolidsNearSeptopertM18Locally

/-- info: 'MinimalityExtra.symmetricLocallySolidsNearSeptopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.symmetricLocallySolidsNearSeptopert

/-- info: 'MinimalityExtra.nopertsNearSeptopertSatisfy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.nopertsNearSeptopertSatisfy

/-- info: 'M7Rigid.hrig_m7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms M7Rigid.hrig_m7

-- This one has a hypothesis about the Septopert that is not proved yet: its contact fits are trivial.
/-- info: 'M7Rigid.nopertsNearSeptopert_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms M7Rigid.nopertsNearSeptopert_of_fits

/-- info: 'M18Rigid.rigidAt_m18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms M18Rigid.rigidAt_m18

/--
info: 'MinimalityExtra.septopertM12IsLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinimalityExtra.septopertM12IsLocallyUnique

-- The Noperts near the SeptopertM18.
/-- info: 'SeptopertM18.nopertsNearSeptopertM18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM18.nopertsNearSeptopertM18

/-- info: 'SeptopertM18.septopertM18FamilyOfNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM18.septopertM18FamilyOfNoperts

/-- info: 'SeptopertM18.passagesOfPulledSeptopertM18Shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM18.passagesOfPulledSeptopertM18Shrink

/-- info: 'MinimalityExtra.symmetricNopertsSatisfy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.symmetricNopertsSatisfy

-- One `ε` for a region of the Septopert's family.
/-- info: 'MinimalityExtra.septopertFamilyIsLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.septopertFamilyIsLocallyUnique

/-- info: 'MinimalityExtra.symmetricNopertsLieInCubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.symmetricNopertsLieInCubes

-- One `ε` for all symmetric Noperts with the faces of the Septopert.
/-- info: 'MinimalityExtra.symmetricNopertsAreLocallyUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.symmetricNopertsAreLocallyUnique

/-- info: 'SeptopertM18.passagesNearSeptopertM18AreLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertM18.passagesNearSeptopertM18AreLocal

/-- info: 'ClassicRigid.hrig_classic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ClassicRigid.hrig_classic

/-- info: 'SeptopertClassic.nopertsNearSeptopertClassic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SeptopertClassic.nopertsNearSeptopertClassic

/-- info: 'MinimalityExtra.nopertsNearSeptopertM12Satisfy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopertsNearSeptopertM12Satisfy

/-- info: 'M12Rigid.hrig_m12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms M12Rigid.hrig_m12

/-- info: 'MinimalityExtra.septopertHasSixSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.septopertHasSixSymmetries

-- The Chipped M18 is a Nopert, and so are the solids near it with an angle of at least 90 degrees at the apex (`ChippedM18FamilyOfNoperts`).
/-- info: 'ChippedM18.isNopert_chippedM18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ChippedM18.isNopert_chippedM18

/-- info: 'ChippedM18.chippedM18FamilyOfNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ChippedM18.chippedM18FamilyOfNoperts

/-- info: 'MinimalityExtra.ChippedNear.chippedM18FamilyOfNoperts_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ChippedNear.chippedM18FamilyOfNoperts_of_fits

/-- info: 'ChippedRupert.isRupert_chippedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ChippedRupert.isRupert_chippedFamily

/-- info: 'ChippedRigid.rigidAt_chipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ChippedRigid.rigidAt_chipped

/-- info: 'ChippedRigid.rigidAlong_chipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ChippedRigid.rigidAlong_chipped

-- Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts, with an explicit size.
/-- info: 'MinimalityExtra.septopertFamilyIsUniqueWithin120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.septopertFamilyIsUniqueWithin120

/-- info: 'MinimalityExtra.symmetricNopertsAreUniqueWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinimalityExtra.symmetricNopertsAreUniqueWithin

-- A third of a turn implies the mirrors.
/-- info: 'MinimalityExtra.nopertWithThirdTurnHasMirrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MinimalityExtra.nopertWithThirdTurnHasMirrors

-- The region of the symmetric noperts with the faces of the Septopert.
/-- info: 'MinimalityExtra.symmetricSeptopertHasFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.symmetricSeptopertHasFaces

/-- info: 'MinimalityExtra.outsideSeptopertRegionLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outsideSeptopertRegionLocally

/-- info: 'MinimalityExtra.symmetricNopertsLieInRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.symmetricNopertsLieInRegion

/-- info: 'MinimalityExtra.septopertClassicIsInRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertClassicIsInRegion

/-- info: 'MinimalityExtra.septopertRegionIsEnclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertRegionIsEnclosed

-- Rupert solids in the region of the symmetric noperts: below a closed fit.
/-- info: 'MinimalityExtra.solidsBelowAClosedFitAreRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidsBelowAClosedFitAreRupert

/-- info: 'MinimalityExtra.septopertRegionContainsRupertSolids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertRegionContainsRupertSolids

/-- info: 'ClosedFitBelow.isRupert_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ClosedFitBelow.isRupert_below

-- The island of Septopert Classic: its size, and the fifth wall.
/-- info: 'MinimalityExtra.septopertRegionIsSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertRegionIsSmall

/-- info: 'MinimalityExtra.solidsBelowAPlaneAreRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidsBelowAPlaneAreRupert

/-- info: 'MinimalityExtra.outsideSeptopertIslandIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.outsideSeptopertIslandIsRupert

-- Affine images of the Septopert's family.
theorem MinimalityExtra.copyWithContactsOnAnySegmentIsRupert : MinimalityExtra.CopyWithContactsOnAnySegmentIsRupert :=
  fun _ hV _ hg _ _ _ hp hq h => MinimalityExtra.AffineFamily.isRupert_of_any_segment hg hV hp hq h

/-- info: 'MinimalityExtra.copyWithContactsOnAnySegmentIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.copyWithContactsOnAnySegmentIsRupert

/-- info: 'MinimalityExtra.solidWithASkewMirrorIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidWithASkewMirrorIsRupert

/-- info: 'MinimalityExtra.affineSeptopertFamilyIsRupertOrSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.affineSeptopertFamilyIsRupertOrSymmetric

/-- info: 'MinimalityExtra.affineImageOfFamilyRupertOrSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.affineImageOfFamilyRupertOrSymmetric

-- Solids close to the Septopert family.
/-- info: 'MinimalityExtra.solidNearSeptopertWithoutMirrorRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearSeptopertWithoutMirrorRupert

/-- info: 'MinimalityExtra.nopertNearTheSeptopertIsInTheFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.nopertNearTheSeptopertIsInTheFamily

/-- info: 'MinimalityExtra.solidWithDominantLengthDifferenceRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidWithDominantLengthDifferenceRupert

/-- info: 'MinimalityExtra.solidNearSeptopertWithLongerAxisRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidNearSeptopertWithLongerAxisRupert

/-- info: 'MinimalityExtra.septopertWithUnequalAxesIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertWithUnequalAxesIsRupert

/-- info: 'MinimalityExtra.SameFaces.exampleLowerTip_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.SameFaces.exampleLowerTip_conditions

/-- info: 'MinimalityExtra.PiercingSum.Rows.exists_slide_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PiercingSum.Rows.exists_slide_large

/-- info: 'MinimalityExtra.PiercingSum.Rows.guard_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PiercingSum.Rows.guard_pos

/-- info: 'MinimalityExtra.PiercingSum.exists_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.PiercingSum.exists_slide

/-- info: 'MinimalityExtra.septopertFamilyWithAnyUnequalAxesRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertFamilyWithAnyUnequalAxesRupert

-- `EqualLengthsNearSeptopertOrSymmetric`.
example : MinimalityExtra.EqualLengthsNearSeptopertOrSymmetric := MinimalityExtra.equalLengthsNearSeptopertOrSymmetric

/-- info: 'MinimalityExtra.equalLengthsNearSeptopertOrSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.equalLengthsNearSeptopertOrSymmetric

-- `SolidWithASkewMirrorIsRupert`.
example : MinimalityExtra.SolidWithASkewMirrorIsRupert := MinimalityExtra.solidWithASkewMirrorIsRupert

-- `AffineSeptopertFamilyIsRupertOrSymmetric`.
example : MinimalityExtra.AffineSeptopertFamilyIsRupertOrSymmetric := MinimalityExtra.affineSeptopertFamilyIsRupertOrSymmetric

-- `AffineImageOfFamilyRupertOrSymmetric`.
example : MinimalityExtra.AffineImageOfFamilyRupertOrSymmetric := MinimalityExtra.affineImageOfFamilyRupertOrSymmetric

-- `UnequalTwistsOfSeptopertFamilyRupert`.
example : MinimalityExtra.UnequalTwistsOfSeptopertFamilyRupert :=
  MinimalityExtra.unequalTwistsOfSeptopertFamilyRupert

/-- info: 'MinimalityExtra.unequalTwistsOfSeptopertFamilyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.unequalTwistsOfSeptopertFamilyRupert
