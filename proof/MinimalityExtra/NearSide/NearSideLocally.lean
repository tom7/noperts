module

public import MinimalityExtra.NearSide.AngleY
public import MinimalityExtra.NearSide.TwoAngles

/-!
# One wrong sign on the near side: the solid is locally Rupert

The three inequalities between real numbers `angleK`, `angleT`, `angleY` give the three acute angles, and so `OneWrongSignOnNearSideLocally`.
-/

@[expose] public section

namespace MinimalityExtra

/-- **The three acute angles.** -/
theorem threeAcuteAnglesOfNotLocally : ThreeAcuteAnglesOfNotLocally :=
  threeAcuteAnglesOfNotLocally_of_real OneWrongSignAngles.angleK OneWrongSignAngles.angleT NearSideY.angleY

/-- **One wrong sign on the near side.** -/
theorem oneWrongSignOnNearSideLocally : OneWrongSignOnNearSideLocally :=
  nearSideOfThreeAcuteAngles.1 threeAcuteAnglesOfNotLocally

end MinimalityExtra

/-- info: 'MinimalityExtra.threeAcuteAnglesOfNotLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.threeAcuteAnglesOfNotLocally

/-- info: 'MinimalityExtra.oneWrongSignOnNearSideLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.oneWrongSignOnNearSideLocally
