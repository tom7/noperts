module

public import MinimalityExtra
public import MinimalityExtra.FoldSeven
public import MinimalityExtra.FourDim
public import MinimalityExtra.StretchedShadow

/-!
# Proofs and axiom checks: passages in general

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

/-- info: 'MinimalityExtra.rupertIffSomeLiftMovesInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rupertIffSomeLiftMovesInside

/-- info: 'MinimalityExtra.rupertIffInteriorPointsMatchDistances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rupertIffInteriorPointsMatchDistances

/-- info: 'MinimalityExtra.affineMapWithTwoSquaresIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.affineMapWithTwoSquaresIsRupert

/-- info: 'MinimalityExtra.sevenHeightsAreOneFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenHeightsAreOneFold

/-- info: 'MinimalityExtra.eightHeightsNeedNotBeOneFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.eightHeightsNeedNotBeOneFold

/-- info: 'MinimalityExtra.sevenVertexRupertIffOneFoldMovesInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.sevenVertexRupertIffOneFoldMovesInside

/-- info: 'MinimalityExtra.rupertIffAStretchedShadowFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.rupertIffAStretchedShadowFits
