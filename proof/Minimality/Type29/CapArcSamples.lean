module

public import MathlibSubset
public import Basic
public import Minimality.GenericAffineSamples
public import Minimality.LevelCorner
public import Minimality.LinkDSP24
public import Minimality.SAT.Lit
public import Minimality.SATBlocks
public import Minimality.SVC
public import Minimality.Sym24Transport
public import Minimality.Type24SAT.K24.Wire24
public import Minimality.Type24SAT.Tie.DataNotation
public import Minimality.Type24SAT.Tie.TRule
public import Minimality.Type29.GA
public import Minimality.Type29.TSAT.TRule

@[expose] public section

open Finset

namespace Minimality.H29

/-- The samples of `GenericAffineSamples` on the unit arc. -/
noncomputable abbrev capArcSamples (C : Finset ℝ) : Finset ℝ :=
  GenericAffineSamples.samples 0 1 C

/-- Nonconstant rows are cut at their unique zero. Each row is a
pair of intercept and slope. -/
noncomputable abbrev capAffineCuts (R : Finset (ℝ × ℝ)) : Finset ℝ :=
  GenericAffineSamples.affineCuts R

end Minimality.H29

open scoped RealInnerProductSpace

namespace Minimality.H21

end Minimality.H21

open Filter
open scoped Topology

namespace Minimality.H21

end Minimality.H21

namespace Minimality.H29

end Minimality.H29
