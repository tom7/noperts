/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailLam2Split
public import Minimality.Q45
public import Minimality.Type24HoleReduce
public import Minimality.Type24CornerOpen
public import Minimality.TailSplit
public import Minimality.TailK2Wire
public import Minimality.TailK2Close
public import Minimality.Type24SAT.Facets24

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailQ45Loci

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Corner
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailK2Close
  Minimality.TailLam2Split Minimality.T24.Q45

/-! ### 1. Extracting `Q45Special'` from `CoreRestDomain` + `Q45HalfPred` -/

/-- On `CoreRestDomain` inside `Q45HalfPred`, `Hole24.Region24` forces `Q45.Q45Special' F`. -/
theorem q45Special_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hq : Q45HalfPred F) : Q45Special' F := by
  rcases hdom.2.1.2.2.2 with ⟨_, hsp⟩ | ⟨hnq, _⟩
  · exact hsp
  · exact absurd hq hnq

/-! ### 2. Named locus `Prop`s for every special-position locus of `Q45Special'` -/

/-! ### 3. Assembling `TailLam2Split.TailQ45CoreOpen` from the 23 named loci -/

end Minimality.TailQ45Loci
