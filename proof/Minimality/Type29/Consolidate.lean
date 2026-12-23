module

public import MathlibSubset
public import Minimality.Type29.PlanarRegion
public import Minimality.Type29.Tie356

/-!
# Type 29: the walls of 12-20 without the exceptions of the 356 tie and the order tie

`WallH4SN` (h4 also on the 356 tie) and `WallOrdSN` (the strict order wall) remove the antecedents
`(1 - t)(1 + c) + s e ≠ s k` and `(1 - t) K ≠ s κ` from the later walls: `u ≥ 0`, FarFails, the consequences of FarFails, `e < c`
for `k ≥ 1`, the SlidePerp reduction and `K < h s` for `k ≥ 1`.  The proofs are those of the original walls.
-/

@[expose] public section

noncomputable section

open Finset
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS

namespace Minimality.H29.Consolidate

variable {x : Fin 7 → ℝ³}

/-- `WallK2SN` without the tie guard. -/
def WallK2SNT (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
            N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))

end Minimality.H29.Consolidate
