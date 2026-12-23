module

public import Minimality.GenericLeaves
public import Minimality.Type29Faces
public import Minimality.Type29.GA
public import Minimality.Type29.KSAT.K1CornerOB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

/-!
# Type 29: Single Named Open Hole (`Hole29`)

Isolates the open Type-29 case (class `K1` on `OB6` off `Z`, under `H29GenResid N.facets`) as a
named predicate `Hole29 x N` in `Minimality.lean`, also negating the generic `S0xFac` Rupert
leaves (`AnyFaceChord29`, `LexAny29`, `SplitAny29`).
-/

/-- Generic lexicographic closed-cell leaf on Type 29. -/
abbrev LexAny29 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) : Prop :=
  LexAny F

/-- Type-29 class K1 (`a2 < 0 < b0, V < 0` or `0 < a2, b0 < 0 < V`). -/
def K1_29 {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  (N.a2 < 0 ∧ 0 < N.b0 ∧ N.V < 0) ∨ (0 < N.a2 ∧ N.b0 < 0 ∧ 0 < N.V)

/-- Type-29 corner stratum `Z` (vertex 6 trirectangular). -/
def Z29 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 3 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0

end Minimality.H29
