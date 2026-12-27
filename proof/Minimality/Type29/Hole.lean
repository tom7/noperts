module

public import Minimality.GenericLeaves
public import Minimality.SilS0XD
public import Minimality.Type29Faces
public import Minimality.Type29.KSAT.K1CornerOB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.H21 Minimality.H29K1

namespace Minimality.H29

/-!
# Type 29: the class K1 and the corner stratum Z

`K1_29` is the class K1 of the normal form, `Z29` says that the three edges 63, 64, 65 are at right angles, and `LexAny29` is the lexicographic criterion for the facets of type 29.
`StageGDomain` is the domain of the final argument.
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

/-- Class K1a, the obtuse corner `OB6`, off the stratum `Z`. -/
structure StageGDomain {x : Fin 7 → ℝ³} (N : NF29 x) : Prop where
  ha2 : N.a2 < 0
  hb0 : 0 < N.b0
  hV : N.V < 0
  hOB : OB6 x
  hZ : ¬ Z29 x

end Minimality.H29
