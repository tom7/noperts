module

public import Minimality.SevenTypes
public import Minimality.Type16
public import Minimality.Type08SAT.LinkEIGHT

@[expose] public section

/-!
# Type 08: every solid with the faces of type 08 is Rupert

`hasInwardMotion_type08` (`LinkEIGHT.lean`) for the realizations of `sevenTypeFaces 7`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08.SAT

variable {x : Fin 7 → ℝ³}

/-- The facets of the encoder are faces of type 08. -/
theorem f08_mem (t : Fin 7) : f08 t ∈ sevenTypeFaces 7 := by fin_cases t <;> decide

/-- The facet `t` from the realization `hR`. -/
noncomputable def face08 (hR : RealizesFaces x (sevenTypeFaces 7)) (t : Fin 7) : Face16 x (f08 t) :=
  Face16.ofAffine (hR _ (f08_mem t)).choose (hR _ (f08_mem t)).choose_spec

/-- The seven facets of a realization of type 08. -/
noncomputable def fac08 (hR : RealizesFaces x (sevenTypeFaces 7)) : S0xFac 7 f08 x where
  f t := (face08 hR t).f
  N t := (face08 hR t).N
  hN t := (face08 hR t).hN
  zero t := (face08 hR t).zero
  neg t := (face08 hR t).neg

/-- **Type 08: every realizing solid has an inward motion.** -/
theorem hasInwardMotion_of_realizes08 (hR : RealizesFaces x (sevenTypeFaces 7)) : HasInwardMotion (univ.image x) :=
  hasInwardMotion_type08 (fac08 hR)

end Minimality.H08.SAT
