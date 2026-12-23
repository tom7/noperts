module

public import Minimality.Type16SAT.KDec16

@[expose] public section

/-!
# Type 16: the dispatcher with a class clause (`rowSK`) and the top theorem `caseSK_of_unsat`

The dispatcher `rowSc` of `KDec16` accepts a family 26 row only as a single literal of the class unit list `U`.  A core
with a class *clause* (a case hypothesis: "one of these atoms is nonzero") has one family 26 row with several literals.
`rowSKc U C fam p cl` is `rowSc U fam p cl`, or a family 26 row whose literals include all of the class clause `C`
(`coversW cl C`).  Soundness needs `HoldsW (rhoW (geoF F)) C`.  Same construction as the type 29 `rowKc`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16K.SAT
open Minimality.H29.SAT Minimality.H16.SAT Minimality.H16T.SAT

variable {x : Fin 7 → ℝ³}

/-- The check of a decoded row: the dispatcher `rowSc`, or a family 26 row containing the class clause `C`. -/
def rowSKc (U C : List LitW) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowSc U fam p cl || (fam == 26 && coversW cl C)

/-- A checked row holds under `rhoW` of every non-Rupert type 16 shape, given the class literals `U` and the class
clause `C`. -/
theorem rowSKc_holds (U C : List LitW) (F : S0xFac 8 V2.fIdx x) (hx : Function.Injective x)
    (hNR : ¬ IsRupert (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    (hC : HoldsW (rhoW (geoF F)) C)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSKc U C fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSKc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowSc_holds U F hx hNR hG hU h1
  · simp only [Bool.and_eq_true] at h2
    exact HoldsW.of_covers (rhoW_proper _) h2.2 hC

end Minimality.H16K.SAT
