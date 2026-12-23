module

public import MathlibSubset
public import Minimality.Type24SAT.Geo.Top
public import Minimality.Type24SAT.Tie.TTop

@[expose] public section

/-!
# Type 24: the dispatcher with several class clauses (`rowKs`) and the top theorem `caseKs_of_unsat`

The dispatcher `rowWc` handles family 26 rows with a single literal of the class unit list `U`.  A core can also have class
clauses, with one family 26 row of several literals each: `rowKs U Cs` accepts a family 26 row that contains one of the
clauses of `Cs` (as `Type29/KSAT/NfZB` does for type 29).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.T24.SAT (s0x_S24)

namespace Minimality.H24K.SAT
open Minimality.H24.SAT Minimality.H29.SAT Minimality.H24T.SAT

variable {x : Fin 7 → ℝ³}

/-- The check of a decoded row: the tree's `rowWc`, or a family 26 row containing one of the class clauses `Cs`. -/
def rowKsc (U : List LitW) (Cs : List (List LitW)) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowWc U fam p cl || (fam == 26 && Cs.any fun C => coversW cl C)

/-- A checked row holds under `rhoW` of every non-Rupert type 24 shape, given the class literals `U` and clauses `Cs`. -/
theorem rowKsc_holds (U : List LitW) (Cs : List (List LitW)) (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (hNR : ¬ IsRupert (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowKsc U Cs fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowKsc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowWc_holds U F hx hNR hG hU h1
  · simp only [Bool.and_eq_true, List.any_eq_true] at h2
    obtain ⟨-, C, hC', hc⟩ := h2
    exact HoldsW.of_covers (rhoW_proper _) hc (hC C hC')

end Minimality.H24K.SAT
