module

public import Minimality.Type08SAT.KDec

@[expose] public section

/-!
# Type 08: the dispatcher with class clauses (`rowSK`) and the top theorem `caseSK_of_unsat`

The dispatcher `rowSc` of `KDec` accepts a family 26 row only as a single literal of the class unit list `U`.  A core
with a class *clause* (a case hypothesis: "one of these atoms is nonzero") has one family 26 row with several literals.
`rowSKc U Cs fam p cl` is `rowSc U fam p cl`, or a family 26 row whose literals include all of the class clauses `Cs`
(`coversW cl C`).  Soundness needs `HoldsW (rhoW (geoF F)) C`.  Same construction as the type 29 `rowKc`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08K.SAT
open Minimality.H29.SAT Minimality.H16T.SAT Minimality.H08.SAT

variable {x : Fin 7 → ℝ³}

/-- The check of a decoded row: the dispatcher `rowSc`, or a family 26 row containing a class clause of the list `Cs`. -/
def rowSKc (U : List LitW) (Cs : List (List LitW)) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowSc U fam p cl || (fam == 26 && Cs.any fun C => coversW cl C)

/-- The check of a packed row. -/
def rowSK (U : List LitW) (Cs : List (List LitW)) (chunks : List (List W)) (n : Nat) : Bool :=
  rowSKc U Cs (SATRow.decRow n).1 (SATRow.decRow n).2.1 ((SATRow.decRow n).2.2.map (litOfCW chunks))

/-- A checked row holds under `rhoW` of every non-Rupert type 08 shape, given the class literals `U` and the the class clauses `Cs`. -/
private theorem rowSKc_holds (U : List LitW) (Cs : List (List LitW)) (F : S0xFac 7 f08 x) (hx : Function.Injective x)
    (hNR : ¬ IsRupert (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSKc U Cs fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSKc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowSc_holds U F hx hNR hG hU h1
  · simp only [Bool.and_eq_true, List.any_eq_true] at h2
    obtain ⟨-, C, hm, hc⟩ := h2
    exact HoldsW.of_covers (rhoW_proper _) hc (hC C hm)

/-- **Top theorem for a type 08 core with class clauses.**  If the numbered clauses are unsatisfiable and every packed
row passes `rowSK`, every type 08 shape of the chirality `0 < [2053]` whose real data satisfy the class literals `U` and
the class clauses `Cs` is Rupert. -/
theorem caseSK_of_unsat (chunks : List (List W)) (rows : List (List Nat)) (U : List LitW) (Cs : List (List LitW))
    (hA : Minimality.SignSAT.CoreUnsat rows) (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK U Cs chunks n = true)
    (F : S0xFac 7 f08 x) (hchir : 0 < det3 (x 0 - x 2) (x 5 - x 2) (x 3 - x 2))
    (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true) (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C) : IsRupert (univ.image x) := by
  by_contra hNR
  have hG := geoOK_of F hchir
  refine hA (fun i => evalW (rhoW (geoF F)) (nmOfW chunks i)) ?_
  intro ch hch n hn
  exact code_of_holdsW chunks _ n
    (rowSKc_holds U Cs F (inj_of_fac F) hNR hG hU hC (hall ch hch n hn))

end Minimality.H08K.SAT
