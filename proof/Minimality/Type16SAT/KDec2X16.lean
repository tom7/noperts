module

public import Minimality.SATRow
public import MathlibSubset
public import Minimality.Type16SAT.KDecK16
public import Minimality.Type16SAT.Shape

@[expose] public section

/-!
# Type 16: the dispatcher with two class clauses (`rowSK2X`, `caseSK2X_of_unsat`)

`rowSK2Xc U C C2` is `rowSKc U C` (`KDecK16`), or a family 26 row containing the second class clause `C2`.  For the cores whose
case is "some entry of `Z` is nonzero and some entry of the `sigma16` image of `Z` is nonzero" (`Cls16ZZ`).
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

/-- The check of a decoded row: `rowSKc` with the first clause `C`, or a family 26 row containing `C2`. -/
def rowSK2Xc (U C C2 : List LitW) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowSKc U C fam p cl || (fam == 26 && coversW cl C2)

/-- The check of a packed row. -/
def rowSK2X (U C C2 : List LitW) (chunks : List (List W)) (n : Nat) : Bool :=
  rowSK2Xc U C C2 (Minimality.SATRow.decRow n).1 (Minimality.SATRow.decRow n).2.1 ((Minimality.SATRow.decRow n).2.2.map (litOfCW chunks))

/-- A checked row holds under `rhoW` of every non-Rupert type 16 shape. -/
private theorem rowSK2Xc_holds (U C C2 : List LitW) (F : S0xFac 8 V2.fIdx x) (hx : Function.Injective x)
    (hNR : ¬ IsRupert (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    (hC : HoldsW (rhoW (geoF F)) C) (hC2 : HoldsW (rhoW (geoF F)) C2)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSK2Xc U C C2 fam p cl = true) :
    HoldsW (rhoW (geoF F)) cl := by
  unfold rowSK2Xc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowSKc_holds U C F hx hNR hG hU hC h1
  · simp only [Bool.and_eq_true] at h2
    exact HoldsW.of_covers (rhoW_proper _) h2.2 hC2

/-- **Top theorem for a type 16 core with two class clauses.** -/
theorem caseSK2X_of_unsat (chunks : List (List W)) (rows : List (List Nat)) (U C C2 : List LitW)
    (hA : Minimality.SignSAT.CoreUnsat rows) (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK2X U C C2 chunks n = true)
    (F : S0xFac 8 V2.fIdx x) (hchir : 0 < det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3))
    (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true) (hC : HoldsW (rhoW (geoF F)) C)
    (hC2 : HoldsW (rhoW (geoF F)) C2) : IsRupert (univ.image x) := by
  by_contra hNR
  have hG := geoOK_of F hchir
  refine hA (fun i => evalW (rhoW (geoF F)) (nmOfW chunks i)) ?_
  intro ch hch n hn
  exact code_of_holdsW chunks _ n
    (rowSK2Xc_holds U C C2 F (inj_of_fac F) hNR hG hU hC hC2 (hall ch hch n hn))

end Minimality.H16K.SAT
