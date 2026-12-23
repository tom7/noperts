module

public import Minimality.Type24SAT.K24.KDecs
public import Minimality.Type24SAT.K24.QFac

@[expose] public section

/-!
# Type 24: the dispatcher with the split families 40 to 45 (`rowSK`) and the top theorem `caseSK_of_unsat`

`rowSK U Cs` is `rowKs U Cs` of `KDecs` (class units `U`, class clauses `Cs`), or a row of a split family of `SSplit` or `QFac`:
* 40 (split rule; `p = [kind, key, side, pp, 0, aux]`, `aux` = the mask of the sibling rule `17 e pp mask ..` for kind 0, the zero
  facet `zs` of the sibling `23 t f sd pp mask zs ..` for kind 1, stored `999` for none);
* 41 (certificate; `p = [0, kind, key, side, a, cc, sig]`, `sig` stored `+1000` if negative; the cycle is read off the `sf` literal);
* 42 and 43 (`Q` zero sums, `p = [key, e1, e2]`), 44 (`p = [kind, key, e1, e2]`), 45 (QFAC, `p = [kind, key, e1, e2, A]`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.T24.SAT (s0x_S24)

namespace Minimality.H24K.SAT
open Minimality.H29.SAT Minimality.H24.SAT Minimality.H24T.SAT

variable {x : Fin 7 → ℝ³}

/-- The cycle of the flag `sf kind view f sd _` of a family 41 row (its literal there is negative: `-sf`). -/
def sfCycOf (cl : List LitW) (kind view f sd : Nat) : List Nat :=
  (cl.findSome? fun l => match l with
    | (_, .sf k' v' f' sd' c) => if k' == kind && v' == view && f' == f && sd' == sd then some c else none
    | _ => none).getD []

/-- The check of a split family row (40 to 45). -/
def rowSplit (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  (fam == 40 && (if p.getD 0 0 == 0 then split0OK (p.getD 1 0) (p.getD 3 0) (p.getD 5 0) cl
      else split1OK (p.getD 1 0 / 32) (p.getD 1 0 % 32) (p.getD 2 0) (p.getD 3 0) (zs1Of (p.getD 5 0)) cl)) ||
  (fam == 41 &&
    (let kind := p.getD 1 0
     let view := if kind == 0 then p.getD 2 0 else p.getD 2 0 / 32
     let f := if kind == 0 then 0 else p.getD 2 0 % 32
     certOK kind view f (p.getD 3 0) (p.getD 4 0) (p.getD 5 0) (if toI (p.getD 6 0) == 1 then 1 else 0)
       (sfCycOf cl kind view f (p.getD 3 0)) cl)) ||
  (fam == 42 && chk42 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) cl) ||
  (fam == 43 && chk43 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) cl) ||
  (fam == 44 && chk44 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) cl) ||
  (fam == 45 && chk45 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) (p.getD 4 0) cl)

/-- A checked split row holds under `rhoW` of every non-Rupert type 24 shape with `GeoOK`. -/
private theorem rowSplit_holds (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (hNR : ¬ IsRupert (univ.image x)) (hG : GeoOK (geoF F))
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSplit fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSplit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨-, h0⟩ | ⟨-, h1⟩) | ⟨-, h2⟩) | ⟨-, h3⟩) | ⟨-, h4⟩) | ⟨-, h5⟩
  · by_cases hk : p.getD 0 0 = 0
    · rw [ite_eq_left (by simpa using hk)] at h0
      exact split0OK_sound F hx hNR hG h0
    · rw [ite_eq_right (by simpa using hk)] at h0
      exact split1OK_sound F hx hNR hG h0
  · exact certOK_sound hG h1
  · exact chk42_sound hG h2
  · exact chk43_sound hG h3
  · exact chk44_sound _ h4
  · exact chk45_sound hG h5

/-- The check of a decoded row: `rowKsc`, or a split family row. -/
def rowSKc (U : List LitW) (Cs : List (List LitW)) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowKsc U Cs fam p cl || rowSplit fam p cl

/-- The check of a packed row. -/
def rowSK (U : List LitW) (Cs : List (List LitW)) (chunks : List (List W)) (n : Nat) : Bool :=
  rowSKc U Cs (decRow n).1 (decRow n).2.1 ((decRow n).2.2.map (litOfCW chunks))

/-- **Top theorem for a type 24 core with split rows.**  If the numbered clauses are unsatisfiable and every row passes its check,
every type 24 shape of the chirality `[0126] < 0` that satisfies the class literals `U` and all class clauses `Cs` is Rupert. -/
theorem caseSK_of_unsat (chunks : List (List W)) (rows : List (List Nat)) (U : List LitW) (Cs : List (List LitW))
    (hA : CoreUnsat rows) (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK U Cs chunks n = true)
    (F : S0xFac 9 s0x_S24 x) (hchir : det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0)
    (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true) (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C) :
    IsRupert (univ.image x) := by
  by_contra hNR
  have hG := geoOK_of F hchir
  refine hA (fun i => evalW (rhoW (geoF F)) (nmOfW chunks i)) ?_
  intro ch hch n hn
  refine code_of_holdsW chunks _ n ?_
  rcases Bool.or_eq_true _ _ |>.mp (hall ch hch n hn) with h | h
  · exact rowKsc_holds U Cs F (inj_of_fac F) hNR hG hU hC h
  · exact rowSplit_holds F (inj_of_fac F) hNR hG h

end Minimality.H24K.SAT
