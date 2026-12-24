module
public import Minimality.SignSAT.SplitDec
public import Minimality.SignSAT.Top

@[expose] public section

/-!
# The shared SAT bridge: the row dispatcher `rowSK` with class clauses, and the top theorem of a core

A core can use facts about the class of shapes it treats: a list `U` of literals and a list `Cs` of clauses.  They are the rows
of family 26.  `rowSK U Cs` accepts the rows of `rowSc` (`SignSAT.SplitDec`), and the rows of family 26 that contain a clause
of `Cs`.  `caseSK_of_unsat`: if the numbered clauses are unsatisfiable and all rows pass, then every shape of the type for
which `U` and `Cs` hold is Rupert.  `holdsW_atom_ne` gives a class clause from an atom that is not zero.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.H16T.SAT
namespace Minimality.SignSAT
variable [Shape] [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK] [TieData] [TieOK]
variable {x : Fin 7 → ℝ³}

/-- The check of a decoded row: the dispatcher `rowSc`, or a family 26 row containing a class clause of the list `Cs`. -/
def rowSKc (U : List LitW) (Cs : List (List LitW)) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowSc U fam p cl || (fam == 26 && Cs.any fun C => coversW cl C)

/-- The check of a packed row. -/
def rowSK (U : List LitW) (Cs : List (List LitW)) (chunks : List (List W)) (n : Nat) : Bool :=
  rowSKc U Cs (SATRow.decRow n).1 (SATRow.decRow n).2.1 ((SATRow.decRow n).2.2.map (litOfCW chunks))

/-- A checked row holds under `rhoW` of every shape of the type that has no inward motion, given the class literals `U` and the class clauses `Cs`. -/
private theorem rowSKc_holds (U : List LitW) (Cs : List (List LitW)) (F : S0xFac Shape.nF fS x) (hx : Function.Injective x)
    (hNR : ¬ HasInwardMotion (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSKc U Cs fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSKc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowSc_holds U F hx hNR hG hU h1
  · simp only [Bool.and_eq_true, List.any_eq_true] at h2
    obtain ⟨-, C, hm, hc⟩ := h2
    exact HoldsW.of_covers (rhoW_proper _) hc (hC C hm)

/-- **Top theorem for a core with class clauses.**  If the numbered clauses are unsatisfiable and every packed
row passes `rowSK`, every shape of the type with `GeoOK` whose real data satisfy the class literals `U` and
the class clauses `Cs` has an inward motion. -/
theorem caseSK_of_unsat (chunks : List (List W)) (rows : List (List Nat)) (U : List LitW) (Cs : List (List LitW))
    (hA : CoreUnsat rows) (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK U Cs chunks n = true)
    (F : S0xFac Shape.nF fS x) (hG : GeoOK (geoF F))
    (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true) (hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C) : HasInwardMotion (univ.image x) := by
  by_contra hNR
  refine hA (fun i => evalW (rhoW (geoF F)) (nmOfW chunks i)) ?_
  intro ch hch n hn
  exact code_of_holdsW chunks _ n
    (rowSKc_holds U Cs F (inj_of_fac F) hNR hG hU hC (hall ch hch n hn))

/-- A lifted variable keeps its value. -/
theorem rhoW_base (g : Geo) (v : V) : rhoW g (W.base v) = rho g v := rfl

/-- A clause that holds the positive literals of an atom and of its negation holds when the atom is nonzero (`g.atom a ≠ 0`). -/
theorem holdsW_atom_ne {g : Geo} {a : V} (h : rho g a = decide (0 < g.atom a)) {cl : List LitW}
    (h1 : ((true, W.base a) : LitW) ∈ cl) (h2 : ((true, W.base (V.ng a)) : LitW) ∈ cl) (hne : g.atom a ≠ 0) :
    HoldsW (rhoW g) cl := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · refine ⟨_, h2, ?_⟩
    show evalL (rho g) (true, V.ng a) = true
    simp [evalL, rho, hl]
  · refine ⟨_, h1, ?_⟩
    show evalL (rho g) (true, a) = true
    simp [evalL, h, hl]

end Minimality.SignSAT
