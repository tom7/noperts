module

public meta import Lean.Elab.Term
public import Minimality.SAT.Checker

/-!
Compact literals for LRAT data.  `lrat_steps% "..."` and `lrat_cnf% "..."`
build the list terms directly (raw natural literals), without the parser,
the elaborator or the compiler seeing each number.  The result is an ordinary
term which the kernel checks like any other.

Steps: one per line, `id lit .. 0 hint ..`.  Clauses: one per line, `lit ..`.
-/

open Lean Elab Term

public meta section

namespace Minimality.SAT.Lit

def nats (line : String) : TermElabM (List Nat) :=
  (line.splitOn " ").filterMapM fun w => do
    if w.isEmpty then return none
    let some n := w.toNat? | throwError "lrat literal: not a number: {w}"
    return some n

def natT : Expr := mkConst ``Nat

def mkList (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def natList (l : List Nat) : Expr := mkList natT (l.toArray.map mkRawNatLit)

syntax (name := lratSteps) "lrat_steps% " str : term
syntax (name := lratCnf) "lrat_cnf% " str : term

@[term_elab lratSteps] def elabSteps : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let clT := mkApp (mkConst ``List [.zero]) natT
  let pairT := mkApp2 (mkConst ``Prod [.zero, .zero]) clT clT
  let stepT := mkApp2 (mkConst ``Prod [.zero, .zero]) natT pairT
  let mut out : Array Expr := #[]
  for line in s.splitOn "\n" do
    let ws ← nats line
    match ws with
    | [] => pure ()
    | id :: rest =>
      let lits := rest.takeWhile (· != 0)
      let hints := (rest.dropWhile (· != 0)).drop 1
      let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) clT clT
        (natList lits) (natList hints)
      out := out.push <| mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natT pairT
        (mkRawNatLit id) pair
  return mkList stepT out

@[term_elab lratCnf] def elabCnf : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let clT := mkApp (mkConst ``List [.zero]) natT
  let mut out : Array Expr := #[]
  for line in s.splitOn "\n" do
    let ws ← nats line
    unless ws.isEmpty do out := out.push (natList ws)
  return mkList clT out

end Minimality.SAT.Lit
