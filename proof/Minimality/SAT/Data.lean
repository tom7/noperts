module

public meta import Lean.Elab.Term

/-!
Compact literals for generated SAT data, beside `Minimality.SAT.Lit`.

* `nats% "5 0x1f .."`: a list of naturals, decimal or hexadecimal.
* `prefix_terms% W V "base br 0 1 2 3 .."`: a list of terms of the inductive type `W`, each in prefix notation: a constructor of
  `W`, or else of `V`, and then its arguments.  Every constructor takes a fixed number of arguments, so no parentheses are
  needed.  The other tokens are naturals, `T` and `F` for the Booleans, and `[ 0 1 2 ]` for a list of naturals.

Tokens are separated by spaces or line breaks.  The list is built directly, with raw natural literals, without the parser, the
elaborator or the compiler seeing each entry.  The result is an ordinary term, which the kernel checks like any other.
-/

open Lean Elab Term

public meta section

namespace Minimality.SAT.Data

def tokens (s : String) : List String :=
  ((s.splitOn "\n").flatMap (·.splitOn " ")).filter (!·.isEmpty)

def hex? (s : List Char) : Option Nat :=
  s.foldlM (init := 0) fun n c =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - 48))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 87)) else none

def nat? (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: r => hex? r
  | _ => s.toNat?

def mkList (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l) (mkApp (mkConst ``List.nil [.zero]) ty)

/-- A constructor of the first type that has one of this name, and its number of arguments. -/
def ctor? (env : Environment) (tys : List Name) (s : String) : Option (Expr × Nat) :=
  tys.findSome? fun ty =>
    match env.find? (.str ty s) with
    | some (.ctorInfo c) => some (mkConst c.name, c.numFields)
    | _ => none

/-- One prefix term. -/
partial def term (env : Environment) (tys : List Name) : List String → Except String (Expr × List String)
  | [] => .error "unexpected end"
  | "T" :: r => .ok (mkConst ``Bool.true, r)
  | "F" :: r => .ok (mkConst ``Bool.false, r)
  | "[" :: r => do
    let xs := r.takeWhile (· != "]")
    let ns ← xs.mapM fun x => (nat? x).elim (.error s!"not a number: {x}") .ok
    return (mkList (mkConst ``Nat) (ns.toArray.map mkRawNatLit), r.drop (xs.length + 1))
  | s :: r =>
    match nat? s with
    | some n => .ok (mkRawNatLit n, r)
    | none => do
      let some (c, k) := ctor? env tys s | .error s!"unknown token: {s}"
      let mut e := c
      let mut r := r
      for _ in [0:k] do
        let (a, r') ← term env tys r
        e := mkApp e a
        r := r'
      return (e, r)

partial def terms (env : Environment) (tys : List Name) (l : List String) (out : Array Expr) :
    Except String (Array Expr) :=
  if l.isEmpty then .ok out else do
    let (e, r) ← term env tys l
    terms env tys r (out.push e)

syntax (name := natsLit) "nats% " str : term
syntax (name := prefixTerms) "prefix_terms% " ident ident str : term

@[term_elab natsLit] def elabNats : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let ns ← (tokens s).mapM fun x => do
    let some n := nat? x | throwError "nats%: not a number: {x}"
    return mkRawNatLit n
  return mkList (mkConst ``Nat) ns.toArray

@[term_elab prefixTerms] def elabPrefixTerms : TermElab := fun stx _ => do
  let some s := stx[3].isStrLit? | throwUnsupportedSyntax
  let tW ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let tV ← realizeGlobalConstNoOverloadWithInfo stx[2]
  match terms (← getEnv) [tW, tV] (tokens s) #[] with
  | .ok out => return mkList (mkConst tW) out
  | .error e => throwError "prefix_terms%: {e}"

end Minimality.SAT.Data
