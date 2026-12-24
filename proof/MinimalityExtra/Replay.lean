module

public meta import Lean.Elab.Command

/-!
# Replaying a proof with a stronger conclusion

Suppose that a long chain of theorems about a predicate `P` uses only a few facts about `P`, and that
a predicate `Q` satisfies the same facts. Then the whole chain holds for `Q`. The command

`replay_theorem foo as bar where P, P_fact₁, ... => Q, Q_fact₁, ...`

carries this out: It copies the proof of `foo`, and the proofs of all theorems and definitions below it
whose statement mentions `P`, with every constant on the left replaced by the one on the right,
and calls the copy of `foo` `bar`. All other copies are private. This is the method of Mathlib's
`to_additive`. Each copy is an ordinary declaration that the kernel checks, so nothing has to be trusted
about the command: If some proof uses another property of `P`, its copy is rejected.

The proofs have to be visible, so the modules that contain them must be imported with `import all`
(the error message names a missing one).
-/

public meta section

namespace MinimalityExtra.Replay

open Lean Elab Command

/-- The copies made so far, and the constants known to need none. -/
structure State where
  /-- a constant and its copy -/
  copy : Std.HashMap Name Name
  /-- the constants that do not depend on the replaced ones -/
  same : Std.HashSet Name := {}

/-- The expression with every copied constant replaced by its copy. -/
def replaceConsts (copy : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const c ls => (copy[c]?).map (.const · ls)
    | _ => none

/-- Makes the copy of `c`, called `name?` if given, after those of the constants it needs. Constants of
modules before number `first`, and those that do not mention a replaced constant, are kept. Returns
whether there is a copy. -/
partial def visit (first : Nat) (c : Name) (name? : Option Name := none) :
    StateRefT State CoreM Bool := do
  if (← get).copy.contains c then return true
  if (← get).same.contains c then return false
  let env ← getEnv
  let keep : StateRefT State CoreM Bool := do
    modify fun s => { s with same := s.same.insert c }
    return false
  let some idx := env.getModuleIdxFor? c | keep
  if idx.toNat < first then return ← keep
  let some info := env.find? c | throwError "unknown constant {c}"
  let visitAll (e : Expr) : StateRefT State CoreM Bool :=
    e.getUsedConstants.foldlM (fun b d => return (← visit first d) || b) false
  let mod := env.header.moduleNames[idx.toNat]!
  let inType ← match info with
    | .inductInfo v =>
      -- marked before its constructors, whose types mention it
      modify fun s => { s with same := s.same.insert c }
      v.ctors.foldlM (fun b k => do
        let some ki := env.find? k | return b
        return (← visitAll ki.type) || b) (← visitAll v.type)
    | _ => visitAll info.type
  let name := name?.getD (mkPrivateName env (`Replay ++ privateToUserName c))
  let add (value : Expr) (mk : Name → Expr → Expr → Declaration) : StateRefT State CoreM Bool := do
    if (← getEnv).contains name then throwError "two copies would be called {name}"
    let copy := (← get).copy
    addDecl (mk name (replaceConsts copy info.type) (replaceConsts copy value))
    modify fun s => { s with copy := s.copy.insert c name }
    return true
  match info with
  | .thmInfo v =>
    unless inType do return ← keep
    discard <| visitAll v.value
    add v.value fun n t p => .thmDecl { v with name := n, type := t, value := p, all := [n] }
  | .defnInfo v =>
    unless (← visitAll v.value) || inType do return ← keep
    add v.value fun n t p => .defnDecl { v with name := n, type := t, value := p, all := [n] }
  | _ =>
    unless inType do return ← keep
    throwError "cannot copy {c}: its proof is not visible (try `import all {mod}`), \
      or it is neither a theorem nor a definition"

/-- `replay_theorem foo as bar where P, fact, ... => Q, fact', ...` proves `bar`, the statement of
`foo` with the constants on the left replaced by those on the right, by the same replacement in the proof
of `foo` and in all theorems and definitions below it that mention a replaced constant. The first
constant on the left has to be the oldest one. -/
elab "replay_theorem " src:ident " as " dst:ident " where " ls:sepBy1(ident, ", ") " => "
    rs:sepBy1(ident, ", ") : command => liftCoreM do
  let resolve (i : Ident) : CoreM Name := realizeGlobalConstNoOverloadWithInfo i
  let ls ← ls.getElems.mapM resolve
  let rs ← rs.getElems.mapM resolve
  unless ls.size = rs.size do throwError "the two lists have different lengths"
  let env ← getEnv
  let some first := env.getModuleIdxFor? ls[0]! | throwError "{ls[0]!} is not imported"
  let src ← resolve src
  let copied ← (visit first.toNat src ((← getCurrNamespace) ++ dst.getId)).run'
    { copy := Std.HashMap.ofList (ls.zip rs).toList }
  unless copied do throwError "{src} does not mention {ls[0]!}"

end MinimalityExtra.Replay

end
