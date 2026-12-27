import MinimalityLibrary
import Minimality

/-!
# The library of tools: axioms, and the names in its index

This file fails to build if a theorem of `MinimalityLibrary` uses more than the standard axioms, or if a theorem of `Minimality` that the index in
`MinimalityLibrary.lean` names doesn't exist any more.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let theorems := env.constants.map₁.toList.filter fun (name, info) => (`MinimalityLibrary).isPrefixOf name && info.isTheorem
  if theorems.isEmpty then throwError "no theorems found"
  for (name, _) in theorems do
    for a in ← liftCoreM (collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{name} depends on {a}"

open Lean Elab Command in
run_cmd do
  let some doc := getModuleDoc? (← getEnv) `MinimalityLibrary | throwError "the index is missing"
  let text := "\n".intercalate (doc.toList.map (·.doc))
  -- Every second part is between two backquotes.
  let names := (text.splitOn "`").filter fun s => s.startsWith "Minimality." && !s.endsWith ".md"
  if names.length < 10 then throwError "the index has only {names.length} names"
  for s in names do
    unless (← getEnv).contains s.toName do throwError "the index names {s}, which doesn't exist"
