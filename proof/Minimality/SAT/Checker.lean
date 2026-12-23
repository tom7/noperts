module

@[expose] public section
/-!
# a small verified RUP (LRAT-hint) checker, shared by all SAT routes

Literal code `c`: variable `c / 2`, positive iff `c % 2 = 0`.  A clause is a `List Nat`.
The clause database is a binary trie keyed by clause id (depth `D`).  The partial assignment during
unit propagation is a Nat bitmask over literal codes (bit `l` set = literal `l` is true).
-/
set_option autoImplicit false
set_option linter.unusedVariables false

namespace Minimality.SAT.Checker

abbrev Cl := List Nat

def Sat (ρ : Nat → Bool) (l : Nat) : Prop := ((l % 2 == 0) == ρ (l / 2)) = true
def SatCl (ρ : Nat → Bool) (c : Cl) : Prop := ∃ l ∈ c, Sat ρ l

/-! ## The trie -/

/-! ## Unit propagation driven by hints -/

/-! ## The proof steps and the whole check -/

abbrev Step := Nat × Cl × List Nat

/-! ## Chunked checking: each chunk is one kernel declaration, the derived clauses are passed forward as data -/

end Minimality.SAT.Checker

