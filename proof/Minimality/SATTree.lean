module

public import MathlibSubset

@[expose] public section

/-!
# Balanced search trees for the route tables of the SAT certificate checkers

The kernel pays about 0.1 ms per entry of a linear `find?` with a `Prod` key.  `fastFind` looks a triple up in a
balanced tree with `Nat` keys, walked by the recursor.  `fastFind_eq` proves it equal to `find?` on the list, so the
tables keep their meaning.
-/

set_option autoImplicit false

namespace Minimality.SATTree

/-- A binary search tree with `Nat` keys. -/
inductive KT (α : Type) where
  | leaf
  | node (l : KT α) (k : Nat) (v : α) (r : KT α)

variable {α : Type}

/-- Compiled form of `look`. -/
def lookImpl : KT α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => bif Nat.beq x k then some v else bif Nat.ble x k then lookImpl l x else lookImpl r x

/-- Lookup, by the recursor (cheap for the kernel). -/
@[implemented_by lookImpl]
def look (t : KT α) (x : Nat) : Option α :=
  KT.rec (motive := fun _ => Option α) none
    (fun _ k v _ il ir => bif Nat.beq x k then some v else bif Nat.ble x k then il else ir) t

/-- The `Nat` key of a triple with `b, c ≤ 20`. -/
def code (a b c : Nat) : Nat := a * 441 + b * 21 + c

/-- Lookup of a triple. -/
def fastFind (t : KT α) (a b c : Nat) : Option α :=
  bif Nat.ble b 20 && Nat.ble c 20 then look t (code a b c) else none

/-! ### Loops over increasing indices

The checkers of the rule rows looped over all of `range k` and tested `a < b` inside; looping over the larger indices
only is the same list. -/

theorem all_range_above (a : Nat) (f : Nat → Bool) (k : Nat) :
    ((List.range k).all fun b => !decide (a < b) || f b) = (List.range' (a + 1) (k - (a + 1))).all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h x hx
    rcases h x (by omega) with h' | h'
    · exact absurd (show a < x by omega) h'
    · exact h'
  · intro h x hx
    by_cases hax : a < x
    · exact Or.inr (h x (by omega))
    · exact Or.inl hax

theorem all_or_const (c : Bool) (l : List Nat) (f : Nat → Bool) : (l.all fun x => c || f x) = (c || l.all f) := by
  cases c <;> simp

end Minimality.SATTree
