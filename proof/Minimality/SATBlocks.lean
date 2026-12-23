module

@[expose] public section

/-!
# Checking a chunk of certificate rows in blocks

The kernel keeps every term it reduces until the declaration it is checking is done, so the memory needed by
`(l.all p) = true := by decide +kernel` grows with the length of `l`.  `decide_blocks` proves the same statement by
checking 25 rows at a time, each block in its own auxiliary declaration, after which the kernel frees its caches.
-/

set_option autoImplicit false

namespace Minimality

/-- A list passes a check if its first `n` entries and the rest both pass. -/
theorem all_of_take_drop {α : Type} {p : α → Bool} {l : List α} (n : Nat) (h₁ : (l.take n).all p = true)
    (h₂ : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h₁, h₂]
  rfl

/-- Prove `(l.all p) = true` by `decide +kernel` on blocks of 25 entries: fifteen blocks and then the rest, which covers
chunks of 400 rows; a longer list is still proved, with a larger last block. -/
macro "decide_blocks" : tactic =>
  `(tactic| (iterate 15 refine Minimality.all_of_take_drop 25 (by decide +kernel) ?_
             decide +kernel))

end Minimality
