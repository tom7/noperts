module

public import Minimality.SAT.Checker
public import Minimality.Type08SAT.Dec

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# Type 08, link, shared part (J8): comparing the decoded rows with the checker's CNF chunk by chunk

Copy of `Type29/SAT/LinkBase` over the type 08 decoder `Minimality.H08.SAT.decRow` (`digs 128`, so it is no longer the
type 29 `decRow`).  `cnfOfRows08 rows` is the checker's view of the packed rows.  `chkAt16 rows c o` says the decoded rows,
chunk by chunk, are consecutive slices of `c` starting at offset `o`; one `decide +kernel` per chunk keeps the kernel's cache small.
-/

namespace Minimality.H08K.SAT

open Minimality.SAT.Checker

/-- The CNF of a core as the checker sees it: the decoded rows (type 08 decoder), in order. -/
def cnfOfRows08 (rows : List (List Nat)) : List Cl :=
  rows.flatMap fun ch => ch.map fun n => (Minimality.H08.SAT.decRow n).2.2

/-- The chunks `rows` decode to consecutive slices of `c` from offset `o` on, and nothing is left. -/
def chkAt16 : List (List Nat) → List Cl → Nat → Prop
  | [], c, o => c.drop o = []
  | r :: rs, c, o => (c.drop o).take r.length = cnfOfRows08 [r] ∧ chkAt16 rs c (o + r.length)

theorem cnfOfRows08_of_chkAt : ∀ (rs : List (List Nat)) (c : List Cl) (o : Nat), chkAt16 rs c o →
    cnfOfRows08 rs = c.drop o
  | [], c, o, h => by simpa [cnfOfRows08] using h.symm
  | r :: rs, c, o, ⟨h1, h2⟩ => by
    have ih := cnfOfRows08_of_chkAt rs c (o + r.length) h2
    have e : cnfOfRows08 (r :: rs) = cnfOfRows08 [r] ++ cnfOfRows08 rs := by simp [cnfOfRows08]
    rw [e, ih, ← h1, show List.drop (o + r.length) c = (List.drop o c).drop r.length from (List.drop_drop ..).symm]
    exact List.take_append_drop _ _

end Minimality.H08K.SAT
