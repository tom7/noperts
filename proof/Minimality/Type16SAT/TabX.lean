module

public import Minimality.Type16SAT.KTreeX
public import Minimality.Type16SAT.TriSoundX
public import Minimality.Type16SAT.Tabs

@[expose] public section

/-!
# The triple table with the extra routes: `tab3X`, and `EntOK` on the keys of both route lists

`triRoutesX` (`TriDataX`) lists routes for triples that `triRoutes` lacks.  The table `tab3X` looks a key up in `triRoutes`
first, then in `triRoutesX`.  It serves the family 13 rows (`row4OKX`) of cores that need more triple keys than the first
twelve cores; the existing table and its soundness are untouched.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Classical
open Minimality.SATTree
open Minimality.H29.SAT

namespace Minimality.H16.SAT

/-- The key `(a, b, c)` is in `triRoutes` or in `triRoutesX`. -/
def hasKeyX (a b c : Nat) : Bool := hasTri a b c || (fastFind triTreeX a b c).isSome

theorem hasKeyX_eq (a b c : Nat) : hasKeyX a b c = (hasKey3 triRoutes a b c || hasKey3 triRoutesX a b c) := by
  unfold hasKeyX hasKey3
  rw [hasTri_eq, triTreeX_find, Option.isSome_map]; rfl

end Minimality.H16.SAT
