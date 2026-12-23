module

public import Minimality.Type16SAT.KDecK16
public import Minimality.Type16SAT.TabX

@[expose] public section

/-!
# Type 16: the dispatcher with a class clause and the extra triple routes (`rowSKX`, `caseSKX_of_unsat`)

`row4OKX` is the family 13 check `row4OK` over the extended table `tab3X` (`TabX.lean`).  `rowSKXc` is `rowSKc` (`KDecK16`), or a
family 13 row passing `row4OKX`.  The soundness proof is that of `row4OK_sound` with `entOK_tab3X`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

namespace Minimality.H16K.SAT
open Minimality.H29.SAT Minimality.H16.SAT Minimality.H16T.SAT

variable {x : Fin 7 → ℝ³}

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

end Minimality.H16K.SAT
