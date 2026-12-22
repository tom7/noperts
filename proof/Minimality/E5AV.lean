module

public import Minimality.Type24EPHide
public import Minimality.Type24WDCell
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# E5 (A468 section 1(a)): Almost-Vertical Edge-Plane certificate near the 012/025 vertex

View `w` (the negative of Carbon's `u`, tilted so that facet 025 is strictly up) in the open chamber
`(+ + + + + - - - +)` on facets `0..8`: rim `1-2-5-3-6` (case `N8.(x2-x0) < 0`), vertices `0` and `4` hidden,
rim edge `1 -> 2` (`a = 0`), transition vertex `t* = x 6`.  Depth order along `w`: `z2, z5, z3 < z6 < z1`,
`D = <x2 - x1, w> < 0`.  Mirror `E5'` (046 side): rim `1-6-4-3-2`, hidden `0, 5`, edge `1 -> 6`, `t* = x 2`.
-/

namespace Minimality.E5AV

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Sym

/-- rim `1,2,5,3,6` -/
def c5 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
/-- facet pattern `(+ + + + + - - - +)` -/
def p5 : Fin 9 → Bool := ![true, true, true, true, true, false, false, false, true]

theorem c5_inj : Function.Injective c5 := by decide

end Minimality.E5AV
