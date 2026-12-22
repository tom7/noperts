module

public import Minimality.Type24Z0
public import Minimality.RimCellClosed
public import Minimality.Crossing

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell0234
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell

/-- Up facets of the cell 0234 (`025`, `0345`, `235` = C, D, G). -/
def U0234 : Finset (Fin 9) := {2, 3, 6}
/-- Down facets of the cell 0234. -/
def Dn0234 : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
/-- Up facets of the mirror cell 0536 (`046`, `0345`, `346` = E, D, I). -/
def U0536 : Finset (Fin 9) := {3, 4, 8}
/-- Down facets of the mirror cell 0536. -/
def Dn0536 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}

/-- Cycle of the cell 0234. -/
def c0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
/-- Cycle of the cell 0536. -/
def c0536 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

theorem cyc0234 : S0xCycUD s0x_S24 c0234 U0234 Dn0234 := by decide
theorem cyc0536 : S0xCycUD s0x_S24 c0536 U0536 Dn0536 := by decide

private theorem inj0234 : Function.Injective c0234 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
private theorem inj0536 : Function.Injective c0536 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

end Minimality.T24.Cell0234
