module

public import MathlibSubset
public import Minimality.SAT.Lit
public import Minimality.SATBlocks
public import Minimality.Sym24Transport
public import Minimality.Type24SAT.K24.Wire24
public import Minimality.Type24SAT.Tie.DataNotation
public import Minimality.Type24SAT.Tie.TRule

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

/-- Cycle of the cell 0234. -/
def c0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

theorem cyc0234 : S0xCycUD s0x_S24 c0234 U0234 Dn0234 := by decide

end Minimality.T24.Cell0234
