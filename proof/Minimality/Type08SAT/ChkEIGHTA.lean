-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type08SAT.DataEIGHT

@[expose] public section

/-!
# Type 08: core EIGHT, the kernel checks of the row chunks 0 to 2
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08K.SAT
open Minimality.H08.SAT Minimality.H16T.SAT Minimality.H29.SAT

/-- Chunk 0 of core EIGHT: all rows pass. -/
theorem chkEIGHT0 : (rowsEIGHT0.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

/-- Chunk 1 of core EIGHT: all rows pass. -/
theorem chkEIGHT1 : (rowsEIGHT1.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

/-- Chunk 2 of core EIGHT: all rows pass. -/
theorem chkEIGHT2 : (rowsEIGHT2.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

end Minimality.H08K.SAT
