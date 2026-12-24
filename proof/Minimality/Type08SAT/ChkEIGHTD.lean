-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type08SAT.DataEIGHT

@[expose] public section

/-!
# Type 08: core EIGHT, the kernel checks of the row chunks 10 to 12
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

/-- Chunk 10 of core EIGHT: all rows pass. -/
theorem chkEIGHT10 : (rowsEIGHT10.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

/-- Chunk 11 of core EIGHT: all rows pass. -/
theorem chkEIGHT11 : (rowsEIGHT11.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

/-- Chunk 12 of core EIGHT: all rows pass. -/
theorem chkEIGHT12 : (rowsEIGHT12.all (rowSK [] clausesEIGHT chunksEIGHT)) = true := by decide_blocks

end Minimality.H08K.SAT
