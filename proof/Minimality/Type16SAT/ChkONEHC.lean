-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type16SAT.DataONEH
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 16: core ONEH, the kernel checks of the row chunks 8 to 11
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16K.SAT
open Minimality.H16T.SAT Minimality.H16.SAT Minimality.H29.SAT

/-- Chunk 8 of core ONEH: all rows pass. -/
theorem chkONEH8 : (rowsONEH8.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 9 of core ONEH: all rows pass. -/
theorem chkONEH9 : (rowsONEH9.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 10 of core ONEH: all rows pass. -/
theorem chkONEH10 : (rowsONEH10.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 11 of core ONEH: all rows pass. -/
theorem chkONEH11 : (rowsONEH11.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

end Minimality.H16K.SAT
