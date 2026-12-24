-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type16SAT.DataONEH
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 16: core ONEH, the kernel checks of the row chunks 12 to 15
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

/-- Chunk 12 of core ONEH: all rows pass. -/
theorem chkONEH12 : (rowsONEH12.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 13 of core ONEH: all rows pass. -/
theorem chkONEH13 : (rowsONEH13.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 14 of core ONEH: all rows pass. -/
theorem chkONEH14 : (rowsONEH14.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 15 of core ONEH: all rows pass. -/
theorem chkONEH15 : (rowsONEH15.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

end Minimality.H16K.SAT
