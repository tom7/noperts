-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type16SAT.DataONEH
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 16: core ONEH, the kernel checks of the row chunks 0 to 3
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

/-- Chunk 0 of core ONEH: all rows pass. -/
theorem chkONEH0 : (rowsONEH0.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 1 of core ONEH: all rows pass. -/
theorem chkONEH1 : (rowsONEH1.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 2 of core ONEH: all rows pass. -/
theorem chkONEH2 : (rowsONEH2.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

/-- Chunk 3 of core ONEH: all rows pass. -/
theorem chkONEH3 : (rowsONEH3.all (rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH)) = true := by decide_blocks

end Minimality.H16K.SAT
