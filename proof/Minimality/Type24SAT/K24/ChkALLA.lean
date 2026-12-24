-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.Type24SAT.K24.CasesAll
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 24: core ALL, the kernel checks of the row chunks 0 to 3
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Chunk 0 of core ALL: all rows pass. -/
theorem chkALL0 : (rowsALL0.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 1 of core ALL: all rows pass. -/
theorem chkALL1 : (rowsALL1.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 2 of core ALL: all rows pass. -/
theorem chkALL2 : (rowsALL2.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 3 of core ALL: all rows pass. -/
theorem chkALL3 : (rowsALL3.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

end Minimality.H24K.SAT
