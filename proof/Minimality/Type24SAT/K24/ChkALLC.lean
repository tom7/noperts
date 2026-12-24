-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.Type24SAT.K24.CasesAll
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 24: core ALL, the kernel checks of the row chunks 9 to 13
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Chunk 9 of core ALL: all rows pass. -/
theorem chkALL9 : (rowsALL9.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 10 of core ALL: all rows pass. -/
theorem chkALL10 : (rowsALL10.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 11 of core ALL: all rows pass. -/
theorem chkALL11 : (rowsALL11.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 12 of core ALL: all rows pass. -/
theorem chkALL12 : (rowsALL12.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 13 of core ALL: all rows pass. -/
theorem chkALL13 : (rowsALL13.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

end Minimality.H24K.SAT
