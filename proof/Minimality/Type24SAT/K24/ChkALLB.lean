-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.Type24SAT.K24.CasesAll
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 24: core ALL, the kernel checks of the row chunks 4 to 8
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Chunk 4 of core ALL: all rows pass. -/
theorem chkALL4 : (rowsALL4.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 5 of core ALL: all rows pass. -/
theorem chkALL5 : (rowsALL5.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 6 of core ALL: all rows pass. -/
theorem chkALL6 : (rowsALL6.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 7 of core ALL: all rows pass. -/
theorem chkALL7 : (rowsALL7.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 8 of core ALL: all rows pass. -/
theorem chkALL8 : (rowsALL8.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

end Minimality.H24K.SAT
