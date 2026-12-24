-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.Type24SAT.K24.CasesAll
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 24: core ALL, the kernel checks of the row chunks 19 to 23
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Chunk 19 of core ALL: all rows pass. -/
theorem chkALL19 : (rowsALL19.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 20 of core ALL: all rows pass. -/
theorem chkALL20 : (rowsALL20.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 21 of core ALL: all rows pass. -/
theorem chkALL21 : (rowsALL21.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 22 of core ALL: all rows pass. -/
theorem chkALL22 : (rowsALL22.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 23 of core ALL: all rows pass. -/
theorem chkALL23 : (rowsALL23.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

end Minimality.H24K.SAT
