-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.Type24SAT.K24.CasesAll
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# Type 24: core ALL, the kernel checks of the row chunks 14 to 18
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Chunk 14 of core ALL: all rows pass. -/
theorem chkALL14 : (rowsALL14.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 15 of core ALL: all rows pass. -/
theorem chkALL15 : (rowsALL15.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 16 of core ALL: all rows pass. -/
theorem chkALL16 : (rowsALL16.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 17 of core ALL: all rows pass. -/
theorem chkALL17 : (rowsALL17.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

/-- Chunk 18 of core ALL: all rows pass. -/
theorem chkALL18 : (rowsALL18.all (rowSK [] clausesAll chunksALL)) = true := by decide_blocks

end Minimality.H24K.SAT
