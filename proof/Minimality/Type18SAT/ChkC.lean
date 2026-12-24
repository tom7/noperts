-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type18SAT.Data
public import Minimality.Type18SAT.Tower

@[expose] public section

/-! # Type 18: the kernel checks of the row chunks 12 to 17 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H18.SAT.shape Minimality.H18.SAT.ruleData Minimality.H18.SAT.tieData
namespace Minimality.H18.SAT

/-- Chunk 12 of the core: all rows pass. -/
theorem chk12 : (rowsCore12.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 13 of the core: all rows pass. -/
theorem chk13 : (rowsCore13.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 14 of the core: all rows pass. -/
theorem chk14 : (rowsCore14.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 15 of the core: all rows pass. -/
theorem chk15 : (rowsCore15.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 16 of the core: all rows pass. -/
theorem chk16 : (rowsCore16.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 17 of the core: all rows pass. -/
theorem chk17 : (rowsCore17.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

end Minimality.H18.SAT
