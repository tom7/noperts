-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type18SAT.Data
public import Minimality.Type18SAT.Tower

@[expose] public section

/-! # Type 18: the kernel checks of the row chunks 0 to 5 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H18.SAT.shape Minimality.H18.SAT.ruleData Minimality.H18.SAT.tieData
namespace Minimality.H18.SAT

/-- Chunk 0 of the core: all rows pass. -/
theorem chk0 : (rowsCore0.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 1 of the core: all rows pass. -/
theorem chk1 : (rowsCore1.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 2 of the core: all rows pass. -/
theorem chk2 : (rowsCore2.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 3 of the core: all rows pass. -/
theorem chk3 : (rowsCore3.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 4 of the core: all rows pass. -/
theorem chk4 : (rowsCore4.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

/-- Chunk 5 of the core: all rows pass. -/
theorem chk5 : (rowsCore5.all (rowSK [] [towerClause] chunksCore)) = true := by decide_blocks

end Minimality.H18.SAT
