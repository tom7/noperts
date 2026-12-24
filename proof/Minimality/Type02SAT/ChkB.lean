-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type02SAT.Data
public import Minimality.Type02SAT.Rect

@[expose] public section

/-! # Type 02: the kernel checks of the row chunks 7 to 13 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H02.SAT.shape Minimality.H02.SAT.ruleData Minimality.H02.SAT.tieData
namespace Minimality.H02.SAT

/-- Chunk 7 of the core: all rows pass. -/
theorem chk7 : (rowsCore7.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 8 of the core: all rows pass. -/
theorem chk8 : (rowsCore8.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 9 of the core: all rows pass. -/
theorem chk9 : (rowsCore9.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 10 of the core: all rows pass. -/
theorem chk10 : (rowsCore10.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 11 of the core: all rows pass. -/
theorem chk11 : (rowsCore11.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 12 of the core: all rows pass. -/
theorem chk12 : (rowsCore12.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

/-- Chunk 13 of the core: all rows pass. -/
theorem chk13 : (rowsCore13.all (rowSK [] [rectClause, rectClause'] chunksCore)) = true := by decide_blocks

end Minimality.H02.SAT
