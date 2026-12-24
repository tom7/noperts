-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.SignSAT.Core
public import Minimality.Type20SAT.Data
public import Minimality.Type20SAT.RuleData

@[expose] public section

/-! # Type 20: the kernel checks of the row chunks 0 to 2 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H20.SAT.shape Minimality.H20.SAT.ruleData Minimality.H20.SAT.tieData
namespace Minimality.H20.SAT

/-- Chunk 0 of the core: all rows pass. -/
theorem chk0 : (rowsCore0.all (rowW chunksCore)) = true := by decide_blocks

/-- Chunk 1 of the core: all rows pass. -/
theorem chk1 : (rowsCore1.all (rowW chunksCore)) = true := by decide_blocks

/-- Chunk 2 of the core: all rows pass. -/
theorem chk2 : (rowsCore2.all (rowW chunksCore)) = true := by decide_blocks

end Minimality.H20.SAT
