-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.SignSAT.Core
public import Minimality.Type20SAT.Data
public import Minimality.Type20SAT.RuleData

@[expose] public section

/-! # Type 20: the kernel checks of the row chunks 3 to 5 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H20.SAT.shape Minimality.H20.SAT.ruleData Minimality.H20.SAT.tieData
namespace Minimality.H20.SAT

/-- Chunk 3 of the core: all rows pass. -/
theorem chk3 : (rowsCore3.all (rowW chunksCore)) = true := by decide_blocks

/-- Chunk 4 of the core: all rows pass. -/
theorem chk4 : (rowsCore4.all (rowW chunksCore)) = true := by decide_blocks

/-- Chunk 5 of the core: all rows pass. -/
theorem chk5 : (rowsCore5.all (rowW chunksCore)) = true := by decide_blocks

end Minimality.H20.SAT
