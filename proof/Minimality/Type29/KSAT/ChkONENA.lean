-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type29.KSAT.DataONEN
public import Minimality.Type29.KSAT.OneDefs

@[expose] public section

/-!
# Type 29: core ONEN, the kernel checks of the row chunks 0 to 9
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- Chunk 0 of core ONEN: all rows pass. -/
theorem chkONEN0 : (rowsONEN0.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 1 of core ONEN: all rows pass. -/
theorem chkONEN1 : (rowsONEN1.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 2 of core ONEN: all rows pass. -/
theorem chkONEN2 : (rowsONEN2.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 3 of core ONEN: all rows pass. -/
theorem chkONEN3 : (rowsONEN3.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 4 of core ONEN: all rows pass. -/
theorem chkONEN4 : (rowsONEN4.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 5 of core ONEN: all rows pass. -/
theorem chkONEN5 : (rowsONEN5.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 6 of core ONEN: all rows pass. -/
theorem chkONEN6 : (rowsONEN6.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 7 of core ONEN: all rows pass. -/
theorem chkONEN7 : (rowsONEN7.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 8 of core ONEN: all rows pass. -/
theorem chkONEN8 : (rowsONEN8.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 9 of core ONEN: all rows pass. -/
theorem chkONEN9 : (rowsONEN9.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

end Minimality.H29K.SAT
