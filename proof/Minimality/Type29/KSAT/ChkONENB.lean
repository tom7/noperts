-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type29.KSAT.DataONEN
public import Minimality.Type29.KSAT.OneDefs

@[expose] public section

/-!
# Type 29: core ONEN, the kernel checks of the row chunks 10 to 17
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- Chunk 10 of core ONEN: all rows pass. -/
theorem chkONEN10 : (rowsONEN10.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 11 of core ONEN: all rows pass. -/
theorem chkONEN11 : (rowsONEN11.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 12 of core ONEN: all rows pass. -/
theorem chkONEN12 : (rowsONEN12.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 13 of core ONEN: all rows pass. -/
theorem chkONEN13 : (rowsONEN13.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 14 of core ONEN: all rows pass. -/
theorem chkONEN14 : (rowsONEN14.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 15 of core ONEN: all rows pass. -/
theorem chkONEN15 : (rowsONEN15.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 16 of core ONEN: all rows pass. -/
theorem chkONEN16 : (rowsONEN16.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 17 of core ONEN: all rows pass. -/
theorem chkONEN17 : (rowsONEN17.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

end Minimality.H29K.SAT
