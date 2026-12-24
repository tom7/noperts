-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type29.KSAT.DataONEN
public import Minimality.Type29.KSAT.OneDefs

@[expose] public section

/-!
# Type 29: core ONEN, the kernel checks of the row chunks 24 to 26
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- Chunk 24 of core ONEN: all rows pass. -/
theorem chkONEN24 : (rowsONEN24.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 25 of core ONEN: all rows pass. -/
theorem chkONEN25 : (rowsONEN25.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 26 of core ONEN: all rows pass. -/
theorem chkONEN26 : (rowsONEN26.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

end Minimality.H29K.SAT
