-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type29.KSAT.DataONEN
public import Minimality.Type29.KSAT.OneDefs

@[expose] public section

/-!
# Type 29: core ONEN, the kernel checks of the row chunks 18 to 23
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- Chunk 18 of core ONEN: all rows pass. -/
theorem chkONEN18 : (rowsONEN18.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 19 of core ONEN: all rows pass. -/
theorem chkONEN19 : (rowsONEN19.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 20 of core ONEN: all rows pass. -/
theorem chkONEN20 : (rowsONEN20.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 21 of core ONEN: all rows pass. -/
theorem chkONEN21 : (rowsONEN21.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 22 of core ONEN: all rows pass. -/
theorem chkONEN22 : (rowsONEN22.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

/-- Chunk 23 of core ONEN: all rows pass. -/
theorem chkONEN23 : (rowsONEN23.all (rowSK unitsOne clausesOne chunksONEN)) = true := by decide_blocks

end Minimality.H29K.SAT
