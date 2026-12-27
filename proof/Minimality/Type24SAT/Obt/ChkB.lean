-- Generated; do not edit by hand.
module

public import Minimality.SATBlocks
public import Minimality.Type24SAT.Obt.Data
public import Minimality.Type24SAT.K24.CasesObt

@[expose] public section

/-! # Type 24 on `OB1`: the kernel checks of the row chunks 6 to 11 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT Minimality.H24K.SAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24.Obt

/-- Chunk 6 of the core: all rows pass. -/
theorem chk6 : (rowsCore6.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

/-- Chunk 7 of the core: all rows pass. -/
theorem chk7 : (rowsCore7.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

/-- Chunk 8 of the core: all rows pass. -/
theorem chk8 : (rowsCore8.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

/-- Chunk 9 of the core: all rows pass. -/
theorem chk9 : (rowsCore9.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

/-- Chunk 10 of the core: all rows pass. -/
theorem chk10 : (rowsCore10.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

/-- Chunk 11 of the core: all rows pass. -/
theorem chk11 : (rowsCore11.all (rowSK [] (clausesObt ++ clausesRegion) chunksCore)) = true := by decide_blocks

end Minimality.H24.Obt
