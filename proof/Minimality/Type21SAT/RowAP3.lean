module

public import Minimality.Type21SAT.RowADef

@[expose] public section

/-!
# L3, part 15: core A, the kernel check of chunks 2, 6, 10

Kernel checks within one module run one after another, so the chunks are spread over four
modules (every fourth, to balance them).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape
namespace Minimality.H21.SAT
open Minimality.H29.SAT

export SATRow (decRow lget)

/-- Chunk 2 of core A passes the non-rule check. -/
theorem chunk2 : (rowsA2.all rowD) = true := by decide +kernel

/-- Chunk 6 of core A passes the non-rule check. -/
theorem chunk6 : (rowsA6.all rowD) = true := by decide +kernel

/-- Chunk 10 of core A passes the non-rule check. -/
theorem chunk10 : (rowsA10.all rowD) = true := by decide +kernel

end Minimality.H21.SAT
