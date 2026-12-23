module

public import Minimality.Type21SAT.RowADef

@[expose] public section

/-!
# L3, part 15: core A, the kernel check of chunks 3, 7, 11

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

/-- Chunk 3 of core A passes the non-rule check. -/
theorem chunk3 : (rowsA3.all rowD) = true := by decide +kernel

/-- Chunk 7 of core A passes the non-rule check. -/
theorem chunk7 : (rowsA7.all rowD) = true := by decide +kernel

/-- Chunk 11 of core A passes the non-rule check. -/
theorem chunk11 : (rowsA11.all rowD) = true := by decide +kernel

end Minimality.H21.SAT
