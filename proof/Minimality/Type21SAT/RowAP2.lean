module

public import Minimality.Type21SAT.RowADef

@[expose] public section

/-!
# L3, part 15: core A, the kernel check of chunks 1, 5, 9, 13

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

/-- Chunk 1 of core A passes the non-rule check. -/
theorem chunk1 : (rowsA1.all rowD) = true := by decide +kernel

/-- Chunk 5 of core A passes the non-rule check. -/
theorem chunk5 : (rowsA5.all rowD) = true := by decide +kernel

/-- Chunk 9 of core A passes the non-rule check. -/
theorem chunk9 : (rowsA9.all rowD) = true := by decide +kernel

/-- Chunk 13 of core A passes the non-rule check. -/
theorem chunk13 : (rowsA13.all rowD) = true := by decide +kernel

end Minimality.H21.SAT
