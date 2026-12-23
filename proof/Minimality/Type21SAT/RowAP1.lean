module

public import Minimality.Type21SAT.RowADef

@[expose] public section

/-!
# L3, part 15: core A, the kernel check of chunks 0, 4, 8, 12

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

/-- Chunk 0 of core A passes the non-rule check. -/
theorem chunk0 : (rowsA0.all rowD) = true := by decide +kernel

/-- Chunk 4 of core A passes the non-rule check. -/
theorem chunk4 : (rowsA4.all rowD) = true := by decide +kernel

/-- Chunk 8 of core A passes the non-rule check. -/
theorem chunk8 : (rowsA8.all rowD) = true := by decide +kernel

/-- Chunk 12 of core A passes the non-rule check. -/
theorem chunk12 : (rowsA12.all rowD) = true := by decide +kernel

end Minimality.H21.SAT
