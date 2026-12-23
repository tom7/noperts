module

public import Minimality.SignSAT.Rule2
public import Minimality.Type21SAT.RuleData
public import Minimality.Type21SAT.RowA

@[expose] public section

/-!
# L3, part 18: rule rows of core A, soundness and the kernel check
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Classical
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape Minimality.H21.SAT.ruleData
namespace Minimality.H21.SAT
open Minimality.H29.SAT

/-- A packed row is not a rule row, or its rule check passes. -/
def ruleD (n : Nat) : Bool :=
  let r := decRow n
  r.1 != 17 || ruleOK r.2.1 (r.2.2.map litOfA)

/-- Chunk 0 of core A: rule rows pass. -/
theorem rchunk0 : (rowsA0.all ruleD) = true := by decide +kernel

/-- Chunk 1 of core A: rule rows pass. -/
theorem rchunk1 : (rowsA1.all ruleD) = true := by decide +kernel

/-- Chunk 2 of core A: rule rows pass. -/
theorem rchunk2 : (rowsA2.all ruleD) = true := by decide +kernel

/-- Chunk 3 of core A: rule rows pass. -/
theorem rchunk3 : (rowsA3.all ruleD) = true := by decide +kernel

/-- Chunk 4 of core A: rule rows pass. -/
theorem rchunk4 : (rowsA4.all ruleD) = true := by decide +kernel

/-- Chunk 5 of core A: rule rows pass. -/
theorem rchunk5 : (rowsA5.all ruleD) = true := by decide +kernel

/-- Chunk 6 of core A: rule rows pass. -/
theorem rchunk6 : (rowsA6.all ruleD) = true := by decide +kernel

/-- Chunk 7 of core A: rule rows pass. -/
theorem rchunk7 : (rowsA7.all ruleD) = true := by decide +kernel

/-- Chunk 8 of core A: rule rows pass. -/
theorem rchunk8 : (rowsA8.all ruleD) = true := by decide +kernel

/-- Chunk 9 of core A: rule rows pass. -/
theorem rchunk9 : (rowsA9.all ruleD) = true := by decide +kernel

/-- Chunk 10 of core A: rule rows pass. -/
theorem rchunk10 : (rowsA10.all ruleD) = true := by decide +kernel

/-- Chunk 11 of core A: rule rows pass. -/
theorem rchunk11 : (rowsA11.all ruleD) = true := by decide +kernel

/-- Chunk 12 of core A: rule rows pass. -/
theorem rchunk12 : (rowsA12.all ruleD) = true := by decide +kernel

/-- Chunk 13 of core A: rule rows pass. -/
theorem rchunk13 : (rowsA13.all ruleD) = true := by decide +kernel


end Minimality.H21.SAT
