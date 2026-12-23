module

public import MathlibSubset
public import Minimality.SATBlocks
public import Minimality.Type29.KSAT.DataZA
public import Minimality.Type29.KSAT.ProofZA
public import Minimality.Type29.SAT.LinkBase
public import Minimality.Type29.SAT.Top
public import Minimality.Type29.TSAT.TRule

@[expose] public section

/-!
# Type 29, K2a on `Z1`, case A: core ZA, `CoreUnsat rowsZA` from the kernel-checked LRAT proof
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

namespace Minimality.H29.SAT.Lrat
open Minimality.SAT.Checker

open Minimality.H29.SAT Minimality.H29T.SAT

theorem ZAe0 : (ZACnf.drop (0)).take rowsZA0.length = cnfOfRows [rowsZA0] := by decide +kernel
theorem ZAe1 : (ZACnf.drop (0 + rowsZA0.length)).take rowsZA1.length = cnfOfRows [rowsZA1] := by decide +kernel
theorem ZAe2 : (ZACnf.drop (0 + rowsZA0.length + rowsZA1.length)).take rowsZA2.length = cnfOfRows [rowsZA2] := by decide +kernel
theorem ZAeEnd : ZACnf.drop (0 + rowsZA0.length + rowsZA1.length + rowsZA2.length) = [] := by decide +kernel

/-- The checker's input CNF equals the rows of core ZA, chunk by chunk. -/
theorem cnf_eqZA : cnfOfRows rowsZA = ZACnf := by
  have h := cnfOfRows_of_chkAt rowsZA ZACnf 0 ⟨ZAe0, ZAe1, ZAe2, ZAeEnd⟩
  simpa using h

end Minimality.H29.SAT.Lrat

namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- **The numbered clauses of core ZA are unsatisfiable**, from the kernel-checked LRAT certificate. -/
theorem coreUnsatZA : CoreUnsat rowsZA := by
  intro ρ hρ
  have h := Minimality.H29.SAT.Lrat.ZAunsat ρ
  apply h
  intro c hc
  rw [← Minimality.H29.SAT.Lrat.cnf_eqZA] at hc
  simp only [Minimality.H29.SAT.Lrat.cnfOfRows, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  obtain ⟨l, hl, hs⟩ := hρ ch hch n hn
  exact ⟨l, hl, hs⟩

end Minimality.H29K.SAT
