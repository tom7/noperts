-- Generated; do not edit by hand.
module

public import Minimality.Type16SAT.ProofONEH
public import Minimality.Type16SAT.ChkONEH

@[expose] public section

/-!
# Type 16: core ONEH, `CoreUnsat rowsONEH` from the kernel-checked LRAT proof, and `core16One`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16K.SAT

open Minimality.SAT.Checker Minimality.H29.SAT.Lrat

/-- **The numbered clauses of core ONEH are unsatisfiable**, from the kernel-checked LRAT certificate. -/
private theorem coreUnsatONEH : Minimality.SignSAT.CoreUnsat rowsONEH := by
  intro ρ hρ
  have h := Minimality.H29.SAT.Lrat.ONEHunsat ρ
  apply h
  intro c hc
  simp only [Minimality.H29.SAT.Lrat.ONEHCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

end Minimality.H16K.SAT

/-- **The single core of type 16**: every solid with `0 < C` and `0 ≤ [0126]`, off `OnPL16` and off its `sigma16` image, is
Rupert. -/
theorem Minimality.H16.SAT.core16One : Minimality.H16.SAT.Core16One :=
  Minimality.H16K.SAT.rupert_of_core_dataONEH Minimality.H16K.SAT.coreUnsatONEH
