module

public import Minimality.Type24SAT.K24.ChkONESA
public import Minimality.Type24SAT.K24.ChkONESB
public import Minimality.Type24SAT.K24.ChkONESC

@[expose] public section

/-!
# Type 24: core ONES, from the row checks to `Core24One`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Minimality.H24K.SAT
open Minimality.H24T.SAT

/-- Every row of core ONES passes the check. -/
private theorem allOKONES : ∀ ch ∈ rowsONES, ∀ n ∈ ch, rowKs unitsOne clausesOne chunksONES n = true := by
  intro ch hch n hn
  simp only [rowsONES, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chkONES0 n hn
  · exact List.all_eq_true.mp chkONES1 n hn
  · exact List.all_eq_true.mp chkONES2 n hn
  · exact List.all_eq_true.mp chkONES3 n hn
  · exact List.all_eq_true.mp chkONES4 n hn
  · exact List.all_eq_true.mp chkONES5 n hn
  · exact List.all_eq_true.mp chkONES6 n hn
  · exact List.all_eq_true.mp chkONES7 n hn
  · exact List.all_eq_true.mp chkONES8 n hn
  · exact List.all_eq_true.mp chkONES9 n hn
  · exact List.all_eq_true.mp chkONES10 n hn
  · exact List.all_eq_true.mp chkONES11 n hn

/-- **Core ONES gives `Core24One`**, from the unsatisfiability of its numbered clauses. -/
theorem rupert_of_core_dataONES (hU : Minimality.H24.SAT.CoreUnsat rowsONES) : Core24One := by
  intro x F hc h0 hO hS
  exact caseKs_of_unsat chunksONES rowsONES unitsOne clausesOne hU allOKONES F hc (unitsOne_true F h0) (clausesOne_true F hO hS)

end Minimality.H24K.SAT
