-- Generated; do not edit by hand.
module

public import Minimality.Type29.KSAT.ChkONENA
public import Minimality.Type29.KSAT.ChkONENB
public import Minimality.Type29.KSAT.ChkONENC
public import Minimality.Type29.KSAT.ChkONEND
public import Minimality.Type29.KSAT.ProofONEN

@[expose] public section

/-!
# Type 29: core ONEN, `core29One` from the row checks and the LRAT proof
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT

/-- Every row of core ONEN passes the check. -/
private theorem allOKONEN : ∀ ch ∈ rowsONEN, ∀ n ∈ ch, rowSK unitsOne clausesOne chunksONEN n = true := by
  intro ch hch n hn
  simp only [rowsONEN, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chkONEN0 n hn
  · exact List.all_eq_true.mp chkONEN1 n hn
  · exact List.all_eq_true.mp chkONEN2 n hn
  · exact List.all_eq_true.mp chkONEN3 n hn
  · exact List.all_eq_true.mp chkONEN4 n hn
  · exact List.all_eq_true.mp chkONEN5 n hn
  · exact List.all_eq_true.mp chkONEN6 n hn
  · exact List.all_eq_true.mp chkONEN7 n hn
  · exact List.all_eq_true.mp chkONEN8 n hn
  · exact List.all_eq_true.mp chkONEN9 n hn
  · exact List.all_eq_true.mp chkONEN10 n hn
  · exact List.all_eq_true.mp chkONEN11 n hn
  · exact List.all_eq_true.mp chkONEN12 n hn
  · exact List.all_eq_true.mp chkONEN13 n hn
  · exact List.all_eq_true.mp chkONEN14 n hn
  · exact List.all_eq_true.mp chkONEN15 n hn
  · exact List.all_eq_true.mp chkONEN16 n hn
  · exact List.all_eq_true.mp chkONEN17 n hn
  · exact List.all_eq_true.mp chkONEN18 n hn
  · exact List.all_eq_true.mp chkONEN19 n hn
  · exact List.all_eq_true.mp chkONEN20 n hn
  · exact List.all_eq_true.mp chkONEN21 n hn
  · exact List.all_eq_true.mp chkONEN22 n hn
  · exact List.all_eq_true.mp chkONEN23 n hn
  · exact List.all_eq_true.mp chkONEN24 n hn
  · exact List.all_eq_true.mp chkONEN25 n hn
  · exact List.all_eq_true.mp chkONEN26 n hn

/-- **The numbered clauses of core ONEN are unsatisfiable**, from the kernel-checked LRAT certificate. -/
private theorem coreUnsatONEN : CoreUnsat rowsONEN := by
  intro ρ hρ
  apply Lrat.ONENunsat ρ
  intro c hc
  simp only [Lrat.ONENCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

/-- **The single core of type 29**: `0 < [0123]`, `[0245] ≤ 0`, off the region of the hand proof (class K1a on `OB6` off `Z`) and
off the region of the Slide leaf: Rupert. -/
theorem core29One : Core29One := core29One_of_unsat chunksONEN rowsONEN coreUnsatONEN allOKONEN

end Minimality.H29K.SAT
