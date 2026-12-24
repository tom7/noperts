-- Generated; do not edit by hand.
module

public import Minimality.Type18SAT.ChkA
public import Minimality.Type18SAT.ChkB
public import Minimality.Type18SAT.ChkC
public import Minimality.Type18SAT.Proof

@[expose] public section

/-!
# Type 18: every solid with the faces of type 18 is Rupert

One sign-matrix SAT core on the shared bridge (`Minimality.SignSAT`) covers every position at which its class clauses hold; at the
others `x` is in the stratum of `Tower.lean`, which `hasInwardMotion_of_clause` closes by hand.  So no position is left out.  The two
chiralities are mirror images (`hasInwardMotion_of_coreK`).
-/

set_option maxRecDepth 100000
open scoped RealInnerProductSpace
open Minimality.SignSAT
attribute [local instance] Minimality.H18.SAT.shape Minimality.H18.SAT.ruleData Minimality.H18.SAT.tieData
namespace Minimality.H18.SAT

/-- The clauses of the core are unsatisfiable, as the bridge states it. -/
private theorem coreUnsat : CoreUnsat rowsCore := by
  intro ρ hρ
  apply Lrat.Coreunsat ρ
  intro c hc
  simp only [Lrat.CoreCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

/-- Every row of the core passes the check. -/
private theorem rows_ok : ∀ ch ∈ rowsCore, ∀ n ∈ ch, rowSK [] [towerClause] chunksCore n = true := by
  intro ch hch n hn
  simp only [rowsCore, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk0 n hn
  · exact List.all_eq_true.mp chk1 n hn
  · exact List.all_eq_true.mp chk2 n hn
  · exact List.all_eq_true.mp chk3 n hn
  · exact List.all_eq_true.mp chk4 n hn
  · exact List.all_eq_true.mp chk5 n hn
  · exact List.all_eq_true.mp chk6 n hn
  · exact List.all_eq_true.mp chk7 n hn
  · exact List.all_eq_true.mp chk8 n hn
  · exact List.all_eq_true.mp chk9 n hn
  · exact List.all_eq_true.mp chk10 n hn
  · exact List.all_eq_true.mp chk11 n hn
  · exact List.all_eq_true.mp chk12 n hn
  · exact List.all_eq_true.mp chk13 n hn
  · exact List.all_eq_true.mp chk14 n hn
  · exact List.all_eq_true.mp chk15 n hn
  · exact List.all_eq_true.mp chk16 n hn
  · exact List.all_eq_true.mp chk17 n hn

/-- **Type 18: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem hasInwardMotion_type18 {x : Fin 7 → ℝ³} (hR : RealizesFaces x (sevenTypeFaces 17)) : HasInwardMotion (Finset.univ.image x) :=
  hasInwardMotion_of_coreK coreUnsat rows_ok chain_ok chir_free hasInwardMotion_of_clause (by decide) hR

end Minimality.H18.SAT
