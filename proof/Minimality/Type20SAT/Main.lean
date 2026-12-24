-- Generated; do not edit by hand.
module

public import Minimality.Type20SAT.ChkA
public import Minimality.Type20SAT.ChkB
public import Minimality.Type20SAT.Proof

@[expose] public section

/-!
# Type 20: every solid with the faces of type 20 is Rupert

One sign-matrix SAT core on the shared bridge (`Minimality.SignSAT`) covers the whole type: it has no class clause, so no
position is excluded and nothing is left for a proof by hand.  The two chiralities are mirror images (`hasInwardMotion_of_core`).
-/

set_option maxRecDepth 100000
open scoped RealInnerProductSpace
open Minimality.SignSAT
attribute [local instance] Minimality.H20.SAT.shape Minimality.H20.SAT.ruleData Minimality.H20.SAT.tieData
namespace Minimality.H20.SAT

/-- The clauses of the core are unsatisfiable, as the bridge states it. -/
private theorem coreUnsat : CoreUnsat rowsCore := by
  intro ρ hρ
  apply Lrat.Coreunsat ρ
  intro c hc
  simp only [Lrat.CoreCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

/-- Every row of the core passes the check. -/
private theorem rows_ok : ∀ ch ∈ rowsCore, ∀ n ∈ ch, rowW chunksCore n = true := by
  intro ch hch n hn
  simp only [rowsCore, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk0 n hn
  · exact List.all_eq_true.mp chk1 n hn
  · exact List.all_eq_true.mp chk2 n hn
  · exact List.all_eq_true.mp chk3 n hn
  · exact List.all_eq_true.mp chk4 n hn
  · exact List.all_eq_true.mp chk5 n hn

/-- **Type 20: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem hasInwardMotion_type20 {x : Fin 7 → ℝ³} (hR : RealizesFaces x (sevenTypeFaces 19)) : HasInwardMotion (Finset.univ.image x) :=
  hasInwardMotion_of_core coreUnsat rows_ok chain_ok chir_free (by decide) hR

end Minimality.H20.SAT
