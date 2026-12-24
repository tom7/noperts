-- Generated; do not edit by hand.
module

public import Minimality.Type08SAT.ProofEIGHT
public import Minimality.Type08SAT.ChkEIGHT

@[expose] public section

/-!
# Type 08: `CoreUnsat rowsEIGHT` from the kernel-checked LRAT proof, and `hasInwardMotion_type08`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08K.SAT

open Minimality.SAT.Checker Minimality.H08.SAT.Lrat

/-- **The numbered clauses of the core are unsatisfiable**, from the kernel-checked LRAT certificate. -/
private theorem coreUnsatEIGHT : Minimality.SignSAT.CoreUnsat rowsEIGHT := by
  intro ρ hρ
  apply EIGHTunsat ρ
  intro c hc
  simp only [Minimality.H08.SAT.Lrat.EIGHTCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

end Minimality.H08K.SAT

/-- **Type 08: every solid with these seven facets has an inward motion**: the SAT core, the mirror image, and the prism lemma. -/
theorem Minimality.H08.SAT.hasInwardMotion_type08 {x : Fin 7 → ℝ³} (F : Minimality.H21.S0xFac 7 Minimality.H08.SAT.f08 x) :
    HasInwardMotion (Finset.univ.image x) :=
  Minimality.H08.SAT.hasInwardMotion_of_core08 (Minimality.H08K.SAT.rupert_of_core_dataEIGHT Minimality.H08K.SAT.coreUnsatEIGHT) F
