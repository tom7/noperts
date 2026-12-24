-- Generated; do not edit by hand.
module

public import Minimality.Type21SAT.ProofB
public import Minimality.Type21SAT.TopB

@[expose] public section

/-!
# `Minimality.H21.SAT.CoreUnsatB` from the kernel-checked LRAT proof
-/

open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape Minimality.H21.SAT.ruleData
namespace Minimality.H21.SAT

/-- **Core B is unsatisfiable**, from the kernel-checked LRAT certificate. -/
theorem coreUnsatB : CoreUnsatB := by
  intro ρ hρ
  apply Lrat.Bunsat ρ
  intro c hc
  simp only [Lrat.BCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

end Minimality.H21.SAT
