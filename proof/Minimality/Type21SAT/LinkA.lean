-- Generated; do not edit by hand.
module

public import Minimality.Type21SAT.ProofA
public import Minimality.Type21SAT.Top

@[expose] public section

/-!
# `Minimality.H21.SAT.CoreUnsatA` from the kernel-checked LRAT proof
-/

open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape Minimality.H21.SAT.ruleData
namespace Minimality.H21.SAT

/-- **Core A is unsatisfiable**, from the kernel-checked LRAT certificate. -/
theorem coreUnsatA : CoreUnsatA := by
  intro ρ hρ
  apply Lrat.Aunsat ρ
  intro c hc
  simp only [Lrat.ACnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

end Minimality.H21.SAT
