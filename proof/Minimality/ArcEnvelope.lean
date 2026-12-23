module

public import MathlibSubset

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Minimality.ArcEnvelope

variable {ι : Type*} [Fintype ι]

/-- (H1) or (H2) of Fable's Lemma H. -/
def H1 (a b : ι → ℝ) : Prop := ∃ i, 0 ≤ a i ∧ 0 ≤ b i
def H2 (a b : ι → ℝ) : Prop := ∃ i j, 0 ≤ a i ∧ 0 ≤ b j ∧ a j * b i ≤ a i * b j

/-- Satisfiability witness: rows a = (1,-1), b = (-1,1) (H2 with i=1, j=2 equality). -/
example : H2 (ι := Fin 2) ![1, -1] ![-1, 1] := ⟨0, 1, by simp, by simp, by simp⟩
example : ¬ (H1 (ι := Fin 2) ![1, -1] ![-1, 1]) := by
  rintro ⟨i, h1, h2⟩; fin_cases i <;> simp at h1 h2 <;> linarith

/-! ### (B) circle(016) monotonicity -/

end Minimality.ArcEnvelope
