module

public import MathlibSubset
public import Minimality.SeamInstances

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst

namespace Minimality.SeamGe

macro "memlin" : tactic => `(tactic| (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; (repeat' apply And.intro) <;> linarith))

/-! ### Case A: view 04, `u = x 4 - x 0`, rim `1 2 3 4 6`; instances `3:2|146`, `3:12|46`, `2:3|146` -/

/-! ### Case E1: view 53, `u = x 3 - x 5` -/

/-! ### Case E0: face-circle view 03+, `u = x 3 - x 0`, `D = 0345` edge-on, tilted up; F = 126 down: rim `0 5 2 6 4` -/

/-- Satisfiability of lemma 0's hypotheses with `c = 11/8 ≥ r = 69/80` (`s = 1/2`, `t = 7/5`). -/
example : ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Y 0 = ![1, 0, 0] ∧
    Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) ∧ 0 < t ∧ 0 < Y 4 2 ∧ 0 < Y 5 2 ∧
    Y 3 2 ≤ Y 4 2 ∧ s < 1 := by
  refine ⟨![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![89/80, 89/80, 69/80], ![7/8, 1/8, 11/8],
    ![9/8, 3/4, 1/8], ![0, 0, 1]], 1/2, 7/5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · funext i; fin_cases i <;> simp <;> norm_num
  all_goals norm_num

/-! ### Satisfiability at an explicit shape: frame coordinates `y` (`x1 = 0, x0 = e1, x2 = e2, x6 = e3`,
`x3 = x0 + 1/2 (x4 - x0) + 7/5 (x5 - x0)`, `c = 11/8 ≥ r = 69/80`), embedded by a rational lower-triangular map. -/

noncomputable def cs : Fin 9 → ℝ := ![0, 0, 30, 13650, 30, 0, 15960, 2670, 8010]

end Minimality.SeamGe
