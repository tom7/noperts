module

public import Minimality.FaceTieBridge
public import Minimality.ResidueRows

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge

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

noncomputable def xs : Fin 7 → ℝ³ :=
  ![!₂[5/4, -1/2, -1/4], !₂[0, 0, 0], !₂[0, 3/2, 1/4], !₂[89/64, 89/80, 69/80], !₂[35/32, -1/4, 19/16], !₂[45/32, 9/16, 1/32], !₂[0, 0, 1]]

noncomputable def Ns : Fin 9 → ℝ³ :=
  ![!₂[-4, 5, -30], !₂[-2, -5, 0], !₂[4, 55, -210], !₂[10444, -1925, 1470], !₂[-52, -205, 30], !₂[-3, 0, 0], !₂[6748, 11935, -7770], !₂[-804, 1335, 2670], !₂[-892, 2105, 8010]]

noncomputable def cs : Fin 9 → ℝ := ![0, 0, 30, 13650, 30, 0, 15960, 2670, 8010]

noncomputable def Fs : S0xFac 9 s0x_S24 xs where
  f t y := ⟪Ns t, y⟫ - cs t
  N := Ns
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [SeamInst.inner3, Ns, xs, cs])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [SeamInst.inner3, Ns, xs, cs])

end Minimality.SeamGe
