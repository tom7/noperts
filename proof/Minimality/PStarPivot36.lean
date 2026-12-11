module

public import Minimality.PStarPivot

@[expose] public section

namespace Minimality.PStarPivot36

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

/-- Shared `convSet` closure membership for `σ = Y 3 - Y 6` on `y = ![Y 0, Y 5, Y 3, Y 6]`. -/
theorem sigma36_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {y : ZMod 4 → Fin 3 → ℝ} (hy0 : y 0 = Y 0) (hy1 : y 1 = Y 5) (hy2 : y 2 = Y 3) (hy3 : y 3 = Y 6)
    {q₀ : Fin 3 → ℝ} (hy_inj : Function.Injective y)
    (hyY : ∀ i : ZMod 4, y i ∈ Finset.univ.image Y)
    (hq₀ : q₀ ∈ cellSet (Finset.univ.image Y) y) :
    Y 3 - Y 6 ∈ closure (convSet y) := by
  have hs0 : 0 < s := H.hs
  have ha6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := H.a6
  have h3k : ∀ k, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have := congrFun H.hx3 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have key : 0 ≤ s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det :=
    mul_nonneg hs0.le ha6.le
  refine Minimality.CornerEQ.mem_closure_convSet (cellSet_subset_convSet (by norm_num) hy_inj hyY hq₀) fun i => ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
  rcases hi with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide, hy0, hy1, hy2]
    dsimp only [omega]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3k] at key ⊢
    nlinarith [key]
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide, hy1, hy2, hy3]
    dsimp only [omega]
    apply le_of_eq
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide, hy2, hy3, hy0]
    dsimp only [omega]
    apply le_of_eq
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide, hy3, hy0, hy1]
    dsimp only [omega]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3k] at key ⊢
    nlinarith [key]

theorem pstar36_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  obtain ⟨hy_inj, hyY, ⟨_, hq₀⟩, hρ_mem⟩ := Minimality.PStarPivot.rho1_mem_closure_cellSet H hw hq1 hXi hLam hOm1
  have hσ_mem := sigma36_mem_closure_convSet H rfl rfl rfl rfl hy_inj hyY hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hy_inj
    (Finset.univ.image Y) hyY hρ_mem hσ_mem hlt)

end Minimality.PStarPivot36
