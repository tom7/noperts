module

public import Minimality.TailRowsE

@[expose] public section

namespace Minimality.SeamRowC12346

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

/-- `F_k = - det (x3-x2, x5-x2, xk-x2)` (inward distances to facet G). -/
def Fk (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det

/-- `rho = n_{012} x n_G = (F1, F0 - F1, 0)`. -/
def rho12346 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Fk Y 1, Fk Y 0 - Fk Y 1, 0]

def y12346 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ :=
  ![Y 1, Y 2, Y 3, Y 4, Y 6]

lemma y12346_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y12346 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y12346] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y12346_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y12346 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option hygiene false in
macro "cell_id" : tactic => `(tactic| (
  simp only [Fk, rho12346]
  try rw [h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]
  ring))

set_option maxHeartbeats 1600000 in
theorem rho_mem_closure_cellSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (S1 : Fk Y 0 < Fk Y 1) (S2 : Y 5 2 < Y 3 2)
    (S3 : Fk Y 4 < Y 4 2 * Fk Y 6)
    (S4 : 0 < (Y 4 2 - Y 3 2) * Fk Y 6 + Fk Y 4 * (Y 3 2 - 1))
    (S5 : 0 < (Y 4 2 - Y 3 2) * Fk Y 1 + Y 3 2 * Fk Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y)) ∧
      rho12346 Y ∈ closure (cellSet (Finset.univ.image Y) (y12346 Y)) := by
  have hF0 : 0 < Fk Y 0 := by have := H.f0; unfold Fk; linarith
  have hF1 : 0 < Fk Y 1 := by have := H.f1; unfold Fk; linarith
  have hF4 : 0 < Fk Y 4 := by have := H.f4; unfold Fk; linarith
  have hF6 : 0 < Fk Y 6 := by have := H.f6; unfold Fk; linarith
  have h3 : Y 3 = s • (Y 4 - ![1, 0, 0]) + t • (Y 5 - ![1, 0, 0]) + ![1, 0, 0] := by
    rw [← H.hY0]; exact eq_add_of_sub_eq H.hx3
  obtain ⟨m, hm⟩ : ∃ m : ℝ, Fk Y 1 - Fk Y 6 ≤ m := ⟨_, le_refl _⟩
  have hp := H.p30
  have hq := H.p31
  have hr := H.p32
  have hb := H.p41
  have hc := H.p42
  have hf := H.p52
  have hd := H.p50
  have he := H.p51
  have hy0 : y12346 Y 0 = Y 1 := rfl
  have hy1 : y12346 Y 1 = Y 2 := rfl
  have hy2 : y12346 Y 2 = Y 3 := rfl
  have hy3 : y12346 Y 3 = Y 4 := rfl
  have hy4 : y12346 Y 4 = Y 6 := rfl
  have hy01 : y12346 Y (0 + 1) = Y 2 := rfl
  have hy11 : y12346 Y (1 + 1) = Y 3 := rfl
  have hy21 : y12346 Y (2 + 1) = Y 4 := rfl
  have hy31 : y12346 Y (3 + 1) = Y 6 := rfl
  have hy41 : y12346 Y (4 + 1) = Y 1 := rfl
  refine mem_closure_cellSet_dir (d := ![0, m + 1, -Fk Y 1]) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E12 v0 : zero
    right; rw [hy0, hy01]; refine ⟨?_, ?_⟩
    · cell_id
    · have h : (Matrix.of ![Y 2 - Y 1, Y 0 - Y 1, ![0, m + 1, -Fk Y 1]]).det = Fk Y 1 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2]; ring
      rw [h]; exact hF1
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, rho12346 Y]).det = Fk Y 1 * Y 3 2 := by cell_id
    rw [h]; exact mul_pos hF1 hr
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 4 - Y 1, rho12346 Y]).det = Fk Y 1 * Y 4 2 := by cell_id
    rw [h]; exact mul_pos hF1 hc
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, rho12346 Y]).det = Fk Y 1 * Y 5 2 := by cell_id
    rw [h]; exact mul_pos hF1 hf
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, rho12346 Y]).det = Fk Y 1 := by cell_id
    rw [h]; exact hF1
  · -- E23 v0
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rho12346 Y]).det = Y 3 2 * Fk Y 0 := by cell_id
    rw [h]; exact mul_pos hr hF0
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, rho12346 Y]).det = Y 3 2 * Fk Y 1 := by cell_id
    rw [h]; exact mul_pos hr hF1
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, rho12346 Y]).det = Y 3 2 * Fk Y 4 := by cell_id
    rw [h]; exact mul_pos hr hF4
  · -- E23 v5 : zero
    right; rw [hy1, hy11]; refine ⟨?_, ?_⟩
    · cell_id
    · have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![0, m + 1, -Fk Y 1]]).det =
          Fk Y 1 * (m + 1 - (Fk Y 1 - Fk Y 6)) := by cell_id
      rw [h]; exact mul_pos hF1 (by linarith)
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rho12346 Y]).det = Y 3 2 * Fk Y 6 := by cell_id
    rw [h]; exact mul_pos hr hF6
  · -- E34 v0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rho12346 Y]).det =
        t * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * Fk Y 0 +
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det * (Fk Y 1 - Fk Y 0)) := by cell_id
    rw [h]
    exact mul_pos H.ht (by nlinarith [mul_pos H.a1 hF0, mul_pos H.a2 (sub_pos.mpr S1)])
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho12346 Y]).det =
        (Y 4 2 - Y 3 2) * Fk Y 1 + Y 3 2 * Fk Y 4 := by cell_id
    rw [h]; exact S5
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, rho12346 Y]).det = Y 3 2 * Fk Y 4 := by cell_id
    rw [h]; exact mul_pos hr hF4
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho12346 Y]).det =
        Fk Y 4 * (Y 3 2 - Y 5 2) := by cell_id
    rw [h]; exact mul_pos hF4 (by linarith)
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, rho12346 Y]).det =
        (Y 4 2 - Y 3 2) * Fk Y 6 + Fk Y 4 * (Y 3 2 - 1) := by cell_id
    rw [h]; exact S4
  · -- E46 v0
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho12346 Y]).det =
        Y 4 1 * Fk Y 1 + (Y 4 0 + Y 4 2 - 1) * (Fk Y 1 - Fk Y 0) := by cell_id
    rw [h]; nlinarith [mul_pos hb hF1, mul_pos hA4 (sub_pos.mpr S1)]
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, rho12346 Y]).det =
        Y 4 1 * Fk Y 1 + Y 4 0 * (Fk Y 1 - Fk Y 0) := by cell_id
    rw [h]; nlinarith [mul_pos hb hF1, mul_pos H.p40 (sub_pos.mpr S1)]
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, rho12346 Y]).det =
        Y 4 2 * Fk Y 6 - Fk Y 4 := by cell_id
    rw [h]; linarith
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, rho12346 Y]).det =
        (Y 4 2 - Y 3 2) * Fk Y 6 + Fk Y 4 * (Y 3 2 - 1) := by cell_id
    rw [h]; exact S4
  · left; rw [hy3, hy31]
    have h : Y 3 2 * (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, rho12346 Y]).det =
        (Y 3 2 - Y 5 2) * (Y 4 2 * Fk Y 6 - Fk Y 4) +
          Y 5 2 * ((Y 4 2 - Y 3 2) * Fk Y 6 + Fk Y 4 * (Y 3 2 - 1)) := by cell_id
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hr.le (neg_nonneg.mpr hn), mul_pos (sub_pos.mpr S2) (sub_pos.mpr S3),
      mul_pos hf S4]
  · -- E61 v0
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 0 - Y 6, rho12346 Y]).det = Fk Y 1 - Fk Y 0 := by cell_id
    rw [h]; linarith
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, rho12346 Y]).det = Fk Y 1 := by cell_id
    rw [h]; exact hF1
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 3 - Y 6, rho12346 Y]).det =
        Y 3 1 * Fk Y 1 + Y 3 0 * (Fk Y 1 - Fk Y 0) := by cell_id
    rw [h]; nlinarith [mul_pos hq hF1, mul_pos hp (sub_pos.mpr S1)]
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 4 - Y 6, rho12346 Y]).det =
        Y 4 1 * Fk Y 1 + Y 4 0 * (Fk Y 1 - Fk Y 0) := by cell_id
    rw [h]; nlinarith [mul_pos hb hF1, mul_pos H.p40 (sub_pos.mpr S1)]
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 5 - Y 6, rho12346 Y]).det =
        Y 5 1 * Fk Y 1 + Y 5 0 * (Fk Y 1 - Fk Y 0) := by cell_id
    rw [h]; nlinarith [mul_pos he hF1, mul_pos hd (sub_pos.mpr S1)]

theorem sigma_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y))
    (S6 : Y 3 0 * (Y 4 1 - 1) ≤ Y 4 0 * (Y 3 1 - 1)) :
    (![0, 0, -1] : Fin 3 → ℝ) ∈ closure (convSet (y12346 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y12346_inj H) y12346_mem hq₀) fun i => ?_
  have hy0 : y12346 Y 0 = Y 1 := rfl
  have hy1 : y12346 Y 1 = Y 2 := rfl
  have hy2 : y12346 Y 2 = Y 3 := rfl
  have hy3 : y12346 Y 3 = Y 4 := rfl
  have hy4 : y12346 Y 4 = Y 6 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have h1 : y12346 Y (0 + 1) = Y 2 := rfl
    have h2 : y12346 Y (0 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, ![0, 0, -1]]).det = Y 3 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]; ring
    rw [h]; exact H.p30.le
  · have h1 : y12346 Y (1 + 1) = Y 3 := rfl
    have h2 : y12346 Y (1 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![0, 0, -1]]).det =
        Y 4 0 * (Y 3 1 - 1) - Y 3 0 * (Y 4 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2]; ring
    rw [h]; linarith
  · have h1 : y12346 Y (2 + 1) = Y 4 := rfl
    have h2 : y12346 Y (2 + 2) = Y 6 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![0, 0, -1]]).det =
        (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY6]; ring
    rw [h]; exact H.e1.le
  · have h1 : y12346 Y (3 + 1) = Y 6 := rfl
    have h2 : y12346 Y (3 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, ![0, 0, -1]]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY6]; ring
    rw [h]
  · have h1 : y12346 Y (4 + 1) = Y 1 := rfl
    have h2 : y12346 Y (4 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, ![0, 0, -1]]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2, H.hY6]; ring
    rw [h]

theorem c12346_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (S1 : Fk Y 0 < Fk Y 1) (S2 : Y 5 2 < Y 3 2)
    (S3 : Fk Y 4 < Y 4 2 * Fk Y 6)
    (S4 : 0 < (Y 4 2 - Y 3 2) * Fk Y 6 + Fk Y 4 * (Y 3 2 - 1))
    (S5 : 0 < (Y 4 2 - Y 3 2) * Fk Y 1 + Y 3 2 * Fk Y 4)
    (S6 : Y 3 0 * (Y 4 1 - 1) ≤ Y 4 0 * (Y 3 1 - 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ ![0, 0, -1]) ⬝ᵥ rho12346 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure_cellSet H hA4 S1 S2 S3 S4 S5
  have hσ := sigma_mem_closure_convSet H hq₀ S6
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y12346 Y)
    (y12346_inj H) (Finset.univ.image Y) y12346_mem hρ hσ hlt)


/-! ### Satisfiability: exact point with g = 0, q > 1, a5 > 1. -/

/-- exact rational point (g = 0). -/
noncomputable def Yex : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1801/324, 18179/6075, 1225/324],
    ![9/4, 4/5, 5/2], ![5/2, 1, 3/20], ![0, 0, 1]]

theorem Yex_facts : Facts Yex (7/5) (455/243) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [Yex] <;> norm_num
  all_goals (simp [Yex, Matrix.det_fin_three]; try norm_num)

theorem Yex_g0 : (Matrix.of ![Yex 4 - Yex 0, Yex 6 - Yex 0, Yex 3 - Yex 2]).det = 0 := by
  simp [Yex, Matrix.det_fin_three]; norm_num

theorem Yex_q1 : 1 < Yex 3 1 := by simp [Yex]; norm_num
theorem Yex_a5 : 1 < Yex 5 0 := by simp [Yex]; norm_num

theorem Yex_hyps :
    0 < Yex 4 0 + Yex 4 2 - 1 ∧ Fk Yex 0 < Fk Yex 1 ∧ Yex 5 2 < Yex 3 2 ∧
    Fk Yex 4 < Yex 4 2 * Fk Yex 6 ∧
    0 < (Yex 4 2 - Yex 3 2) * Fk Yex 6 + Fk Yex 4 * (Yex 3 2 - 1) ∧
    0 < (Yex 4 2 - Yex 3 2) * Fk Yex 1 + Yex 3 2 * Fk Yex 4 ∧
    Yex 3 0 * (Yex 4 1 - 1) ≤ Yex 4 0 * (Yex 3 1 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Yex, Fk, Matrix.det_fin_three] <;> norm_num

end Minimality.SeamRowC12346
