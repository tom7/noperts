import Minimality.PStarPivot

/-!
# Head `K06` Fact (`HeadK06.lean`, HT162)

Formalizes `k06_of_not_rupert` (and `k02_of_not_rupert` with explicit validity hypotheses)
from `head153_REPORT196.md`:
on the 4-cycle `y = ![Y 0, Y 5, Y 2, Y 6]` with generator `σ = Y 6 - Y 0`,
`ρ₀₆ = ![p * (a + b + c - 1), b * (p + W), W * (a + c - 1) - p * b]`
lies in `closure (cellSet (Finset.univ.image Y) y)` under `Facts Y s t`, `0 ≤ Del`, and `0 < g`,
and `σ` lies in `closure (convSet y)` (`[-c6, -c6, 0, 0]`).
Hence `¬ IsRupert ((Finset.univ.image Y).image (emb E))` and `0 < E.det` imply
`0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ ρ₀₆`.
-/

namespace Minimality.HeadK06

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.PStarPivot

private lemma det3_add_smul (u v w dv : Fin 3 → ℝ) (t : ℝ) :
    (Matrix.of ![u, v, w + t • dv]).det =
      (Matrix.of ![u, v, w]).det + t * (Matrix.of ![u, v, dv]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma two_mul_abs_add_one_pos (x : ℝ) : 0 < 2 * (|x| + 1) := by positivity

private lemma two_mul_norm_add_one_pos (x : Fin 3 → ℝ) : 0 < 2 * (‖x‖ + 1) := by positivity

private lemma pos_add_mul_gt_zero {m x δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) (hb : δ * |x| ≤ m / 2) :
    0 < m + δ * x := by
  have h1 : -|x| ≤ x := neg_abs_le x
  have h2 : -(δ * |x|) ≤ δ * x := by nlinarith
  linarith

private lemma exists_eps_min {m d0 d1 : ℝ} (hm : 0 < m) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ m / (2 * (|d0| + 1)) ∧ ε₁ ≤ m / (2 * (|d1| + 1)) :=
  ⟨min (m / (2 * (|d0| + 1))) (m / (2 * (|d1| + 1))),
    lt_min (div_pos hm (two_mul_abs_add_one_pos d0)) (div_pos hm (two_mul_abs_add_one_pos d1)),
    min_le_left _ _, min_le_right _ _⟩

private lemma mem_closure_ray {S : Set (Fin 3 → ℝ)} {σ dv : Fin 3 → ℝ} {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hmem : ∀ ε, 0 < ε → ε ≤ ε₁ → σ + ε • dv ∈ S) :
    σ ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro δ' hδ'
  have h2n := two_mul_norm_add_one_pos dv
  let ε := min ε₁ (δ' / (2 * (‖dv‖ + 1)))
  have hε_pos : 0 < ε := lt_min hε₁ (div_pos hδ' h2n)
  refine ⟨σ + ε • dv, hmem ε hε_pos (min_le_left _ _), ?_⟩
  rw [dist_eq_norm, show σ - (σ + ε • dv) = -(ε • dv) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg hε_pos.le]
  have hε_le : ε ≤ δ' / (2 * (‖dv‖ + 1)) := min_le_right _ _
  have h1 : ε * ‖dv‖ ≤ δ' / 2 := by
    calc ε * ‖dv‖ ≤ (δ' / (2 * (‖dv‖ + 1))) * ‖dv‖ :=
          mul_le_mul_of_nonneg_right hε_le (norm_nonneg dv)
      _ ≤ (δ' / (2 * (‖dv‖ + 1))) * (‖dv‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ' h2n).le
      _ = δ' / 2 := by field_simp [h2n.ne']
  linarith

private def y0526 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 2, Y 6]

private lemma y0526_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y0526 Y) := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) j
  have hY02 : Y 0 ≠ Y 2 := fun h => by
    have := congrFun h 0; simp [H.hY0, H.hY2] at this
  have hY06 : Y 0 ≠ Y 6 := fun h => by
    have := congrFun h 0; simp [H.hY0, H.hY6] at this
  have hY26 : Y 2 ≠ Y 6 := fun h => by
    have := congrFun h 1; simp [H.hY2, H.hY6] at this
  have hY50 : Y 5 ≠ Y 0 := fun h => by
    have := H.c6; rw [h] at this
    simp [Matrix.det_fin_three, Matrix.of_apply] at this
  have hY52 : Y 5 ≠ Y 2 := fun h => by
    have := H.c6; rw [h] at this
    simp [Matrix.det_fin_three, Matrix.of_apply] at this; linarith
  have hY56 : Y 5 ≠ Y 6 := fun h => by
    have := H.c6; rw [h] at this
    simp [Matrix.det_fin_three, Matrix.of_apply] at this; linarith
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd hij hY02 | exact absurd hij hY06 | exact absurd hij hY26 |
    exact absurd hij hY50 | exact absurd hij hY50.symm | exact absurd hij hY52 |
    exact absurd hij hY52.symm | exact absurd hij hY56 | exact absurd hij hY56.symm |
    exact absurd hij hY02.symm | exact absurd hij hY06.symm | exact absurd hij hY26.symm

set_option maxHeartbeats 400000 in
/-- `cellSet` closure membership for `ρ₀₆` on `y = ![Y 0, Y 5, Y 2, Y 6]` under `Facts`, `0 ≤ Del`,
and `0 < g`. -/
theorem rho06_mem_closure_cellSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    Function.Injective (y0526 Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0526 Y)) ∧
    ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
      Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
      (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] ∈
      closure (cellSet (Finset.univ.image Y) (y0526 Y)) := by
  let p := Y 3 0
  let q := Y 3 1
  let r := Y 3 2
  let W := q + r - 1
  let a := Y 4 0
  let b := Y 4 1
  let c := Y 4 2
  let d := Y 5 0
  let e := Y 5 1
  let f := Y 5 2
  let A4 := a + c - 1
  let D5 := d + e - 1
  let Del : ℝ := W * A4 * D5 - (W * b * f + A4 * p * f + D5 * p * b) - 2 * p * b * f
  change 0 ≤ Del at hDel
  let ρ₀₆ : Fin 3 → ℝ := ![p * (a + b + c - 1), b * (p + W), W * A4 - p * b]
  let y := y0526 Y
  have hy0 : y 0 = Y 0 := rfl
  have hy1 : y 1 = Y 5 := rfl
  have hy2 : y 2 = Y 2 := rfl
  have hy3 : y 3 = Y 6 := rfl
  have hy01 : y (0 + 1) = Y 5 := rfl
  have hy11 : y (1 + 1) = Y 2 := rfl
  have hy21 : y (2 + 1) = Y 6 := rfl
  have hy31 : y (3 + 1) = Y 0 := rfl
  let g : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
  let Q : ℝ := (a + b + c - 1) - t * ((a - 1) * (e + f) - (d - 1) * (b + c))
  have hQ_eq : Q = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + g := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [Q, g, a, b, c, d, e, f]
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]
    ring
  have hQ : 0 < Q := by rw [hQ_eq]; exact add_pos (mul_pos H.ht H.a2) hg
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hmc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hmc1 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := neg_pos.mpr H.c1
  have hdet_pos : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      ¬ ((i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 0) ∨ (i = 2 ∧ v = 3) ∨ (i = 3 ∧ v = 4)) →
      0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det := by
    intro i v hvi hvi1 hnz
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
    have hv7 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 :=
      (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) v
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hv7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try (exact absurd rfl hvi)
      try (exact absurd rfl hvi1)
      try (exact absurd (Or.inl ⟨rfl, rfl⟩) hnz)
      try (exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnz)
      try (exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnz)
      try (exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnz)
    · -- E05 v=1: (-c6) * det = e * Del + f * a6 * d0
      rw [hy0, hy01]
      have h : (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) *
          (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ρ₀₆]).det =
          e * Del + f * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, Del, W, A4, D5, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
      have hpos : 0 < (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) *
          (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ρ₀₆]).det := by
        rw [h]
        exact add_pos_of_nonneg_of_pos (mul_nonneg H.p51.le hDel)
          (mul_pos (mul_pos H.p52 H.a6) H.d0)
      exact (mul_pos_iff_of_pos_left hmc6).mp hpos
    · -- E05 v=3: s * a6 * Q
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ρ₀₆]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        have h30 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := H.hx3
        dsimp [ρ₀₆, Q, W, A4, p, q, r, a, b, c, d, e, f]
        rw [h30, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.hs H.a6) hQ
    · -- E05 v=4: a6 * Q
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ₀₆]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        dsimp [ρ₀₆, Q, W, A4, p, q, r, a, b, c, d, e, f]
        rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 hQ
    · -- E05 v=6: a6 * d0
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₀₆]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d0
    · -- E52 v=1: (-c6) * det = d * Del + f * (-b2) * d5
      rw [hy1, hy11]
      have h : (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) *
          (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, ρ₀₆]).det =
          d * Del + f * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        dsimp [ρ₀₆, Del, W, A4, D5, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
      have hpos : 0 < (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) *
          (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, ρ₀₆]).det := by
        rw [h]
        exact add_pos_of_nonneg_of_pos (mul_nonneg H.p50.le hDel)
          (mul_pos (mul_pos H.p52 hmb2) H.d5)
      exact (mul_pos_iff_of_pos_left hmc6).mp hpos
    · -- E52 v=3: d5 * g
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, ρ₀₆]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det * g := by
        dsimp [ρ₀₆, g, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.d5 hg
    · -- E52 v=4: s * det = d5 * g + (s + t - 1) * Del
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : s * (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, ρ₀₆]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det * g + (s + t - 1) * Del := by
        dsimp [ρ₀₆, g, Del, W, A4, D5, p, q, r, a, b, c, d, e, f]
        rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      have hpos : 0 < s * (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, ρ₀₆]).det := by
        rw [h]
        exact add_pos_of_pos_of_nonneg (mul_pos H.d5 hg) (mul_nonneg H.hst.le hDel)
      exact (mul_pos_iff_of_pos_left H.hs).mp hpos
    · -- E52 v=6: (-b2) * d5
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, ρ₀₆]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d5
    · -- E26 v=0: (-b2) * d0
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, ρ₀₆]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d0
    · -- E26 v=1: p * (-b2)
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, ρ₀₆]).det =
          p * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.p30 hmb2
    · -- E26 v=4: (-b2) * d4
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, ρ₀₆]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d4
    · -- E26 v=5: (-b2) * d5
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, ρ₀₆]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d5
    · -- E60 v=1: b * d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, ρ₀₆]).det =
          b * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.p41 H.d0
    · -- E60 v=2: (-b2) * d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, ρ₀₆]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d0
    · -- E60 v=3: t * a6 * d0
      rw [hy3, hy31]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ρ₀₆]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]; rw [h36, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d0
    · -- E60 v=5: a6 * d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ρ₀₆]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d0
  have hdet_nonneg : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      0 ≤ (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det := by
    intro i v hvi hvi1
    by_cases hnz : (i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 0) ∨ (i = 2 ∧ v = 3) ∨ (i = 3 ∧ v = 4)
    · rcases hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hy0, hy01]
        have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ρ₀₆]).det = Del := by
          dsimp [ρ₀₆, Del, W, A4, D5, p, q, r, a, b, c, d, e, f]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2]; ring
        rw [h]; exact hDel
      · rw [hy1, hy11]
        have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, ρ₀₆]).det = Del := by
          dsimp [ρ₀₆, Del, W, A4, D5, p, q, r, a, b, c, d, e, f]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2]; ring
        rw [h]; exact hDel
      · rw [hy2, hy21]
        have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, ρ₀₆]).det = 0 := by
          dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]; ring
        rw [h]
      · rw [hy3, hy31]
        have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ρ₀₆]).det = 0 := by
          dsimp [ρ₀₆, W, A4, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
        rw [h]
    · exact le_of_lt (hdet_pos i v hvi hvi1 hnz)
  -- Interior witness for `cellSet (Finset.univ.image Y) y`:
  -- `dv := (Y 6 - Y 2) + δ • (Y 2 - Y 1)` with `δ = min ((-b2)/(2*(|A4|+1))) ((-c6)/(2*(|c1|+1)))`.
  let c1 : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  have h2A4 : 0 < 2 * (|A4| + 1) := two_mul_abs_add_one_pos A4
  have h2c1 : 0 < 2 * (|c1| + 1) := two_mul_abs_add_one_pos c1
  obtain ⟨δ, hδ_pos, hδ_leA4, hδ_lec1⟩ :
      ∃ δ : ℝ, 0 < δ ∧
        δ ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|A4| + 1)) ∧
        δ ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|c1| + 1)) :=
    ⟨min ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|A4| + 1)))
        ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|c1| + 1))),
      lt_min (div_pos hmb2 h2A4) (div_pos hmc6 h2c1), min_le_left _ _, min_le_right _ _⟩
  let dv : Fin 3 → ℝ := (Y 6 - Y 2) + δ • (Y 2 - Y 1)
  have hdv_02 : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, dv]).det := by
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, dv]).det =
        (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) + δ * c1 := by
      dsimp [dv, c1]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]
    have hbound : δ * |c1| ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
      calc δ * |c1| ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|c1| + 1))) * |c1| :=
            mul_le_mul_of_nonneg_right hδ_lec1 (abs_nonneg c1)
        _ ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|c1| + 1))) * (|c1| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hmc6 h2c1).le
        _ = (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
            field_simp [h2c1.ne']
    exact pos_add_mul_gt_zero hmc6 hδ_pos.le hbound
  have hdv_10 : 0 < (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, dv]).det := by
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, dv]).det =
        (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, dv]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact hdv_02
  have hdv_23 : 0 < (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, dv]).det := by
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, dv]).det =
        δ * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
      dsimp [dv]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos hδ_pos H.d1
  have hdv_34 : 0 < (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, dv]).det := by
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, dv]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) + δ * (-A4) := by
      dsimp [dv, A4, a, c]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]
    have hbound : δ * |A4| ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
      calc δ * |A4| ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|A4| + 1))) * |A4| :=
            mul_le_mul_of_nonneg_right hδ_leA4 (abs_nonneg A4)
        _ ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|A4| + 1))) * (|A4| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hmb2 h2A4).le
        _ = (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
            field_simp [h2A4.ne']
    exact pos_add_mul_gt_zero hmb2 hδ_pos.le (by simpa [abs_neg] using hbound)
  have hdv_nonneg : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det = 0 →
      0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det := by
    intro i v hvi hvi1 hzero
    by_cases hnz : (i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 0) ∨ (i = 2 ∧ v = 3) ∨ (i = 3 ∧ v = 4)
    · rcases hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hy0, hy01]; exact hdv_02
      · rw [hy1, hy11]; exact hdv_10
      · rw [hy2, hy21]; exact hdv_23
      · rw [hy3, hy31]; exact hdv_34
    · exact absurd hzero (hdet_pos i v hvi hvi1 hnz).ne'
  -- Construct `q₀` by choosing `ε₀ > 0` small enough that `ρ₀₆ + ε • dv ∈ cellSet` for `0 < ε ≤ ε₀`.
  have hcell_small : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ρ₀₆ + ε • dv ∈ cellSet (Finset.univ.image Y) y := by
    let P : ZMod 4 × Fin 7 → ℝ := fun iv =>
      if h : Y iv.2 ≠ y iv.1 ∧ Y iv.2 ≠ y (iv.1 + 1) ∧
          (Matrix.of ![y (iv.1 + 1) - y iv.1, Y iv.2 - y iv.1, dv]).det < 0
      then (Matrix.of ![y (iv.1 + 1) - y iv.1, Y iv.2 - y iv.1, ρ₀₆]).det /
        (-2 * (Matrix.of ![y (iv.1 + 1) - y iv.1, Y iv.2 - y iv.1, dv]).det)
      else 1
    let S : Finset (ZMod 4 × Fin 7) := Finset.univ
    have hP_pos : ∀ iv ∈ S, 0 < P iv := by
      intro iv _
      dsimp [P]
      split_ifs with h
      · rcases h with ⟨hvi, hvi1, hdv_neg⟩
        have hnn := hdet_nonneg iv.1 iv.2 hvi hvi1
        have hne : (Matrix.of ![y (iv.1 + 1) - y iv.1, Y iv.2 - y iv.1, ρ₀₆]).det ≠ 0 :=
          fun hz => absurd (hdv_nonneg iv.1 iv.2 hvi hvi1 hz) (not_lt.mpr hdv_neg.le)
        exact div_pos (lt_of_le_of_ne hnn (Ne.symm hne)) (by linarith)
      · exact one_pos
    let ε₀ : ℝ := S.inf' Finset.univ_nonempty P
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr hP_pos
    refine ⟨ε₀, hε₀_pos, fun ε hε hεle i x hx hxi hxi1 => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    rw [det3_add_smul]
    have hnn := hdet_nonneg i v hxi hxi1
    by_cases hdv_neg : (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det < 0
    · have hle : ε ≤ P (i, v) := le_trans hεle (Finset.inf'_le P (Finset.mem_univ (i, v)))
      have hP_eq : P (i, v) = (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det /
          (-2 * (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det) := by
        dsimp [P]; split_ifs with h
        · rfl
        · exact absurd ⟨hxi, hxi1, hdv_neg⟩ h
      rw [hP_eq] at hle
      have hmul := mul_le_mul_of_nonpos_right hle hdv_neg.le
      have hdv_ne : (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det ≠ 0 := hdv_neg.ne
      have hcalc : (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det /
          (-2 * (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det) *
          (Matrix.of ![y (i + 1) - y i, Y v - y i, dv]).det =
          -(Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det / 2 := by
        field_simp [hdv_ne]
      rw [hcalc] at hmul
      have hne : (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det ≠ 0 :=
        fun hz => absurd (hdv_nonneg i v hxi hxi1 hz) (not_lt.mpr hdv_neg.le)
      linarith [lt_of_le_of_ne hnn (Ne.symm hne)]
    · push Not at hdv_neg
      by_cases hzero : (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det = 0
      · rw [hzero, zero_add]
        exact mul_pos hε (hdv_nonneg i v hxi hxi1 hzero)
      · have hpos : 0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₀₆]).det :=
          lt_of_le_of_ne hnn (Ne.symm hzero)
        linarith [mul_nonneg hε.le hdv_neg]
  rcases hcell_small with ⟨ε₀, hε₀_pos, hcell_eps⟩
  have hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y :=
    ⟨ρ₀₆ + ε₀ • dv, hcell_eps ε₀ hε₀_pos le_rfl⟩
  have hmem_closure : ρ₀₆ ∈ closure (cellSet (Finset.univ.image Y) y) := by
    rw [Metric.mem_closure_iff]
    intro δ' hδ'
    let ε := min ε₀ (δ' / (2 * (‖dv‖ + 1)))
    have hε_pos : 0 < ε := lt_min hε₀_pos (div_pos hδ' (by positivity))
    refine ⟨ρ₀₆ + ε • dv, hcell_eps ε hε_pos (min_le_left _ _), ?_⟩
    rw [dist_eq_norm, show ρ₀₆ - (ρ₀₆ + ε • dv) = -(ε • dv) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    have hε_le : ε ≤ δ' / (2 * (‖dv‖ + 1)) := min_le_right _ _
    have h1 : ε * ‖dv‖ ≤ δ' / 2 := by
      calc ε * ‖dv‖ ≤ (δ' / (2 * (‖dv‖ + 1))) * ‖dv‖ :=
            mul_le_mul_of_nonneg_right hε_le (norm_nonneg dv)
        _ ≤ (δ' / (2 * (‖dv‖ + 1))) * (‖dv‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ' (by positivity)).le
        _ = δ' / 2 := by field_simp [show (‖dv‖ + 1) ≠ 0 by positivity]
    linarith
  exact ⟨y0526_inj H, hq₀, hmem_closure⟩

set_option maxHeartbeats 400000 in
/-- Head `K06` fact (`head153_REPORT196.md`, HT162):
from `Facts Y s t`, `0 ≤ Del`, `0 < g`, `0 < E.det`, and
`¬ IsRupert ((Finset.univ.image Y).image (emb E))`, concludes
`0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ ρ₀₆`. -/
theorem k06_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] := by
  let y := y0526 Y
  let ρ₀₆ : Fin 3 → ℝ :=
    ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
      Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
      (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1]
  let σ : Fin 3 → ℝ := Y 6 - Y 0
  obtain ⟨hinj, hq₀, hρ_clos⟩ := rho06_mem_closure_cellSet H hDel hg
  have hy_sub : ∀ i : ZMod 4, y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
    rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hmc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hσ_clos : σ ∈ closure (convSet y) := by
    obtain ⟨dv_c, hdvc_2, hdvc_3⟩ :
        ∃ dv_c : Fin 3 → ℝ,
          0 < (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, dv_c]).det ∧
          0 < (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, dv_c]).det := by
      let k : ℝ := (|(Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 2 - Y 1]).det| + 1) /
        (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det)
      refine ⟨(Y 2 - Y 1) + k • (Y 0 - Y 2), ?_, ?_⟩
      · have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, (Y 2 - Y 1) + k • (Y 0 - Y 2)]).det = 1 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            H.hY0, H.hY1, H.hY2, H.hY6]; ring
        rw [h]; exact one_pos
      · have h3 : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, (Y 2 - Y 1) + k • (Y 0 - Y 2)]).det =
            (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 2 - Y 1]).det +
              k * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            H.hY0, H.hY1, H.hY2, H.hY6]; ring
        rw [h3]
        have hk_eq : k * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) =
            |(Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 2 - Y 1]).det| + 1 := by
          dsimp [k]; exact div_mul_cancel₀ _ hmc6.ne'
        rw [hk_eq]
        linarith [neg_abs_le (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 2 - Y 1]).det]
    let d0 := (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, dv_c]).det
    let d1 := (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, dv_c]).det
    have h2d0 := two_mul_abs_add_one_pos d0
    have h2d1 := two_mul_abs_add_one_pos d1
    obtain ⟨ε₁, hε₁_pos, hε₁_0, hε₁_1⟩ := exists_eps_min (d0 := d0) (d1 := d1) hmc6
    have hconv_eps : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → σ + ε • dv_c ∈ convSet y := by
      intro ε hε hεle i
      dsimp [convSet, omega]
      rw [det3_add_smul (y (i + 1) - y i) (y (i + 2) - y i) σ dv_c ε]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
      rcases hi with rfl | rfl | rfl | rfl
      · have hy0 : y 0 = Y 0 := rfl
        have hy01 : y (0 + 1) = Y 5 := rfl
        have hy02 : y (0 + 2) = Y 2 := rfl
        rw [hy0, hy01, hy02]
        have hσ0 : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, σ]).det =
            -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ0]
        change 0 < (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) + ε * d0
        have hle : ε ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d0| + 1)) :=
          le_trans hεle hε₁_0
        have hbound : ε * |d0| ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
          calc ε * |d0| ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d0| + 1))) * |d0| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg d0)
            _ ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d0| + 1))) * (|d0| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hmc6 h2d0).le
            _ = (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
                field_simp [h2d0.ne']
        linarith [neg_abs_le d0, mul_le_mul_of_nonneg_left (neg_abs_le d0) hε.le]
      · have hy1 : y 1 = Y 5 := rfl
        have hy11 : y (1 + 1) = Y 2 := rfl
        have hy12 : y (1 + 2) = Y 6 := rfl
        rw [hy1, hy11, hy12]
        have hσ1 : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, σ]).det =
            -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ1]
        change 0 < (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) + ε * d1
        have hle : ε ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d1| + 1)) :=
          le_trans hεle hε₁_1
        have hbound : ε * |d1| ≤ (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
          calc ε * |d1| ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d1| + 1))) * |d1| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg d1)
            _ ≤ ((-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / (2 * (|d1| + 1))) * (|d1| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hmc6 h2d1).le
            _ = (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) / 2 := by
                field_simp [h2d1.ne']
        linarith [neg_abs_le d1, mul_le_mul_of_nonneg_left (neg_abs_le d1) hε.le]
      · have hy2 : y 2 = Y 2 := rfl
        have hy21 : y (2 + 1) = Y 6 := rfl
        have hy22 : y (2 + 2) = Y 0 := rfl
        rw [hy2, hy21, hy22]
        have hσ2 : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, σ]).det = 0 := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ2, zero_add]; exact mul_pos hε hdvc_2
      · have hy3 : y 3 = Y 6 := rfl
        have hy31 : y (3 + 1) = Y 0 := rfl
        have hy32 : y (3 + 2) = Y 5 := rfl
        rw [hy3, hy31, hy32]
        have hσ3 : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, σ]).det = 0 := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ3, zero_add]; exact mul_pos hε hdvc_3
    exact mem_closure_ray hε₁_pos hconv_eps
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hinj
    (Finset.univ.image Y) hy_sub hρ_clos hσ_clos hlt)

private def y0264 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 6, Y 4]

set_option maxHeartbeats 400000 in
/-- Head `K02` fact (`head153_REPORT196.md`, §0, with explicit validity hypotheses):
on the 4-cycle `y = ![Y 0, Y 2, Y 6, Y 4]` with generator `σ = Y 2 - Y 0` and
`ρ₀₂ = ![p * (f + D5), W * D5 - p * f, f * (p + W)]`,
under `Facts Y s t`, `q₀ ∈ cellSet`, `hρ_clos : ρ₀₂ ∈ closure (cellSet (Finset.univ.image Y) y)`,
`0 < E.det`, and `¬ IsRupert ((Finset.univ.image Y).image (emb E))`, concludes
`0 ≤ ((Eᵀ * E) *ᵥ (Y 2 - Y 0)) ⬝ᵥ ρ₀₂`. -/
theorem k02_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hinj : Function.Injective (y0264 Y))
    (hρ_clos : ![Y 3 0 * (Y 5 2 + (Y 5 0 + Y 5 1 - 1)),
      (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 3 0 * Y 5 2,
      Y 5 2 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1))] ∈
      closure (cellSet (Finset.univ.image Y) (y0264 Y)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 2 - Y 0)) ⬝ᵥ
      ![Y 3 0 * (Y 5 2 + (Y 5 0 + Y 5 1 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 3 0 * Y 5 2,
        Y 5 2 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1))] := by
  let y : ZMod 4 → Fin 3 → ℝ := y0264 Y
  let ρ₀₂ : Fin 3 → ℝ :=
    ![Y 3 0 * (Y 5 2 + (Y 5 0 + Y 5 1 - 1)),
      (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 3 0 * Y 5 2,
      Y 5 2 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1))]
  let σ : Fin 3 → ℝ := Y 2 - Y 0
  have hy_sub : ∀ i : ZMod 4, y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
    rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hσ_clos : σ ∈ closure (convSet y) := by
    obtain ⟨dv_c, hdvc_0, hdvc_3⟩ :
        ∃ dv_c : Fin 3 → ℝ,
          0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, dv_c]).det ∧
          0 < (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, dv_c]).det := by
      let k : ℝ := (|(Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 2 - Y 1]).det| + 1) /
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det)
      refine ⟨(Y 2 - Y 1) + k • (Y 0 - Y 6), ?_, ?_⟩
      · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, (Y 2 - Y 1) + k • (Y 0 - Y 6)]).det = 1 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            H.hY0, H.hY1, H.hY2, H.hY6]; ring
        rw [h]; exact one_pos
      · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, (Y 2 - Y 1) + k • (Y 0 - Y 6)]).det =
            (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 2 - Y 1]).det +
              k * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            H.hY0, H.hY1, H.hY2, H.hY6]; ring
        rw [h]
        have hk_eq : k * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) =
            |(Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 2 - Y 1]).det| + 1 := by
          dsimp [k]; exact div_mul_cancel₀ _ hmb2.ne'
        rw [hk_eq]
        linarith [neg_abs_le (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 2 - Y 1]).det]
    let d1 := (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, dv_c]).det
    let d2 := (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, dv_c]).det
    have h2d1 := two_mul_abs_add_one_pos d1
    have h2d2 := two_mul_abs_add_one_pos d2
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2⟩ := exists_eps_min (d0 := d1) (d1 := d2) hmb2
    have hconv_eps : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → σ + ε • dv_c ∈ convSet y := by
      intro ε hε hεle i
      dsimp [convSet, omega]
      rw [det3_add_smul (y (i + 1) - y i) (y (i + 2) - y i) σ dv_c ε]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
      rcases hi with rfl | rfl | rfl | rfl
      · have hy0 : y 0 = Y 0 := rfl
        have hy01 : y (0 + 1) = Y 2 := rfl
        have hy02 : y (0 + 2) = Y 6 := rfl
        rw [hy0, hy01, hy02]
        have hσ0 : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, σ]).det = 0 := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ0, zero_add]; exact mul_pos hε hdvc_0
      · have hy1 : y 1 = Y 2 := rfl
        have hy11 : y (1 + 1) = Y 6 := rfl
        have hy12 : y (1 + 2) = Y 4 := rfl
        rw [hy1, hy11, hy12]
        have hσ1 : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, σ]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ1]
        change 0 < (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) + ε * d1
        have hle : ε ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d1| + 1)) :=
          le_trans hεle hε₁_1
        have hbound : ε * |d1| ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
          calc ε * |d1| ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d1| + 1))) * |d1| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg d1)
            _ ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d1| + 1))) * (|d1| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hmb2 h2d1).le
            _ = (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
                field_simp [h2d1.ne']
        linarith [neg_abs_le d1, mul_le_mul_of_nonneg_left (neg_abs_le d1) hε.le]
      · have hy2 : y 2 = Y 6 := rfl
        have hy21 : y (2 + 1) = Y 4 := rfl
        have hy22 : y (2 + 2) = Y 0 := rfl
        rw [hy2, hy21, hy22]
        have hσ2 : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, σ]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ2]
        change 0 < (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) + ε * d2
        have hle : ε ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d2| + 1)) :=
          le_trans hεle hε₁_2
        have hbound : ε * |d2| ≤ (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
          calc ε * |d2| ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d2| + 1))) * |d2| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg d2)
            _ ≤ ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / (2 * (|d2| + 1))) * (|d2| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hmb2 h2d2).le
            _ = (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) / 2 := by
                field_simp [h2d2.ne']
        linarith [neg_abs_le d2, mul_le_mul_of_nonneg_left (neg_abs_le d2) hε.le]
      · have hy3 : y 3 = Y 4 := rfl
        have hy31 : y (3 + 1) = Y 0 := rfl
        have hy32 : y (3 + 2) = Y 2 := rfl
        rw [hy3, hy31, hy32]
        have hσ3 : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, σ]).det = 0 := by
          dsimp [σ]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [hσ3, zero_add]; exact mul_pos hε hdvc_3
    exact mem_closure_ray hε₁_pos hconv_eps
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hinj
    (Finset.univ.image Y) hy_sub hρ_clos hσ_clos hlt)

end Minimality.HeadK06
