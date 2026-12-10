import Minimality.WedgeClosure
import Minimality.PStarPivot
import Minimality.TailLamPos
import Minimality.PStarPivot36

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedVariables false

namespace Minimality.LamZeroRows

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsEG
  Minimality.WedgeClosure

private lemma det_y053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  rw [H.hx3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private lemma det_y530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  rw [h1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private lemma det_y534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, v]).det =
      (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  have h4 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
  rw [h1, h4]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private def y0536 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]

private lemma hy_mem_image {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0536 Y i ∈ Finset.univ.image Y := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

private lemma det3_add_smul (a b u v : Fin 3 → ℝ) (ε : ℝ) :
    (Matrix.of ![a, b, u + ε • v]).det =
      (Matrix.of ![a, b, u]).det + ε * (Matrix.of ![a, b, v]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma sigma05_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q₀ : Fin 3 → ℝ} (hy_inj : Function.Injective (y0536 Y))
    (hq₀ : q₀ ∈ cellSet (Finset.univ.image Y) (y0536 Y)) :
    Y 0 - Y 5 ∈ closure (convSet (y0536 Y)) := by
  have hy0 : y0536 Y 0 = Y 0 := rfl
  have hy1 : y0536 Y 1 = Y 5 := rfl
  have hy2 : y0536 Y 2 = Y 3 := rfl
  have hy3 : y0536 Y 3 = Y 6 := rfl
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) hy_inj hy_mem_image hq₀) fun i => ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]
    rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide, hy0, hy1, hy2]
    have heq : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 0 - Y 5]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]
  · dsimp [omega]
    rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide, hy1, hy2, hy3]
    have heq : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
      have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
      rw [h35, H.hx3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]; ring
    rw [heq]; simpa only [mul_neg, neg_mul] using (mul_pos H.hs (neg_pos.mpr H.b5)).le
  · dsimp [omega]
    rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide, hy2, hy3, hy0]
    have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
      have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
      have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
      rw [h63, h03, H.hx3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, smul_eq_mul]; ring
    rw [heq]; simpa only [mul_neg, neg_mul] using (mul_pos H.hs (neg_pos.mpr H.b5)).le
  · dsimp [omega]
    rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide, hy3, hy0, hy1]
    have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 0 - Y 5]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]

/-- Lam = 0 case: closure of the cell cone of `rho1` via the wedge lemma. -/
lemma rho1_closure_lam0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det = 0)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) :
    let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
    Function.Injective y ∧ (∀ i : ZMod 4, y i ∈ Finset.univ.image Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
    (![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] : Fin 3 → ℝ) ∈
      closure (cellSet (Finset.univ.image Y) y) := by
  let p := Y 3 0
  let q := Y 3 1
  let r := Y 3 2
  let w := q + r - 1
  let Z := p + w
  let ρ : Fin 3 → ℝ := ![p, 0, w]
  let σ : Fin 3 → ℝ := Y 0 - Y 6
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  have hy0 : y 0 = Y 0 := rfl
  have hy1 : y 1 = Y 5 := rfl
  have hy2 : y 2 = Y 3 := rfl
  have hy3 : y 3 = Y 6 := rfl
  have hy01 : y (0 + 1) = Y 5 := rfl
  have hy11 : y (1 + 1) = Y 3 := rfl
  have hy21 : y (2 + 1) = Y 6 := rfl
  have hy31 : y (3 + 1) = Y 0 := rfl
  have hZ : 0 < Z := add_pos H.p30 hw
  have hq0 : 0 < q := H.p31
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hp0 : 0 < p := H.p30
  have he0 : 0 < Y 5 1 := H.p51
  have hb0 : 0 < Y 4 1 := H.p41
  have ha6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := H.a6
  have hd4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := H.d4
  have hf6 : 0 < -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
    have h := H.f6; linarith
  have hs0 : 0 < s := H.hs
  have hst0 : 0 < s + t - 1 := H.hst
  have hyY : ∀ i : ZMod 4, y i ∈ (Finset.univ.image Y) := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  -- The 18 strictly positive cell determinants
  have hdet_pos : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      ¬ ((i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 1) ∨ (i = 0 ∧ v = 3) ∨ (i = 0 ∧ v = 4) ∨ (i = 1 ∧ v = 0) ∨ (i = 1 ∧ v = 4)) →
      0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ]).det := by
    intro i v hvi hvi1 hnz
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
    have hv7 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 :=
      (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) v
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hv7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try (exact absurd rfl hvi)
      try (exact absurd rfl hvi1)
      try (exact (hnz (by decide)).elim)
    · -- i=0, v=1: e * w
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ρ]).det = Y 5 1 * w := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos he0 hw
    · -- i=0, v=2: Xi
      rw [hy0, hy01]; exact hXi
    · -- i=0, v=6: e * Z
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det = Y 5 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos he0 hZ
    · -- i=1, v=1: Om1
      rw [hy1, hy11]; exact hOm1
    · -- i=1, v=2: (q - 1) * (-f6)
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, ρ]).det =
          (q - 1) * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hqm1 hf6
    · -- i=1, v=6: q * (-f6)
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ρ]).det =
          q * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hf6
    · -- i=2, v=0: q * Z
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ρ]).det = q * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hq0 hZ
    · -- i=2, v=1: q * p
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ρ]).det = q * p := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hp0
    · -- i=2, v=4: q * d4
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ρ]).det =
          q * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hd4
    · -- i=2, v=5: q * (-f6)
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ρ]).det =
          q * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hf6
    · -- i=3, v=2: Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, ρ]).det = Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact hZ
    · -- i=3, v=3: q * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ρ]).det = q * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hq0 hZ
    · -- i=3, v=4: b * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ρ]).det = Y 4 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hb0 hZ
    · -- i=3, v=5: e * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ρ]).det = Y 5 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos he0 hZ
  -- vanishing normals
  have hs0' := hs0
  have h3k : ∀ k, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have := congrFun H.hx3 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  let m : Fin 3 → ℝ := cr3 (Y 5 - Y 0) (Y 4 - Y 0)
  let n5 : Fin 3 → ℝ := ![w, -p, -p]
  let n6 : Fin 3 → ℝ := ![0, 1, 0]
  have hdm : dotp m ρ = 0 := by rw [← det_eq_dot]; exact hLam0
  have hm0 : m 0 = (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    simp only [m, cr3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1]; simp; ring
  have hm0pos : 0 < m 0 := by rw [hm0]; exact H.a1
  have hrel : m 2 * w + p * m 0 = 0 := by
    simp only [dotp, ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdm
    linear_combination hdm
  have N1 : cr3 (y (0 + 1) - y 0) (Y 3 - y 0) = s • m := by
    rw [hy0, hy01]; funext i; fin_cases i <;> simp [cr3, m, h3k] <;> ring
  have N2 : cr3 (y (0 + 1) - y 0) (Y 4 - y 0) = (1:ℝ) • m := by
    rw [hy0, hy01]; funext i; fin_cases i <;> simp [cr3, m]
  have N3 : cr3 (y (1 + 1) - y 1) (Y 0 - y 1) = s • m := by
    rw [hy1, hy11]; funext i; fin_cases i <;> simp [cr3, m, h3k] <;> ring
  have N4 : cr3 (y (1 + 1) - y 1) (Y 4 - y 1) = (s + t - 1) • m := by
    rw [hy1, hy11]; funext i; fin_cases i <;> simp [cr3, m, h3k] <;> ring
  have N5 : cr3 (y (2 + 1) - y 2) (Y 2 - y 2) = (1:ℝ) • n5 := by
    rw [hy2, hy21]; funext i; fin_cases i <;> simp [cr3, n5, w, p, q, r, H.hY2, H.hY6] <;> ring
  have N6 : cr3 (y (3 + 1) - y 3) (Y 1 - y 3) = (1:ℝ) • n6 := by
    rw [hy3, hy31]; funext i; fin_cases i <;> simp [cr3, n6, H.hY0, H.hY1, H.hY6] <;> ring
  have hd5 : dotp n5 ρ = 0 := by simp only [dotp, n5, ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; simp; ring
  have hd6 : dotp n6 ρ = 0 := by simp only [dotp, n6, ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; simp
  have hcones : ∀ (a b : Fin 3 → ℝ), 0 < (Matrix.of ![a, b, ρ]).det →
      (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ n5 = α • a + β • b) →
      (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ n6 = α • a + β • b) →
      (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ m = α • a + β • b) →
      (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
        ρ ∈ closure (cellSet (Finset.univ.image Y) y) := by
    intro a b hab h5 h6 hm
    have sc : ∀ c : ℝ, 0 < c → ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ c • m = α • a + β • b := by
      intro c hc
      obtain ⟨α, β, hα, hβ, hαβ, e⟩ := hm
      exact ⟨c * α, c * β, mul_nonneg hc.le hα, mul_nonneg hc.le hβ, by nlinarith, by rw [e]; module⟩
    refine mem_closure_cellSet_wedge hab ?_
    intro i v hv h1 h2
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv
    by_cases hz : (i = 2 ∧ v' = 2) ∨ (i = 3 ∧ v' = 1) ∨ (i = 0 ∧ v' = 3) ∨ (i = 0 ∧ v' = 4) ∨
        (i = 1 ∧ v' = 0) ∨ (i = 1 ∧ v' = 4)
    · right
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N5]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hd5 ⊢; linear_combination hd5
        · rw [N5, one_smul]; exact h5
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N6]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hd6 ⊢; linear_combination hd6
        · rw [N6, one_smul]; exact h6
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N1]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hdm ⊢; linear_combination s * hdm
        · rw [N1]; exact sc s hs0
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N2]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hdm ⊢; linear_combination hdm
        · rw [N2]; exact sc 1 one_pos
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N3]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hdm ⊢; linear_combination s * hdm
        · rw [N3]; exact sc s hs0
      · refine ⟨?_, ?_⟩
        · rw [det_eq_dot, N4]; simp only [dotp, Pi.smul_apply, smul_eq_mul] at hdm ⊢; linear_combination (s + t - 1) * hdm
        · rw [N4]; exact sc _ hst0
    · exact Or.inl (hdet_pos i v' h1 h2 hz)
  have hwne : w ≠ 0 := hw.ne'
  have hm2 : m 2 = -p * m 0 / w := by field_simp; linarith
  have hnm : m = (m 0 / w) • n5 + (m 1 + p * m 0 / w) • n6 := by
    funext i; fin_cases i
    · simp [n5, n6]; field_simp
    · simp [n5, n6]; ring
    · simp [n5, n6]; rw [hm2]; ring
  have hα : 0 < m 0 / w := div_pos hm0pos hw
  have hd56 : 0 < (Matrix.of ![n5, n6, ρ]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, n5, n6, ρ]; simp; nlinarith [sq_pos_of_pos hp0, sq_pos_of_pos hw]
  have hdm6 : 0 < (Matrix.of ![m, n6, ρ]).det := by
    have : (Matrix.of ![m, n6, ρ]).det = (m 0 / w) * (Matrix.of ![n5, n6, ρ]).det := by
      conv_lhs => rw [hnm]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, n5, n6, ρ]; simp; ring
    rw [this]; exact mul_pos hα hd56
  have hwedge : (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
        ρ ∈ closure (cellSet (Finset.univ.image Y) y) := by
    by_cases hβ : 0 ≤ m 1 + p * m 0 / w
    · exact hcones n5 n6 hd56 ⟨1, 0, zero_le_one, le_rfl, by norm_num, by module⟩
        ⟨0, 1, le_rfl, zero_le_one, by norm_num, by module⟩ ⟨_, _, hα.le, hβ, by linarith, hnm⟩
    · push Not at hβ
      have hα1 : 0 < 1 / (m 0 / w) := one_div_pos.mpr hα
      have hβ1 : 0 ≤ -(m 1 + p * m 0 / w) / (m 0 / w) := div_nonneg (by linarith) hα.le
      have hm0ne : m 0 ≠ 0 := hm0pos.ne'
      exact hcones m n6 hdm6 ⟨1 / (m 0 / w), -(m 1 + p * m 0 / w) / (m 0 / w), hα1.le,
        hβ1, by linarith, by
          funext i; fin_cases i
          · simp [n5, n6]; field_simp
          · simp [n5, n6]; field_simp; ring
          · simp [n5, n6]; rw [hm2]; field_simp⟩
        ⟨0, 1, le_rfl, zero_le_one, by norm_num, by module⟩ ⟨1, 0, zero_le_one, le_rfl, by norm_num, by module⟩
  -- injectivity
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hZ4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hi := hZ4 i
    have hj := hZ4 j
    have h05 : Y 0 ≠ Y 5 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith
    have h03 : Y 0 ≠ Y 3 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith
    have h06 : Y 0 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 0) h; rw [H.hY0, H.hY6] at this; simp at this
    have h53 : Y 5 ≠ Y 3 := fun h => by
      have h1 := H.a1
      have h3 := h3k
      have hx : Y 4 - Y 0 = ((1 - t) / s) • (Y 5 - Y 0) := by
        funext k
        have := h3k k
        rw [← h] at this
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp; linarith
      have hz : (Matrix.of ![((1 - t) / s) • (Y 5 - Y 0), Y 5 - Y 0, Y 1 - Y 0]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hx] at h1
      linarith
    have h56 : Y 5 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith
    have h36 : Y 3 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first | rfl | (
      simp only [hy0, hy1, hy2, hy3] at hij
      first | exact absurd hij h05 | exact absurd hij h03 | exact absurd hij h06 |
              exact absurd hij h53 | exact absurd hij h56 | exact absurd hij h36 |
              exact absurd hij.symm h05 | exact absurd hij.symm h03 | exact absurd hij.symm h06 |
              exact absurd hij.symm h53 | exact absurd hij.symm h56 | exact absurd hij.symm h36)
  exact ⟨hy_inj, hyY, hwedge.1, hwedge.2⟩

/-- `rho1` cell-cone closure at `Lam ≥ 0`. -/
lemma rho1_mem_closure_cellSet_ge {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) :
    let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
    Function.Injective y ∧ (∀ i : ZMod 4, y i ∈ Finset.univ.image Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
    (![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] : Fin 3 → ℝ) ∈
      closure (cellSet (Finset.univ.image Y) y) := by
  rcases hLam.lt_or_eq with h | h
  · exact Minimality.PStarPivot.rho1_mem_closure_cellSet H hw hq1 hXi h hOm1
  · exact rho1_closure_lam0 H hw hq1 hXi h.symm hOm1

theorem pstar_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  obtain ⟨hy_inj, hyY, ⟨_, hq₀⟩, hρ_mem⟩ := rho1_mem_closure_cellSet_ge H hw hq1 hXi hLam hOm1
  have hσ_mem := Minimality.PStarPivot.sigma06_mem_closure_convSet H rfl rfl rfl rfl hy_inj hyY hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hy_inj
    (Finset.univ.image Y) hyY hρ_mem hσ_mem hlt)

theorem r2_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  obtain ⟨hy_inj, _, ⟨q₀, hq₀⟩, hρ_mem⟩ := rho1_mem_closure_cellSet_ge H hw hq1 hXi hLam hOm1
  have hσ_mem := sigma05_mem_closure_convSet H hy_inj hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0536 Y)
    hy_inj (Finset.univ.image Y) hy_mem_image hρ_mem hσ_mem hlt)

theorem pstar36_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  obtain ⟨hy_inj, hyY, ⟨_, hq₀⟩, hρ_mem⟩ := rho1_mem_closure_cellSet_ge H hw hq1 hXi hLam hOm1
  have hσ_mem := Minimality.PStarPivot36.sigma36_mem_closure_convSet H rfl rfl rfl rfl hy_inj hyY hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hy_inj
    (Finset.univ.image Y) hyY hρ_mem hσ_mem hlt)

noncomputable def YH176 : Fin 7 → Fin 3 → ℝ :=
  ![![(1 : ℝ), (0 : ℝ), (0 : ℝ)], ![(0 : ℝ), (0 : ℝ), (0 : ℝ)], ![(0 : ℝ), (1 : ℝ), (0 : ℝ)], ![(185 / 96 : ℝ), (26 / 9 : ℝ), (43 / 36 : ℝ)], ![(7 / 4 : ℝ), (2 : ℝ), (1 : ℝ)], ![(5 / 4 : ℝ), (3 / 2 : ℝ), (1 / 4 : ℝ)], ![(0 : ℝ), (0 : ℝ), (1 : ℝ)]]
noncomputable def sH176 : ℝ := (77 / 72 : ℝ)
noncomputable def tH176 : ℝ := (1 / 2 : ℝ)
noncomputable def YT1120 : Fin 7 → Fin 3 → ℝ :=
  ![![(1 : ℝ), (0 : ℝ), (0 : ℝ)], ![(0 : ℝ), (0 : ℝ), (0 : ℝ)], ![(0 : ℝ), (1 : ℝ), (0 : ℝ)], ![(778816772387983679104989 / 1357507668305000000000000 : ℝ), (2489900045 / 579409284 : ℝ), (2023911002167033425635381 / 4072523004915000000000000 : ℝ)], ![(1004113 / 1000000 : ℝ), (6849 / 12500 : ℝ), (90007 / 200000 : ℝ)], ![(859087 / 1000000 : ℝ), (50607 / 40000 : ℝ), (22203 / 500000 : ℝ)], ![(0 : ℝ), (0 : ℝ), (1 : ℝ)]]
noncomputable def sT1120 : ℝ := (803469 / 1000000 : ℝ)
noncomputable def tT1120 : ℝ := (6983821230888890899 / 2290794190264687500 : ℝ)

lemma facts_H176 : Facts YH176 sH176 tH176 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YH176, sH176, tH176] <;> (try norm_num))
  | (simp [YH176, sH176, tH176, Matrix.det_fin_three]; try norm_num)

lemma hyps_H176 :
    0 < YH176 3 1 + YH176 3 2 - 1 ∧ 1 < YH176 3 1 ∧
    0 < (Matrix.of ![YH176 5 - YH176 0, YH176 2 - YH176 0, ![YH176 3 0, 0, YH176 3 1 + YH176 3 2 - 1]]).det ∧
    (Matrix.of ![YH176 5 - YH176 0, YH176 4 - YH176 0, ![YH176 3 0, 0, YH176 3 1 + YH176 3 2 - 1]]).det = 0 ∧
    0 < (Matrix.of ![YH176 3 - YH176 5, YH176 1 - YH176 5, ![YH176 3 0, 0, YH176 3 1 + YH176 3 2 - 1]]).det := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [YH176, Matrix.det_fin_three] <;> norm_num

/-- the Lam = 0 hypotheses of the new lemmas are satisfiable. -/
example : let y : ZMod 4 → Fin 3 → ℝ := ![YH176 0, YH176 5, YH176 3, YH176 6]
    Function.Injective y ∧ (∀ i : ZMod 4, y i ∈ Finset.univ.image YH176) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image YH176) y) ∧
    (![YH176 3 0, 0, YH176 3 1 + YH176 3 2 - 1] : Fin 3 → ℝ) ∈
      closure (cellSet (Finset.univ.image YH176) y) := by
  obtain ⟨a, b, c, d, e⟩ := hyps_H176
  exact rho1_mem_closure_cellSet_ge facts_H176 a b c d.ge e

lemma facts_T1120 : Facts YT1120 sT1120 tT1120 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YT1120, sT1120, tT1120] <;> (try norm_num))
  | (simp [YT1120, sT1120, tT1120, Matrix.det_fin_three]; try norm_num)

lemma hyps_T1120 :
    0 < YT1120 3 1 + YT1120 3 2 - 1 ∧ 1 < YT1120 3 1 ∧
    0 < (Matrix.of ![YT1120 5 - YT1120 0, YT1120 2 - YT1120 0, ![YT1120 3 0, 0, YT1120 3 1 + YT1120 3 2 - 1]]).det ∧
    (Matrix.of ![YT1120 5 - YT1120 0, YT1120 4 - YT1120 0, ![YT1120 3 0, 0, YT1120 3 1 + YT1120 3 2 - 1]]).det = 0 ∧
    0 < (Matrix.of ![YT1120 3 - YT1120 5, YT1120 1 - YT1120 5, ![YT1120 3 0, 0, YT1120 3 1 + YT1120 3 2 - 1]]).det := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [YT1120, Matrix.det_fin_three] <;> norm_num

/-- the Lam = 0 hypotheses of the new lemmas are satisfiable. -/
example : let y : ZMod 4 → Fin 3 → ℝ := ![YT1120 0, YT1120 5, YT1120 3, YT1120 6]
    Function.Injective y ∧ (∀ i : ZMod 4, y i ∈ Finset.univ.image YT1120) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image YT1120) y) ∧
    (![YT1120 3 0, 0, YT1120 3 1 + YT1120 3 2 - 1] : Fin 3 → ℝ) ∈
      closure (cellSet (Finset.univ.image YT1120) y) := by
  obtain ⟨a, b, c, d, e⟩ := hyps_T1120
  exact rho1_mem_closure_cellSet_ge facts_T1120 a b c d.ge e

lemma tail_g_neg : Minimality.TailRow2346.dg YT1120 < 0 := by
  simp [YT1120, Minimality.TailRow2346.dg, Matrix.det_fin_three]; norm_num

end Minimality.LamZeroRows
