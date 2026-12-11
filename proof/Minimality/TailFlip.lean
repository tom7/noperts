module

public import Minimality.ViewSOS

@[expose] public section

/-!
# Tail `Lam < 0` Two-View Flip Certificate (`TailFlip.lean`, HT165)

Formalizes Carbon A225 (`carbon_A225.txt`) using `Minimality.ViewSOS.tail_lam_neg_flip`:
- Explicit rays:
  `r₁ = ![a₆ - a₁, 0, a₁]`,
  `r₂ = ![p * (a₆ - a₂), -Lam, (1 - r) * a₂ + r * a₆]`,
  where `Lam = q * a₂ + (1 - q) * a₆`.
- Flip identity: `(-Lam) • (Y 3 - Y 0) = -(d₀ • r₁) + q • r₂`, so
  `Y 3 - Y 0 = -((d₀ / (-Lam)) • r₁) + (q / (-Lam)) • r₂` with `d₀ / (-Lam) > 0` and `q / (-Lam) > 0`.
- Discharges all 4 `PPRow`s on the two sibling 4-cycles `yA = ![Y 0, Y 5, Y 3, Y 6]` and
  `yB = ![Y 0, Y 4, Y 3, Y 6]` under `Facts Y s t`, `Lam < 0`, and strict `(F1)-(F4)`:
  `(F1) e < q`, `(F2) b < q`, `(F3) d₄ < d₀`, `(F4) d₅ < d₀`.
-/

namespace Minimality.TailFlip

open Finset Matrix
open scoped RealInnerProductSpace
open Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.ViewSOS

private def yA (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
private def yB (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 4, Y 3, Y 6]

private lemma yA_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yA Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yA] at hij; exact absurd hij (hne _ _ (by decide)))

private lemma yB_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yB Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yB] at hij; exact absurd hij (hne _ _ (by decide)))

private lemma yA_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yA Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

private lemma yB_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yB Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

/-- Given two non-parallel vectors `u v : Fin 3 → ℝ` (nonzero cross product),
constructs `dir` with `0 < u ⬝ᵥ dir` and `0 < v ⬝ᵥ dir`. -/
private lemma exists_pos_dot_pair (u v : Fin 3 → ℝ)
    (hcross : u 0 * v 1 - u 1 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0 ∨ u 2 * v 0 - u 0 * v 2 ≠ 0) :
    ∃ dir : Fin 3 → ℝ, 0 < u ⬝ᵥ dir ∧ 0 < v ⬝ᵥ dir := by
  let D : ℝ := (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2
  have hD_eq : D = (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 +
      (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    dsimp [D]; simp only [dotProduct, Fin.sum_univ_three]; ring
  have hD_pos : 0 < D := by
    rw [hD_eq]
    rcases hcross with h | h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have huu_nonneg : 0 ≤ u ⬝ᵥ u := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hvv_nonneg : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have huu_pos : 0 < u ⬝ᵥ u := by
    by_contra hle
    have h0 : u ⬝ᵥ u = 0 := le_antisymm (not_lt.mp hle) huu_nonneg
    have hD_le : D ≤ 0 := by dsimp [D]; rw [h0, zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
    linarith
  let v_orth : Fin 3 → ℝ := (u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u
  let dir : Fin 3 → ℝ := (|u ⬝ᵥ v| + 1) • v_orth + D • u
  refine ⟨dir, ?_, ?_⟩
  · have hu : u ⬝ᵥ dir = D * (u ⬝ᵥ u) := by
      dsimp [dir, v_orth, D]
      simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hu]; exact mul_pos hD_pos huu_pos
  · have hv : v ⬝ᵥ dir = D * (|u ⬝ᵥ v| + 1 + u ⬝ᵥ v) := by
      dsimp [dir, v_orth, D]
      simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hv]; exact mul_pos hD_pos (by linarith [neg_abs_le (u ⬝ᵥ v)])

set_option maxHeartbeats 400000 in
/-- Cell-cone closure at `r₁` on `yA = ![Y 0, Y 5, Y 3, Y 6]`. -/
private lemma r1_yA_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF1 : Y 5 1 < Y 3 1) (hF2 : Y 4 1 < Y 3 1) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yA Y)) ∧
      ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
        0,
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det] ∈
      closure (cellSet (Finset.univ.image Y) (yA Y)) := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let Lam := Y 3 1 * a2 + (1 - Y 3 1) * a6
  change Lam < 0 at hLam
  have ha6_a1 : 0 < a6 - a1 := by
    have hid : d0 * (a6 - a1) = Y 3 0 * a6 + (-Lam) := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      dsimp [d0, a6, a1, a2, Lam]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    have hpos : 0 < d0 * (a6 - a1) := by rw [hid]; exact add_pos (mul_pos H.p30 H.a6) (neg_pos.mpr hLam)
    exact (mul_pos_iff_of_pos_left H.d0).mp hpos
  let r1 : Fin 3 → ℝ := ![a6 - a1, 0, a1]
  obtain ⟨dir, hdir_54, hdir_60⟩ :
      ∃ dir : Fin 3 → ℝ,
        0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det ∧
        0 < (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, dir]).det := by
    refine ⟨a6 • (Y 2 - Y 1) + (|a1 - a2| + 1) • (Y 0 - Y 6), ?_, ?_⟩
    · have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0,
          a6 • (Y 2 - Y 1) + (|a1 - a2| + 1) • (Y 0 - Y 6)]).det =
          a6 * (a1 - a2 + (|a1 - a2| + 1)) := by
        dsimp [a1, a2, a6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 (by linarith [neg_abs_le (a1 - a2)])
    · have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6,
          a6 • (Y 2 - Y 1) + (|a1 - a2| + 1) • (Y 0 - Y 6)]).det = a6 := by
        dsimp [a6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact H.a6
  have hy0 : yA Y 0 = Y 0 := rfl
  have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl
  have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine mem_closure_cellSet_dir (d := dir) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E05 v=1: e * a1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, r1]).det = Y 5 1 * a1 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a1
  · -- E05 v=2: e * a2
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, r1]).det = Y 5 1 * a2 := by
      dsimp [r1, a6, a1, a2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a2
  · -- E05 v=3: 0, dir gives s * a2
    right; rw [hy0, hy01]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, dir]).det =
          s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hs hdir_54
  · -- E05 v=4: 0, dir gives hdir_54
    right; rw [hy0, hy01]
    refine ⟨?_, hdir_54⟩
    dsimp [r1, a6, a1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E05 v=6: e * a6
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6
  · -- E53 v=0: 0, dir gives s * a2
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, dir]).det =
          s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hs hdir_54
  · -- E53 v=1: (q - e) * a1
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a1 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a1
  · -- E53 v=2: (q - e) * a2
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a2 := by
      dsimp [r1, a6, a1, a2]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a2
  · -- E53 v=4: 0, dir gives (s + t - 1) * a2
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, dir]).det =
          (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hst hdir_54
  · -- E53 v=6: (q - e) * a6
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E36 v=0: q * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E36 v=1: q * (a6 - a1)
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r1]).det = Y 3 1 * (a6 - a1) := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 ha6_a1
  · -- E36 v=2: -Lam
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, r1]).det = -Lam := by
      dsimp [r1, Lam, a6, a2, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E36 v=4: (q - b) * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF2) H.a6
  · -- E36 v=5: (q - e) * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E60 v=1: 0, dir gives hdir_60
    right; rw [hy3, hy31]
    refine ⟨?_, hdir_60⟩
    dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E60 v=2: a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r1]).det = a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact H.a6
  · -- E60 v=3: q * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E60 v=4: b * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E60 v=5: e * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6

set_option maxHeartbeats 400000 in
/-- Cell-cone closure at `r₁` on `yB = ![Y 0, Y 4, Y 3, Y 6]`. -/
private lemma r1_yB_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF1 : Y 5 1 < Y 3 1) (hF2 : Y 4 1 < Y 3 1) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yB Y)) ∧
      ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
        0,
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det] ∈
      closure (cellSet (Finset.univ.image Y) (yB Y)) := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let Lam := Y 3 1 * a2 + (1 - Y 3 1) * a6
  change Lam < 0 at hLam
  have ha6_a1 : 0 < a6 - a1 := by
    have hid : d0 * (a6 - a1) = Y 3 0 * a6 + (-Lam) := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      dsimp [d0, a6, a1, a2, Lam]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    have hpos : 0 < d0 * (a6 - a1) := by rw [hid]; exact add_pos (mul_pos H.p30 H.a6) (neg_pos.mpr hLam)
    exact (mul_pos_iff_of_pos_left H.d0).mp hpos
  let r1 : Fin 3 → ℝ := ![a6 - a1, 0, a1]
  obtain ⟨dir, hdir_45, hdir_60⟩ :
      ∃ dir : Fin 3 → ℝ,
        0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det ∧
        0 < (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, dir]).det := by
    refine ⟨a6 • (Y 2 - Y 1) + (|a2 - a1| + 1) • (Y 6 - Y 0), ?_, ?_⟩
    · have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
          a6 • (Y 2 - Y 1) + (|a2 - a1| + 1) • (Y 6 - Y 0)]).det =
          a6 * (a2 - a1 + (|a2 - a1| + 1)) := by
        dsimp [a1, a2, a6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 (by linarith [neg_abs_le (a2 - a1)])
    · have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6,
          a6 • (Y 2 - Y 1) + (|a2 - a1| + 1) • (Y 6 - Y 0)]).det = a6 := by
        dsimp [a6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact H.a6
  have hy0 : yB Y 0 = Y 0 := rfl
  have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl
  have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine mem_closure_cellSet_dir (d := dir) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E04 v=1: b * a1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, r1]).det = Y 4 1 * a1 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a1
  · -- E04 v=2: b * a2
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, r1]).det = Y 4 1 * a2 := by
      dsimp [r1, a6, a1, a2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a2
  · -- E04 v=3: 0, dir gives t * det(4,5,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, dir]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.ht hdir_45
  · -- E04 v=5: 0, dir gives det(4,5,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, hdir_45⟩
    dsimp [r1, a6, a1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E04 v=6: b * a6
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E43 v=0: 0, dir gives t * det(4,5,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, dir]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.ht hdir_45
  · -- E43 v=1: (q - b) * a1
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a1 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF2) H.a1
  · -- E43 v=2: (q - b) * a2
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a2 := by
      dsimp [r1, a6, a1, a2]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF2) H.a2
  · -- E43 v=5: 0, dir gives (s + t - 1) * det(4,5,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, dir]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hst hdir_45
  · -- E43 v=6: (q - b) * a6
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF2) H.a6
  · -- E36 v=0: q * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E36 v=1: q * (a6 - a1)
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r1]).det = Y 3 1 * (a6 - a1) := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 ha6_a1
  · -- E36 v=2: -Lam
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, r1]).det = -Lam := by
      dsimp [r1, Lam, a6, a2, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E36 v=4: (q - b) * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF2) H.a6
  · -- E36 v=5: (q - e) * a6
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E60 v=1: 0, dir gives hdir_60
    right; rw [hy3, hy31]
    refine ⟨?_, hdir_60⟩
    dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E60 v=2: a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r1]).det = a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact H.a6
  · -- E60 v=3: q * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E60 v=4: b * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E60 v=5: e * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6

set_option maxHeartbeats 1200000 in
/-- Cell-cone closure at `r₂` on `yA = ![Y 0, Y 5, Y 3, Y 6]`. -/
private lemma r2_yA_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yA Y)) ∧
      ![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
          (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
          Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det] ∈
      closure (cellSet (Finset.univ.image Y) (yA Y)) := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let d4 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
  let d5 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
  let Lam := Y 3 1 * a2 + (1 - Y 3 1) * a6
  change Lam < 0 at hLam
  have ha6_a2 : 0 < a6 - a2 := by
    have hq : Y 3 1 * (a6 - a2) = a6 - Lam := by dsimp [Lam]; ring
    have hpos : 0 < Y 3 1 * (a6 - a2) := by rw [hq]; linarith [H.a6]
    exact (mul_pos_iff_of_pos_left H.p31).mp hpos
  let r2 : Fin 3 → ℝ := ![Y 3 0 * (a6 - a2), -Lam, (1 - Y 3 2) * a2 + Y 3 2 * a6]
  let nD : Fin 3 → ℝ := ![-a1, a2 - a1, a6 - a1]
  let nH : Fin 3 → ℝ := ![Y 3 1 + Y 3 2 - 1, -Y 3 0, -Y 3 0]
  have hcross : (-nD) 0 * nH 1 - (-nD) 1 * nH 0 ≠ 0 ∨
      (-nD) 1 * nH 2 - (-nD) 2 * nH 1 ≠ 0 ∨
      (-nD) 2 * nH 0 - (-nD) 0 * nH 2 ≠ 0 := by
    right; right
    have heq : (-nD) 2 * nH 0 - (-nD) 0 * nH 2 = Lam := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      dsimp [nD, nH, Lam, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [heq]; linarith
  obtain ⟨dir, hdir_D, hdir_H⟩ := exists_pos_dot_pair (-nD) nH hcross
  have hdir_54 : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
    have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det = (-nD) ⬝ᵥ dir := by
      dsimp [nD, a1, a2, a6]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact hdir_D
  have hdir_62 : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, dir]).det := by
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, dir]).det = nH ⬝ᵥ dir := by
      dsimp [nH]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.sub_apply, H.hY2, H.hY6]; ring
    rw [h]; exact hdir_H
  have hy0 : yA Y 0 = Y 0 := rfl
  have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl
  have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine mem_closure_cellSet_dir (d := dir) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E05 v=1: (d0 - d5) * a1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, r2]).det = (d0 - d5) * a1 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a1
  · -- E05 v=2: (d0 - d5) * a2
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, r2]).det = (d0 - d5) * a2 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a2
  · -- E05 v=3: 0, dir gives s * det(5,4,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, dir]).det =
          s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hs hdir_54
  · -- E05 v=4: 0, dir gives det(5,4,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, hdir_54⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E05 v=6: (d0 - d5) * a6
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, r2]).det = (d0 - d5) * a6 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a6
  · -- E53 v=0: 0, dir gives s * det(5,4,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, dir]).det =
          s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hs hdir_54
  · -- E53 v=1: d5 * a1
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, r2]).det = d5 * a1 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a1
  · -- E53 v=2: d5 * a2
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, r2]).det = d5 * a2 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a2
  · -- E53 v=4: 0, dir gives (s + t - 1) * det(5,4,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, dir]).det =
          (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hst hdir_54
  · -- E53 v=6: d5 * a6
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, r2]).det = d5 * a6 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a6
  · -- E36 v=0: a6 * d0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r2]).det = a6 * d0 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d0
  · -- E36 v=1: a6 * p
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r2]).det = a6 * Y 3 0 := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.p30
  · -- E36 v=2: 0, dir gives hdir_62
    right; rw [hy2, hy21]
    refine ⟨?_, hdir_62⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E36 v=4: a6 * d4
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
      dsimp [r2, Lam, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d4
  · -- E36 v=5: a6 * d5
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r2]).det = a6 * d5 := by
      dsimp [r2, Lam, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d5
  · -- E60 v=1: -Lam
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
      dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E60 v=2: d0 * (a6 - a2)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (a6 - a2) := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    have hpos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (a6 - a2) :=
      mul_pos H.d0 ha6_a2
    rwa [h]
  · -- E60 v=3: d0 * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r2]).det = d0 * a6 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d0 H.a6
  · -- E60 v=4: a6 * (d0 - d4)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r2]).det = a6 * (d0 - d4) := by
      dsimp [r2, Lam, d0, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 (sub_pos.mpr hF3)
  · -- E60 v=5: a6 * (d0 - d5)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r2]).det = a6 * (d0 - d5) := by
      dsimp [r2, Lam, d0, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 (sub_pos.mpr hF4)

set_option maxHeartbeats 1200000 in
/-- Cell-cone closure at `r₂` on `yB = ![Y 0, Y 4, Y 3, Y 6]`. -/
private lemma r2_yB_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yB Y)) ∧
      ![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
          (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
          Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det] ∈
      closure (cellSet (Finset.univ.image Y) (yB Y)) := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let d4 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
  let d5 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
  let Lam := Y 3 1 * a2 + (1 - Y 3 1) * a6
  change Lam < 0 at hLam
  have ha6_a2 : 0 < a6 - a2 := by
    have hq : Y 3 1 * (a6 - a2) = a6 - Lam := by dsimp [Lam]; ring
    have hpos : 0 < Y 3 1 * (a6 - a2) := by rw [hq]; linarith [H.a6]
    exact (mul_pos_iff_of_pos_left H.p31).mp hpos
  let r2 : Fin 3 → ℝ := ![Y 3 0 * (a6 - a2), -Lam, (1 - Y 3 2) * a2 + Y 3 2 * a6]
  let nD : Fin 3 → ℝ := ![-a1, a2 - a1, a6 - a1]
  let nH : Fin 3 → ℝ := ![Y 3 1 + Y 3 2 - 1, -Y 3 0, -Y 3 0]
  have hcross : nD 0 * nH 1 - nD 1 * nH 0 ≠ 0 ∨
      nD 1 * nH 2 - nD 2 * nH 1 ≠ 0 ∨
      nD 2 * nH 0 - nD 0 * nH 2 ≠ 0 := by
    right; right
    have heq : nD 2 * nH 0 - nD 0 * nH 2 = -Lam := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      dsimp [nD, nH, Lam, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [heq]; linarith
  obtain ⟨dir, hdir_D, hdir_H⟩ := exists_pos_dot_pair nD nH hcross
  have hdir_45 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
    have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det = nD ⬝ᵥ dir := by
      dsimp [nD, a1, a2, a6]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact hdir_D
  have hdir_62 : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, dir]).det := by
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, dir]).det = nH ⬝ᵥ dir := by
      dsimp [nH]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.sub_apply, H.hY2, H.hY6]; ring
    rw [h]; exact hdir_H
  have hy0 : yB Y 0 = Y 0 := rfl
  have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl
  have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine mem_closure_cellSet_dir (d := dir) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E04 v=1: (d0 - d4) * a1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, r2]).det = (d0 - d4) * a1 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF3) H.a1
  · -- E04 v=2: (d0 - d4) * a2
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, r2]).det = (d0 - d4) * a2 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF3) H.a2
  · -- E04 v=3: 0, dir gives t * det(4,5,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, dir]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.ht hdir_45
  · -- E04 v=5: 0, dir gives det(4,5,dir)
    right; rw [hy0, hy01]
    refine ⟨?_, hdir_45⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E04 v=6: (d0 - d4) * a6
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, r2]).det = (d0 - d4) * a6 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF3) H.a6
  · -- E43 v=0: 0, dir gives t * det(4,5,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, dir]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.ht hdir_45
  · -- E43 v=1: d4 * a1
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, r2]).det = d4 * a1 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a1
  · -- E43 v=2: d4 * a2
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, r2]).det = d4 * a2 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a2
  · -- E43 v=5: 0, dir gives (s + t - 1) * det(4,5,dir)
    right; rw [hy1, hy11]
    refine ⟨?_, ?_⟩
    · dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    · have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, dir]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
        rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, H.hY0]; ring
      rw [h]; exact mul_pos H.hst hdir_45
  · -- E43 v=6: d4 * a6
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, r2]).det = d4 * a6 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a6
  · -- E36 v=0: a6 * d0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r2]).det = a6 * d0 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d0
  · -- E36 v=1: a6 * p
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r2]).det = a6 * Y 3 0 := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.p30
  · -- E36 v=2: 0, dir gives hdir_62
    right; rw [hy2, hy21]
    refine ⟨?_, hdir_62⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E36 v=4: a6 * d4
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
      dsimp [r2, Lam, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d4
  · -- E36 v=5: a6 * d5
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r2]).det = a6 * d5 := by
      dsimp [r2, Lam, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d5
  · -- E60 v=1: -Lam
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
      dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E60 v=2: d0 * (a6 - a2)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (a6 - a2) := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    have hpos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det * (a6 - a2) :=
      mul_pos H.d0 ha6_a2
    rwa [h]
  · -- E60 v=3: d0 * a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r2]).det = d0 * a6 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d0 H.a6
  · -- E60 v=4: a6 * (d0 - d4)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r2]).det = a6 * (d0 - d4) := by
      dsimp [r2, Lam, d0, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 (sub_pos.mpr hF3)
  · -- E60 v=5: a6 * (d0 - d5)
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r2]).det = a6 * (d0 - d5) := by
      dsimp [r2, Lam, d0, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 (sub_pos.mpr hF4)

private lemma yA_sigma36 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yA Y)) :
    (Y 3 - Y 6) ∈ closure (convSet (yA Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yA_inj H) yA_mem hq₀) fun i => ?_
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hy0 : yA Y 0 = Y 0 := rfl; have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl; have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl; have hy02 : yA Y (0 + 2) = Y 3 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl; have hy12 : yA Y (1 + 2) = Y 6 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl; have hy22 : yA Y (2 + 2) = Y 0 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl; have hy32 : yA Y (3 + 2) = Y 5 := rfl
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> dsimp [omega]
  · rw [hy0, hy01, hy02]
    have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 3 - Y 6]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]; ring
    rw [h]; exact mul_nonneg H.hs.le H.a6.le
  · rw [hy1, hy11, hy12]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 3 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy2, hy21, hy22]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 3 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy3, hy31, hy32]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 3 - Y 6]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]; ring
    rw [h]; exact mul_nonneg H.hs.le H.a6.le

private lemma yB_sigma60 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yB Y)) :
    (Y 6 - Y 0) ∈ closure (convSet (yB Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yB_inj H) yB_mem hq₀) fun i => ?_
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hy0 : yB Y 0 = Y 0 := rfl; have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl; have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl; have hy02 : yB Y (0 + 2) = Y 3 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl; have hy12 : yB Y (1 + 2) = Y 6 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl; have hy22 : yB Y (2 + 2) = Y 0 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl; have hy32 : yB Y (3 + 2) = Y 4 := rfl
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> dsimp [omega]
  · rw [hy0, hy01, hy02]
    have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]; ring
    rw [h]; exact mul_nonneg H.ht.le H.a6.le
  · rw [hy1, hy11, hy12]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, Y 6 - Y 0]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]; ring
    rw [h]; exact mul_nonneg H.ht.le H.a6.le
  · rw [hy2, hy21, hy22]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 6 - Y 0]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy3, hy31, hy32]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 6 - Y 0]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]

private lemma yA_sigma06 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yA Y)) :
    (Y 0 - Y 6) ∈ closure (convSet (yA Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yA_inj H) yA_mem hq₀) fun i => ?_
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hy0 : yA Y 0 = Y 0 := rfl; have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl; have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl; have hy02 : yA Y (0 + 2) = Y 3 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl; have hy12 : yA Y (1 + 2) = Y 6 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl; have hy22 : yA Y (2 + 2) = Y 0 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl; have hy32 : yA Y (3 + 2) = Y 5 := rfl
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> dsimp [omega]
  · rw [hy0, hy01, hy02]
    have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 0 - Y 6]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]; ring
    rw [h]; exact mul_nonneg H.hs.le H.a6.le
  · rw [hy1, hy11, hy12]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]; ring
    rw [h]; exact mul_nonneg H.hs.le H.a6.le
  · rw [hy2, hy21, hy22]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy3, hy31, hy32]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 0 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]

private lemma yB_sigma63 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yB Y)) :
    (Y 6 - Y 3) ∈ closure (convSet (yB Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yB_inj H) yB_mem hq₀) fun i => ?_
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hy0 : yB Y 0 = Y 0 := rfl; have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl; have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl; have hy02 : yB Y (0 + 2) = Y 3 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl; have hy12 : yB Y (1 + 2) = Y 6 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl; have hy22 : yB Y (2 + 2) = Y 0 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl; have hy32 : yB Y (3 + 2) = Y 4 := rfl
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> dsimp [omega]
  · rw [hy0, hy01, hy02]
    have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 3]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]; ring
    rw [h]; exact mul_nonneg H.ht.le H.a6.le
  · rw [hy1, hy11, hy12]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, Y 6 - Y 3]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy2, hy21, hy22]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 6 - Y 3]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]
  · rw [hy3, hy31, hy32]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 6 - Y 3]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]; ring
    rw [h]; exact mul_nonneg H.ht.le H.a6.le

/-- **HT165 (`tail_flip_rupert`)**:
on `Facts Y s t`, `Lam < 0`, `(F1) e < q`, `(F2) b < q`, `(F3) d₄ < d₀`, `(F4) d₅ < d₀`,
and `0 < E.det`, `((Finset.univ.image Y).image (emb E))` is Rupert. -/
theorem tail_flip_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF1 : Y 5 1 < Y 3 1)
    (hF2 : Y 4 1 < Y 3 1)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let Lam := Y 3 1 * a2 + (1 - Y 3 1) * a6
  change Lam < 0 at hLam
  have hmLam : 0 < -Lam := neg_pos.mpr hLam
  let r1 : Fin 3 → ℝ := ![a6 - a1, 0, a1]
  let r2 : Fin 3 → ℝ := ![Y 3 0 * (a6 - a2), -Lam, (1 - Y 3 2) * a2 + Y 3 2 * a6]
  have hflip : Y 3 - Y 0 = -((d0 / (-Lam)) • r1) + (Y 3 1 / (-Lam)) • r2 := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    have hmul : (-Lam) • (Y 3 - Y 0) = -(d0 • r1) + Y 3 1 • r2 := by
      ext k
      fin_cases k
      · change (-Lam) * (Y 3 0 - Y 0 0) = -(d0 * r1 0) + Y 3 1 * r2 0
        dsimp [r1, r2, Lam, d0, a1, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      · change (-Lam) * (Y 3 1 - Y 0 1) = -(d0 * r1 1) + Y 3 1 * r2 1
        dsimp [r1, r2]; rw [H.hY0]; norm_num; ring
      · change (-Lam) * (Y 3 2 - Y 0 2) = -(d0 * r1 2) + Y 3 1 * r2 2
        dsimp [r1, r2, Lam, d0, a1, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
    ext k
    have hk := congrFun hmul k
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hk ⊢
    have hLam_ne : Lam ≠ 0 := hLam.ne
    field_simp [hmLam.ne', hLam_ne]
    linarith
  obtain ⟨hq1A, hr1A⟩ := r1_yA_cell H hLam hF1 hF2
  obtain ⟨hq1B, hr1B⟩ := r1_yB_cell H hLam hF1 hF2
  obtain ⟨hq2A, hr2A⟩ := r2_yA_cell H hLam hF3 hF4
  obtain ⟨hq2B, hr2B⟩ := r2_yB_cell H hLam hF3 hF4
  have h1a : PPRow (Finset.univ.image Y) r1 (Y 6 - Y 0) :=
    ⟨4, inferInstance, by norm_num, yB Y, yB_inj H, yB_mem, Or.inl ⟨hr1B, yB_sigma60 H hq1B⟩⟩
  have h1b : PPRow (Finset.univ.image Y) r1 (Y 3 - Y 6) :=
    ⟨4, inferInstance, by norm_num, yA Y, yA_inj H, yA_mem, Or.inl ⟨hr1A, yA_sigma36 H hq1A⟩⟩
  have h2a : PPRow (Finset.univ.image Y) r2 (Y 0 - Y 6) :=
    ⟨4, inferInstance, by norm_num, yA Y, yA_inj H, yA_mem, Or.inl ⟨hr2A, yA_sigma06 H hq2A⟩⟩
  have h2b : PPRow (Finset.univ.image Y) r2 (Y 6 - Y 3) :=
    ⟨4, inferInstance, by norm_num, yB Y, yB_inj H, yB_mem, Or.inl ⟨hr2B, yB_sigma63 H hq2B⟩⟩
  exact tail_lam_neg_flip H E hE (div_pos H.d0 hmLam) (div_pos H.p31 hmLam) hflip
    h1a h1b h2a h2b

end Minimality.TailFlip
