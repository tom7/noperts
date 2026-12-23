module

public import Minimality.TailRowsE

@[expose] public section

/-!
# Tail Rim `(1, 2, 3, 4, 6)` Conv-Pair Fact (`TailRow12346.lean`, HT163)

Formalizes Carbon A223 Fact (a) (`carbon_A223a.txt`):
on the 5-cycle `y = ![Y 1, Y 2, Y 3, Y 4, Y 6]` with ray `ρ = Y 0 - Y 6` (`![1, 0, -1]`)
and `σ = ![0, a - p - (a * q - b * p), c * p - a * r]`:
- Under `Facts Y s t`, tail `g < 0`, `CbarIn` piece `0 < a + c - 1`, and strict `(C1)`
  `0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det` (`d0 - (-c6) - s * a6 > 0`),
  all 23 non-`0` cell determinants are strictly positive (`E46v0 = 0`, `E61v0 = 0`),
  so `ρ ∈ closure (cellSet (Finset.univ.image Y) y)` via `mem_closure_cellSet_dir` with
  interior direction `(|a + c - 1| + 1) • (Y 0 - Y 1) + b • (Y 2 - Y 1)`.
- Under `(S1) p ≤ a`, `(S2) c * p ≤ a * r`, `(S3) 0 ≤ a * (q - 1) + p * (1 - b)`,
  all 5 `convSet` determinants are `≥ 0`, so `σ ∈ closure (convSet y)`.
- Hence `0 < E.det` and `¬ IsRupert ((Finset.univ.image Y).image (emb E))` imply
  `0 ≤ ((Eᵀ * E) *ᵥ σ) ⬝ᵥ (Y 0 - Y 6)`.
-/

namespace Minimality.TailRow12346

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

def y12346 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ :=
  ![Y 1, Y 2, Y 3, Y 4, Y 6]

private lemma y12346_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y12346 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y12346] at hij; exact absurd hij (hne _ _ (by decide)))

private lemma y12346_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y12346 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 400000 in
/-- Cell-cone closure membership for `ρ = Y 0 - Y 6` on `y = ![Y 1, Y 2, Y 3, Y 4, Y 6]`. -/
private theorem rho_mem_closure_cellSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y)) ∧
      (Y 0 - Y 6) ∈ closure (cellSet (Finset.univ.image Y) (y12346 Y)) := by
  let p := Y 3 0
  let q := Y 3 1
  let r := Y 3 2
  let a := Y 4 0
  let b := Y 4 1
  let c := Y 4 2
  let d := Y 5 0
  let e := Y 5 1
  let f := Y 5 2
  let A4 := a + c - 1
  let y := y12346 Y
  let ρ : Fin 3 → ℝ := Y 0 - Y 6
  let dir : Fin 3 → ℝ := (|A4| + 1) • (Y 0 - Y 1) - b • (Y 2 - Y 1)
  have hmg : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_pos.mpr hg
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hmc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  -- Verify `E23v5 = d0 - (-c6) - s * a6` identity from Carbon A223a:
  have hE23v5_id : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det =
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
        (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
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
  refine mem_closure_cellSet_dir (d := dir) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E12 v=0: 1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 0 - Y 1, ρ]).det = 1 := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact one_pos
  · -- E12 v=3: p + r
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, ρ]).det = p + r := by
      dsimp [ρ, p, r]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos H.p30 H.p32
  · -- E12 v=4: a + c
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 4 - Y 1, ρ]).det = a + c := by
      dsimp [ρ, a, c]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos H.p40 H.p42
  · -- E12 v=5: d + f
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, ρ]).det = d + f := by
      dsimp [ρ, d, f]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos H.p50 H.p52
  · -- E12 v=6: 1
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, ρ]).det = 1 := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact one_pos
  · -- E23 v=0: d0
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ρ]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact H.d0
  · -- E23 v=1: p + r
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ρ]).det = p + r := by
      dsimp [ρ, p, r]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos H.p30 H.p32
  · -- E23 v=4: (-g) + d0
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ρ]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos hmg H.d0
  · -- E23 v=5: C1 > 0
    left; rw [hy1, hy11]; exact hC1
  · -- E23 v=6: d0
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, ρ]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact H.d0
  · -- E34 v=0: e0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, ρ]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
    rw [h]; exact H.e0
  · -- E34 v=1: (-g) + A4 + q
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, ρ]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) + A4 + q := by
      dsimp [ρ, A4, a, c, q]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos (add_pos hmg hA4) H.p31
  · -- E34 v=2: (-g) + d0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, ρ]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact add_pos hmg H.d0
  · -- E34 v=5: e5
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, ρ]).det =
        (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      dsimp [ρ]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]; ring
    rw [h]; exact H.e5
  · -- E34 v=6: e0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ρ]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
    rw [h]; exact H.e0
  · -- E46 v=0: 0, dir gives b * (|A4| + 1 - A4) > 0
    right; rw [hy3, hy31]
    refine ⟨?_, ?_⟩
    · dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
    · have h : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, dir]).det = b * (|A4| + 1 + A4) := by
        dsimp [dir, A4, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]
      exact mul_pos H.p41 (by linarith [abs_nonneg A4, hA4])
  · -- E46 v=1: b
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, ρ]).det = b := by
      dsimp [ρ, b]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact H.p41
  · -- E46 v=2: -b2
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, ρ]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact hmb2
  · -- E46 v=3: e0
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, ρ]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
    rw [h]; exact H.e0
  · -- E46 v=5: a6
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, ρ]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
    rw [h]; exact H.a6
  · -- E61 v=0: 0, dir gives b > 0
    right; rw [hy4, hy41]
    refine ⟨?_, ?_⟩
    · dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    · have h : (Matrix.of ![Y 1 - Y 6, Y 0 - Y 6, dir]).det = b := by
        dsimp [dir, A4, a, b, c]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact H.p41
  · -- E61 v=2: 1
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, ρ]).det = 1 := by
      dsimp [ρ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact one_pos
  · -- E61 v=3: q
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 3 - Y 6, ρ]).det = q := by
      dsimp [ρ, q]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact H.p31
  · -- E61 v=4: b
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 4 - Y 6, ρ]).det = b := by
      dsimp [ρ, b]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact H.p41
  · -- E61 v=5: e
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 1 - Y 6, Y 5 - Y 6, ρ]).det = e := by
      dsimp [ρ, e]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact H.p51

/-- `convSet` closure membership for `σ = ![0, a - p - (a * q - b * p), c * p - a * r]`
on `y = ![Y 1, Y 2, Y 3, Y 4, Y 6]`. -/
private theorem sigma_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y))
    (hS1 : Y 3 0 ≤ Y 4 0)
    (hS2 : Y 4 2 * Y 3 0 ≤ Y 4 0 * Y 3 2)
    (hS3 : 0 ≤ Y 4 0 * (Y 3 1 - 1) + Y 3 0 * (1 - Y 4 1)) :
    (![0, Y 4 0 - Y 3 0 - (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0),
        Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2] : Fin 3 → ℝ) ∈
      closure (convSet (y12346 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y12346_inj H) y12346_mem hq₀) fun i => ?_
  let σ : Fin 3 → ℝ :=
    ![0, Y 4 0 - Y 3 0 - (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0), Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2]
  have hy0 : y12346 Y 0 = Y 1 := rfl
  have hy1 : y12346 Y 1 = Y 2 := rfl
  have hy2 : y12346 Y 2 = Y 3 := rfl
  have hy3 : y12346 Y 3 = Y 4 := rfl
  have hy4 : y12346 Y 4 = Y 6 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · -- nu(1, 2, 3) . σ = p * (a * r - c * p)
    have h1 : y12346 Y (0 + 1) = Y 2 := rfl
    have h2 : y12346 Y (0 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, σ]).det =
        Y 3 0 * (Y 4 0 * Y 3 2 - Y 4 2 * Y 3 0) := by
      dsimp [σ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]; ring
    rw [h]; exact mul_nonneg H.p30.le (sub_nonneg.mpr hS2)
  · -- nu(2, 3, 4) . σ = 0
    have h1 : y12346 Y (1 + 1) = Y 3 := rfl
    have h2 : y12346 Y (1 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, σ]).det = 0 := by
      dsimp [σ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2]; ring
    rw [h]
  · -- nu(3, 4, 6) . σ = d4 * (a - p)
    have h1 : y12346 Y (2 + 1) = Y 4 := rfl
    have h2 : y12346 Y (2 + 2) = Y 6 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, σ]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * (Y 4 0 - Y 3 0) := by
      dsimp [σ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]; ring
    rw [h]; exact mul_nonneg H.d4.le (sub_nonneg.mpr hS1)
  · -- nu(4, 6, 1) . σ = a * (a * (q - 1) + p * (1 - b))
    have h1 : y12346 Y (3 + 1) = Y 6 := rfl
    have h2 : y12346 Y (3 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, σ]).det =
        Y 4 0 * (Y 4 0 * (Y 3 1 - 1) + Y 3 0 * (1 - Y 4 1)) := by
      dsimp [σ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY6]; ring
    rw [h]; exact mul_nonneg H.p40.le hS3
  · -- nu(6, 1, 2) . σ = 0
    have h1 : y12346 Y (4 + 1) = Y 1 := rfl
    have h2 : y12346 Y (4 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, σ]).det = 0 := by
      dsimp [σ]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2, H.hY6]; ring
    rw [h]

/-- **HT163 (`t12346_of_not_rupert`)**:
on the tail rim cycle `(Y 1, Y 2, Y 3, Y 4, Y 6)`, under `Facts Y s t`, tail `g < 0`,
`CbarIn` piece `0 < a + c - 1`, strict `(C1)` (`E23v5 > 0`), and cutting literals
`(S1) p ≤ a`, `(S2) c * p ≤ a * r`, `(S3) 0 ≤ a * (q - 1) + p * (1 - b)`,
`0 < E.det` and `¬ IsRupert ((Finset.univ.image Y).image (emb E))` imply
`0 ≤ ((Eᵀ * E) *ᵥ ![0, a - p - (a * q - b * p), c * p - a * r]) ⬝ᵥ (Y 0 - Y 6)`. -/
theorem t12346_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det)
    (hS1 : Y 3 0 ≤ Y 4 0)
    (hS2 : Y 4 2 * Y 3 0 ≤ Y 4 0 * Y 3 2)
    (hS3 : 0 ≤ Y 4 0 * (Y 3 1 - 1) + Y 3 0 * (1 - Y 4 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ ![0, Y 4 0 - Y 3 0 - (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0),
        Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2]) ⬝ᵥ (Y 0 - Y 6) := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure_cellSet H hg hA4 hC1
  have hσ := sigma_mem_closure_convSet H hq₀ hS1 hS2 hS3
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y12346 Y)
    (y12346_inj H) (Finset.univ.image Y) y12346_mem hρ hσ hlt)

end Minimality.TailRow12346
