module

public import Minimality.PStarPivot
public import Minimality.TailRow12346
public import Minimality.ViewSOS

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Minimality.TailALFlip

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

macro "dt" H:term : tactic =>
  `(tactic| (simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))

/-- the 5-cycle `0,1,2,3,4` -/
def y01234 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 1, Y 2, Y 3, Y 4]

lemma y01234_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y01234 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y01234] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y01234_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y01234 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 1600000 in
theorem rho_mem_closure_cellSet_01234 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y)) ∧
      (Y 0 - Y 6) ∈ closure (cellSet (Finset.univ.image Y) (y01234 Y)) := by
  have hmg : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_pos.mpr hg
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hy01 : y01234 Y (0 + 1) = Y 1 := rfl
  have hy11 : y01234 Y (1 + 1) = Y 2 := rfl
  have hy21 : y01234 Y (2 + 1) = Y 3 := rfl
  have hy31 : y01234 Y (3 + 1) = Y 4 := rfl
  have hy41 : y01234 Y (4 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir
    (d := ![-(|Y 4 0 + Y 4 2 - 1| + 1), Y 4 1, 0]) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- 01 v2
    left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 6]).det = 1 := by dt H
    rw [h]; exact one_pos
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, Y 0 - Y 6]).det = Y 3 1 := by dt H
    rw [h]; exact H.p31
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, Y 0 - Y 6]).det = Y 4 1 := by dt H
    rw [h]; exact H.p41
  · left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, Y 0 - Y 6]).det = Y 5 1 := by dt H
    rw [h]; exact H.p51
  · -- 01 v6 vanishing
    right; rw [hy0, hy01]
    refine ⟨?_, ?_⟩
    · dt H
    · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ![-(|Y 4 0 + Y 4 2 - 1| + 1), Y 4 1, 0]]).det
          = Y 4 1 := by dt H
      rw [h]; exact H.p41
  · -- 12 v0
    left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 2 - Y 1, Y 0 - Y 1, Y 0 - Y 6]).det = 1 := by dt H
    rw [h]; exact one_pos
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 6]).det = Y 3 0 + Y 3 2 := by dt H
    rw [h]; exact add_pos H.p30 H.p32
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 2 - Y 1, Y 4 - Y 1, Y 0 - Y 6]).det = Y 4 0 + Y 4 2 := by dt H
    rw [h]; exact add_pos H.p40 H.p42
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 0 - Y 6]).det = Y 5 0 + Y 5 2 := by dt H
    rw [h]; exact add_pos H.p50 H.p52
  · left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 0 - Y 6]).det = 1 := by dt H
    rw [h]; exact one_pos
  · -- 23 v0
    left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 6]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by dt H
    rw [h]; exact H.d0
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 6]).det = Y 3 0 + Y 3 2 := by dt H
    rw [h]; exact add_pos H.p30 H.p32
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by dt H
    rw [h]; exact add_pos hmg H.d0
  · left; rw [hy2, hy21]; exact hC1
  · left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 6]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by dt H
    rw [h]; exact H.d0
  · -- 34 v0
    left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by dt H
    rw [h]; exact H.e0
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, Y 0 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) + (Y 4 0 + Y 4 2 - 1) + Y 3 1 := by dt H
    rw [h]; exact add_pos (add_pos hmg hA4) H.p31
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by dt H
    rw [h]; exact add_pos hmg H.d0
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 0 - Y 6]).det =
        (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      rw [h3]; dt H
    rw [h]; exact H.e5
  · left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 6]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by dt H
    rw [h]; exact H.e0
  · -- 40 v1
    left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 0 - Y 6]).det = Y 4 1 := by dt H
    rw [h]; exact H.p41
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 0 - Y 6]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by dt H
    rw [h]; exact hmb2
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 0 - Y 6]).det =
        (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by dt H
    rw [h]; exact H.e0
  · left; rw [hy4, hy41]
    have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 0 - Y 6]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by dt H
    rw [h]; exact H.a6
  · -- 40 v6 vanishing
    right; rw [hy4, hy41]
    refine ⟨?_, ?_⟩
    · dt H
    · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, ![-(|Y 4 0 + Y 4 2 - 1| + 1), Y 4 1, 0]]).det
          = Y 4 1 * (|Y 4 0 + Y 4 2 - 1| + 1 + (Y 4 0 + Y 4 2 - 1)) := by dt H
      rw [h]; exact mul_pos H.p41 (by linarith [abs_nonneg (Y 4 0 + Y 4 2 - 1), hA4])

/-- convSet closure for `σ = x3 - x4` (rho = x0 - x6) on the cycle 0,1,2,3,4. -/
theorem sigma_mem_closure_convSet_01234 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y))
    (hL1 : Y 3 2 ≤ Y 4 2) (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0) (hqb : Y 4 1 ≤ Y 3 1) :
    (Y 3 - Y 4) ∈ closure (convSet (y01234 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y01234_inj H) y01234_mem hq₀) fun i => ?_
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have h1 : y01234 Y (0 + 1) = Y 1 := rfl
    have h2 : y01234 Y (0 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 3 - Y 4]).det = Y 4 2 - Y 3 2 := by dt H
    rw [h]; linarith
  · have h1 : y01234 Y (1 + 1) = Y 2 := rfl
    have h2 : y01234 Y (1 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det =
        Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2 := by dt H
    rw [h]; linarith
  · have h1 : y01234 Y (2 + 1) = Y 3 := rfl
    have h2 : y01234 Y (2 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 3 - Y 4]).det = 0 := by dt H
    rw [h]
  · have h1 : y01234 Y (3 + 1) = Y 4 := rfl
    have h2 : y01234 Y (3 + 2) = Y 0 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 4]).det = 0 := by dt H
    rw [h]
  · have h1 : y01234 Y (4 + 1) = Y 0 := rfl
    have h2 : y01234 Y (4 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 4]).det =
        Y 4 2 * Y 3 1 - Y 4 1 * Y 3 2 := by dt H
    rw [h]
    nlinarith [H.p42, H.p41, mul_nonneg H.p42.le (sub_nonneg.mpr hqb),
      mul_nonneg H.p41.le (sub_nonneg.mpr hL1)]

/-- Row 2 (`C01234`). -/
theorem c01234_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det)
    (hL1 : Y 3 2 ≤ Y 4 2) (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0) (hqb : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ (Y 0 - Y 6) := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure_cellSet_01234 H hg hA4 hC1
  have hσ := sigma_mem_closure_convSet_01234 H hq₀ hL1 hL2 hqb
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01234 Y)
    (y01234_inj H) (Finset.univ.image Y) y01234_mem hρ hσ hlt)

/-! Row 3: cycle 1,2,3,4,6, sigma = x1 - x2. -/

def y12346x (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 1, Y 2, Y 3, Y 4, Y 6]

lemma y12346x_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y12346x Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y12346x] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y12346x_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y12346x Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem sigma_mem_closure_convSet_12346x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346x Y))
    (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0)
    (hL3 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det ≤
      (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) :
    (Y 1 - Y 2) ∈ closure (convSet (y12346x Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y12346x_inj H) y12346x_mem hq₀) fun i => ?_
  have hy0 : y12346x Y 0 = Y 1 := rfl
  have hy1 : y12346x Y 1 = Y 2 := rfl
  have hy2 : y12346x Y 2 = Y 3 := rfl
  have hy3 : y12346x Y 3 = Y 4 := rfl
  have hy4 : y12346x Y 4 = Y 6 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have h1 : y12346x Y (0 + 1) = Y 2 := rfl
    have h2 : y12346x Y (0 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 1 - Y 2]).det = 0 := by dt H
    rw [h]
  · have h1 : y12346x Y (1 + 1) = Y 3 := rfl
    have h2 : y12346x Y (1 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 1 - Y 2]).det =
        Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2 := by dt H
    rw [h]; linarith
  · have h1 : y12346x Y (2 + 1) = Y 4 := rfl
    have h2 : y12346x Y (2 + 2) = Y 6 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 1 - Y 2]).det =
        (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det -
          (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by dt H
    rw [h]; linarith
  · have h1 : y12346x Y (3 + 1) = Y 6 := rfl
    have h2 : y12346x Y (3 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 1 - Y 2]).det = Y 4 0 := by dt H
    rw [h]; exact H.p40.le
  · have h1 : y12346x Y (4 + 1) = Y 1 := rfl
    have h2 : y12346x Y (4 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, Y 1 - Y 2]).det = 0 := by dt H
    rw [h]

/-- Row 3 (`C12346`, `sigma = x1 - x2`). -/
theorem c12346x_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det)
    (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0)
    (hL3 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det ≤
      (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 1 - Y 2)) ⬝ᵥ (Y 0 - Y 6) := by
  obtain ⟨hq₀, hρ⟩ := Minimality.TailRow12346.rho_mem_closure_cellSet H hg hA4 hC1
  have hσ := sigma_mem_closure_convSet_12346x H hq₀ hL2 hL3
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y12346x Y)
    (y12346x_inj H) (Finset.univ.image Y) y12346x_mem hρ hσ hlt)


/-- **Tail A L+ flip** (3 rows: `P*`, `C01234`, `C12346`).
Literals: `hL1 : r ≤ c`, `hL2 : a r ≤ c p`, `hL3 : e2 ≤ e1`, `hL4 : 0 < γ`,
`hC1 : 0 < F6 - F0` (strict L6), `hqb : b ≤ q`; L5 is automatic from `g < 0`. -/
theorem tail_AL_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det)
    (hL1 : Y 3 2 ≤ Y 4 2) (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0)
    (hL3 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det ≤
      (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det)
    (hL4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det - Y 3 0 * (Y 3 1 - Y 4 1))
    (hqb : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have r1 := Minimality.PStarPivot.pstar_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot
  have r2 := c01234_of_not_rupert H hg hA4 hC1 hL1 hL2 hqb E hE hnot
  have r3 := c12346x_of_not_rupert H hg hA4 hC1 hL2 hL3 E hE hnot
  set G : Matrix (Fin 3) (Fin 3) ℝ := Eᵀ * E with hGdef
  have hG : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hsym : ∀ u v : Fin 3 → ℝ, (G *ᵥ u) ⬝ᵥ v = (G *ᵥ v) ⬝ᵥ u := by
    intro u v
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG]
  have hne : Y 0 - Y 6 ≠ 0 := sub_ne_zero.mpr (ne_all H 0 6 (by decide))
  have hpos := pairing_pos E hE hne
  set ρ1 : Fin 3 → ℝ := ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] with hρ1
  have hd0 := H.d0
  set d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det with hd0def
  set d4 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det with hd4def
  have hd0e : d0 = Y 3 0 + Y 3 1 + Y 3 2 - 1 := by rw [hd0def]; dt H
  have hd4e : d4 = Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
    rw [hd4def]; dt H
  have hvec : d0 • (Y 3 - Y 4) + (d0 * (Y 3 1 - Y 4 1)) • (Y 1 - Y 2) +
      ((Y 4 0 - Y 3 0) + (Y 4 2 - Y 3 2)) • ρ1 =
      (-(d4 - Y 3 0 * (Y 3 1 - Y 4 1))) • (Y 0 - Y 6) := by
    rw [hd0e, hd4e]
    funext i
    fin_cases i <;>
      simp [hρ1, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, Pi.sub_apply]
    all_goals ring
  have key := congrArg (fun w => (G *ᵥ w) ⬝ᵥ (Y 0 - Y 6)) hvec
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    smul_eq_mul] at key
  rw [hsym ρ1 (Y 0 - Y 6)] at key
  have hγ : d4 - Y 3 0 * (Y 3 1 - Y 4 1) =
      (Y 4 0 - Y 3 0) * (Y 3 1 - 1) - (Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2) := by
    rw [hd4e]; ring
  have hap : 0 < Y 4 0 - Y 3 0 := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonneg (neg_nonneg.mpr hle) (sub_nonneg.mpr hq1.le)]
  have hβ : 0 ≤ (Y 4 0 - Y 3 0) + (Y 4 2 - Y 3 2) := by linarith
  have hc : 0 ≤ d0 * (Y 3 1 - Y 4 1) := mul_nonneg hd0.le (by linarith)
  have t1 := mul_nonneg hd0.le r2
  have t2 := mul_nonneg hc r3
  have t3 := mul_nonneg hβ r1
  have t4 := mul_pos hL4 hpos
  nlinarith

end Minimality.TailALFlip
