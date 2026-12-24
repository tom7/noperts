module

public import Minimality.TailFlipFacet

@[expose] public section

set_option linter.unusedSimpArgs false
-- The unused-variable linter alone takes 20 s of CPU on the case trees below.
set_option linter.unusedVariables false

namespace Minimality.TailLamNeg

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

/-- cell determinant at point `Y w` of the cell of rim `y`, edge `i`. -/
noncomputable def cD (Y : Fin 7 → Fin 3 → ℝ) (y : ZMod 4 → Fin 3 → ℝ) (i : ZMod 4) (w : Fin 7)
    (ρ : Fin 3 → ℝ) : ℝ := (Matrix.of ![y (i + 1) - y i, Y w - y i, ρ]).det

/-- cells where ray 1 on `yA` may vanish with the other ray strictly positive -/
def c1A (i : ZMod 4) (w : Fin 7) : Prop := (i = 2 ∧ w = 4) ∨ (i = 3 ∧ w = 1)
def c2A (i : ZMod 4) (w : Fin 7) : Prop := (i = 3 ∧ w = 4) ∨ (i = 2 ∧ w = 2)
def c1B (i : ZMod 4) (w : Fin 7) : Prop :=
  (i = 1 ∧ w = 1) ∨ (i = 1 ∧ w = 2) ∨ (i = 1 ∧ w = 6) ∨ (i = 2 ∧ w = 4) ∨ (i = 3 ∧ w = 1)
def c2B (i : ZMod 4) (w : Fin 7) : Prop :=
  (i = 0 ∧ w = 1) ∨ (i = 0 ∧ w = 2) ∨ (i = 0 ∧ w = 6) ∨ (i = 3 ∧ w = 4) ∨ (i = 2 ∧ w = 2)

private lemma cD_add (Y : Fin 7 → Fin 3 → ℝ) (y : ZMod 4 → Fin 3 → ℝ) (i : ZMod 4) (w : Fin 7)
    (ρ σ : Fin 3 → ℝ) : cD Y y i w (ρ + σ) = cD Y y i w ρ + cD Y y i w σ := by
  simp only [cD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply]; ring

private lemma comb {x y z : ℝ} {c1 c2 : Prop}
    (hx : (0 < x ∨ (x = 0 ∧ 0 < z)) ∨ (0 ≤ x ∧ c1))
    (hy : (0 < y ∨ (y = 0 ∧ 0 < z)) ∨ (0 ≤ y ∧ c2))
    (hy2 : c1 → 0 < y) : 0 < x + y ∨ (x + y = 0 ∧ 0 < z) := by
  rcases hx with (hx | ⟨hx0, hz⟩) | ⟨hx0, hc1⟩ <;>
    rcases hy with (hy | ⟨hy0, hz'⟩) | ⟨hy0, hc2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨by linarith, hz⟩
  · rcases hy0.lt_or_eq with h | h
    · left; linarith
    · right; exact ⟨by linarith, hz⟩
  · left; linarith [hy2 hc1]
  · left; linarith [hy2 hc1]
  · left; linarith [hy2 hc1]

private lemma ge_of_key {a z : ℝ} {C : Prop} (h : (0 < a ∨ (a = 0 ∧ 0 < z)) ∨ (0 ≤ a ∧ C)) :
    0 ≤ a := by
  rcases h with (h | ⟨h, _⟩) | ⟨h, _⟩ <;> linarith

/-- Joint nonemptiness + closure from the cellwise classification of two rays. -/
private lemma joint_core {Y : Fin 7 → Fin 3 → ℝ} {y : ZMod 4 → Fin 3 → ℝ}
    {R1 R2 dir : Fin 3 → ℝ} {c1 c2 : ZMod 4 → Fin 7 → Prop}
    (k1 : ∀ (i : ZMod 4) (w : Fin 7), Y w ≠ y i → Y w ≠ y (i + 1) →
      ((0 < cD Y y i w R1 ∨ (cD Y y i w R1 = 0 ∧ 0 < cD Y y i w dir)) ∨
        (0 ≤ cD Y y i w R1 ∧ c1 i w)))
    (k2 : ∀ (i : ZMod 4) (w : Fin 7), Y w ≠ y i → Y w ≠ y (i + 1) →
      ((0 < cD Y y i w R2 ∨ (cD Y y i w R2 = 0 ∧ 0 < cD Y y i w dir)) ∨
        (0 ≤ cD Y y i w R2 ∧ c2 i w)))
    (k2' : ∀ (i : ZMod 4) (w : Fin 7), Y w ≠ y i → Y w ≠ y (i + 1) → c1 i w →
      0 < cD Y y i w R2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
      R1 ∈ closure (cellSet (Finset.univ.image Y) y) ∧
      R2 ∈ closure (cellSet (Finset.univ.image Y) y) := by
  have hq : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y := by
    refine (mem_closure_cellSet_dir (d := dir) (ρ := R1 + R2) ?_).1
    intro i v hv hvi hvi1
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    have h := comb (k1 i w hvi hvi1) (k2 i w hvi hvi1) (k2' i w hvi hvi1)
    rw [← cD_add] at h
    exact h
  obtain ⟨q₀, hq₀⟩ := hq
  refine ⟨⟨q₀, hq₀⟩, ?_, ?_⟩
  · refine Minimality.CornerEQ.mem_closure_cellSet hq₀ fun i v hv h1 h2 => ?_
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    exact ge_of_key (k1 i w h1 h2)
  · refine Minimality.CornerEQ.mem_closure_cellSet hq₀ fun i v hv h1 h2 => ?_
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    exact ge_of_key (k2 i w h1 h2)

private lemma dirA {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∃ dir : Fin 3 → ℝ, 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  refine ⟨a6 • (Y 2 - Y 1) + (|a1 - a2| + 1) • (Y 0 - Y 6), ?_⟩
  have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0,
      a6 • (Y 2 - Y 1) + (|a1 - a2| + 1) • (Y 0 - Y 6)]).det =
      a6 * (a1 - a2 + (|a1 - a2| + 1)) := by
    dsimp [a1, a2, a6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]; ring
  rw [h]; exact mul_pos H.a6 (by linarith [neg_abs_le (a1 - a2)])

private lemma dirB {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∃ dir : Fin 3 → ℝ, 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det := by
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a2 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  refine ⟨a6 • (Y 2 - Y 1) + (|a2 - a1| + 1) • (Y 6 - Y 0), ?_⟩
  have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
      a6 • (Y 2 - Y 1) + (|a2 - a1| + 1) • (Y 6 - Y 0)]).det =
      a6 * (a2 - a1 + (|a2 - a1| + 1)) := by
    dsimp [a1, a2, a6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]; ring
  rw [h]; exact mul_pos H.a6 (by linarith [neg_abs_le (a2 - a1)])

set_option maxHeartbeats 1600000 in
private lemma r1_yA_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (dir : Fin 3 → ℝ) (hdir_54 : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det)
    (hF1 : Y 5 1 < Y 3 1) (hF2 : Y 4 1 ≤ Y 3 1) :
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yA Y i → Y w ≠ yA Y (i + 1) →
      ((0 < cD Y (yA Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) ∨ (cD Y (yA Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) = 0 ∧ 0 < cD Y (yA Y) i w dir)) ∨
        (0 ≤ cD Y (yA Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) ∧ c1A i w))) := by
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
  have hy0 : yA Y 0 = Y 0 := rfl
  have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl
  have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  intro i w hvi hvi1
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals unfold cD
  · -- E05 v=1: e * a1
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, r1]).det = Y 5 1 * a1 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a1
  · -- E05 v=2: e * a2
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, r1]).det = Y 5 1 * a2 := by
      dsimp [r1, a6, a1, a2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a2
  · -- E05 v=3: 0, dir gives s * a2
    left; right; rw [hy0, hy01]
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
    left; right; rw [hy0, hy01]
    refine ⟨?_, hdir_54⟩
    dsimp [r1, a6, a1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E05 v=6: e * a6
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6
  · -- E53 v=0: 0, dir gives s * a2
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a1 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a1
  · -- E53 v=2: (q - e) * a2
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a2 := by
      dsimp [r1, a6, a1, a2]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a2
  · -- E53 v=4: 0, dir gives (s + t - 1) * a2
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E36 v=0: q * a6
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E36 v=1: q * (a6 - a1)
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r1]).det = Y 3 1 * (a6 - a1) := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 ha6_a1
  · -- E36 v=2: -Lam
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, r1]).det = -Lam := by
      dsimp [r1, Lam, a6, a2, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E36 v=4: (q - b) * a6
    right; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    refine ⟨?_, by unfold c1A; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF2) (H.a6).le
  · -- E36 v=5: (q - e) * a6
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E60 v=1: 0, dir gives hdir_60
    right; rw [hy3, hy31]
    refine ⟨le_of_eq ?_, by unfold c1A; decide⟩
    dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E60 v=2: a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r1]).det = a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact H.a6
  · -- E60 v=3: q * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E60 v=4: b * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E60 v=5: e * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6

set_option maxHeartbeats 1600000 in
private lemma r1_yB_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (dir : Fin 3 → ℝ) (hdir_45 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det)
    (hF1 : Y 5 1 < Y 3 1) (hF2 : Y 4 1 ≤ Y 3 1) :
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yB Y i → Y w ≠ yB Y (i + 1) →
      ((0 < cD Y (yB Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) ∨ (cD Y (yB Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) = 0 ∧ 0 < cD Y (yB Y) i w dir)) ∨
        (0 ≤ cD Y (yB Y) i w (![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]) ∧ c1B i w))) := by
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
  have hy0 : yB Y 0 = Y 0 := rfl
  have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl
  have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  intro i w hvi hvi1
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals unfold cD
  · -- E04 v=1: b * a1
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, r1]).det = Y 4 1 * a1 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a1
  · -- E04 v=2: b * a2
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, r1]).det = Y 4 1 * a2 := by
      dsimp [r1, a6, a1, a2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a2
  · -- E04 v=3: 0, dir gives t * det(4,5,dir)
    left; right; rw [hy0, hy01]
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
    left; right; rw [hy0, hy01]
    refine ⟨?_, hdir_45⟩
    dsimp [r1, a6, a1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E04 v=6: b * a6
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E43 v=0: 0, dir gives t * det(4,5,dir)
    left; right; rw [hy1, hy11]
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
    right; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a1 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    refine ⟨?_, by unfold c1B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF2) (H.a1).le
  · -- E43 v=2: (q - b) * a2
    right; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a2 := by
      dsimp [r1, a6, a1, a2]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c1B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF2) (H.a2).le
  · -- E43 v=5: 0, dir gives (s + t - 1) * det(4,5,dir)
    left; right; rw [hy1, hy11]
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
    right; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    refine ⟨?_, by unfold c1B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF2) (H.a6).le
  · -- E36 v=0: q * a6
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E36 v=1: q * (a6 - a1)
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r1]).det = Y 3 1 * (a6 - a1) := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 ha6_a1
  · -- E36 v=2: -Lam
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, r1]).det = -Lam := by
      dsimp [r1, Lam, a6, a2, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E36 v=4: (q - b) * a6
    right; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r1]).det = (Y 3 1 - Y 4 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    refine ⟨?_, by unfold c1B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF2) (H.a6).le
  · -- E36 v=5: (q - e) * a6
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r1]).det = (Y 3 1 - Y 5 1) * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF1) H.a6
  · -- E60 v=1: 0, dir gives hdir_60
    right; rw [hy3, hy31]
    refine ⟨le_of_eq ?_, by unfold c1B; decide⟩
    dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  · -- E60 v=2: a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, r1]).det = a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact H.a6
  · -- E60 v=3: q * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r1]).det = Y 3 1 * a6 := by
      dsimp [r1, a6, a1]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p31 H.a6
  · -- E60 v=4: b * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r1]).det = Y 4 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p41 H.a6
  · -- E60 v=5: e * a6
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r1]).det = Y 5 1 * a6 := by
      dsimp [r1, a6, a1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact mul_pos H.p51 H.a6

set_option maxHeartbeats 1600000 in
private lemma r2_yA_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (dir : Fin 3 → ℝ) (hdir_54 : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, dir]).det)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det ≤
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det) :
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yA Y i → Y w ≠ yA Y (i + 1) →
      ((0 < cD Y (yA Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) ∨ (cD Y (yA Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) = 0 ∧ 0 < cD Y (yA Y) i w dir)) ∨
        (0 ≤ cD Y (yA Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) ∧ c2A i w))) ∧
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yA Y i → Y w ≠ yA Y (i + 1) → c1A i w →
      0 < cD Y (yA Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det])) := by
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
  have hy0 : yA Y 0 = Y 0 := rfl
  have hy1 : yA Y 1 = Y 5 := rfl
  have hy2 : yA Y 2 = Y 3 := rfl
  have hy3 : yA Y 3 = Y 6 := rfl
  have hy01 : yA Y (0 + 1) = Y 5 := rfl
  have hy11 : yA Y (1 + 1) = Y 3 := rfl
  have hy21 : yA Y (2 + 1) = Y 6 := rfl
  have hy31 : yA Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine ⟨?_, ?_⟩
  swap
  · intro i w hvi hvi1 hc
    unfold c1A at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold cD
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
        dsimp [r2, Lam, d4, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d4
    · unfold cD
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
        dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
      rw [h]; exact neg_pos.mpr hLam
  intro i w hvi hvi1
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals unfold cD
  · -- E05 v=1: (d0 - d5) * a1
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, r2]).det = (d0 - d5) * a1 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a1
  · -- E05 v=2: (d0 - d5) * a2
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, r2]).det = (d0 - d5) * a2 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a2
  · -- E05 v=3: 0, dir gives s * det(5,4,dir)
    left; right; rw [hy0, hy01]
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
    left; right; rw [hy0, hy01]
    refine ⟨?_, hdir_54⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E05 v=6: (d0 - d5) * a6
    left; left; rw [hy0, hy01]
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, r2]).det = (d0 - d5) * a6 := by
      dsimp [r2, Lam, d0, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hF4) H.a6
  · -- E53 v=0: 0, dir gives s * det(5,4,dir)
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, r2]).det = d5 * a1 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a1
  · -- E53 v=2: d5 * a2
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, r2]).det = d5 * a2 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a2
  · -- E53 v=4: 0, dir gives (s + t - 1) * det(5,4,dir)
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, r2]).det = d5 * a6 := by
      dsimp [r2, Lam, d5, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d5 H.a6
  · -- E36 v=0: a6 * d0
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r2]).det = a6 * d0 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d0
  · -- E36 v=1: a6 * p
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r2]).det = a6 * Y 3 0 := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.p30
  · -- E36 v=2: 0, dir gives hdir_62
    right; rw [hy2, hy21]
    refine ⟨le_of_eq ?_, by unfold c2A; decide⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E36 v=4: a6 * d4
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
      dsimp [r2, Lam, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d4
  · -- E36 v=5: a6 * d5
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r2]).det = a6 * d5 := by
      dsimp [r2, Lam, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d5
  · -- E60 v=1: -Lam
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
      dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E60 v=2: d0 * (a6 - a2)
    left; left; rw [hy3, hy31]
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
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r2]).det = d0 * a6 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d0 H.a6
  · -- E60 v=4: a6 * (d0 - d4)
    right; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r2]).det = a6 * (d0 - d4) := by
      dsimp [r2, Lam, d0, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c2A; decide⟩
    rw [h]; exact mul_nonneg (H.a6).le (sub_nonneg.mpr hF3)
  · -- E60 v=5: a6 * (d0 - d5)
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, r2]).det = a6 * (d0 - d5) := by
      dsimp [r2, Lam, d0, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 (sub_pos.mpr hF4)

set_option maxHeartbeats 1600000 in
private lemma r2_yB_cell {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (dir : Fin 3 → ℝ) (hdir_45 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, dir]).det)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det ≤
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det) :
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yB Y i → Y w ≠ yB Y (i + 1) →
      ((0 < cD Y (yB Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) ∨ (cD Y (yB Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) = 0 ∧ 0 < cD Y (yB Y) i w dir)) ∨
        (0 ≤ cD Y (yB Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det]) ∧ c2B i w))) ∧
    (∀ (i : ZMod 4) (w : Fin 7), Y w ≠ yB Y i → Y w ≠ yB Y (i + 1) → c1B i w →
      0 < cD Y (yB Y) i w (![Y 3 0 * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det - (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det),
        -(Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det),
        (1 - Y 3 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det + Y 3 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det])) := by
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
  have hy0 : yB Y 0 = Y 0 := rfl
  have hy1 : yB Y 1 = Y 4 := rfl
  have hy2 : yB Y 2 = Y 3 := rfl
  have hy3 : yB Y 3 = Y 6 := rfl
  have hy01 : yB Y (0 + 1) = Y 4 := rfl
  have hy11 : yB Y (1 + 1) = Y 3 := rfl
  have hy21 : yB Y (2 + 1) = Y 6 := rfl
  have hy31 : yB Y (3 + 1) = Y 0 := rfl
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine ⟨?_, ?_⟩
  swap
  · intro i w hvi hvi1 hc
    unfold c1B at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold cD
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, r2]).det = d4 * a1 := by
        dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.d4 H.a1
    · unfold cD
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, r2]).det = d4 * a2 := by
        dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.d4 H.a2
    · unfold cD
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, r2]).det = d4 * a6 := by
        dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.d4 H.a6
    · unfold cD
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
        dsimp [r2, Lam, d4, a2, a6]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d4
    · unfold cD
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
        dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
      rw [h]; exact neg_pos.mpr hLam
  intro i w hvi hvi1
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals unfold cD
  · -- E04 v=1: (d0 - d4) * a1
    right; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, r2]).det = (d0 - d4) * a1 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c2B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF3) (H.a1).le
  · -- E04 v=2: (d0 - d4) * a2
    right; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, r2]).det = (d0 - d4) * a2 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c2B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF3) (H.a2).le
  · -- E04 v=3: 0, dir gives t * det(4,5,dir)
    left; right; rw [hy0, hy01]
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
    left; right; rw [hy0, hy01]
    refine ⟨?_, hdir_45⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E04 v=6: (d0 - d4) * a6
    right; rw [hy0, hy01]
    have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, r2]).det = (d0 - d4) * a6 := by
      dsimp [r2, Lam, d0, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c2B; decide⟩
    rw [h]; exact mul_nonneg (sub_nonneg.mpr hF3) (H.a6).le
  · -- E43 v=0: 0, dir gives t * det(4,5,dir)
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, r2]).det = d4 * a1 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a1
  · -- E43 v=2: d4 * a2
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, r2]).det = d4 * a2 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a2
  · -- E43 v=5: 0, dir gives (s + t - 1) * det(4,5,dir)
    left; right; rw [hy1, hy11]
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
    left; left; rw [hy1, hy11]
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, r2]).det = d4 * a6 := by
      dsimp [r2, Lam, d4, a1, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d4 H.a6
  · -- E36 v=0: a6 * d0
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, r2]).det = a6 * d0 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d0
  · -- E36 v=1: a6 * p
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, r2]).det = a6 * Y 3 0 := by
      dsimp [r2, Lam, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.p30
  · -- E36 v=2: 0, dir gives hdir_62
    right; rw [hy2, hy21]
    refine ⟨le_of_eq ?_, by unfold c2B; decide⟩
    dsimp [r2, Lam, a2, a6]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6]; ring
  · -- E36 v=4: a6 * d4
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, r2]).det = a6 * d4 := by
      dsimp [r2, Lam, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d4
  · -- E36 v=5: a6 * d5
    left; left; rw [hy2, hy21]
    have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, r2]).det = a6 * d5 := by
      dsimp [r2, Lam, d5, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d5
  · -- E60 v=1: -Lam
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, r2]).det = -Lam := by
      dsimp [r2, Lam, a2, a6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
    rw [h]; exact neg_pos.mpr hLam
  · -- E60 v=2: d0 * (a6 - a2)
    left; left; rw [hy3, hy31]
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
    left; left; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, r2]).det = d0 * a6 := by
      dsimp [r2, Lam, d0, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.d0 H.a6
  · -- E60 v=4: a6 * (d0 - d4)
    right; rw [hy3, hy31]
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, r2]).det = a6 * (d0 - d4) := by
      dsimp [r2, Lam, d0, d4, a2, a6]; rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY2, H.hY6]; ring
    refine ⟨?_, by unfold c2B; decide⟩
    rw [h]; exact mul_nonneg (H.a6).le (sub_nonneg.mpr hF3)
  · -- E60 v=5: a6 * (d0 - d5)
    left; left; rw [hy3, hy31]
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

private theorem tail_flip_rupert_weak0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : Y 3 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (1 - Y 3 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0)
    (hF1 : Y 5 1 < Y 3 1)
    (hF2 : Y 4 1 ≤ Y 3 1)
    (hF3 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det ≤
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hF4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det <
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsLocallyRupert ((Finset.univ.image Y).image (emb E)) := by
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
  obtain ⟨dA, hdA⟩ := dirA H
  obtain ⟨dB, hdB⟩ := dirB H
  obtain ⟨k2A, k2A'⟩ := r2_yA_cell H hLam dA hdA hF3 hF4
  obtain ⟨k2B, k2B'⟩ := r2_yB_cell H hLam dB hdB hF3 hF4
  obtain ⟨hq1A, hr1A, hr2A⟩ := joint_core (dir := dA) (r1_yA_cell H hLam dA hdA hF1 hF2) k2A k2A'
  obtain ⟨hq1B, hr1B, hr2B⟩ := joint_core (dir := dB) (r1_yB_cell H hLam dB hdB hF1 hF2) k2B k2B'
  have hq2A := hq1A
  have hq2B := hq1B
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


section Final
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.RimCell
  Minimality.TailFlipFacet

/-- Weak tail flip: only `b ≤ q`, `d4 ≤ d0` needed (F1, F4 follow from `Lam < 0`). -/
private theorem tail_flip_rupert_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : LamD Y < 0)
    (h2 : Y 4 1 ≤ Y 3 1) (h3 : dD Y 4 ≤ dD Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsLocallyRupert ((Finset.univ.image Y).image (emb E)) :=
  tail_flip_rupert_weak0 H hLam (F1_of_lam H hLam) h2 h3 (F4_of_lam H hLam) E hE

theorem tail_lam_neg_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hLam : LamD (frameY x 1 0 2 6) < 0)
    (hno : ¬ FacetCellF F)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsLocallyRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E)) := by
  have H := facts_of_fac F hs ht hx3
  have hA := facetCellF_of_q_lt_b F hs ht hx3
  have hB := facetCellF_of_d0_lt_d4 F hs ht hx3
  generalize frameY x 1 0 2 6 = Y at *
  have h2 : Y 4 1 ≤ Y 3 1 := by
    by_contra h; exact hno (hA (not_le.mp h))
  have h3 : dD Y 4 ≤ dD Y 0 := by
    by_contra h; exact hno (hB (not_le.mp h))
  exact tail_flip_rupert_weak H hLam h2 h3 E hE

end Final

end Minimality.TailLamNeg
