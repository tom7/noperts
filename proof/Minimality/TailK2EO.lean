module

public import Minimality.TailK2Final
public import Minimality.EdgeOnFace

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK2EO

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.T24.M4 Minimality.TailK2Wire Minimality.T24.Z0
  Minimality.TailRowsE Minimality.TailK2Final

/-- one cell-determinant row at the rays `u`, `w` (`rho_M = M u - w`, `M` large). -/
def RowOK (a b v u w d : Fin 3 → ℝ) : Prop :=
  0 < (Matrix.of ![b - a, v - a, u]).det ∨
  ((Matrix.of ![b - a, v - a, u]).det = 0 ∧ 0 < -(Matrix.of ![b - a, v - a, w]).det) ∨
  ((Matrix.of ![b - a, v - a, u]).det = 0 ∧ (Matrix.of ![b - a, v - a, w]).det = 0 ∧
    0 < (Matrix.of ![b - a, v - a, d]).det)

theorem det3_lin (a b u w : Fin 3 → ℝ) (M : ℝ) :
    (Matrix.of ![a, b, M • u - w]).det =
      M * (Matrix.of ![a, b, u]).det - (Matrix.of ![a, b, w]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cell_ev {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)} {y : ZMod k → Fin 3 → ℝ}
    {u w d : Fin 3 → ℝ}
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) → RowOK (y i) (y (i + 1)) v u w d) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet Y y) ∧ (M • u - w) ∈ closure (cellSet Y y) := by
  have hev : ∀ᶠ M : ℝ in atTop, ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, M • u - w]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, M • u - w]).det = 0 ∧
        0 < (Matrix.of ![y (i + 1) - y i, v - y i, d]).det) := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all_finset]; intro v hv
    by_cases h1 : v ≠ y i ∧ v ≠ y (i + 1)
    · rcases h i v hv h1.1 h1.2 with hp | ⟨h0, hn⟩ | ⟨h0, h5, hd⟩
      · filter_upwards [Filter.eventually_gt_atTop
          ((Matrix.of ![y (i + 1) - y i, v - y i, w]).det /
            (Matrix.of ![y (i + 1) - y i, v - y i, u]).det)] with M hM _ _
        left; rw [det3_lin]; have := (div_lt_iff₀ hp).mp hM; linarith
      · refine Filter.Eventually.of_forall fun M _ _ => ?_
        left; rw [det3_lin, h0]; linarith
      · refine Filter.Eventually.of_forall fun M _ _ => ?_
        right; rw [det3_lin, h0, h5]; exact ⟨by ring, hd⟩
    · exact Filter.Eventually.of_forall fun M a b => absurd ⟨a, b⟩ h1
  filter_upwards [hev] with M hM
  exact mem_closure_cellSet_dir hM

theorem zq4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

def y1 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
def y2 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 4, Y 3, Y 6]

theorem y1_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y1 Y) := by
  have hne := ne_all H
  intro i j hij
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases zq4 j with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y1] at hij; exact absurd hij (hne _ _ (by decide)))

theorem y2_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y2 Y) := by
  have hne := ne_all H
  intro i j hij
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases zq4 j with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y2] at hij; exact absurd hij (hne _ _ (by decide)))

theorem y1_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y1 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  rcases zq4 i with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem y2_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y2 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  rcases zq4 i with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem cell_y1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det)
    (hL1 : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 4 - Y 0]).det) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y1 Y)) ∧
      (M • (Y 4 - Y 0) - (Y 5 - Y 0)) ∈ closure (cellSet (Finset.univ.image Y) (y1 Y)) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine cell_ev (d := Y 0 - Y 1) ?_
  intro i v hv h1 h2
  rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases fc7 w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · show RowOK (Y 0) (Y 5) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 4 - Y 0]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a1
  · show RowOK (Y 0) (Y 5) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 4 - Y 0]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a2
  · show RowOK (Y 0) (Y 5) (Y 3) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, (Y 0 - Y 1)]).det = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.hs H.a1
  · show RowOK (Y 0) (Y 5) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, (Y 0 - Y 1)]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a1
  · show RowOK (Y 0) (Y 5) (Y 6) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a6
  · show RowOK (Y 5) (Y 3) (Y 0) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, (Y 0 - Y 1)]).det = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.hs H.a1
  · show RowOK (Y 5) (Y 3) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, Y 4 - Y 0]).det = (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos (sub_pos.mpr ht1) H.a1
  · show RowOK (Y 5) (Y 3) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, Y 4 - Y 0]).det = (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos (sub_pos.mpr ht1) H.a2
  · show RowOK (Y 5) (Y 3) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, (Y 0 - Y 1)]).det = (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.hst H.a1
  · show RowOK (Y 5) (Y 3) (Y 6) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 4 - Y 0]).det = (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos (sub_pos.mpr ht1) H.a6
  · show RowOK (Y 3) (Y 6) (Y 0) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 3) (Y 6) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    exact hL1
  · show RowOK (Y 3) (Y 6) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    exact hTI
  · show RowOK (Y 3) (Y 6) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 3) (Y 6) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, Y 4 - Y 0]).det = (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos (sub_pos.mpr ht1) H.a6
  · show RowOK (Y 6) (Y 0) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, Y 4 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact neg_pos.mpr H.b1
  · show RowOK (Y 6) (Y 0) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, Y 4 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact neg_pos.mpr H.b2
  · show RowOK (Y 6) (Y 0) (Y 3) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 6) (Y 0) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    right; left
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 5 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; linarith [H.a6]
  · show RowOK (Y 6) (Y 0) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 0 - Y 1)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 4 - Y 0]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a6

theorem cell_y2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det)
    (hL1 : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 4 - Y 0]).det) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2 Y)) ∧
      (M • (Y 4 - Y 0) - (Y 5 - Y 0)) ∈ closure (cellSet (Finset.univ.image Y) (y2 Y)) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine cell_ev (d := Y 1 - Y 0) ?_
  intro i v hv h1 h2
  rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases fc7 w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · show RowOK (Y 0) (Y 4) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; left
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 5 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; linarith [H.a1]
  · show RowOK (Y 0) (Y 4) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; left
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 5 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; linarith [H.a2]
  · show RowOK (Y 0) (Y 4) (Y 3) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, (Y 1 - Y 0)]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a1
  · show RowOK (Y 0) (Y 4) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, (Y 1 - Y 0)]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a1
  · show RowOK (Y 0) (Y 4) (Y 6) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; left
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; linarith [H.a6]
  · show RowOK (Y 4) (Y 3) (Y 0) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, (Y 1 - Y 0)]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a1
  · show RowOK (Y 4) (Y 3) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a1
  · show RowOK (Y 4) (Y 3) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a2
  · show RowOK (Y 4) (Y 3) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; right
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, (Y 1 - Y 0)]).det = (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.hst H.a1
  · show RowOK (Y 4) (Y 3) (Y 6) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 3) (Y 6) (Y 0) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 3) (Y 6) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    exact hL1
  · show RowOK (Y 3) (Y 6) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    exact hTI
  · show RowOK (Y 3) (Y 6) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 3) (Y 6) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, Y 4 - Y 0]).det = (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos (sub_pos.mpr ht1) H.a6
  · show RowOK (Y 6) (Y 0) (Y 1) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, Y 4 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact neg_pos.mpr H.b1
  · show RowOK (Y 6) (Y 0) (Y 2) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, Y 4 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact neg_pos.mpr H.b2
  · show RowOK (Y 6) (Y 0) (Y 3) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos H.ht H.a6
  · show RowOK (Y 6) (Y 0) (Y 4) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    right; left
    refine ⟨by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring, ?_⟩
    have e : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 5 - Y 0]).det = -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; linarith [H.a6]
  · show RowOK (Y 6) (Y 0) (Y 5) (Y 4 - Y 0) (Y 5 - Y 0) (Y 1 - Y 0)
    unfold RowOK
    left
    have e : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 4 - Y 0]).det = 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact mul_pos one_pos H.a6

theorem conv_y1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i : ZMod 4, 0 ≤ omega (Y 0 - Y 6) (y1 Y (i + 1) - y1 Y i) (y1 Y (i + 2) - y1 Y i) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  intro i
  rcases zq4 i with rfl | rfl | rfl | rfl
  · show 0 ≤ omega (Y 0 - Y 6) (Y 5 - Y 0) (Y 3 - Y 0)
    unfold omega
    have e : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 0 - Y 6]).det = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact (mul_pos H.hs H.a6).le
  · show 0 ≤ omega (Y 0 - Y 6) (Y 3 - Y 5) (Y 6 - Y 5)
    unfold omega
    have e : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact (mul_pos H.hs H.a6).le
  · show 0 ≤ omega (Y 0 - Y 6) (Y 6 - Y 3) (Y 0 - Y 3)
    unfold omega
    exact le_of_eq (by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring)
  · show 0 ≤ omega (Y 0 - Y 6) (Y 0 - Y 6) (Y 5 - Y 6)
    unfold omega
    exact le_of_eq (by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring)

theorem conv_y2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i : ZMod 4, 0 ≤ omega (-(Y 0 - Y 6)) (y2 Y (i + 1) - y2 Y i) (y2 Y (i + 2) - y2 Y i) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  intro i
  rcases zq4 i with rfl | rfl | rfl | rfl
  · show 0 ≤ omega (-(Y 0 - Y 6)) (Y 4 - Y 0) (Y 3 - Y 0)
    unfold omega
    have e : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, -(Y 0 - Y 6)]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact (mul_pos H.ht H.a6).le
  · show 0 ≤ omega (-(Y 0 - Y 6)) (Y 3 - Y 4) (Y 6 - Y 4)
    unfold omega
    have e : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, -(Y 0 - Y 6)]).det = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      try rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [e]; exact (mul_pos H.ht H.a6).le
  · show 0 ≤ omega (-(Y 0 - Y 6)) (Y 6 - Y 3) (Y 0 - Y 3)
    unfold omega
    exact le_of_eq (by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring)
  · show 0 ≤ omega (-(Y 0 - Y 6)) (Y 0 - Y 6) (Y 4 - Y 6)
    unfold omega
    exact le_of_eq (by (try rw [h3]); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring)

theorem eo_core_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det)
    (hL1 : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 4 - Y 0]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 ∧
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 5 - Y 0) = 0 := by
  obtain ⟨M0, hM⟩ := Filter.eventually_atTop.mp
    ((cell_y1 H ht1 hTI hL1).and (cell_y2 H ht1 hTI hL1))
  have pair : ∀ M : ℝ, M0 ≤ M →
      ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (M • (Y 4 - Y 0) - (Y 5 - Y 0)) = 0 := by
    intro M hMge
    obtain ⟨⟨⟨q1, hq1⟩, hρ1⟩, ⟨⟨q2, hq2⟩, hρ2⟩⟩ := hM M hMge
    have hσ1 : (Y 0 - Y 6) ∈ closure (convSet (y1 Y)) :=
      Minimality.CornerEQ.mem_closure_convSet
        (cellSet_subset_convSet (by norm_num) (y1_inj H) y1_mem hq1) (conv_y1 H)
    have hσ2 : -(Y 0 - Y 6) ∈ closure (convSet (y2 Y)) :=
      Minimality.CornerEQ.mem_closure_convSet
        (cellSet_subset_convSet (by norm_num) (y2_inj H) y2_mem hq2) (conv_y2 H)
    exact isRupert_or_pair_eq_zero (by norm_num) (by norm_num) E hE (y1 Y) (y1_inj H) (y2 Y)
      (y2_inj H) _ y1_mem y2_mem hρ1 hρ2 hσ1 hσ2 hnot
  have h1 := pair M0 le_rfl
  have h2 := pair (M0 + 1) (by linarith)
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2
  have hP4 : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 := by linarith
  refine ⟨hP4, ?_⟩
  rw [hP4, mul_zero] at h1
  linarith

theorem t_gt_one_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hC1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det) : 1 < t := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hid : t * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det =
      (t - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
        s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    first | ring | (simp; ring)
  by_contra hle
  push Not at hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) H.d0.le, mul_pos H.ht hC1,
    mul_pos H.hs (neg_pos.mpr hg)]

theorem t_gt_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hK : CellK2 x) : 1 < t :=
  t_gt_one_Y C.facts C.hg hK.hC1

/-- EO rows. `hTI`, `hL1` are the two named literals (`LamF x < 0` itself is not used). -/
theorem eoRows_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (ht1 : 1 < t) (_hLam : LamF x < 0)
    (hTI : 0 < (Matrix.of ![Yf x 6 - Yf x 3, Yf x 2 - Yf x 3, Yf x 4 - Yf x 0]).det)
    (hL1 : 0 < (Matrix.of ![Yf x 6 - Yf x 3, Yf x 1 - Yf x 3, Yf x 4 - Yf x 0]).det) :
    EORows x :=
  fun E hE hnot => eo_core_Y C.facts ht1 hTI hL1 E hE hnot

theorem tailK2_closed {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x)
    (hTI : 0 < (Matrix.of ![Yf x 6 - Yf x 3, Yf x 2 - Yf x 3, Yf x 4 - Yf x 0]).det)
    (hL1 : 0 < (Matrix.of ![Yf x 6 - Yf x 3, Yf x 1 - Yf x 3, Yf x 4 - Yf x 0]).det) :
    IsRupert (Finset.univ.image x) :=
  tailK2_final C hC hK fun hL => eoRows_of C (t_gt_one C hK) hL hTI hL1

end Minimality.TailK2EO
