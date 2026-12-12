module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.OffBandT2Rows

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

theorem zc4S : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem zc5S : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

lemma x3coordsS {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
    Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith

def yS5 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 3, Y 4]
noncomputable def rayS5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![(Y 5 0)*(Y 3 2) - (Y 5 2)*(Y 3 0), (Y 5 1)*(Y 3 2) - (Y 5 2)*(Y 3 1) + (Y 5 2) - (Y 3 2), 0]
noncomputable def sigS5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := Y 3 - Y 4

def yS6 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 6, Y 3, Y 5, Y 2, Y 1]
noncomputable def rayS6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![-(Y 4 0) + (Y 3 0), -(Y 4 1) + (Y 3 1), -(Y 4 2) + (Y 3 2)]
noncomputable def sigS6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := Y 2 - Y 5

set_option hygiene false in
macro "chkS" : tactic => `(tactic| (
  simp only [rayS5, sigS5, rayS6, sigS6, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## Label 5: cycle 0234 -/

lemma yS5_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yS5 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4S i
  have hj := zc4S j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yS5] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yS5_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yS5 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4S i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 4000000 in
theorem rayS5_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < (Y 4 2)*s + (Y 5 2)*t - (Y 5 2)) (hx2 : 0 < -(Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)) (hx3 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s^2 - (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 4 2)*s^2 + (Y 4 0)*(Y 4 2)*s + (Y 4 0)*(Y 5 1)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 0)*(Y 5 2)*s*t + (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2)*t - (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s^2 + (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 0)*(Y 5 2)*s*t - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 1)*(Y 5 2)*s + (Y 4 1)*(Y 5 2)*t - (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 1)*s^2 - (Y 4 2)*(Y 5 1)*s*t + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2) + (Y 4 2)*s^2 + (Y 4 2)*s*t - (Y 4 2)*s - (Y 5 0)*(Y 5 2)*t^2 + (Y 5 0)*(Y 5 2)*t - (Y 5 1)*(Y 5 2)*s*t - (Y 5 1)*(Y 5 2)*t^2 + (Y 5 1)*(Y 5 2)*t + (Y 5 2)*s*t - (Y 5 2)*s + (Y 5 2)*t^2 - 2*(Y 5 2)*t + (Y 5 2)) (hx4 : 0 < -(Y 4 1)*(Y 5 2)*s + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*s - (Y 5 2)*t + (Y 5 2)) (hx5 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*s - (Y 4 0)*(Y 5 2)*t + (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)*t + (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s - (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*t + (Y 4 2)*(Y 5 2) + (Y 4 2)*s + (Y 5 2)*t - (Y 5 2)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS5 Y)) ∧
      rayS5 Y ∈ closure (cellSet (Finset.univ.image Y) (yS5 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  refine mem_closure_cellSet_dir (d := (![-3, 3, 0] + (1) • (Y 3 - Y 2))) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4S i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · have h0 : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rayS5 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, (![-3, 3, 0] + (1) • (Y 3 - Y 2))]).det = (Y 3 2) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.p32 h.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * (s) * (Y 3 2) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.hs) H.p32) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rayS5 Y]).det = (Y 4 2) * (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.p42 H.hs) H.a2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rayS5 Y]).det = (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos (neg_pos.mpr H.c1) H.hs) H.a2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rayS5 Y]).det = (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.hs H.a2) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * (s) * (Y 3 2) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.hs) H.p32) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, rayS5 Y]).det = (Y 3 2) * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p32 H.f1) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) * (Y 3 2) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.hst) H.p32) h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, rayS5 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, (![-3, 3, 0] + (1) • (Y 3 - Y 2))]).det = (3 : ℝ) * (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) H.hs) H.a2) h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rayS5 Y]).det = (Y 3 2) * ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p32 H.d5) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * (t) * (((Y 4 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.ht) hx1) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rayS5 Y]).det = ((-(Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) * (Y 3 2) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.hst) H.p32) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) * (((Y 4 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.hst) hx1) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, rayS5 Y]).det = (((Y 4 0)*(Y 4 2)*(Y 5 1)*s^2 - (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 4 2)*s^2 + (Y 4 0)*(Y 4 2)*s + (Y 4 0)*(Y 5 1)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 0)*(Y 5 2)*s*t + (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2)*t - (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s^2 + (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 0)*(Y 5 2)*s*t - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 1)*(Y 5 2)*s + (Y 4 1)*(Y 5 2)*t - (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 1)*s^2 - (Y 4 2)*(Y 5 1)*s*t + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2) + (Y 4 2)*s^2 + (Y 4 2)*s*t - (Y 4 2)*s - (Y 5 0)*(Y 5 2)*t^2 + (Y 5 0)*(Y 5 2)*t - (Y 5 1)*(Y 5 2)*s*t - (Y 5 1)*(Y 5 2)*t^2 + (Y 5 1)*(Y 5 2)*t + (Y 5 2)*s*t - (Y 5 2)*s + (Y 5 2)*t^2 - 2*(Y 5 2)*t + (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx3 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rayS5 Y]).det = (Y 4 2) * ((-(Y 4 1)*(Y 5 2)*s + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*s - (Y 5 2)*t + (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p42 hx4) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rayS5 Y]).det = (Y 4 2) * (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.p42 H.hs) H.a2) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * (t) * (((Y 4 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.a2 H.ht) hx1) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rayS5 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * (((Y 4 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 hx1) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rayS5 Y]).det = (((Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*s - (Y 4 0)*(Y 5 2)*t + (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)*t + (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s - (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*t + (Y 4 2)*(Y 5 2) + (Y 4 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)

set_option maxHeartbeats 4000000 in
theorem sigS5_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) 
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS5 Y)) :
    sigS5 Y ∈ closure (convSet (yS5 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yS5_inj H) yS5_mem hq₀) fun i => ?_
  have hi := zc4S i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]
    have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, sigS5 Y]).det = (t) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact le_of_le_of_eq ((mul_pos H.ht H.a2)).le h.symm
  · dsimp [omega]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, sigS5 Y]).det = 0 := by chkS
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, sigS5 Y]).det = 0 := by chkS
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, sigS5 Y]).det = (t) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by chkS
    exact le_of_le_of_eq ((mul_pos H.ht H.a2)).le h.symm

/-- Row (label 5): conv-pair on the cycle 0234 with ray `rayS5` and cone vector `sigS5`. -/
theorem label5_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < (Y 4 2)*s + (Y 5 2)*t - (Y 5 2)) (hx2 : 0 < -(Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)) (hx3 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s^2 - (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 4 2)*s^2 + (Y 4 0)*(Y 4 2)*s + (Y 4 0)*(Y 5 1)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 0)*(Y 5 2)*s*t + (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2)*t - (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s^2 + (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 0)*(Y 5 2)*s*t - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 1)*(Y 5 2)*s + (Y 4 1)*(Y 5 2)*t - (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 1)*s^2 - (Y 4 2)*(Y 5 1)*s*t + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2) + (Y 4 2)*s^2 + (Y 4 2)*s*t - (Y 4 2)*s - (Y 5 0)*(Y 5 2)*t^2 + (Y 5 0)*(Y 5 2)*t - (Y 5 1)*(Y 5 2)*s*t - (Y 5 1)*(Y 5 2)*t^2 + (Y 5 1)*(Y 5 2)*t + (Y 5 2)*s*t - (Y 5 2)*s + (Y 5 2)*t^2 - 2*(Y 5 2)*t + (Y 5 2)) (hx4 : 0 < -(Y 4 1)*(Y 5 2)*s + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*s - (Y 5 2)*t + (Y 5 2)) (hx5 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*s - (Y 4 0)*(Y 5 2)*t + (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)*t + (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s - (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*t + (Y 4 2)*(Y 5 2) + (Y 4 2)*s + (Y 5 2)*t - (Y 5 2))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS5 Y) ⬝ᵥ rayS5 Y := by
  obtain ⟨hq₀, hρ⟩ := rayS5_mem H hx1 hx2 hx3 hx4 hx5
  have hσ := sigS5_mem H  hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (yS5 Y)
    (yS5_inj H) (Finset.univ.image Y) yS5_mem hρ hσ hlt)


/-! ## Label 6: cycle 63521 -/

lemma yS6_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yS6 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5S i
  have hj := zc5S j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yS6] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yS6_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, yS6 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5S i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 4000000 in
theorem rayS6_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 2)*s - (Y 4 2) + (Y 5 2)*t) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hx6 : 0 < -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1) (hx7 : 0 < (Y 4 1)*s - (Y 4 1) + (Y 5 1)*t) (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS6 Y)) ∧
      rayS6 Y ∈ closure (cellSet (Finset.univ.image Y) (yS6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  refine mem_closure_cellSet_dir (d := (![0, -1, 0] + (-1) • (Y 3 - Y 2))) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5S i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, rayS6 Y]).det = (t) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht H.a6) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.d4 h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.e1 h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.hs H.a1) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 hx1) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx3 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 0 - Y 2, rayS6 Y]).det = (((Y 4 2)*s - (Y 4 2) + (Y 5 2)*t)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx4 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 3 - Y 2, rayS6 Y]).det = (((Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 4 - Y 2, rayS6 Y]).det = (((Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 5 - Y 2, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, rayS6 Y]).det = ((-(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx6 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, rayS6 Y]).det = (((Y 4 1)*s - (Y 4 1) + (Y 5 1)*t)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx7 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, rayS6 Y]).det = ((-(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx6 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx8 h.symm)

set_option maxHeartbeats 4000000 in
theorem sigS6_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx570 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS6 Y)) :
    sigS6 Y ∈ closure (convSet (yS6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yS6_inj H) yS6_mem hq₀) fun i => ?_
  have hi := zc5S i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · dsimp [omega]
    have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, sigS6 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by chkS
    exact le_of_le_of_eq (H.d5).le h.symm
  · dsimp [omega]
    have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, sigS6 Y]).det = 0 := by chkS
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, sigS6 Y]).det = 0 := by chkS
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, sigS6 Y]).det = (Y 5 0) := by chkS
    exact le_of_le_of_eq (H.p50).le h.symm
  · dsimp [omega]
    have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, sigS6 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1)) := by chkS
    exact le_of_le_of_eq (hx570).le h.symm

/-- Row (label 6): conv-pair on the cycle 63521 with ray `rayS6` and cone vector `sigS6`. -/
theorem label6_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 2)*s - (Y 4 2) + (Y 5 2)*t) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hx570 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1) (hx6 : 0 < -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1) (hx7 : 0 < (Y 4 1)*s - (Y 4 1) + (Y 5 1)*t) (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y := by
  obtain ⟨hq₀, hρ⟩ := rayS6_mem H hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8
  have hσ := sigS6_mem H hx570 hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yS6 Y)
    (yS6_inj H) (Finset.univ.image Y) yS6_mem hρ hσ hlt)



/-! ## P4 with its three trivial guards derived from `1 < s` -/

/-- Row P4 `<Y2 - Y5, Y3 - Y4>_G >= 0` (cycle C12536, ray `Y3 - Y4`): the guards `hx1 (s > 1)`,
`hx4 (r > c)`, `hx7 (q > b)` follow from `1 < s`; the remaining six are named-split hypotheses. -/
theorem p4_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hx570 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1) (hx6 : 0 < -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1)  (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y :=
  label6_of_not_rupert H (hx1 := sub_pos.2 hs1)
    (hx4 := by nlinarith [mul_pos H.p42 (sub_pos.2 hs1), mul_pos H.p52 H.ht])
    (hx7 := by nlinarith [mul_pos H.p41 (sub_pos.2 hs1), mul_pos H.p51 H.ht])
    (hx2 := hx2) (hx3 := hx3) (hx5 := hx5) (hx570 := hx570) (hx6 := hx6) (hx8 := hx8) E hE hnot

/-- Row L5: conv-pair on rim y0234, ray `R5 = (d r - f p, e r - f q + f - r, 0)`, `S = Y3 - Y4`
(row `<Y3 - Y4, R5>_G >= 0`).  The five guards are raw (see the report: hx1, hx2, hx3 hold on all 363
T2 shapes, hx4 / hx5 split 15 / 28 off). -/
theorem l5_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < (Y 4 2)*s + (Y 5 2)*t - (Y 5 2)) (hx2 : 0 < -(Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2)) (hx3 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s^2 - (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*(Y 5 2)*s*t - (Y 4 0)*(Y 4 2)*s^2 + (Y 4 0)*(Y 4 2)*s + (Y 4 0)*(Y 5 1)*(Y 5 2)*s*t - (Y 4 0)*(Y 5 2)^2*t^2 + (Y 4 0)*(Y 5 2)^2*t - (Y 4 0)*(Y 5 2)*s*t + (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2)*t - (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s^2 + (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s^2 - (Y 4 1)*(Y 4 2)*(Y 5 2)*s*t + (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 0)*(Y 5 2)*s*t - (Y 4 1)*(Y 5 2)^2*s*t - (Y 4 1)*(Y 5 2)^2*t^2 + (Y 4 1)*(Y 5 2)^2*t + (Y 4 1)*(Y 5 2)*s + (Y 4 1)*(Y 5 2)*t - (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 0)*s*t + (Y 4 2)^2*(Y 5 1)*s^2 + (Y 4 2)^2*(Y 5 1)*s*t - (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s^2 - (Y 4 2)^2*s*t + (Y 4 2)^2*s + (Y 4 2)*(Y 5 0)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 1)*(Y 5 2)*t^2 - (Y 4 2)*(Y 5 1)*(Y 5 2)*t - (Y 4 2)*(Y 5 1)*s^2 - (Y 4 2)*(Y 5 1)*s*t + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*s*t + (Y 4 2)*(Y 5 2)*s - (Y 4 2)*(Y 5 2)*t^2 + 2*(Y 4 2)*(Y 5 2)*t - (Y 4 2)*(Y 5 2) + (Y 4 2)*s^2 + (Y 4 2)*s*t - (Y 4 2)*s - (Y 5 0)*(Y 5 2)*t^2 + (Y 5 0)*(Y 5 2)*t - (Y 5 1)*(Y 5 2)*s*t - (Y 5 1)*(Y 5 2)*t^2 + (Y 5 1)*(Y 5 2)*t + (Y 5 2)*s*t - (Y 5 2)*s + (Y 5 2)*t^2 - 2*(Y 5 2)*t + (Y 5 2)) (hx4 : 0 < -(Y 4 1)*(Y 5 2)*s + (Y 4 2)*(Y 5 1)*s - (Y 4 2)*s - (Y 5 2)*t + (Y 5 2)) (hx5 : 0 < (Y 4 0)*(Y 4 2)*(Y 5 1)*s - (Y 4 0)*(Y 4 2)*s - (Y 4 0)*(Y 5 2)*t + (Y 4 0)*(Y 5 2) - (Y 4 1)*(Y 4 2)*(Y 5 0)*s - (Y 4 1)*(Y 4 2)*(Y 5 2)*s - (Y 4 1)*(Y 5 2)*t + (Y 4 1)*(Y 5 2) + (Y 4 2)^2*(Y 5 1)*s - (Y 4 2)^2*s - (Y 4 2)*(Y 5 1)*s - (Y 4 2)*(Y 5 2)*t + (Y 4 2)*(Y 5 2) + (Y 4 2)*s + (Y 5 2)*t - (Y 5 2))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS5 Y) ⬝ᵥ rayS5 Y :=
  label5_of_not_rupert H hx1 hx2 hx3 hx4 hx5 E hE hnot

/-! ## T2 guard algebra (frame coordinates)
`X = (e-1)(a+c-1) - b(d+f)`, `Y = c(d+e-1) - f(a+b-1) - (d+e+f-1)`;
`sigma = (s-1) X + t Y`, `tau = s X + (t-1) Y`, `(s+t-1) X = t tau - (t-1) sigma`. -/

theorem x_nonneg_T2 {a b c d e f s t : ℝ} (ht : 0 < t) (hst : 0 < s + t - 1)
    (hσ : (s - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) +
      t * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1)) = 0)
    (hτ : 0 ≤ s * ((e - 1) * (a + c - 1) - b * (d + f)) +
      (t - 1) * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1))) :
    0 ≤ (e - 1) * (a + c - 1) - b * (d + f) := by
  have h : (s + t - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) =
      t * (s * ((e - 1) * (a + c - 1) - b * (d + f)) +
        (t - 1) * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1))) -
      (t - 1) * ((s - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) +
        t * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1))) := by ring
  rw [hσ] at h
  have h2 : 0 ≤ (s + t - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) := by
    rw [h]; nlinarith [mul_nonneg ht.le hτ]
  exact (mul_nonneg_iff_of_pos_left hst).1 h2

/-- `e > 1` on T2 (uses `1 <= a + c`, i.e. NoCellIneqs9, and `X >= 0`). -/
theorem e_gt_one_T2 {a b d e f : ℝ} {c : ℝ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) (hac : 1 ≤ a + c)
    (hX : 0 ≤ (e - 1) * (a + c - 1) - b * (d + f)) : 1 < e := by
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hac), mul_pos hb (add_pos hd hf)]

/-- `Y <= 0` once `s > 1` (and `X >= 0`). -/
theorem y_nonpos_T2 {a b c d e f s t : ℝ} (ht : 0 < t) (hs1 : 1 < s)
    (hX : 0 ≤ (e - 1) * (a + c - 1) - b * (d + f))
    (hσ : (s - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) +
      t * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1)) = 0) :
    c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1) ≤ 0 := by
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_pos.2 hs1).le hX, mul_pos ht h]

/-- Partial `s > 1`: if `c <= 1` (and `1 <= d + e`) then `s > 1` on T2. -/
theorem s_gt_one_of_c_le_one_T2 {a b c d e f s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (ht : 0 < t) (hc : c ≤ 1) (hde : 1 ≤ d + e)
    (hX : 0 ≤ (e - 1) * (a + c - 1) - b * (d + f))
    (hσ : (s - 1) * ((e - 1) * (a + c - 1) - b * (d + f)) +
      t * (c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1)) = 0) : 1 < s := by
  by_contra h
  push Not at h
  have hY : c * (d + e - 1) - f * (a + b - 1) - (d + e + f - 1) < 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hde), mul_pos hf (add_pos ha hb)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) hX, mul_neg_of_pos_of_neg ht hY]

end Minimality.OffBandT2Rows
