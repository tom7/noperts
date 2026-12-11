module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped Topology Matrix RealInnerProductSpace
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsES


variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem coord3 (H : Facts Y s t) (i : Fin 3) :
    Y 3 i = Y 0 i + s * (Y 4 i - Y 0 i) + t * (Y 5 i - Y 0 i) := by
  have := congrFun H.hx3 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

theorem frame_vals (H : Facts Y s t) :
    Y 0 0 = 1 ∧ Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 2 0 = 0 ∧ Y 2 1 = 1 ∧ Y 2 2 = 0 ∧
    Y 6 0 = 0 ∧ Y 6 1 = 0 ∧ Y 6 2 = 1 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0 ∧ Y 1 2 = 0 := by
  simp [H.hY0, H.hY1, H.hY2, H.hY6]

/-- `s * det[Y5-Y2, Y0-Y2, Y4-Y3] = (s-1) * F0`. -/
theorem id_x0 (H : Facts Y s t) :
    s * (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det
      = (s - 1) * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1)) := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2⟩ := frame_vals H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, smul_eq_mul]
  simp only [coord3 H, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
  ring

/-- `s * det[Y5-Y2, Y6-Y2, Y4-Y3] = (s-1) d5 + (s+t-1) (-c6)`. -/
theorem id_x1 (H : Facts Y s t) :
    s * (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det
      = (s - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
        + (s + t - 1) * ((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * (-1)) := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2⟩ := frame_vals H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, smul_eq_mul]
  simp only [coord3 H, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
  ring

/-- `Y 3 1 - Y 4 1 = (s-1) Y 4 1 + t Y 5 1`. -/
theorem id_w1 (H : Facts Y s t) : Y 3 1 - Y 4 1 = (s - 1) * Y 4 1 + t * Y 5 1 := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2⟩ := frame_vals H
  rw [coord3 H 1, a1]
  ring

theorem hw1_of_s (H : Facts Y s t) (hs1 : 1 ≤ s) : Y 4 1 < Y 3 1 := by
  have h := id_w1 H
  have h1 : 0 ≤ (s - 1) * Y 4 1 := mul_nonneg (by linarith) H.p41.le
  have h2 : 0 < t * Y 5 1 := mul_pos H.ht H.p51
  linarith

theorem e2_of_not_rupert_of_s {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hs1 : 1 < s) (hw0 : Y 3 0 < Y 4 0) (hw2 : Y 4 2 < Y 3 2)
    (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 2)) ⬝ᵥ (Y 4 - Y 3) := by
  have hw1 : Y 4 1 < Y 3 1 := hw1_of_s H hs1.le
  have hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det := by
    have hp : 0 < s * (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det := by
      rw [id_x0 H]
      exact mul_pos (by linarith) H.f0
    exact pos_of_mul_pos_right hp H.hs.le
  have hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det := by
    have hp : 0 < s * (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det := by
      rw [id_x1 H]
      have h1 : 0 ≤ (s - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
        mul_nonneg (by linarith) H.d5.le
      have h2 : 0 < (s + t - 1) * ((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * (-1)) :=
        mul_pos H.hst (by linarith [H.c6])
      linarith
    exact pos_of_mul_pos_right hp H.hs.le
  exact Minimality.TailRowsE.e2_of_not_rupert H hw0 hw1 hw2 hx0 hx1 hx2 E hE hnot

theorem e1_of_not_rupert_of_s {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hs1 : 1 ≤ s) (hw0 : Y 3 0 < Y 4 0) (hw2 : Y 3 2 < Y 4 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4) := by
  have hw1 : Y 4 1 < Y 3 1 := hw1_of_s H hs1
  exact Minimality.TailRowsE.e1_of_not_rupert H hw0 hw1 hw2 E hE hnot

end Minimality.TailRowsES
