module

public import Minimality.ResidueRows

@[expose] public section

/-!
# s185 frame side: crossing / span relations modulo `h = Y0 - Y6` and the projected
orientations of the pentagon `0,1,2,3,4` (scratch, not in the tree)

`o3 h P Q R = det [Q - P, R - P, h]` is the orientation of `P, Q, R` projected along `h`.
-/

set_option autoImplicit false

namespace Minimality.TailTieEO

open Minimality.T24.ResidueRows

/-- Orientation of `P, Q, R` projected along `h`. -/
noncomputable def o3 (h P Q R : Fin 3 → ℝ) : ℝ := (Matrix.of ![Q - P, R - P, h]).det

/-- Crossing identity of four points modulo `h` (any `A B C D h`). -/
theorem cross4 (h A B C D : Fin 3 → ℝ) :
    o3 h B C D • A + o3 h A B D • C =
      o3 h A C D • B + o3 h A B C • D + (-(Matrix.of ![B - A, C - A, D - A]).det) • h := by
  ext i; fin_cases i <;>
  simp [o3, Matrix.det_fin_three] <;> ring

theorem cross4_sum (h A B C D : Fin 3 → ℝ) :
    o3 h B C D + o3 h A B D = o3 h A C D + o3 h A B C := by
  simp [o3, Matrix.det_fin_three]; ring

/-- Span of `U` by two projected differences modulo `h` (Cramer). -/
theorem span3 (h A B C U : Fin 3 → ℝ) (hne : o3 h A B C ≠ 0) :
    ∃ α β κ : ℝ, U = α • (B - A) + β • (C - A) + κ • h := by
  have key : o3 h A B C • U = (Matrix.of ![U, C - A, h]).det • (B - A) +
      (Matrix.of ![B - A, U, h]).det • (C - A) + (Matrix.of ![B - A, C - A, U]).det • h := by
    ext i; fin_cases i <;> simp [o3, Matrix.det_fin_three] <;> ring
  refine ⟨(Matrix.of ![U, C - A, h]).det / o3 h A B C, (Matrix.of ![B - A, U, h]).det / o3 h A B C,
    (Matrix.of ![B - A, C - A, U]).det / o3 h A B C, ?_⟩
  calc U = (o3 h A B C)⁻¹ • (o3 h A B C • U) := (inv_smul_smul₀ hne U).symm
    _ = _ := by rw [key]; simp only [smul_add, smul_smul, div_eq_inv_mul]

/-- Frame coordinates of `Y 3`. -/
theorem y3_coord {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (i : Fin 3) :
    Y 3 i = Y 0 i + s * (Y 4 i - Y 0 i) + t * (Y 5 i - Y 0 i) := by
  have := congrFun H.hx3 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- The ten projected orientations of the pentagon `0,1,2,3,4` along `h = Y0 - Y6`, as Facts
literals (EXACT identities). -/
theorem o_pent {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    let h := Y 0 - Y 6
    o3 h (Y 0) (Y 1) (Y 2) = 1 ∧
    o3 h (Y 0) (Y 1) (Y 3) = s * Y 4 1 + t * Y 5 1 ∧
    o3 h (Y 0) (Y 1) (Y 4) = Y 4 1 ∧
    o3 h (Y 0) (Y 2) (Y 3) = s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) +
      t * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) ∧
    o3 h (Y 0) (Y 2) (Y 4) = -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det ∧
    o3 h (Y 0) (Y 3) (Y 4) = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ∧
    o3 h (Y 1) (Y 2) (Y 3) = Y 3 0 + Y 3 2 ∧
    o3 h (Y 1) (Y 2) (Y 4) = Y 4 0 + Y 4 2 ∧
    o3 h (Y 1) (Y 3) (Y 4) = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
      (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det ∧
    o3 h (Y 2) (Y 3) (Y 4) = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
  intro h
  have e0 := y3_coord H 0; have e1 := y3_coord H 1; have e2 := y3_coord H 2
  simp only [h, o3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at *
  simp only [e0, e1, e2]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- All ten are positive under `Facts`. -/
theorem o_pent_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    let h := Y 0 - Y 6
    0 < o3 h (Y 0) (Y 1) (Y 2) ∧ 0 < o3 h (Y 0) (Y 1) (Y 3) ∧ 0 < o3 h (Y 0) (Y 1) (Y 4) ∧
    0 < o3 h (Y 0) (Y 2) (Y 3) ∧ 0 < o3 h (Y 0) (Y 2) (Y 4) ∧ 0 < o3 h (Y 0) (Y 3) (Y 4) ∧
    0 < o3 h (Y 1) (Y 2) (Y 3) ∧ 0 < o3 h (Y 1) (Y 2) (Y 4) ∧ 0 < o3 h (Y 1) (Y 3) (Y 4) ∧
    0 < o3 h (Y 2) (Y 3) (Y 4) := by
  intro h
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := o_pent H
  have hs := H.hs; have ht := H.ht
  have b2 := H.b2; have c6 := H.c6; have a6 := H.a6; have a1 := H.a1; have a2 := H.a2
  have e1 := H.e1; have d4 := H.d4
  have p41 := H.p41; have p51 := H.p51; have p30 := H.p30; have p32 := H.p32
  have p40 := H.p40; have p42 := H.p42
  refine ⟨by rw [q0]; norm_num, by rw [q1]; positivity, by rw [q2]; exact p41, ?_, by rw [q4]; linarith,
    by rw [q5]; positivity, by rw [q6]; positivity, by rw [q7]; positivity, ?_, ?_⟩
  · rw [q3]; have := mul_pos hs (neg_pos.mpr b2); have := mul_pos ht (neg_pos.mpr c6); linarith
  · rw [q8]; have := mul_pos ht a1; linarith
  · rw [q9]; have := mul_pos ht a2; linarith

/-- Vertex `6` projects onto vertex `0` along `h = Y0 - Y6`. -/
theorem o3_six (Y : Fin 7 → Fin 3 → ℝ) (P Q : Fin 3 → ℝ) :
    o3 (Y 0 - Y 6) P Q (Y 6) = o3 (Y 0 - Y 6) P Q (Y 0) ∧
    o3 (Y 0 - Y 6) P (Y 6) Q = o3 (Y 0 - Y 6) P (Y 0) Q ∧
    o3 (Y 0 - Y 6) (Y 6) P Q = o3 (Y 0 - Y 6) (Y 0) P Q := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [o3, Matrix.det_fin_three] <;> ring

end Minimality.TailTieEO
