module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Minimality.RowDirs

open scoped Matrix

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cr3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- 3D dot product on `Fin 3 → ℝ`. -/
def dotp (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr3, dotp]
  ring

/-- Canonical tie-breaking direction `d = n2 × (n1 × n2) + (n1 × n2) × n1`. -/
def dirv (n1 n2 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 n2 (cr3 n1 n2) + cr3 (cr3 n1 n2) n1

/-- `d = n2 × r + r × n1` (`r = n1 × n2`) satisfies `n1 · d = n2 · d = ‖r‖²`. -/
lemma dirlem (n1 n2 r : Fin 3 → ℝ) (h : r = cr3 n1 n2) :
    dotp n1 (cr3 n2 r + cr3 r n1) = dotp r r ∧
    dotp n2 (cr3 n2 r + cr3 r n1) = dotp r r := by
  subst h
  simp only [dotp, cr3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma dir_pos (n1 n2 : Fin 3 → ℝ) (h : 0 < dotp (cr3 n1 n2) (cr3 n1 n2)) :
    0 < dotp n1 (dirv n1 n2) ∧ 0 < dotp n2 (dirv n1 n2) := by
  unfold dirv
  rw [(dirlem n1 n2 _ rfl).1, (dirlem n1 n2 _ rfl).2]
  exact ⟨h, h⟩

lemma tie_dir (m1 m2 : Fin 3 → ℝ) (h : 0 < dotp (cr3 m1 m2) (cr3 m1 m2)) :
    ∃ d : Fin 3 → ℝ, 0 < dotp m1 d ∧ 0 < dotp m2 d :=
  ⟨dirv m1 m2, dir_pos m1 m2 h⟩

lemma dotp_pos0 (r : Fin 3 → ℝ) (h : r 0 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 1), sq_nonneg (r 2)]

lemma dotp_pos1 (r : Fin 3 → ℝ) (h : r 1 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 0), sq_nonneg (r 2)]

lemma dotp_pos2 (r : Fin 3 → ℝ) (h : r 2 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 1), sq_nonneg (r 0)]

lemma dotp_pos_of_det (u w r : Fin 3 → ℝ) (h : 0 < (Matrix.of ![u, w, r]).det) :
    0 < dotp r r := by
  by_contra hc
  push Not at hc
  have h0 : r 0 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have h1 : r 1 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have h2 : r 2 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  rw [det_eq_dot] at h; unfold dotp at h; rw [h0, h1, h2] at h; simp at h

lemma zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

end Minimality.RowDirs
