module

public import Minimality.Type24CollarWire
public import Minimality.Type24CollarI1T

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-- the hexagon `0 4 6 2 3 5` -/
def c6 : ZMod 6 → Fin 7 := ![0, 4, 6, 2, 3, 5]

theorem c6_inj : Function.Injective c6 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem zmod6_cases : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

/-- The metric-free facts on the frame points `Y = frameY x 1 0 2 6` of a type-24 shape
(all consequences of `S0xFac 9 s0x_S24`, `hx3`, `s,t > 0`; each one is a tree lemma). -/
structure Facts (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hY0 : Y 0 = ![1, 0, 0]
  hY1 : Y 1 = ![0, 0, 0]
  hY2 : Y 2 = ![0, 1, 0]
  hY6 : Y 6 = ![0, 0, 1]
  hx3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)
  hs : 0 < s
  ht : 0 < t
  hst : 0 < s + t - 1
  p30 : 0 < Y 3 0
  p31 : 0 < Y 3 1
  p32 : 0 < Y 3 2
  p40 : 0 < Y 4 0
  p41 : 0 < Y 4 1
  p42 : 0 < Y 4 2
  p50 : 0 < Y 5 0
  p51 : 0 < Y 5 1
  p52 : 0 < Y 5 2
  a1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  a2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  a6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  b1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0
  b2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0
  b3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0
  b5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0
  c1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det < 0
  c3 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det < 0
  c4 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det < 0
  c6 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0
  d0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  d1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det
  d4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
  d5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
  e0 : 0 < (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det
  e1 : 0 < (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det
  e2 : 0 < (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det
  e5 : 0 < (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det
  f0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1)
  f1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)
  f4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * (-1)
  f6 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1)

/-- expansion of all determinants over the normalised frame -/
macro "dexp" : tactic => `(tactic| simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Facts.hY0 _, Facts.hY1 _, Facts.hY2 _, Facts.hY6 _] at *)

theorem Facts.h345 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det = 0 := by
  rw [H.hx3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring


theorem rho_0_4_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push_neg at hT
  linarith [mul_pos a6 hT, mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht, mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht, mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht, mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht, mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht, mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht, mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht, mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht, mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht, mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht, mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht, mul_pos hs hs, mul_pos hs ht, mul_pos ht ht, mul_nonneg a1.le hg1, mul_nonneg a2.le hg1, mul_nonneg a6.le hg1, mul_nonneg (neg_pos.mpr b1).le hg1, mul_nonneg (neg_pos.mpr b2).le hg1, mul_nonneg (neg_pos.mpr b3).le hg1, mul_nonneg (neg_pos.mpr b5).le hg1, mul_nonneg (neg_pos.mpr c1).le hg1, mul_nonneg (neg_pos.mpr c3).le hg1, mul_nonneg (neg_pos.mpr c4).le hg1, mul_nonneg (neg_pos.mpr c6).le hg1, mul_nonneg hs.le hg1, mul_nonneg ht.le hg1, mul_nonneg hg1 hg1, mul_pos d0 a1, mul_pos d0 a2, mul_pos d0 a6, mul_pos d0 (neg_pos.mpr b1), mul_pos d0 (neg_pos.mpr b2), mul_pos d0 (neg_pos.mpr b3), mul_pos d0 (neg_pos.mpr b5), mul_pos d0 (neg_pos.mpr c1), mul_pos d0 (neg_pos.mpr c3), mul_pos d0 (neg_pos.mpr c4), mul_pos d0 (neg_pos.mpr c6), mul_pos d0 hs, mul_pos d0 ht, mul_pos d1 a1, mul_pos d1 a2, mul_pos d1 a6, mul_pos d1 (neg_pos.mpr b1), mul_pos d1 (neg_pos.mpr b2), mul_pos d1 (neg_pos.mpr b3), mul_pos d1 (neg_pos.mpr b5), mul_pos d1 (neg_pos.mpr c1), mul_pos d1 (neg_pos.mpr c3), mul_pos d1 (neg_pos.mpr c4), mul_pos d1 (neg_pos.mpr c6), mul_pos d1 hs, mul_pos d1 ht, mul_pos d4 a1, mul_pos d4 a2, mul_pos d4 a6, mul_pos d4 (neg_pos.mpr b1), mul_pos d4 (neg_pos.mpr b2), mul_pos d4 (neg_pos.mpr b3), mul_pos d4 (neg_pos.mpr b5), mul_pos d4 (neg_pos.mpr c1), mul_pos d4 (neg_pos.mpr c3), mul_pos d4 (neg_pos.mpr c4), mul_pos d4 (neg_pos.mpr c6), mul_pos d4 hs, mul_pos d4 ht, mul_pos d5 a1, mul_pos d5 a2, mul_pos d5 a6, mul_pos d5 (neg_pos.mpr b1), mul_pos d5 (neg_pos.mpr b2), mul_pos d5 (neg_pos.mpr b3), mul_pos d5 (neg_pos.mpr b5), mul_pos d5 (neg_pos.mpr c1), mul_pos d5 (neg_pos.mpr c3), mul_pos d5 (neg_pos.mpr c4), mul_pos d5 (neg_pos.mpr c6), mul_pos d5 hs, mul_pos d5 ht, mul_pos e0 a1, mul_pos e0 a2, mul_pos e0 a6, mul_pos e0 (neg_pos.mpr b1), mul_pos e0 (neg_pos.mpr b2), mul_pos e0 (neg_pos.mpr b3), mul_pos e0 (neg_pos.mpr b5), mul_pos e0 (neg_pos.mpr c1), mul_pos e0 (neg_pos.mpr c3), mul_pos e0 (neg_pos.mpr c4), mul_pos e0 (neg_pos.mpr c6), mul_pos e0 hs, mul_pos e0 ht, mul_pos e1 a1, mul_pos e1 a2, mul_pos e1 a6, mul_pos e1 (neg_pos.mpr b1), mul_pos e1 (neg_pos.mpr b2), mul_pos e1 (neg_pos.mpr b3), mul_pos e1 (neg_pos.mpr b5), mul_pos e1 (neg_pos.mpr c1), mul_pos e1 (neg_pos.mpr c3), mul_pos e1 (neg_pos.mpr c4), mul_pos e1 (neg_pos.mpr c6), mul_pos e1 hs, mul_pos e1 ht, mul_pos e2 a1, mul_pos e2 a2, mul_pos e2 a6, mul_pos e2 (neg_pos.mpr b1), mul_pos e2 (neg_pos.mpr b2), mul_pos e2 (neg_pos.mpr b3), mul_pos e2 (neg_pos.mpr b5), mul_pos e2 (neg_pos.mpr c1), mul_pos e2 (neg_pos.mpr c3), mul_pos e2 (neg_pos.mpr c4), mul_pos e2 (neg_pos.mpr c6), mul_pos e2 hs, mul_pos e2 ht, mul_pos e5 a1, mul_pos e5 a2, mul_pos e5 a6, mul_pos e5 (neg_pos.mpr b1), mul_pos e5 (neg_pos.mpr b2), mul_pos e5 (neg_pos.mpr b3), mul_pos e5 (neg_pos.mpr b5), mul_pos e5 (neg_pos.mpr c1), mul_pos e5 (neg_pos.mpr c3), mul_pos e5 (neg_pos.mpr c4), mul_pos e5 (neg_pos.mpr c6), mul_pos e5 hs, mul_pos e5 ht, mul_pos f0 a1, mul_pos f0 a2, mul_pos f0 a6, mul_pos f0 (neg_pos.mpr b1), mul_pos f0 (neg_pos.mpr b2), mul_pos f0 (neg_pos.mpr b3), mul_pos f0 (neg_pos.mpr b5), mul_pos f0 (neg_pos.mpr c1), mul_pos f0 (neg_pos.mpr c3), mul_pos f0 (neg_pos.mpr c4), mul_pos f0 (neg_pos.mpr c6), mul_pos f0 hs, mul_pos f0 ht, mul_pos f1 a1, mul_pos f1 a2, mul_pos f1 a6, mul_pos f1 (neg_pos.mpr b1), mul_pos f1 (neg_pos.mpr b2), mul_pos f1 (neg_pos.mpr b3), mul_pos f1 (neg_pos.mpr b5), mul_pos f1 (neg_pos.mpr c1), mul_pos f1 (neg_pos.mpr c3), mul_pos f1 (neg_pos.mpr c4), mul_pos f1 (neg_pos.mpr c6), mul_pos f1 hs, mul_pos f1 ht, mul_pos f4 a1, mul_pos f4 a2, mul_pos f4 a6, mul_pos f4 (neg_pos.mpr b1), mul_pos f4 (neg_pos.mpr b2), mul_pos f4 (neg_pos.mpr b3), mul_pos f4 (neg_pos.mpr b5), mul_pos f4 (neg_pos.mpr c1), mul_pos f4 (neg_pos.mpr c3), mul_pos f4 (neg_pos.mpr c4), mul_pos f4 (neg_pos.mpr c6), mul_pos f4 hs, mul_pos f4 ht, mul_pos f6 a1, mul_pos f6 a2, mul_pos f6 a6, mul_pos f6 (neg_pos.mpr b1), mul_pos f6 (neg_pos.mpr b2), mul_pos f6 (neg_pos.mpr b3), mul_pos f6 (neg_pos.mpr b5), mul_pos f6 (neg_pos.mpr c1), mul_pos f6 (neg_pos.mpr c3), mul_pos f6 (neg_pos.mpr c4), mul_pos f6 (neg_pos.mpr c6), mul_pos f6 hs, mul_pos f6 ht]

theorem rho_0_4_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  linarith [mul_pos hs a1, mul_pos hs a2, mul_pos hs a6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos hs (neg_pos.mpr b1), mul_pos hs (neg_pos.mpr b2), mul_pos hs (neg_pos.mpr b3), mul_pos hs (neg_pos.mpr b5), mul_pos hs (neg_pos.mpr c1), mul_pos hs (neg_pos.mpr c3), mul_pos hs (neg_pos.mpr c4), mul_pos hs (neg_pos.mpr c6), mul_nonneg hs.le hg1, mul_pos ht a1, mul_pos ht a2, mul_pos ht a6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos ht (neg_pos.mpr b1), mul_pos ht (neg_pos.mpr b2), mul_pos ht (neg_pos.mpr b3), mul_pos ht (neg_pos.mpr b5), mul_pos ht (neg_pos.mpr c1), mul_pos ht (neg_pos.mpr c3), mul_pos ht (neg_pos.mpr c4), mul_pos ht (neg_pos.mpr c6), mul_nonneg ht.le hg1, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_nonneg p40.le hg1, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_nonneg p41.le hg1, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_nonneg p42.le hg1, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_nonneg p50.le hg1, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_nonneg p51.le hg1, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_nonneg p52.le hg1]

theorem rho_0_4_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  linarith [mul_pos hs a1, mul_pos hs a2, mul_pos hs a6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos hs (neg_pos.mpr b1), mul_pos hs (neg_pos.mpr b2), mul_pos hs (neg_pos.mpr b3), mul_pos hs (neg_pos.mpr b5), mul_pos hs (neg_pos.mpr c1), mul_pos hs (neg_pos.mpr c3), mul_pos hs (neg_pos.mpr c4), mul_pos hs (neg_pos.mpr c6), mul_nonneg hs.le hg1, mul_pos ht a1, mul_pos ht a2, mul_pos ht a6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos ht (neg_pos.mpr b1), mul_pos ht (neg_pos.mpr b2), mul_pos ht (neg_pos.mpr b3), mul_pos ht (neg_pos.mpr b5), mul_pos ht (neg_pos.mpr c1), mul_pos ht (neg_pos.mpr c3), mul_pos ht (neg_pos.mpr c4), mul_pos ht (neg_pos.mpr c6), mul_nonneg ht.le hg1, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_nonneg p40.le hg1, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_nonneg p41.le hg1, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_nonneg p42.le hg1, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_nonneg p50.le hg1, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_nonneg p51.le hg1, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_nonneg p52.le hg1]

theorem rho_0_4_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_0_4_6 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_4_6_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_4_6_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_4_6_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_6_2_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_6_2_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_6_2_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_6_2_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_6_2_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_2_3_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_2_3_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_2_3_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_2_3_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_2_3_6 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_3_5_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_3_5_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_3_5_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_3_5_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_3_5_6 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_5_0_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  linarith [mul_pos hs a1, mul_pos hs a2, mul_pos hs a6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos hs (neg_pos.mpr b1), mul_pos hs (neg_pos.mpr b2), mul_pos hs (neg_pos.mpr b3), mul_pos hs (neg_pos.mpr b5), mul_pos hs (neg_pos.mpr c1), mul_pos hs (neg_pos.mpr c3), mul_pos hs (neg_pos.mpr c4), mul_pos hs (neg_pos.mpr c6), mul_nonneg hs.le hg1, mul_pos ht a1, mul_pos ht a2, mul_pos ht a6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos ht (neg_pos.mpr b1), mul_pos ht (neg_pos.mpr b2), mul_pos ht (neg_pos.mpr b3), mul_pos ht (neg_pos.mpr b5), mul_pos ht (neg_pos.mpr c1), mul_pos ht (neg_pos.mpr c3), mul_pos ht (neg_pos.mpr c4), mul_pos ht (neg_pos.mpr c6), mul_nonneg ht.le hg1, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_nonneg p40.le hg1, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_nonneg p41.le hg1, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_nonneg p42.le hg1, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_nonneg p50.le hg1, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_nonneg p51.le hg1, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_nonneg p52.le hg1]

theorem rho_5_0_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_5_0_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_5_0_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  linarith

theorem rho_5_0_6 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  linarith [mul_pos hs a1, mul_pos hs a2, mul_pos hs a6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos hs (neg_pos.mpr b1), mul_pos hs (neg_pos.mpr b2), mul_pos hs (neg_pos.mpr b3), mul_pos hs (neg_pos.mpr b5), mul_pos hs (neg_pos.mpr c1), mul_pos hs (neg_pos.mpr c3), mul_pos hs (neg_pos.mpr c4), mul_pos hs (neg_pos.mpr c6), mul_nonneg hs.le hg1, mul_pos ht a1, mul_pos ht a2, mul_pos ht a6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos ht (neg_pos.mpr b1), mul_pos ht (neg_pos.mpr b2), mul_pos ht (neg_pos.mpr b3), mul_pos ht (neg_pos.mpr b5), mul_pos ht (neg_pos.mpr c1), mul_pos ht (neg_pos.mpr c3), mul_pos ht (neg_pos.mpr c4), mul_pos ht (neg_pos.mpr c6), mul_nonneg ht.le hg1, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_nonneg p40.le hg1, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_nonneg p41.le hg1, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_nonneg p42.le hg1, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_nonneg p50.le hg1, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_nonneg p51.le hg1, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_nonneg p52.le hg1]

theorem sigE_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith

theorem sigE_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith

theorem sigE_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith

theorem sigE_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith

theorem sigE_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith

theorem sigE_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 0]).det ≤ 0 := by
  have h345 := H.h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hc2 hc3 ⊢
  linarith


theorem c6_eval : c6 0 = 0 ∧ c6 1 = 4 ∧ c6 2 = 6 ∧ c6 3 = 2 ∧ c6 4 = 3 ∧ c6 5 = 5 := by decide
theorem z6a1 : ((0:ZMod 6)+1 = 1) ∧ ((1:ZMod 6)+1 = 2) ∧ ((2:ZMod 6)+1 = 3) ∧ ((3:ZMod 6)+1 = 4) ∧
    ((4:ZMod 6)+1 = 5) ∧ ((5:ZMod 6)+1 = 0) := by decide
theorem z6a2 : ((0:ZMod 6)+2 = 2) ∧ ((1:ZMod 6)+2 = 3) ∧ ((2:ZMod 6)+2 = 4) ∧ ((3:ZMod 6)+2 = 5) ∧
    ((4:ZMod 6)+2 = 0) ∧ ((5:ZMod 6)+2 = 1) := by decide

set_option hygiene false in
macro "zs" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [z6a1.1, z6a1.2.1, z6a1.2.2.1,
  z6a1.2.2.2.1, z6a1.2.2.2.2.1, z6a1.2.2.2.2.2, z6a2.1, z6a2.2.1, z6a2.2.2.1, z6a2.2.2.2.1, z6a2.2.2.2.2.1,
  z6a2.2.2.2.2.2, c6_eval.1, c6_eval.2.1, c6_eval.2.2.1, c6_eval.2.2.2.1, c6_eval.2.2.2.2.1,
  c6_eval.2.2.2.2.2] $l:location)


theorem rho_edge_0_4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 0 → w ≠ 4 → (Matrix.of ![Y 4 - Y 0, Y w - Y 0, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact absurd rfl h1
  · exact rho_0_4_1 H hg1
  · exact rho_0_4_2 H hg1
  · exact rho_0_4_3 H hg1
  · exact absurd rfl h2
  · exact rho_0_4_5 H hg1
  · exact rho_0_4_6 H hg1

theorem rho_edge_4_6 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 4 → w ≠ 6 → (Matrix.of ![Y 6 - Y 4, Y w - Y 4, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact rho_4_6_0 H hg1
  · exact hr461
  · exact rho_4_6_2 H hg1
  · exact rho_4_6_3 H hg1
  · exact absurd rfl h1
  · exact hr465
  · exact absurd rfl h2

theorem rho_edge_6_2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 6 → w ≠ 2 → (Matrix.of ![Y 2 - Y 6, Y w - Y 6, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact rho_6_2_0 H hg1
  · exact rho_6_2_1 H hg1
  · exact absurd rfl h2
  · exact rho_6_2_3 H hg1
  · exact rho_6_2_4 H hg1
  · exact rho_6_2_5 H hg1
  · exact absurd rfl h1

theorem rho_edge_2_3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 2 → w ≠ 3 → (Matrix.of ![Y 3 - Y 2, Y w - Y 2, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact rho_2_3_0 H hg1
  · exact rho_2_3_1 H hg1
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact rho_2_3_4 H hg1
  · exact rho_2_3_5 H hg1
  · exact rho_2_3_6 H hg1

theorem rho_edge_3_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 3 → w ≠ 5 → (Matrix.of ![Y 5 - Y 3, Y w - Y 3, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact rho_3_5_0 H hg1
  · exact rho_3_5_1 H hg1
  · exact rho_3_5_2 H hg1
  · exact absurd rfl h1
  · exact rho_3_5_4 H hg1
  · exact absurd rfl h2
  · exact rho_3_5_6 H hg1

theorem rho_edge_5_0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ w : Fin 7, w ≠ 5 → w ≠ 0 → (Matrix.of ![Y 0 - Y 5, Y w - Y 5, Y 3 - Y 2]).det ≤ 0 := by
  intro w h1 h2
  fin_cases w
  · exact absurd rfl h2
  · exact rho_5_0_1 H hg1
  · exact rho_5_0_2 H hg1
  · exact rho_5_0_3 H hg1
  · exact rho_5_0_4 H hg1
  · exact absurd rfl h1
  · exact rho_5_0_6 H hg1

theorem rho_nonpos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0) :
    ∀ i : ZMod 6, ∀ w : Fin 7, w ≠ c6 i → w ≠ c6 (i + 1) →
      (Matrix.of ![Y (c6 (i + 1)) - Y (c6 i), Y w - Y (c6 i), Y 3 - Y 2]).det ≤ 0 := by
  intro i w h1 h2
  rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> zs at h1 h2 ⊢
  · exact rho_edge_0_4 H hg1 hr461 hr465 w h1 h2
  · exact rho_edge_4_6 H hg1 hr461 hr465 w h1 h2
  · exact rho_edge_6_2 H hg1 hr461 hr465 w h1 h2
  · exact rho_edge_2_3 H hg1 hr461 hr465 w h1 h2
  · exact rho_edge_3_5 H hg1 hr461 hr465 w h1 h2
  · exact rho_edge_5_0 H hg1 hr461 hr465 w h1 h2

theorem sig_nonpos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0) :
    ∀ i : ZMod 6, (Matrix.of ![Y (c6 (i + 1)) - Y (c6 i), Y (c6 (i + 2)) - Y (c6 i), Y 4 - Y 0]).det ≤ 0 := by
  intro i
  rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> zs at ⊢
  · exact sigE_0 H hc2 hc3
  · exact sigE_1 H hc2 hc3
  · exact sigE_2 H hc2 hc3
  · exact sigE_3 H hc2 hc3
  · exact sigE_4 H hc2 hc3
  · exact sigE_5 H hc2 hc3


noncomputable def vol0123 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 3 - Y 0]).det
noncomputable def vol0346 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 0, Y 4 - Y 0, Y 6 - Y 0]).det
/-- the pivot ray and generator of the row `z4 - z0 = <x4 - x0, x3 - x2>` -/
noncomputable def rhoS3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := vol0123 Y • (Y 3 - Y 2)
noncomputable def sigS3 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Fin 3 → ℝ := ((s / t) * vol0346 Y) • (Y 4 - Y 0)

theorem Facts.vol0123_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : vol0123 Y < 0 := by
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  unfold vol0123
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, hY0, hY1, hY2, hY6]
  linarith

theorem Facts.vol0346_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : vol0346 Y < 0 := by
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  unfold vol0346
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, hY0, hY1, hY2, hY6] at b3 ⊢
  linarith

theorem det_smul3 (e v d : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![e, v, c • d]).det = c * (Matrix.of ![e, v, d]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- strict witness for the rho-cell of the hexagon (open obligation) -/
def StrictQ (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ q0 : Fin 3 → ℝ, ∀ i : ZMod 6, ∀ w : Fin 7, w ≠ c6 i → w ≠ c6 (i + 1) →
    0 < (Matrix.of ![Y (c6 (i + 1)) - Y (c6 i), Y w - Y (c6 i), q0]).det

/-- strict witness for the sigma-cone of the hexagon (open obligation) -/
def StrictS (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ s0 : Fin 3 → ℝ, ∀ i : ZMod 6, 0 < RimCell.omega s0 (Y (c6 (i + 1)) - Y (c6 i)) (Y (c6 (i + 2)) - Y (c6 i))

theorem pivValid_S3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det ≤ 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det ≤ 0)
    (hQ : StrictQ Y) (hS : StrictS Y) :
    ∃ q s0, PivValid Y c6 (rhoS3 Y) (sigS3 Y s t) q s0 := by
  obtain ⟨q0, hq0⟩ := hQ
  obtain ⟨s0, hs0⟩ := hS
  refine ⟨q0, s0, ?_, hq0, ?_, hs0⟩
  · intro i w h1 h2
    simp only [rhoS3, det_smul3]
    exact mul_nonneg_of_nonpos_of_nonpos H.vol0123_neg.le (rho_nonpos H hg1 hr461 hr465 i w h1 h2)
  · intro i
    simp only [sigS3, RimCell.omega]
    have hdet : (Matrix.of ![Y (c6 (i + 1)) - Y (c6 i), Y (c6 (i + 2)) - Y (c6 i),
        ((s / t) * vol0346 Y) • (Y 4 - Y 0)]).det =
        ((s / t) * vol0346 Y) * (Matrix.of ![Y (c6 (i + 1)) - Y (c6 i), Y (c6 (i + 2)) - Y (c6 i),
        Y 4 - Y 0]).det := det_smul3 _ _ _ _
    rw [hdet]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_pos_of_neg (div_pos H.hs H.ht) H.vol0346_neg).le
      (sig_nonpos H hc2 hc3 i)

theorem facts_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : Facts (frameY x 1 0 2 6) s t := by
  have hE := frameE_det_ne_of_fac F
  exact {
    hY0 := frameY_0 hE, hY1 := frameY_1, hY2 := frameY_2 hE, hY6 := frameY_6 hE
    hx3 := frameY_hx3 hx3, hs := hs, ht := ht, hst := s_add_t_gt_one F hx3
    p30 := coord_pos_2 F 3 (by decide), p31 := coord_pos_1 F 3 (by decide), p32 := coord_pos_0 F 3 (by decide)
    p40 := coord_pos_2 F 4 (by decide), p41 := coord_pos_1 F 4 (by decide), p42 := coord_pos_0 F 4 (by decide)
    p50 := coord_pos_2 F 5 (by decide), p51 := coord_pos_1 F 5 (by decide), p52 := coord_pos_0 F 5 (by decide)
    a1 := d0345_pos F 1 (by decide), a2 := d0345_pos F 2 (by decide), a6 := d0345_pos F 6 (by decide)
    b1 := d046_neg F 1 (by decide), b2 := d046_neg F 2 (by decide), b3 := d046_neg F 3 (by decide),
    b5 := d046_neg F 5 (by decide)
    c1 := d025_neg F 1 (by decide), c3 := d025_neg F 3 (by decide), c4 := d025_neg F 4 (by decide),
    c6 := d025_neg F 6 (by decide)
    d0 := d236_pos F 0 (by decide), d1 := d236_pos F 1 (by decide), d4 := d236_pos F 4 (by decide),
    d5 := d236_pos F 5 (by decide)
    e0 := d346_pos F 0 (by decide), e1 := d346_pos F 1 (by decide), e2 := d346_pos F 2 (by decide),
    e5 := d346_pos F 5 (by decide)
    f0 := d235_pos_of_r418 F 0 (by decide), f1 := d235_pos_of_r418 F 1 (by decide),
    f4 := d235_pos_of_r418 F 4 (by decide), f6 := d235_pos_of_r418 F 6 (by decide) }

/-- **S3.**  On the type-24 locus: the cell `z4 - z0 = <x4 - x0, x3 - x2>_G` is nonnegative or the solid is
Rupert.  Extra hypotheses (all metric-free literals on `Y = frameY x 1 0 2 6`): `hg1` (tail region), `hc2 hc3`
(sigma validity), `hr461 hr465` (two rho-validity literals not derived), `hQ hS` (strict witnesses). -/
theorem depthZ40 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hc2 : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det ≤ 0)
    (hc3 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det ≤ 0)
    (hr461 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, frameY x 1 0 2 6 1 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0)
    (hr465 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, frameY x 1 0 2 6 5 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0)
    (hQ : StrictQ (frameY x 1 0 2 6)) (hS : StrictS (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 0, x 3 - x 2⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hg : 0 ≤ -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det := g1_det_nonneg F hg1
  have hPV := pivValid_S3 H hg hr461 hr465 hc2 hc3 hQ hS
  rcases rowOr F (k := 6) (by norm_num) c6 c6_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hip : ipG (frameGram x 1 0 2 6) (rhoS3 (frameY x 1 0 2 6)) (sigS3 (frameY x 1 0 2 6) s t) =
      (vol0123 (frameY x 1 0 2 6) * ((s / t) * vol0346 (frameY x 1 0 2 6))) *
        ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
          (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) := by
    simp only [ipG, rhoS3, sigS3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  have hmid : ⟪x 4 - x 0, x 3 - x 2⟫ = ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
      (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) := by
    rw [inner_frameGram x 1 0 2 6 hE 4 0 3 2]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]
    ring
  have hk : 0 < vol0123 (frameY x 1 0 2 6) * ((s / t) * vol0346 (frameY x 1 0 2 6)) :=
    mul_pos_of_neg_of_neg H.vol0123_neg (mul_neg_of_pos_of_neg (div_pos hs ht) H.vol0346_neg)
  rw [hip] at h
  rw [hmid]
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_pos hk (neg_pos.mpr hneg)]

end Minimality.T24.ResidueRows


