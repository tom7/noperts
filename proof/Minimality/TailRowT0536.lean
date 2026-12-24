module

public import Minimality.PStarPivot
public import Minimality.CornerEQCert
public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowT0536

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

set_option hygiene false in
macro "fprep" : tactic => `(tactic| (
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hxf, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 ⊢
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx0
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx1
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hr0
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx3
  rw [e30, e31, e32] at *))

private theorem hr0_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (he : 1 < Y 5 1) :
    0 < Y 5 0 + Y 5 1 - 1 := by linarith [H.p50]

private theorem zc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
private theorem fc7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- all `Y i` distinct -/
private theorem ne_all {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i j : Fin 7, i ≠ j → Y i ≠ Y j := by
  intro i j hij h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have := H.p30; have := H.p31; have := H.p32; have := H.p40; have := H.p41; have := H.p42
  have := H.p50; have := H.p51; have := H.p52
  have hi := fc7 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact hij rfl) <;>
    first
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; done)
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; linarith)
    | (have hh := H.d4; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.d5; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.a1; rw [h] at hh; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)

private theorem t0536c_051 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (neg_pos.mpr c1) (sub_pos.mpr he), p52]

private theorem t0536c_052 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det = 0 ∧ 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![(-2:ℝ), 1, 0]]).det := by
  constructor <;> (fprep; linarith only [p52])

private theorem t0536c_053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [c3, mul_pos (neg_pos.mpr c3) (sub_pos.mpr he)]

private theorem t0536c_054 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [a2, mul_pos a2 (sub_pos.mpr he)]

private theorem t0536c_056 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [he, mul_pos (neg_pos.mpr c6) (sub_pos.mpr he), p50, p52]

private theorem t0536c_530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [c3, mul_pos (neg_pos.mpr c3) (sub_pos.mpr he)]

private theorem t0536c_531 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep
  by_contra hh; push Not at hh
  have hc6 := neg_pos.mpr c6
  linarith only [hh, mul_nonneg hc6.le (neg_nonneg.mpr hh), mul_pos p52 hx3, mul_pos (mul_pos (mul_pos hr0 hs) p51) a2]

private theorem t0536c_532 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (neg_pos.mpr c3) (sub_pos.mpr he)]

private theorem t0536c_534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [f4, mul_pos (sub_pos.mpr he) f4]

private theorem t0536c_536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [hx3]

private theorem t0536c_360 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (mul_pos hs p41) (sub_pos.mpr he), mul_pos (mul_pos hs p41) p50, mul_pos (mul_pos hs p41) p52, mul_pos (mul_pos ht p51) hr0, mul_pos (mul_pos ht p51) p52]

private theorem t0536c_361 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (mul_pos hs p41) (sub_pos.mpr he), mul_pos (mul_pos hs p41) p50, mul_pos (mul_pos ht p51) hr0]

private theorem t0536c_362 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [d5, mul_pos (sub_pos.mpr he) d0]

private theorem t0536c_364 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [hx0]

private theorem t0536c_365 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [hx3]

private theorem t0536c_601 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det = 0 ∧ 0 < (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, ![(-2:ℝ), 1, 0]]).det := by
  constructor <;> (fprep; linarith only [])

private theorem t0536c_602 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [he, p50, p52]

private theorem t0536c_603 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (mul_pos hs p41) (sub_pos.mpr he), mul_pos (mul_pos hs p41) p50, mul_pos (mul_pos hs p41) p52, mul_pos (mul_pos ht p51) hr0, mul_pos (mul_pos ht p51) p52]

private theorem t0536c_604 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6)]

private theorem t0536c_605 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 < (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
  fprep; linarith only [he, mul_pos (neg_pos.mpr c6) (sub_pos.mpr he), p50, p52]

private theorem t0536v_053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 ≤ (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 3 - Y 5]).det := by
  fprep; linarith only []

private theorem t0536v_536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 ≤ (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 3 - Y 5]).det := by
  fprep; linarith only []

private theorem t0536v_360 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 ≤ (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 3 - Y 5]).det := by
  fprep; linarith only [mul_pos a6 hs]

private theorem t0536v_605 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr0 : 0 < Y 5 0 + Y 5 1 - 1) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    0 ≤ (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 3 - Y 5]).det := by
  fprep; linarith only [mul_pos a6 hs]
def yT0536 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
private theorem yT0536_0 (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y 0 = Y 0 := rfl
private theorem yT0536_0p (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (0 + 1) = Y 5 := rfl
private theorem yT0536_0q (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (0 + 2) = Y 3 := rfl
private theorem yT0536_1 (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y 1 = Y 5 := rfl
private theorem yT0536_1p (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (1 + 1) = Y 3 := rfl
private theorem yT0536_1q (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (1 + 2) = Y 6 := rfl
private theorem yT0536_2 (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y 2 = Y 3 := rfl
private theorem yT0536_2p (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (2 + 1) = Y 6 := rfl
private theorem yT0536_2q (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (2 + 2) = Y 0 := rfl
private theorem yT0536_3 (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y 3 = Y 6 := rfl
private theorem yT0536_3p (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (3 + 1) = Y 0 := rfl
private theorem yT0536_3q (Y : Fin 7 → Fin 3 → ℝ) : yT0536 Y (3 + 2) = Y 5 := rfl

private theorem t0536_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yT0536 Y)) ∧
    (![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]) ∈ closure (cellSet (Finset.univ.image Y) (yT0536 Y)) := by
  have hr0 := hr0_of H he
  refine mem_closure_cellSet_dir (d := ![(-2:ℝ), 1, 0]) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc4 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi; exact absurd rfl hvi
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_051 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inr (t0536c_052 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_053 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_054 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_056 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_530 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_531 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_532 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_534 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi; exact absurd rfl hvi
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_536 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_360 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_361 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_362 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi; exact absurd rfl hvi
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_364 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_365 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inr (t0536c_601 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_602 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_603 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_604 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact Or.inl (t0536c_605 H hr0 he hq hx0 hx3)
  · simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hvi; exact absurd rfl hvi

private theorem t0536_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yT0536 Y) := by
  have hne := ne_all H
  intro a b hab
  have ha := zc4 a
  have hb := zc4 b
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q] at hab; exact absurd hab (hne _ _ (by decide)))

private theorem t0536_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, (yT0536 Y) i ∈ Finset.univ.image Y := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

private theorem t0536_sigma {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) :
    (Y 3 - Y 5) ∈ closure (convSet (yT0536 Y)) := by
  have hr0 := hr0_of H he
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := t0536_closure H he hq hx0 hx3
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (t0536_inj H) t0536_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [omega, yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact t0536v_053 H hr0 he hq hx0 hx3
  · simp only [omega, yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact t0536v_536 H hr0 he hq hx0 hx3
  · simp only [omega, yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact t0536v_360 H hr0 he hq hx0 hx3
  · simp only [omega, yT0536_0, yT0536_0p, yT0536_0q, yT0536_1, yT0536_1p, yT0536_1q, yT0536_2, yT0536_2p, yT0536_2q, yT0536_3, yT0536_3p, yT0536_3q]; exact t0536v_605 H hr0 he hq hx0 hx3

/-- `T0536`: `0 ≤ <(Eᵀ E)(Y 3 - Y 5), ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]>` under `¬ IsLocallyRupert`. -/
theorem t0536_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (he : 1 < Y 5 1) (hq : 1 < Y 3 1) (hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det) (hx3 : 0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsLocallyRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 5)) ⬝ᵥ (![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]) := by
  have hr0 := hr0_of H he
  by_contra hlt
  push Not at hlt
  exact hnot (isLocallyRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE _
    (t0536_inj H) (Finset.univ.image Y) t0536_mem ((t0536_closure H he hq hx0 hx3).2) (t0536_sigma H he hq hx0 hx3) hlt)

end Minimality.TailRowT0536
