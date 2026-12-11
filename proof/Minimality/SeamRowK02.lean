module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Minimality.SeamRowK02

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

/-- `cK Y i`: signed volume of the tetrahedron `0 2 5 i` (normal `n = (Y2-Y0) x (Y5-Y0)` applied to `Yi-Y0`). -/
def cK (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y i - Y 0]).det
/-- `mK Y i`: signed volume of the tetrahedron `6 4 3 i`. -/
def mK (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ := (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y i - Y 6]).det
/-- The ray of the K02 row: the intersection line of the planes `0 2 5` and `6 4 3`,
`rhoK02 = (n . d) c - (n . c) d = n x (c x d)` with `n = cons 025`, `c = Y4-Y6`, `d = Y3-Y6`
(= `cons 025 x cons 643`). -/
def rhoK02 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det • (Y 4 - Y 6)
    - (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 6]).det • (Y 3 - Y 6)

theorem det_rho_planar215 (a b c d g h : Fin 3 → ℝ) :
    (Matrix.of ![g, h, (Matrix.of ![a, b, d]).det • c - (Matrix.of ![a, b, c]).det • d]).det =
      (Matrix.of ![a, b, g]).det * (Matrix.of ![c, d, h]).det
        - (Matrix.of ![c, d, g]).det * (Matrix.of ![a, b, h]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cell_val215 (Y : Fin 7 → Fin 3 → ℝ) (x y v : Fin 7) :
    (Matrix.of ![Y y - Y x, Y v - Y x, rhoK02 Y]).det =
      (cK Y y - cK Y x) * (mK Y v - mK Y x) - (mK Y y - mK Y x) * (cK Y v - cK Y x) := by
  have h := det_rho_planar215 (Y 2 - Y 0) (Y 5 - Y 0) (Y 4 - Y 6) (Y 3 - Y 6) (Y y - Y x) (Y v - Y x)
  have e1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y y - Y x]).det = cK Y y - cK Y x := by
    simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have e2 : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y v - Y x]).det = mK Y v - mK Y x := by
    simp only [mK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have e3 : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y y - Y x]).det = mK Y y - mK Y x := by
    simp only [mK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have e4 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y v - Y x]).det = cK Y v - cK Y x := by
    simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  rw [e1, e2, e3, e4] at h
  exact h

/-- decomposition used for the two cells not decided by the planar picture alone -/
theorem cell_lin215 (Y : Fin 7 → Fin 3 → ℝ) (g h : Fin 3 → ℝ) :
    (Matrix.of ![g, h, rhoK02 Y]).det =
      (cK Y 3 - cK Y 4) * (Matrix.of ![g, h, Y 4 - Y 6]).det
        + (cK Y 6 - cK Y 4) * (Matrix.of ![g, h, Y 3 - Y 4]).det := by
  simp only [rhoK02, cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring


set_option hygiene false in
macro "gprep" : tactic => `(tactic| (
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [cK, mK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hu ⊢
  try rw [e30] at hw0
  rw [e30, e31, e32] at *))

set_option hygiene false in
macro "gclose" : tactic => `(tactic| first
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hs1), (neg_pos.mpr hu), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52]
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hs1), (neg_pos.mpr hu), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52, mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht, mul_pos a1 hst, mul_pos a1 (sub_pos.mpr hs1), mul_pos a1 (neg_pos.mpr hu), mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht, mul_pos a2 hst, mul_pos a2 (sub_pos.mpr hs1), mul_pos a2 (neg_pos.mpr hu), mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht, mul_pos a6 hst, mul_pos a6 (sub_pos.mpr hs1), mul_pos a6 (neg_pos.mpr hu), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht, mul_pos (neg_pos.mpr b1) hst, mul_pos (neg_pos.mpr b1) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht, mul_pos (neg_pos.mpr b2) hst, mul_pos (neg_pos.mpr b2) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht, mul_pos (neg_pos.mpr b3) hst, mul_pos (neg_pos.mpr b3) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht, mul_pos (neg_pos.mpr b5) hst, mul_pos (neg_pos.mpr b5) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht, mul_pos (neg_pos.mpr c1) hst, mul_pos (neg_pos.mpr c1) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht, mul_pos (neg_pos.mpr c3) hst, mul_pos (neg_pos.mpr c3) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c3) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht, mul_pos (neg_pos.mpr c4) hst, mul_pos (neg_pos.mpr c4) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c4) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht, mul_pos (neg_pos.mpr c6) hst, mul_pos (neg_pos.mpr c6) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c6) (neg_pos.mpr hu), mul_pos hs hs, mul_pos hs ht, mul_pos hs hst, mul_pos hs (sub_pos.mpr hs1), mul_pos hs (neg_pos.mpr hu), mul_pos ht ht, mul_pos ht hst, mul_pos ht (sub_pos.mpr hs1), mul_pos ht (neg_pos.mpr hu), mul_pos hst hst, mul_pos hst (sub_pos.mpr hs1), mul_pos hst (neg_pos.mpr hu), mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hs1), mul_pos (sub_pos.mpr hs1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr hu) (neg_pos.mpr hu), mul_pos a1 d0, mul_pos a1 d1, mul_pos a1 d4, mul_pos a1 d5, mul_pos a1 e0, mul_pos a1 e1, mul_pos a1 e2, mul_pos a1 e5, mul_pos a1 f0, mul_pos a1 f1, mul_pos a1 f4, mul_pos a1 f6, mul_pos a2 d0, mul_pos a2 d1, mul_pos a2 d4, mul_pos a2 d5, mul_pos a2 e0, mul_pos a2 e1, mul_pos a2 e2, mul_pos a2 e5, mul_pos a2 f0, mul_pos a2 f1, mul_pos a2 f4, mul_pos a2 f6, mul_pos a6 d0, mul_pos a6 d1, mul_pos a6 d4, mul_pos a6 d5, mul_pos a6 e0, mul_pos a6 e1, mul_pos a6 e2, mul_pos a6 e5, mul_pos a6 f0, mul_pos a6 f1, mul_pos a6 f4, mul_pos a6 f6, mul_pos (neg_pos.mpr b1) d0, mul_pos (neg_pos.mpr b1) d1, mul_pos (neg_pos.mpr b1) d4, mul_pos (neg_pos.mpr b1) d5, mul_pos (neg_pos.mpr b1) e0, mul_pos (neg_pos.mpr b1) e1, mul_pos (neg_pos.mpr b1) e2, mul_pos (neg_pos.mpr b1) e5, mul_pos (neg_pos.mpr b1) f0, mul_pos (neg_pos.mpr b1) f1, mul_pos (neg_pos.mpr b1) f4, mul_pos (neg_pos.mpr b1) f6, mul_pos (neg_pos.mpr b2) d0, mul_pos (neg_pos.mpr b2) d1, mul_pos (neg_pos.mpr b2) d4, mul_pos (neg_pos.mpr b2) d5, mul_pos (neg_pos.mpr b2) e0, mul_pos (neg_pos.mpr b2) e1, mul_pos (neg_pos.mpr b2) e2, mul_pos (neg_pos.mpr b2) e5, mul_pos (neg_pos.mpr b2) f0, mul_pos (neg_pos.mpr b2) f1, mul_pos (neg_pos.mpr b2) f4, mul_pos (neg_pos.mpr b2) f6, mul_pos (neg_pos.mpr b3) d0, mul_pos (neg_pos.mpr b3) d1, mul_pos (neg_pos.mpr b3) d4, mul_pos (neg_pos.mpr b3) d5, mul_pos (neg_pos.mpr b3) e0, mul_pos (neg_pos.mpr b3) e1, mul_pos (neg_pos.mpr b3) e2, mul_pos (neg_pos.mpr b3) e5, mul_pos (neg_pos.mpr b3) f0, mul_pos (neg_pos.mpr b3) f1, mul_pos (neg_pos.mpr b3) f4, mul_pos (neg_pos.mpr b3) f6, mul_pos (neg_pos.mpr b5) d0, mul_pos (neg_pos.mpr b5) d1, mul_pos (neg_pos.mpr b5) d4, mul_pos (neg_pos.mpr b5) d5, mul_pos (neg_pos.mpr b5) e0, mul_pos (neg_pos.mpr b5) e1, mul_pos (neg_pos.mpr b5) e2, mul_pos (neg_pos.mpr b5) e5, mul_pos (neg_pos.mpr b5) f0, mul_pos (neg_pos.mpr b5) f1, mul_pos (neg_pos.mpr b5) f4, mul_pos (neg_pos.mpr b5) f6, mul_pos (neg_pos.mpr c1) d0, mul_pos (neg_pos.mpr c1) d1, mul_pos (neg_pos.mpr c1) d4, mul_pos (neg_pos.mpr c1) d5, mul_pos (neg_pos.mpr c1) e0, mul_pos (neg_pos.mpr c1) e1, mul_pos (neg_pos.mpr c1) e2, mul_pos (neg_pos.mpr c1) e5, mul_pos (neg_pos.mpr c1) f0, mul_pos (neg_pos.mpr c1) f1, mul_pos (neg_pos.mpr c1) f4, mul_pos (neg_pos.mpr c1) f6, mul_pos (neg_pos.mpr c3) d0, mul_pos (neg_pos.mpr c3) d1, mul_pos (neg_pos.mpr c3) d4, mul_pos (neg_pos.mpr c3) d5, mul_pos (neg_pos.mpr c3) e0, mul_pos (neg_pos.mpr c3) e1, mul_pos (neg_pos.mpr c3) e2, mul_pos (neg_pos.mpr c3) e5, mul_pos (neg_pos.mpr c3) f0, mul_pos (neg_pos.mpr c3) f1, mul_pos (neg_pos.mpr c3) f4, mul_pos (neg_pos.mpr c3) f6, mul_pos (neg_pos.mpr c4) d0, mul_pos (neg_pos.mpr c4) d1, mul_pos (neg_pos.mpr c4) d4, mul_pos (neg_pos.mpr c4) d5, mul_pos (neg_pos.mpr c4) e0, mul_pos (neg_pos.mpr c4) e1, mul_pos (neg_pos.mpr c4) e2, mul_pos (neg_pos.mpr c4) e5, mul_pos (neg_pos.mpr c4) f0, mul_pos (neg_pos.mpr c4) f1, mul_pos (neg_pos.mpr c4) f4, mul_pos (neg_pos.mpr c4) f6, mul_pos (neg_pos.mpr c6) d0, mul_pos (neg_pos.mpr c6) d1, mul_pos (neg_pos.mpr c6) d4, mul_pos (neg_pos.mpr c6) d5, mul_pos (neg_pos.mpr c6) e0, mul_pos (neg_pos.mpr c6) e1, mul_pos (neg_pos.mpr c6) e2, mul_pos (neg_pos.mpr c6) e5, mul_pos (neg_pos.mpr c6) f0, mul_pos (neg_pos.mpr c6) f1, mul_pos (neg_pos.mpr c6) f4, mul_pos (neg_pos.mpr c6) f6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos hst d0, mul_pos hst d1, mul_pos hst d4, mul_pos hst d5, mul_pos hst e0, mul_pos hst e1, mul_pos hst e2, mul_pos hst e5, mul_pos hst f0, mul_pos hst f1, mul_pos hst f4, mul_pos hst f6, mul_pos (sub_pos.mpr hs1) d0, mul_pos (sub_pos.mpr hs1) d1, mul_pos (sub_pos.mpr hs1) d4, mul_pos (sub_pos.mpr hs1) d5, mul_pos (sub_pos.mpr hs1) e0, mul_pos (sub_pos.mpr hs1) e1, mul_pos (sub_pos.mpr hs1) e2, mul_pos (sub_pos.mpr hs1) e5, mul_pos (sub_pos.mpr hs1) f0, mul_pos (sub_pos.mpr hs1) f1, mul_pos (sub_pos.mpr hs1) f4, mul_pos (sub_pos.mpr hs1) f6, mul_pos (neg_pos.mpr hu) d0, mul_pos (neg_pos.mpr hu) d1, mul_pos (neg_pos.mpr hu) d4, mul_pos (neg_pos.mpr hu) d5, mul_pos (neg_pos.mpr hu) e0, mul_pos (neg_pos.mpr hu) e1, mul_pos (neg_pos.mpr hu) e2, mul_pos (neg_pos.mpr hu) e5, mul_pos (neg_pos.mpr hu) f0, mul_pos (neg_pos.mpr hu) f1, mul_pos (neg_pos.mpr hu) f4, mul_pos (neg_pos.mpr hu) f6]
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hs1), (neg_pos.mpr hu), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52, mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht, mul_pos a1 hst, mul_pos a1 (sub_pos.mpr hs1), mul_pos a1 (neg_pos.mpr hu), mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht, mul_pos a2 hst, mul_pos a2 (sub_pos.mpr hs1), mul_pos a2 (neg_pos.mpr hu), mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht, mul_pos a6 hst, mul_pos a6 (sub_pos.mpr hs1), mul_pos a6 (neg_pos.mpr hu), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht, mul_pos (neg_pos.mpr b1) hst, mul_pos (neg_pos.mpr b1) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht, mul_pos (neg_pos.mpr b2) hst, mul_pos (neg_pos.mpr b2) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht, mul_pos (neg_pos.mpr b3) hst, mul_pos (neg_pos.mpr b3) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr hu), mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht, mul_pos (neg_pos.mpr b5) hst, mul_pos (neg_pos.mpr b5) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht, mul_pos (neg_pos.mpr c1) hst, mul_pos (neg_pos.mpr c1) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht, mul_pos (neg_pos.mpr c3) hst, mul_pos (neg_pos.mpr c3) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c3) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht, mul_pos (neg_pos.mpr c4) hst, mul_pos (neg_pos.mpr c4) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c4) (neg_pos.mpr hu), mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht, mul_pos (neg_pos.mpr c6) hst, mul_pos (neg_pos.mpr c6) (sub_pos.mpr hs1), mul_pos (neg_pos.mpr c6) (neg_pos.mpr hu), mul_pos hs hs, mul_pos hs ht, mul_pos hs hst, mul_pos hs (sub_pos.mpr hs1), mul_pos hs (neg_pos.mpr hu), mul_pos ht ht, mul_pos ht hst, mul_pos ht (sub_pos.mpr hs1), mul_pos ht (neg_pos.mpr hu), mul_pos hst hst, mul_pos hst (sub_pos.mpr hs1), mul_pos hst (neg_pos.mpr hu), mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hs1), mul_pos (sub_pos.mpr hs1) (neg_pos.mpr hu), mul_pos (neg_pos.mpr hu) (neg_pos.mpr hu), mul_pos a1 d0, mul_pos a1 d1, mul_pos a1 d4, mul_pos a1 d5, mul_pos a1 e0, mul_pos a1 e1, mul_pos a1 e2, mul_pos a1 e5, mul_pos a1 f0, mul_pos a1 f1, mul_pos a1 f4, mul_pos a1 f6, mul_pos a2 d0, mul_pos a2 d1, mul_pos a2 d4, mul_pos a2 d5, mul_pos a2 e0, mul_pos a2 e1, mul_pos a2 e2, mul_pos a2 e5, mul_pos a2 f0, mul_pos a2 f1, mul_pos a2 f4, mul_pos a2 f6, mul_pos a6 d0, mul_pos a6 d1, mul_pos a6 d4, mul_pos a6 d5, mul_pos a6 e0, mul_pos a6 e1, mul_pos a6 e2, mul_pos a6 e5, mul_pos a6 f0, mul_pos a6 f1, mul_pos a6 f4, mul_pos a6 f6, mul_pos (neg_pos.mpr b1) d0, mul_pos (neg_pos.mpr b1) d1, mul_pos (neg_pos.mpr b1) d4, mul_pos (neg_pos.mpr b1) d5, mul_pos (neg_pos.mpr b1) e0, mul_pos (neg_pos.mpr b1) e1, mul_pos (neg_pos.mpr b1) e2, mul_pos (neg_pos.mpr b1) e5, mul_pos (neg_pos.mpr b1) f0, mul_pos (neg_pos.mpr b1) f1, mul_pos (neg_pos.mpr b1) f4, mul_pos (neg_pos.mpr b1) f6, mul_pos (neg_pos.mpr b2) d0, mul_pos (neg_pos.mpr b2) d1, mul_pos (neg_pos.mpr b2) d4, mul_pos (neg_pos.mpr b2) d5, mul_pos (neg_pos.mpr b2) e0, mul_pos (neg_pos.mpr b2) e1, mul_pos (neg_pos.mpr b2) e2, mul_pos (neg_pos.mpr b2) e5, mul_pos (neg_pos.mpr b2) f0, mul_pos (neg_pos.mpr b2) f1, mul_pos (neg_pos.mpr b2) f4, mul_pos (neg_pos.mpr b2) f6, mul_pos (neg_pos.mpr b3) d0, mul_pos (neg_pos.mpr b3) d1, mul_pos (neg_pos.mpr b3) d4, mul_pos (neg_pos.mpr b3) d5, mul_pos (neg_pos.mpr b3) e0, mul_pos (neg_pos.mpr b3) e1, mul_pos (neg_pos.mpr b3) e2, mul_pos (neg_pos.mpr b3) e5, mul_pos (neg_pos.mpr b3) f0, mul_pos (neg_pos.mpr b3) f1, mul_pos (neg_pos.mpr b3) f4, mul_pos (neg_pos.mpr b3) f6, mul_pos (neg_pos.mpr b5) d0, mul_pos (neg_pos.mpr b5) d1, mul_pos (neg_pos.mpr b5) d4, mul_pos (neg_pos.mpr b5) d5, mul_pos (neg_pos.mpr b5) e0, mul_pos (neg_pos.mpr b5) e1, mul_pos (neg_pos.mpr b5) e2, mul_pos (neg_pos.mpr b5) e5, mul_pos (neg_pos.mpr b5) f0, mul_pos (neg_pos.mpr b5) f1, mul_pos (neg_pos.mpr b5) f4, mul_pos (neg_pos.mpr b5) f6, mul_pos (neg_pos.mpr c1) d0, mul_pos (neg_pos.mpr c1) d1, mul_pos (neg_pos.mpr c1) d4, mul_pos (neg_pos.mpr c1) d5, mul_pos (neg_pos.mpr c1) e0, mul_pos (neg_pos.mpr c1) e1, mul_pos (neg_pos.mpr c1) e2, mul_pos (neg_pos.mpr c1) e5, mul_pos (neg_pos.mpr c1) f0, mul_pos (neg_pos.mpr c1) f1, mul_pos (neg_pos.mpr c1) f4, mul_pos (neg_pos.mpr c1) f6, mul_pos (neg_pos.mpr c3) d0, mul_pos (neg_pos.mpr c3) d1, mul_pos (neg_pos.mpr c3) d4, mul_pos (neg_pos.mpr c3) d5, mul_pos (neg_pos.mpr c3) e0, mul_pos (neg_pos.mpr c3) e1, mul_pos (neg_pos.mpr c3) e2, mul_pos (neg_pos.mpr c3) e5, mul_pos (neg_pos.mpr c3) f0, mul_pos (neg_pos.mpr c3) f1, mul_pos (neg_pos.mpr c3) f4, mul_pos (neg_pos.mpr c3) f6, mul_pos (neg_pos.mpr c4) d0, mul_pos (neg_pos.mpr c4) d1, mul_pos (neg_pos.mpr c4) d4, mul_pos (neg_pos.mpr c4) d5, mul_pos (neg_pos.mpr c4) e0, mul_pos (neg_pos.mpr c4) e1, mul_pos (neg_pos.mpr c4) e2, mul_pos (neg_pos.mpr c4) e5, mul_pos (neg_pos.mpr c4) f0, mul_pos (neg_pos.mpr c4) f1, mul_pos (neg_pos.mpr c4) f4, mul_pos (neg_pos.mpr c4) f6, mul_pos (neg_pos.mpr c6) d0, mul_pos (neg_pos.mpr c6) d1, mul_pos (neg_pos.mpr c6) d4, mul_pos (neg_pos.mpr c6) d5, mul_pos (neg_pos.mpr c6) e0, mul_pos (neg_pos.mpr c6) e1, mul_pos (neg_pos.mpr c6) e2, mul_pos (neg_pos.mpr c6) e5, mul_pos (neg_pos.mpr c6) f0, mul_pos (neg_pos.mpr c6) f1, mul_pos (neg_pos.mpr c6) f4, mul_pos (neg_pos.mpr c6) f6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos hst d0, mul_pos hst d1, mul_pos hst d4, mul_pos hst d5, mul_pos hst e0, mul_pos hst e1, mul_pos hst e2, mul_pos hst e5, mul_pos hst f0, mul_pos hst f1, mul_pos hst f4, mul_pos hst f6, mul_pos (sub_pos.mpr hs1) d0, mul_pos (sub_pos.mpr hs1) d1, mul_pos (sub_pos.mpr hs1) d4, mul_pos (sub_pos.mpr hs1) d5, mul_pos (sub_pos.mpr hs1) e0, mul_pos (sub_pos.mpr hs1) e1, mul_pos (sub_pos.mpr hs1) e2, mul_pos (sub_pos.mpr hs1) e5, mul_pos (sub_pos.mpr hs1) f0, mul_pos (sub_pos.mpr hs1) f1, mul_pos (sub_pos.mpr hs1) f4, mul_pos (sub_pos.mpr hs1) f6, mul_pos (neg_pos.mpr hu) d0, mul_pos (neg_pos.mpr hu) d1, mul_pos (neg_pos.mpr hu) d4, mul_pos (neg_pos.mpr hu) d5, mul_pos (neg_pos.mpr hu) e0, mul_pos (neg_pos.mpr hu) e1, mul_pos (neg_pos.mpr hu) e2, mul_pos (neg_pos.mpr hu) e5, mul_pos (neg_pos.mpr hu) f0, mul_pos (neg_pos.mpr hu) f1, mul_pos (neg_pos.mpr hu) f4, mul_pos (neg_pos.mpr hu) f6, mul_pos p30 a1, mul_pos p30 a2, mul_pos p30 a6, mul_pos p30 (neg_pos.mpr b1), mul_pos p30 (neg_pos.mpr b2), mul_pos p30 (neg_pos.mpr b3), mul_pos p30 (neg_pos.mpr b5), mul_pos p30 (neg_pos.mpr c1), mul_pos p30 (neg_pos.mpr c3), mul_pos p30 (neg_pos.mpr c4), mul_pos p30 (neg_pos.mpr c6), mul_pos p30 hs, mul_pos p30 ht, mul_pos p30 hst, mul_pos p30 (sub_pos.mpr hs1), mul_pos p30 (neg_pos.mpr hu), mul_pos p30 d0, mul_pos p30 d1, mul_pos p30 d4, mul_pos p30 d5, mul_pos p30 e0, mul_pos p30 e1, mul_pos p30 e2, mul_pos p30 e5, mul_pos p30 f0, mul_pos p30 f1, mul_pos p30 f4, mul_pos p30 f6, mul_pos p31 a1, mul_pos p31 a2, mul_pos p31 a6, mul_pos p31 (neg_pos.mpr b1), mul_pos p31 (neg_pos.mpr b2), mul_pos p31 (neg_pos.mpr b3), mul_pos p31 (neg_pos.mpr b5), mul_pos p31 (neg_pos.mpr c1), mul_pos p31 (neg_pos.mpr c3), mul_pos p31 (neg_pos.mpr c4), mul_pos p31 (neg_pos.mpr c6), mul_pos p31 hs, mul_pos p31 ht, mul_pos p31 hst, mul_pos p31 (sub_pos.mpr hs1), mul_pos p31 (neg_pos.mpr hu), mul_pos p31 d0, mul_pos p31 d1, mul_pos p31 d4, mul_pos p31 d5, mul_pos p31 e0, mul_pos p31 e1, mul_pos p31 e2, mul_pos p31 e5, mul_pos p31 f0, mul_pos p31 f1, mul_pos p31 f4, mul_pos p31 f6, mul_pos p32 a1, mul_pos p32 a2, mul_pos p32 a6, mul_pos p32 (neg_pos.mpr b1), mul_pos p32 (neg_pos.mpr b2), mul_pos p32 (neg_pos.mpr b3), mul_pos p32 (neg_pos.mpr b5), mul_pos p32 (neg_pos.mpr c1), mul_pos p32 (neg_pos.mpr c3), mul_pos p32 (neg_pos.mpr c4), mul_pos p32 (neg_pos.mpr c6), mul_pos p32 hs, mul_pos p32 ht, mul_pos p32 hst, mul_pos p32 (sub_pos.mpr hs1), mul_pos p32 (neg_pos.mpr hu), mul_pos p32 d0, mul_pos p32 d1, mul_pos p32 d4, mul_pos p32 d5, mul_pos p32 e0, mul_pos p32 e1, mul_pos p32 e2, mul_pos p32 e5, mul_pos p32 f0, mul_pos p32 f1, mul_pos p32 f4, mul_pos p32 f6, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_pos p40 hs, mul_pos p40 ht, mul_pos p40 hst, mul_pos p40 (sub_pos.mpr hs1), mul_pos p40 (neg_pos.mpr hu), mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_pos p41 hs, mul_pos p41 ht, mul_pos p41 hst, mul_pos p41 (sub_pos.mpr hs1), mul_pos p41 (neg_pos.mpr hu), mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_pos p42 hs, mul_pos p42 ht, mul_pos p42 hst, mul_pos p42 (sub_pos.mpr hs1), mul_pos p42 (neg_pos.mpr hu), mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_pos p50 hs, mul_pos p50 ht, mul_pos p50 hst, mul_pos p50 (sub_pos.mpr hs1), mul_pos p50 (neg_pos.mpr hu), mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_pos p51 hs, mul_pos p51 ht, mul_pos p51 hst, mul_pos p51 (sub_pos.mpr hs1), mul_pos p51 (neg_pos.mpr hu), mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_pos p52 hs, mul_pos p52 ht, mul_pos p52 hst, mul_pos p52 (sub_pos.mpr hs1), mul_pos p52 (neg_pos.mpr hu), mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6])

theorem kc3_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 3 = s * cK Y 4 := by
  gprep; ring

theorem kc36_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 3 < cK Y 6 := by
  gprep; linarith

theorem kc34_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 4 < cK Y 3 := by
  gprep; nlinarith [mul_pos (sub_pos.mpr hs1) (neg_pos.mpr c4)]

theorem km0_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 0 < 0 := by
  gprep; gclose

theorem km1_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 1 < 0 := by
  gprep; gclose

theorem km2_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 2 < 0 := by
  gprep; gclose

theorem km5_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 5 < 0 := by
  gprep; gclose

theorem km05_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 0 < mK Y 5 := by
  gprep; gclose

theorem km52_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 5 < mK Y 2 := by
  exact hm52

theorem km3_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 3 = 0 := by
  gprep; ring

theorem km4_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 4 = 0 := by
  gprep; ring

theorem km6_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    mK Y 6 = 0 := by
  gprep; ring

theorem kc0_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 0 = 0 := by
  gprep; ring

theorem kc2_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 2 = 0 := by
  gprep; ring

theorem kc5_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    cK Y 5 = 0 := by
  gprep; ring

theorem kD261_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det := by
  gprep; gclose

theorem kE261_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) (hw0 : Y 4 0 < Y 3 0) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 3 - Y 4]).det := by
  gprep; linarith

theorem kD401_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det := by
  gprep; gclose

theorem kE401_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 4]).det := by
  gprep; gclose
theorem kcell021_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell023_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell024_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kdir1_215 (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, (Y 2 - Y 0) + (Y 6 - Y 4)]).det = cK Y 6 - cK Y 4 := by
  simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply]; ring

theorem kcell025_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rhoK02 Y]).det = 0 ∧
    0 < (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, (Y 2 - Y 0) + (Y 6 - Y 4)]).det := by
  constructor
  · rw [cell_val215]; simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52]; ring
  · rw [kdir1_215]; have := kc34_215 H hs1 hu hm52; have := kc36_215 H hs1 hu hm52; linarith

theorem kcell026_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell260_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell261_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) (hw0 : Y 4 0 < Y 3 0) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rhoK02 Y]).det := by
  rw [cell_lin215]
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by have := kc34_215 H hs1 hu hm52; have := kc36_215 H hs1 hu hm52; linarith
  exact add_pos (mul_pos r34 (kD261_215 H hs1 hu hm52)) (mul_pos r46 (kE261_215 H hs1 hu hm52 hw0))

theorem kcell263_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell264_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell265_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell640_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell641_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell642_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kdir2_215 (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, (Y 2 - Y 0) + (Y 6 - Y 4)]).det = mK Y 2 - mK Y 0 + (mK Y 6 - mK Y 4) := by
  simp only [mK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply]; ring

theorem kcell643_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoK02 Y]).det = 0 ∧
    0 < (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, (Y 2 - Y 0) + (Y 6 - Y 4)]).det := by
  constructor
  · rw [cell_val215]; simp only [km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]; ring
  · rw [kdir2_215]; have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; have := km4_215 H hs1 hu hm52; have := km6_215 H hs1 hu hm52; linarith

theorem kcell645_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell401_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoK02 Y]).det := by
  rw [cell_lin215]
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by have := kc34_215 H hs1 hu hm52; have := kc36_215 H hs1 hu hm52; linarith
  exact add_pos (mul_pos r34 (kD401_215 H hs1 hu hm52)) (mul_pos r46 (kE401_215 H hs1 hu hm52))

theorem kcell402_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell403_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell405_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kcell406_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoK02 Y]).det := by
  have q1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have q3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have q4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have q6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have r34 : 0 < cK Y 3 - cK Y 4 := sub_pos.mpr (kc34_215 H hs1 hu hm52)
  have r36 : 0 < cK Y 6 - cK Y 3 := sub_pos.mpr (kc36_215 H hs1 hu hm52)
  have r46 : 0 < cK Y 6 - cK Y 4 := by linarith
  have n0 : 0 < -mK Y 0 := neg_pos.mpr (km0_215 H hs1 hu hm52)
  have n1 : 0 < -mK Y 1 := neg_pos.mpr (km1_215 H hs1 hu hm52)
  have n2 : 0 < -mK Y 2 := neg_pos.mpr (km2_215 H hs1 hu hm52)
  have n5 : 0 < -mK Y 5 := neg_pos.mpr (km5_215 H hs1 hu hm52)
  have g20 : 0 < mK Y 2 - mK Y 0 := by have := km05_215 H hs1 hu hm52; have := km52_215 H hs1 hu hm52; linarith
  have g25 : 0 < mK Y 2 - mK Y 5 := sub_pos.mpr (km52_215 H hs1 hu hm52)
  have g50 : 0 < mK Y 5 - mK Y 0 := sub_pos.mpr (km05_215 H hs1 hu hm52)
  rw [cell_val215]
  simp only [kc0_215 H hs1 hu hm52, kc2_215 H hs1 hu hm52, kc5_215 H hs1 hu hm52, km3_215 H hs1 hu hm52, km4_215 H hs1 hu hm52, km6_215 H hs1 hu hm52]
  linarith [mul_pos q1 q1, mul_pos q1 q3, mul_pos q1 q4, mul_pos q1 q6, mul_pos q1 r46, mul_pos q1 r34, mul_pos q1 r36, mul_pos q1 n0, mul_pos q1 n1, mul_pos q1 n2, mul_pos q1 n5, mul_pos q1 g20, mul_pos q1 g25, mul_pos q1 g50, mul_pos q3 q3, mul_pos q3 q4, mul_pos q3 q6, mul_pos q3 r46, mul_pos q3 r34, mul_pos q3 r36, mul_pos q3 n0, mul_pos q3 n1, mul_pos q3 n2, mul_pos q3 n5, mul_pos q3 g20, mul_pos q3 g25, mul_pos q3 g50, mul_pos q4 q4, mul_pos q4 q6, mul_pos q4 r46, mul_pos q4 r34, mul_pos q4 r36, mul_pos q4 n0, mul_pos q4 n1, mul_pos q4 n2, mul_pos q4 n5, mul_pos q4 g20, mul_pos q4 g25, mul_pos q4 g50, mul_pos q6 q6, mul_pos q6 r46, mul_pos q6 r34, mul_pos q6 r36, mul_pos q6 n0, mul_pos q6 n1, mul_pos q6 n2, mul_pos q6 n5, mul_pos q6 g20, mul_pos q6 g25, mul_pos q6 g50, mul_pos r46 r46, mul_pos r46 r34, mul_pos r46 r36, mul_pos r46 n0, mul_pos r46 n1, mul_pos r46 n2, mul_pos r46 n5, mul_pos r46 g20, mul_pos r46 g25, mul_pos r46 g50, mul_pos r34 r34, mul_pos r34 r36, mul_pos r34 n0, mul_pos r34 n1, mul_pos r34 n2, mul_pos r34 n5, mul_pos r34 g20, mul_pos r34 g25, mul_pos r34 g50, mul_pos r36 r36, mul_pos r36 n0, mul_pos r36 n1, mul_pos r36 n2, mul_pos r36 n5, mul_pos r36 g20, mul_pos r36 g25, mul_pos r36 g50, mul_pos n0 n0, mul_pos n0 n1, mul_pos n0 n2, mul_pos n0 n5, mul_pos n0 g20, mul_pos n0 g25, mul_pos n0 g50, mul_pos n1 n1, mul_pos n1 n2, mul_pos n1 n5, mul_pos n1 g20, mul_pos n1 g25, mul_pos n1 g50, mul_pos n2 n2, mul_pos n2 n5, mul_pos n2 g20, mul_pos n2 g25, mul_pos n2 g50, mul_pos n5 n5, mul_pos n5 g20, mul_pos n5 g25, mul_pos n5 g50, mul_pos g20 g20, mul_pos g20 g25, mul_pos g20 g50, mul_pos g25 g25, mul_pos g25 g50, mul_pos g50 g50]

theorem kconv0_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 ≤ (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det := by
  gprep; gclose

theorem kconv1_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 ≤ (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 4 - Y 0]).det := by
  gprep; gclose

theorem kconv2_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 4 - Y 0]).det := by
  gprep; gclose

theorem kconv3_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) :
    0 ≤ (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det := by
  gprep; gclose

def yK02 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 6, Y 4]

theorem yK02_0 (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y 0 = Y 0 := rfl
theorem yK02_0p (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (0 + 1) = Y 2 := rfl
theorem yK02_0q (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (0 + 2) = Y 6 := rfl
theorem yK02_1 (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y 1 = Y 2 := rfl
theorem yK02_1p (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (1 + 1) = Y 6 := rfl
theorem yK02_1q (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (1 + 2) = Y 4 := rfl
theorem yK02_2 (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y 2 = Y 6 := rfl
theorem yK02_2p (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (2 + 1) = Y 4 := rfl
theorem yK02_2q (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (2 + 2) = Y 0 := rfl
theorem yK02_3 (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y 3 = Y 4 := rfl
theorem yK02_3p (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (3 + 1) = Y 0 := rfl
theorem yK02_3q (Y : Fin 7 → Fin 3 → ℝ) : yK02 Y (3 + 2) = Y 2 := rfl

theorem k02_closure_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) (hw0 : Y 4 0 < Y 3 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yK02 Y)) ∧
    (rhoK02 Y) ∈ closure (cellSet (Finset.univ.image Y) (yK02 Y)) := by
  refine mem_closure_cellSet_dir (d := (Y 2 - Y 0) + (Y 6 - Y 4)) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc4 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi; exact absurd rfl hvi
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell021_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell023_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell024_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inr (kcell025_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell026_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell260_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell261_215 H hs1 hu hm52 hw0)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi; exact absurd rfl hvi
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell263_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell264_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell265_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell640_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell641_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell642_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inr (kcell643_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell645_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi; exact absurd rfl hvi
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell401_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell402_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell403_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hvi; exact absurd rfl hvi
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell405_215 H hs1 hu hm52)
  · simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact Or.inl (kcell406_215 H hs1 hu hm52)

theorem k02_inj_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yK02 Y) := by
  have hne := ne_all H
  intro a b hab
  have ha := zc4 a
  have hb := zc4 b
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q] at hab; exact absurd hab (hne _ _ (by decide)))

theorem k02_mem_215 {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, (yK02 Y) i ∈ Finset.univ.image Y := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem k02_sigma_215 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) (hw0 : Y 4 0 < Y 3 0) :
    (Y 4 - Y 0) ∈ closure (convSet (yK02 Y)) := by
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := k02_closure_215 H hs1 hu hm52 hw0
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (k02_inj_215 H) k02_mem_215 hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact kconv0_215 H hs1 hu hm52
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact kconv1_215 H hs1 hu hm52
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact kconv2_215 H hs1 hu hm52
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]; exact kconv3_215 H hs1 hu hm52

/-- `K02` row (cycle `0 2 6 4`, ray `rhoK02 = cons 025 x cons 643`, generator `x4 - x0`):
`0 <= <(E^T E)(Y4 - Y0), rhoK02>` under `not IsRupert`.  Validity: `s < 1` and `det[Y2-Y0,Y5-Y0,Y3-Y6] < 0`. -/
theorem k02_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : s < 1) (hu : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0) (hm52 : mK Y 5 < mK Y 2) (hw0 : Y 4 0 < Y 3 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 0)) ⬝ᵥ rhoK02 Y := by
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE _
    (k02_inj_215 H) (Finset.univ.image Y) k02_mem_215 ((k02_closure_215 H hs1 hu hm52 hw0).2) (k02_sigma_215 H hs1 hu hm52 hw0) hlt)

/-- Satisfiability: one explicit instance of `Facts` together with all four validity hypotheses. -/
theorem k02_instance_215 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧ s < 1 ∧
      (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det < 0 ∧ mK Y 5 < mK Y 2 ∧ Y 4 0 < Y 3 0 := by
  refine ⟨![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![41/40, 299/100, 293/200], ![9/10, 23/20, 3/2],
    ![21/20, 17/20, 1/20], ![0, 0, 1]], 9/10, 23/10, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Matrix.det_fin_three]
  · norm_num
  · norm_num [Matrix.det_fin_three]
  · norm_num [mK, Matrix.det_fin_three]
  · norm_num

end Minimality.SeamRowK02
