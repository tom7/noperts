module

public import Minimality.ResidueRows

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell
namespace Minimality.T24.ResidueRows

theorem rho_4_6_1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0 := by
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
  linarith [mul_pos (neg_pos.mpr b2) hT, mul_nonneg p40.le hg1, mul_pos (neg_pos.mpr b1) d4]

theorem rho_4_6_5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0 := by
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
  linarith [mul_pos ht hT, e2, mul_nonneg hst.le hg1]

theorem depthZ40' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hc2 : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det ≤ 0)
    (hc3 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det ≤ 0)
    (hQ : StrictQ (frameY x 1 0 2 6)) (hS : StrictS (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 0, x 3 - x 2⟫ := by
  have H := facts_of_fac F hs ht hx3
  have hg : 0 ≤ -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det := g1_det_nonneg F hg1
  exact depthZ40 F hs ht hx3 hg1 hc2 hc3 (rho_4_6_1 H hg) (rho_4_6_5 H hg) hQ hS

end Minimality.T24.ResidueRows
