/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TMH3
public import Minimality.Sym24Transport
public import Minimality.M4Sym24

@[expose] public section

/-!
# Type 24 `T \ H`: the `pi24` mirror of the square family (`Type24TMH3B`)

`tmhSq_isRupert_B`: the `Phi_B < 0` half, by applying `tmhSq_isRupert` to `x ∘ pi24` and transporting.
`tmh_cover`: `Phi_A < 0 ∨ Phi_B < 0` gives Rupert.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.T24.TMH3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.TailHinge Minimality.T24.TailCerts Minimality.T24.Sym

theorem phiA_mirror (Y : Fin 7 → Fin 3 → ℝ) :
    PhiA (fun i a => Y (pi24 i) (![0, 2, 1] a)) = PhiB Y := by
  simp only [PhiA, PhiB, Matrix.det_fin_three, Matrix.of_apply, pi24, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  simp [Equiv.coe_fn_mk]
  ring

theorem tmhSq_isRupert_B {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hPB : PhiB (frameY x 1 0 2 6) < 0) : IsRupert (univ.image x) := by
  have hE : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  let x' : Fin 7 → ℝ³ := x ∘ pi24
  let swap : Fin 3 → Fin 3 := ![0, 2, 1]
  have hE' : frameE x' 1 0 2 6 = (frameE x 1 0 2 6).submatrix id swap := by
    ext i j
    fin_cases j <;> simp [frameE, x', pi24, swap]
  have hdet' : (frameE x' 1 0 2 6).det ≠ 0 := by
    have hdet_eq : (frameE x' 1 0 2 6).det = -(frameE x 1 0 2 6).det := by
      rw [hE']
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, swap,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet_eq]
    exact neg_ne_zero.mpr hE
  let y : Fin 7 → Fin 3 → ℝ := frameY x 1 0 2 6
  let y' : Fin 7 → Fin 3 → ℝ := fun i a => y (pi24 i) (swap a)
  have hY' : frameY x' 1 0 2 6 = y' := by
    have hEinv : ∀ i, Matrix.mulVec (frameE x' 1 0 2 6) (y' i) = (x' i - x' 1).ofLp := by
      intro i
      have hi : Matrix.mulVec (frameE x 1 0 2 6) (y (pi24 i)) = (x (pi24 i) - x 1).ofLp := by
        have hfy : frameY x 1 0 2 6 (pi24 i) =
            Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x (pi24 i) - x 1).ofLp := rfl
        rw [show y (pi24 i) = frameY x 1 0 2 6 (pi24 i) from rfl, hfy, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
      ext r
      have hr := congr_fun hi r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr ⊢
      rw [hE']
      simp only [x', y', swap, Function.comp_apply, Matrix.submatrix_apply, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply] at hr ⊢
      rw [show pi24 1 = 1 from rfl]
      linarith
    ext i a
    have hmul := congr_arg (Matrix.mulVec (frameE x' 1 0 2 6)⁻¹) (hEinv i)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec] at hmul
    have hfy : frameY x' 1 0 2 6 i = Matrix.mulVec (frameE x' 1 0 2 6)⁻¹ (x' i - x' 1).ofLp := rfl
    rw [hfy, ← hmul]
  have hG' : ∀ a b, frameGram x' 1 0 2 6 a b = frameGram x 1 0 2 6 (swap a) (swap b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [frameGram, x', pi24, swap]
  have hPA : PhiA (frameY x' 1 0 2 6) < 0 := by
    rw [hY']
    have h := phiA_mirror y
    have h2 : PhiA y' = PhiB y := h
    rw [h2]; exact hPB
  have hGo' : ∀ a b : Fin 3, a ≠ b → frameGram x' 1 0 2 6 a b ≤ 0 := by
    intro a b hab
    rw [hG']
    exact hGo _ _ (by fin_cases a <;> fin_cases b <;> simp_all [swap])
  have hx3' : x' 3 - x' 0 = t • (x' 4 - x' 0) + s • (x' 5 - x' 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3, add_comm]
  exact isRupert_of_comp_pi24 (tmhSq_isRupert (s := t) (t := s) (sym24 F)
    ((cbarIn_comp_pi24 x).2 hC) hGo' ht hs hx3' hg5 hg6 hg1 hg3 hg56 hg13 hPA)

/-- `Phi_A < 0` or `Phi_B < 0` on `T` gives Rupert. -/
theorem tmh_cover {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hP : PhiA (frameY x 1 0 2 6) < 0 ∨ PhiB (frameY x 1 0 2 6) < 0) :
    IsRupert (univ.image x) := by
  rcases hP with h | h
  · exact tmhSq_isRupert F hC hGo hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 h
  · exact tmhSq_isRupert_B F hC hGo hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 h

end Minimality.T24.TMH3
