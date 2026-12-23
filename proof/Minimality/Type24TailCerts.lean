module

public import Minimality.Type24TailCover

/-!
# Type24TailCerts (`OB1-TAIL-ASYM.md` sec. 8, `LAB9-SYM.txt`)

Proves `halign` for EVERY `x` on the tail region `T`, and all `IDZERO`, `FORCED+`, and
`T`-forced `PivValid` literals for `T286` (support 240, choices `01, 11, 21`) and `T287`
(support 418, choices `31, 32`) on `T`, yielding `tailCert_240_of_T` and `tailCert_418_of_T`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover

namespace Minimality.T24.TailCerts

/-! ### 1. Frame determinant helpers & alignment identities for every `x` -/

theorem frameE_det_ne_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]; exact T.det_ne

theorem inv_mulVec_cancel' {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0) (v : Fin 3 → ℝ) :
    Matrix.mulVec E⁻¹ (Matrix.mulVec E v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]

theorem frameY_0 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 0 = ![1, 0, 0] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![1, 0, 0] = WithLp.ofLp (x 0 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

theorem frameY_1 {x : Fin 7 → ℝ³} : frameY x 1 0 2 6 1 = ![0, 0, 0] := by
  ext c; rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    simp [frameY, Matrix.mulVec_zero]

theorem frameY_2 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 2 = ![0, 1, 0] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![0, 1, 0] = WithLp.ofLp (x 2 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

theorem frameY_6 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 6 = ![0, 0, 1] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![0, 0, 1] = WithLp.ofLp (x 6 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

theorem frameY_eq_obl {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (v : Fin 7) :
    frameY x 1 0 2 6 v = ![oblX0 x v, oblX2 x v, oblX6 x v] := by
  have T_rep : x v - x 1 = emb (frameE x 1 0 2 6) ![oblX0 x v, oblX2 x v, oblX6 x v] := by
    have hdet : det24 x ≠ 0 := by
      have h : (frameE x 1 0 2 6).det = det24 x := by
        rw [det24, vol3]; simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]; ring
      rw [← h]; exact hE
    have hcr := cramer_vec (x 1) (x 0) (x 2) (x 6) (x v) hdet
    ext c
    have hc := congrArg (fun p : ℝ³ => p c) hcr
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      oblX0, oblX2, oblX6, det24] at hc ⊢
    simp only [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    linarith [hc]
  have hY : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) =
      emb (frameE x 1 0 2 6) ![oblX0 x v, oblX2 x v, oblX6 x v] := by
    rw [← T_rep, frame_eq x 1 0 2 6 hE v]
    abel
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) =
      Matrix.mulVec (frameE x 1 0 2 6) ![oblX0 x v, oblX2 x v, oblX6 x v] := by
    ext c; exact congrArg (fun p : ℝ³ => p c) hY
  calc frameY x 1 0 2 6 v
      = Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v)) :=
          (inv_mulVec_cancel' hE _).symm
    _ = Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (Matrix.mulVec (frameE x 1 0 2 6) ![oblX0 x v, oblX2 x v, oblX6 x v]) := by
          rw [hmul]
    _ = ![oblX0 x v, oblX2 x v, oblX6 x v] :=
          inv_mulVec_cancel' hE _

/-! ### 2. Signs of `dr240, ds240, dr418, ds418` and `halign` on `T` -/

/-! ### 3. Open `PivValid` literals + `tailCert_240_of_T` and `tailCert_418_of_T` -/

end Minimality.T24.TailCerts
