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

def dr240 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 6]).det

def ds240 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det

def dr418 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 5 - Y 2]).det

def ds418 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 0]).det

theorem rho240_eq_smul (Y : Fin 7 → Fin 3 → ℝ) :
    rho240 Y = dr240 Y • (Y 6 - Y 3) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho240, dr240, cross3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]; ring)

private theorem zmod5_add1' :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2' :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem c04625_eval :
    c04625 0 = 0 ∧ c04625 1 = 4 ∧ c04625 2 = 6 ∧ c04625 3 = 2 ∧ c04625 4 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sig240_eq_smul (Y : Fin 7 → Fin 3 → ℝ) :
    sig240 Y = ds240 Y • (Y 4 - Y 0) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig240, nu04625, c04625, zmod5_add1', zmod5_add2', ds240, cross3,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)

theorem rho418_eq_smul (Y : Fin 7 → Fin 3 → ℝ) :
    rho418 Y = (-dr418 Y) • (Y 3 - Y 2) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [rho418, dr418, cross3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]; ring)

theorem sig418_eq_smul (Y : Fin 7 → Fin 3 → ℝ) :
    sig418 Y = ds418 Y • (Y 5 - Y 0) := by
  ext c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    (simp only [sig418, nu04625, c04625, zmod5_add1', zmod5_add2', ds418, cross3,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring)

theorem align240_id (x : Fin 7 → ℝ³) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    pivC (rho240 Y) (sig240 Y) a b +
      (-(dr240 Y * ds240 Y)) * (rowL2_note x 1 0 2 6 1 0 a b - rowL2_note x 1 0 2 6 0 0 a b) = 0 := by
  intro Y
  rw [rho240_eq_smul Y, sig240_eq_smul Y]
  simp only [pivC, rowL2_note, rowsL2_lex, symOuter, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem align418_id (x : Fin 7 → ℝ³) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    pivC (rho418 Y) (sig418 Y) a b +
      (-(dr418 Y * ds418 Y)) * (rowL1_note x 1 0 2 6 3 0 a b - rowL1_note x 1 0 2 6 0 0 a b) = 0 := by
  intro Y
  rw [rho418_eq_smul Y, sig418_eq_smul Y]
  simp only [pivC, rowL1_note, rowsL1_lex, symOuter, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val]
  ring

private theorem det_linear_cramer (l0 l1 l2 : ℝ) (v1 v2 vw vab : Fin 3 → ℝ)
    (h1 : l0 * v1 0 + l1 * v1 1 + l2 * v1 2 = 0)
    (h2 : l0 * v2 0 + l1 * v2 1 + l2 * v2 2 = 0) :
    (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det =
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det := by
  have hid :
      (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det -
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det =
      (l0 * v1 0 + l1 * v1 1 + l2 * v1 2) * (Matrix.of ![v2, vw, vab]).det -
      (l0 * v2 0 + l1 * v2 1 + l2 * v2 2) * (Matrix.of ![v1, vw, vab]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, h2, zero_mul, zero_mul, sub_self] at hid
  linarith

private theorem face_inner_det_eq {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (Fc : Face16 x S)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ S) (hj2 : j2 ∈ S) (hj3 : j3 ∈ S) :
    ⟪Fc.N, x a - x b⟫ *
        (Matrix.of ![frameY x 1 0 2 6 j2 - frameY x 1 0 2 6 j1,
          frameY x 1 0 2 6 j3 - frameY x 1 0 2 6 j1,
          frameY x 1 0 2 6 w - frameY x 1 0 2 6 j1]).det =
      Fc.f (x w) *
        (Matrix.of ![frameY x 1 0 2 6 j2 - frameY x 1 0 2 6 j1,
          frameY x 1 0 2 6 j3 - frameY x 1 0 2 6 j1,
          frameY x 1 0 2 6 a - frameY x 1 0 2 6 b]).det := by
  let E := frameE x 1 0 2 6
  let Y := frameY x 1 0 2 6
  have hsub : ∀ i j : Fin 7, x i - x j = emb E (Y i - Y j) := fun i j => by
    rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
    simp only [Y, emb, Matrix.mulVec_sub, WithLp.toLp_sub]
    abel
  let L : (Fin 3 → ℝ) → ℝ := fun u => ⟪Fc.N, emb E u⟫
  let l0 := L (Pi.single 0 1)
  let l1 := L (Pi.single 1 1)
  let l2 := L (Pi.single 2 1)
  have hL : ∀ u : Fin 3 → ℝ, L u = l0 * u 0 + l1 * u 1 + l2 * u 2 := by
    intro u
    have hu : u = u 0 • Pi.single 0 (1 : ℝ) + u 1 • Pi.single 1 (1 : ℝ) +
        u 2 • Pi.single 2 (1 : ℝ) := by
      ext c; fin_cases c <;> simp
    have hemb : ∀ (r : ℝ) (v : Fin 3 → ℝ), emb E (r • v) = r • emb E v := fun r v => by
      simp [emb, Matrix.mulVec_smul]
    have hemb_add : ∀ v1 v2 : Fin 3 → ℝ, emb E (v1 + v2) = emb E v1 + emb E v2 := fun v1 v2 => by
      simp [emb, Matrix.mulVec_add]
    conv_lhs => rw [hu]
    simp only [L, hemb_add, hemb, inner_add_right, inner_smul_right, l0, l1, l2]
    ring
  have hL_diff : ∀ i j : Fin 7, ⟪Fc.N, x i - x j⟫ = L (Y i - Y j) := fun i j => by
    simp only [L, ← hsub i j]
  have hf1 : Fc.f (x j1) = 0 := Fc.zero j1 hj1
  have hf2 : Fc.f (x j2) = 0 := Fc.zero j2 hj2
  have hf3 : Fc.f (x j3) = 0 := Fc.zero j3 hj3
  have h1 : l0 * (Y j2 - Y j1) 0 + l1 * (Y j2 - Y j1) 1 + l2 * (Y j2 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, ← Fc.hN, hf2, hf1, sub_self]
  have h2 : l0 * (Y j3 - Y j1) 0 + l1 * (Y j3 - Y j1) 1 + l2 * (Y j3 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, ← Fc.hN, hf3, hf1, sub_self]
  have hcr := det_linear_cramer l0 l1 l2 (Y j2 - Y j1) (Y j3 - Y j1) (Y w - Y j1) (Y a - Y b) h1 h2
  rw [← hL, ← hL, ← hL_diff, ← hL_diff, ← Fc.hN (x w) (x j1), hf1, sub_zero] at hcr
  exact hcr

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

private theorem b4_c5_lt_c4_b5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5 := by
  have T := type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hω4 : 0 < omega4 x := hC.2.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have eq4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by have := T.eq4; linarith
  have eq5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by have := T.eq5; linarith
  have lt2_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have := T.lt025 (v := 4) (by decide); linarith
  have lt4_5 : oblX0 x 5 + oblX6 x 5 - omega4 x * oblX2 x 5 < 1 := by
    have := T.lt046 (v := 5) (by decide); linarith
  have h1 : (1 + omega4 x) * oblX2 x 4 < (1 + omega5 x) * oblX6 x 4 := by linarith
  have h2 : (1 + omega5 x) * oblX6 x 5 < (1 + omega4 x) * oblX2 x 5 := by linarith
  have hp1 : 0 < 1 + omega4 x := by linarith
  have hp2 : 0 < 1 + omega5 x := by linarith
  have hprod : ((1 + omega4 x) * oblX2 x 4) * ((1 + omega5 x) * oblX6 x 5) <
      ((1 + omega5 x) * oblX6 x 4) * ((1 + omega4 x) * oblX2 x 5) :=
    mul_lt_mul h1 h2.le (mul_pos hp2 hc5) (mul_pos hp2 hc4).le
  have hfact : (1 + omega4 x) * (1 + omega5 x) * (oblX2 x 4 * oblX6 x 5) <
      (1 + omega4 x) * (1 + omega5 x) * (oblX6 x 4 * oblX2 x 5) := by linarith
  exact lt_of_mul_lt_mul_left hfact (mul_pos hp1 hp2).le

/-! ### 2. Signs of `dr240, ds240, dr418, ds418` and `halign` on `T` -/

private theorem frameY_decomp {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
  intro Y
  have hemb : emb (frameE x 1 0 2 6) (Y 3 - Y 0) =
      emb (frameE x 1 0 2 6) (s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) := by
    have hsub : ∀ i j : Fin 7, emb (frameE x 1 0 2 6) (Y i - Y j) = x i - x j := fun i j => by
      rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
      simp only [Y, emb, Matrix.mulVec_sub, WithLp.toLp_sub]; abel
    simp only [emb, Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul]
    change emb (frameE x 1 0 2 6) (Y 3 - Y 0) =
      s • emb (frameE x 1 0 2 6) (Y 4 - Y 0) + t • emb (frameE x 1 0 2 6) (Y 5 - Y 0)
    rw [hsub 3 0, hsub 4 0, hsub 5 0, hx3]
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (Y 3 - Y 0) =
      Matrix.mulVec (frameE x 1 0 2 6) (s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) := by
    ext c; exact congrArg (fun p : ℝ³ => p c) hemb
  calc Y 3 - Y 0
      = Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (Matrix.mulVec (frameE x 1 0 2 6) (Y 3 - Y 0)) :=
          (inv_mulVec_cancel' hE _).symm
    _ = Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (Matrix.mulVec (frameE x 1 0 2 6) (s • (Y 4 - Y 0) + t • (Y 5 - Y 0))) := by
          rw [hmul]
    _ = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) :=
          inv_mulVec_cancel' hE _

private theorem det_AB_x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h10 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 4, frameY_eq_obl hE 5, frameY_0 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    have := b4_c5_lt_c4_b5 F hC
    linarith
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 3 0 4 5 1 6 0 (by decide) (by decide) (by decide)
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf60 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  nlinarith

private theorem det_346_0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {t : ℝ} (ht : 0 < t) {s : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hY3 := frameY_decomp hE hx3
  have h3 : Y 3 = Y 0 + s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
    calc Y 3 = (Y 3 - Y 0) + Y 0 := by abel
      _ = _ := by rw [hY3]; abel
  have hdet : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
      t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  exact mul_pos ht (det_AB_x0_pos F hC)

theorem det_346_w_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (w : Fin 7) (hw : w ∉ s0x_S24 8) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y w - Y 4]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h0 := det_346_0_pos F hC ht hx3
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 w 4 (by decide) (by decide) (by decide)
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hfw : ⟪F.N 8, x w - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero]; exact F.neg 8 w hw
  nlinarith

theorem dr240_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < dr240 (frameY x 1 0 2 6) := by
  have h2 := det_346_w_pos F hC ht hx3 2 (by decide)
  have heq : dr240 (frameY x 1 0 2 6) =
      (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4,
        frameY x 1 0 2 6 2 - frameY x 1 0 2 6 4]).det := by
    simp only [dr240, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; exact h2

theorem det_046_w_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (w : Fin 7) (hw : w ∉ s0x_S24 4) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det < 0 := by
  intro Y
  have T := type24OfFac F
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -oblX2 x 4 := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 4, frameY_6 hE, frameY_0 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 w 0 (by decide) (by decide) (by decide)
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hfw : ⟪F.N 4, x w - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero]; exact F.neg 4 w hw
  rw [h1] at hcr
  nlinarith

theorem ds240_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ds240 (frameY x 1 0 2 6) < 0 :=
  det_046_w_neg F 5 (by decide)

theorem det_236_w_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (w : Fin 7) (hw : w ∉ ({2, 3, 6} : Finset (Fin 7))) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y w - Y 6]).det := by
  intro Y
  have T := type24OfFac F
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 1 - Y 6]).det = oblX0 x 3 := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 3, frameY_2 hE, frameY_6 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hcr := face_inner_det_eq T.t236 hE 6 2 3 1 w 6 (by decide) (by decide) (by decide)
  have hf1 : T.t236.f (x 1) < 0 := T.t236.neg 1 (by decide)
  have hfw : ⟪T.t236.N, x w - x 6⟫ < 0 := by
    rw [← T.t236.hN, T.t236.zero 6 (by decide), sub_zero]; exact T.t236.neg w hw
  rw [h1] at hcr
  nlinarith

theorem dr418_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < dr418 (frameY x 1 0 2 6) := by
  have h5 := det_236_w_pos F 5 (by decide)
  have heq : dr418 (frameY x 1 0 2 6) =
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6]).det := by
    simp only [dr418, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; exact h5

theorem det_025_w_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (w : Fin 7) (hw : w ∉ s0x_S24 2) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y w - Y 2]).det < 0 := by
  intro Y
  have T := type24OfFac F
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det = -oblX6 x 5 := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 5, frameY_0 hE, frameY_2 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 w 2 (by decide) (by decide) (by decide)
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hfw : ⟪F.N 2, x w - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero]; exact F.neg 2 w hw
  rw [h1] at hcr
  nlinarith

theorem ds418_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ds418 (frameY x 1 0 2 6) < 0 := by
  have h4 := det_025_w_neg F 4 (by decide)
  have heq : ds418 (frameY x 1 0 2 6) =
      (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2]).det := by
    simp only [ds418, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; exact h4

/-- **`halign` for `T286` (support 240) at EVERY `x` on `T`:** -/
theorem halign_240_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6)) a b +
        c * (rowL2_note x 1 0 2 6 1 0 a b - rowL2_note x 1 0 2 6 0 0 a b) = 0 :=
  ⟨-(dr240 (frameY x 1 0 2 6) * ds240 (frameY x 1 0 2 6)),
    neg_pos.mpr (mul_neg_of_pos_of_neg (dr240_pos F hC ht hx3) (ds240_neg F)),
    fun a b => align240_id x a b⟩

/-- **`halign` for `T287` (support 418) at EVERY `x` on `T`:** -/
theorem halign_418_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : Fin 3,
      pivC (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6)) a b +
        c * (rowL1_note x 1 0 2 6 3 0 a b - rowL1_note x 1 0 2 6 0 0 a b) = 0 :=
  ⟨-(dr418 (frameY x 1 0 2 6) * ds418 (frameY x 1 0 2 6)),
    neg_pos.mpr (mul_neg_of_pos_of_neg (dr418_pos F) (ds418_neg F)),
    fun a b => align418_id x a b⟩

/-! ### 3. Open `PivValid` literals + `tailCert_240_of_T` and `tailCert_418_of_T` -/

/-- Remaining open `PivValid` literals for `T286` (`S240`: `04625|46v3x62v3+|+n0x+n4`) on `T`:
the 9 `SAMP` `ρ`-literals (`r04v1, r04v2, r04v5, r25v1, r25v4, r50v1, r50v3, r50v4, r50v6`),
`CUT E` (`g2(625)`), and the strict witness `(q0, s0)` obligations. -/
def S240Open (Y : Fin 7 → Fin 3 → ℝ) (q0 s0 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho240 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho240 Y]).det ∧
  0 ≤ RimCell.omega (sig240 Y) (Y 2 - Y 6) (Y 5 - Y 6) ∧
  (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c04625 i → w ≠ c04625 (i + 1) →
    0 < (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), q0]).det) ∧
  (∀ i : ZMod 5, 0 < RimCell.omega s0 (Y (c04625 (i + 1)) - Y (c04625 i))
    (Y (c04625 (i + 2)) - Y (c04625 i)))

/-- Remaining open `PivValid` literals for `T287` (`S418`: `04625|62v3x25v3+|+n3x-n4`) on `T`:
the 9 `SAMP` `ρ`-literals (`r04v1, r04v2, r04v3, r04v5, r46v1, r46v5, r50v1, r50v4, r50v6`),
`CUT F` (`g1(462)`), and the strict witness `(q0, s0)` obligations. -/
def S418Open (Y : Fin 7 → Fin 3 → ℝ) (q0 s0 : Fin 3 → ℝ) : Prop :=
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho418 Y]).det ∧
  0 ≤ (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho418 Y]).det ∧
  0 ≤ RimCell.omega (sig418 Y) (Y 6 - Y 4) (Y 2 - Y 4) ∧
  (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c04625 i → w ≠ c04625 (i + 1) →
    0 < (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), q0]).det) ∧
  (∀ i : ZMod 5, 0 < RimCell.omega s0 (Y (c04625 (i + 1)) - Y (c04625 i))
    (Y (c04625 (i + 2)) - Y (c04625 i)))

private theorem zc5' (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem det_235_6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 6 2 5 3 6 0 2 (by decide) (by decide) (by decide)
  --Wait: use `det_236_w_pos F 5`: `det(Y 2 - Y 6, Y 3 - Y 6, Y 5 - Y 6) > 0`, which equals `det(Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2)`!
  have h5 := det_236_w_pos F 5 (by decide)
  have heq : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det =
      (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 5 - Y 6]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; exact h5

private theorem det_235_6_3_nonneg_of_g5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det := by
  intro Y
  have T := type24OfFac F
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det = -oblX6 x 5 := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 5, frameY_0 hE, frameY_2 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 6 3 (by decide) (by decide) (by decide)
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h63 : 0 ≤ ⟪F.N 2, x 6 - x 3⟫ := by rw [F.inner_sub]; linarith
  rw [h1] at hcr
  nlinarith

theorem pivValid_240_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (q0 s0 : Fin 3 → ℝ) (hopen : S240Open (frameY x 1 0 2 6) q0 s0) :
    PivValid (frameY x 1 0 2 6) c04625
      (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6)) q0 s0 := by
  let Y := frameY x 1 0 2 6
  have hdr := dr240_pos F hC ht hx3
  have hds := ds240_neg F
  have hdet_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      (Matrix.of ![u, v, k • w]).det = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  have hom_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      RimCell.omega (k • w) u v = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  rcases hopen with ⟨hr01, hr02, hr05, hr21, hr24, hr51, hr53, hr54, hr56, hg2, hq0, hs0⟩
  refine ⟨?_, hq0, ?_, hs0⟩
  · intro i w hwi hwi1
    rcases zc5' i with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1', c04625_eval] at hwi hwi1 ⊢
    all_goals try exact absurd rfl hwi
    all_goals try exact absurd rfl hwi1
    all_goals try with_reducible exact hr01
    all_goals try with_reducible exact hr02
    all_goals try with_reducible exact hr05
    all_goals try with_reducible exact hr21
    all_goals try with_reducible exact hr24
    all_goals try with_reducible exact hr51
    all_goals try with_reducible exact hr53
    all_goals try with_reducible exact hr54
    all_goals try with_reducible exact hr56
    · -- i=0, w=3 (r04v3)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 3]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (neg_nonneg.mpr (det_046_w_neg F 3 (by decide)).le)
    · -- i=0, w=6 (r04v6)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 6 - Y 3]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (neg_nonneg.mpr (det_046_w_neg F 3 (by decide)).le)
    · -- i=1, w=0 (r46v0)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det =
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_346_0_pos F hC ht hx3).le
    · -- i=1, w=1 (r46v1)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det =
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 1 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_346_w_pos F hC ht hx3 1 (by decide)).le
    · -- i=1, w=2 (r46v2)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det =
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_346_w_pos F hC ht hx3 2 (by decide)).le
    · -- i=1, w=3 (r46v3, IDZERO)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 6 - Y 3]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=1, w=5 (r46v5)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det =
          (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 5 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_346_w_pos F hC ht hx3 5 (by decide)).le
    · -- i=2, w=0 (r62v0)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_236_w_pos F 0 (by decide)).le
    · -- i=2, w=1 (r62v1)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 1 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_236_w_pos F 1 (by decide)).le
    · -- i=2, w=3 (r62v3, IDZERO)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 6 - Y 3]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=2, w=4 (r62v4)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_236_w_pos F 4 (by decide)).le
    · -- i=2, w=5 (r62v5)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 5 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_236_w_pos F 5 (by decide)).le
    · -- i=3, w=0 (r25v0, T from hg5)
      rw [rho240_eq_smul Y, hdet_smul]
      exact mul_nonneg hdr.le (det_235_6_3_nonneg_of_g5 F hg5)
    · -- i=3, w=3 (r25v3)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 3]).det =
          (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_235_6_pos F).le
    · -- i=3, w=6 (r25v6)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 6 - Y 3]).det =
          (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_235_6_pos F).le
    · -- i=4, w=2 (r50v2, T from hg5)
      rw [rho240_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 6 - Y 3]).det =
          (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg hdr.le (det_235_6_3_nonneg_of_g5 F hg5)
  · intro i
    rcases zc5' i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1', zmod5_add2', c04625_eval]
    · -- i=0: g0(046), IDZERO
      rw [sig240_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=1: g1(462), FORCED+
      rw [sig240_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos hds.le (det_046_w_neg F 2 (by decide)).le
    · exact hg2
    · -- i=3: g3(250), FORCED+
      rw [sig240_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 0]).det = ds418 Y := rfl
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos hds.le (ds418_neg F).le
    · -- i=4: g4(504), IDZERO
      rw [sig240_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 0]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]

private theorem det_046_3_2_nonneg_of_g1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  intro Y
  have T := type24OfFac F
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -oblX2 x 4 := by
    dsimp only [Y]
    rw [frameY_eq_obl hE 4, frameY_6 hE, frameY_0 hE, frameY_1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 3 2 (by decide) (by decide) (by decide)
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h32 : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  rw [h1] at hcr
  nlinarith

theorem pivValid_418_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (q0 s0 : Fin 3 → ℝ) (hopen : S418Open (frameY x 1 0 2 6) q0 s0) :
    PivValid (frameY x 1 0 2 6) c04625
      (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6)) q0 s0 := by
  let Y := frameY x 1 0 2 6
  have hdr := dr418_pos F
  have hds := ds418_neg F
  have hdet_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      (Matrix.of ![u, v, k • w]).det = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  have hom_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      RimCell.omega (k • w) u v = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  rcases hopen with ⟨hr01, hr02, hr03, hr05, hr11, hr15, hr51, hr54, hr56, hg1', hq0, hs0⟩
  refine ⟨?_, hq0, ?_, hs0⟩
  · intro i w hwi hwi1
    rcases zc5' i with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1', c04625_eval] at hwi hwi1 ⊢
    all_goals try exact absurd rfl hwi
    all_goals try exact absurd rfl hwi1
    all_goals try with_reducible exact hr01
    all_goals try with_reducible exact hr02
    all_goals try with_reducible exact hr03
    all_goals try with_reducible exact hr05
    all_goals try with_reducible exact hr11
    all_goals try with_reducible exact hr15
    all_goals try with_reducible exact hr51
    all_goals try with_reducible exact hr54
    all_goals try with_reducible exact hr56
    · -- i=0, w=6 (r04v6, T from hg1)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := rfl
      have hneg := det_046_3_2_nonneg_of_g1 F hg1
      nlinarith
    · -- i=1, w=0 (r46v0, T from hg1)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 3 - Y 2]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hneg := det_046_3_2_nonneg_of_g1 F hg1
      nlinarith
    · -- i=1, w=2 (r46v2, FORCED+)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_346_w_pos F hC ht hx3 2 (by decide)
      nlinarith
    · -- i=1, w=3 (r46v3, FORCED+)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 4]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_346_w_pos F hC ht hx3 2 (by decide)
      nlinarith
    · -- i=2, w=0 (r62v0)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_236_w_pos F 0 (by decide)
      nlinarith
    · -- i=2, w=1 (r62v1)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 1 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_236_w_pos F 1 (by decide)
      nlinarith
    · -- i=2, w=3 (r62v3, IDZERO)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 3 - Y 2]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=2, w=4 (r62v4)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_236_w_pos F 4 (by decide)
      nlinarith
    · -- i=2, w=5 (r62v5)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 5 - Y 6]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have hpos := det_236_w_pos F 5 (by decide)
      nlinarith
    · -- i=3, w=0 (r25v0)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h235 : 0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        have hcr := facet_inner_det_eq F (frameE_det_ne_of_fac F) Y (fun _ => rfl) 6 2 5 3 6 0 2
          (by decide) (by decide) (by decide)
        -- Use `Y 6 - Y 2` from `det_235_6_pos`:
        have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
        have h02 : ⟪F.N 6, x 0 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 0 (by decide)
        have h6 := det_235_6_pos F
        nlinarith
      nlinarith
    · -- i=3, w=1 (r25v1)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 1 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h235 : 0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 1 - Y 2]).det := by
        have hcr := facet_inner_det_eq F (frameE_det_ne_of_fac F) Y (fun _ => rfl) 6 2 5 3 6 1 2
          (by decide) (by decide) (by decide)
        have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
        have h12 : ⟪F.N 6, x 1 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 1 (by decide)
        have h6 := det_235_6_pos F
        nlinarith
      nlinarith
    · -- i=3, w=3 (r25v3, IDZERO)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 3 - Y 2]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=3, w=4 (r25v4)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h235 : 0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 4 - Y 2]).det := by
        have hcr := facet_inner_det_eq F (frameE_det_ne_of_fac F) Y (fun _ => rfl) 6 2 5 3 6 4 2
          (by decide) (by decide) (by decide)
        have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
        have h42 : ⟪F.N 6, x 4 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 4 (by decide)
        have h6 := det_235_6_pos F
        nlinarith
      nlinarith
    · -- i=3, w=6 (r25v6)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h6 := det_235_6_pos F
      nlinarith
    · -- i=4, w=2 (r50v2)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h235 : 0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        have hcr := facet_inner_det_eq F (frameE_det_ne_of_fac F) Y (fun _ => rfl) 6 2 5 3 6 0 2
          (by decide) (by decide) (by decide)
        have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
        have h02 : ⟪F.N 6, x 0 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 0 (by decide)
        have h6 := det_235_6_pos F
        nlinarith
      nlinarith
    · -- i=4, w=3 (r50v3)
      rw [rho418_eq_smul Y, hdet_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      have h235 : 0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 0 - Y 2]).det := by
        have hcr := facet_inner_det_eq F (frameE_det_ne_of_fac F) Y (fun _ => rfl) 6 2 5 3 6 0 2
          (by decide) (by decide) (by decide)
        have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
        have h02 : ⟪F.N 6, x 0 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 0 (by decide)
        have h6 := det_235_6_pos F
        nlinarith
      nlinarith
  · intro i
    rcases zc5' i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1', zmod5_add2', c04625_eval]
    · -- i=0: g0(046), FORCED+
      rw [sig418_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det = ds240 Y := rfl
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos hds.le (ds240_neg F).le
    · exact hg1'
    · -- i=2: g2(625), FORCED+
      rw [sig418_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det =
          (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos hds.le (det_025_w_neg F 6 (by decide)).le
    · -- i=3: g3(250), IDZERO
      rw [sig418_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 5 - Y 0]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]
    · -- i=4: g4(504), IDZERO
      rw [sig418_eq_smul Y, hom_smul]
      have h0 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 5 - Y 0]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [h0, mul_zero]

/-- **Corollary `tailCert_240_of_T`:** discharges `TailCert x i 1` (note choices `01, 11, 21`)
using only the tail region `T` hypotheses, `S240Open`, and the `dd ≥ 1` tie fallback `htie`. -/
theorem tailCert_240_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (q0 s0 : Fin 3 → ℝ) (hopen : S240Open (frameY x 1 0 2 6) q0 s0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x))
    (i : Fin 4) : TailCert x i 1 :=
  tailCert_240 (EdgeViewLink.inj_of_fac24 F) i q0 s0
    (pivValid_240_of_T F hC ht hx3 hg5 q0 s0 hopen)
    (halign_240_of_T F hC ht hx3) htie

/-- **Corollary `tailCert_418_of_T`:** discharges `TailCert x 3 j` (note choices `31, 32`)
using only the tail region `T` hypotheses, `S418Open`, and the `dd ≥ 1` tie fallback `htie`. -/
theorem tailCert_418_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (q0 s0 : Fin 3 → ℝ) (hopen : S418Open (frameY x 1 0 2 6) q0 s0)
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) = 0 →
      IsRupert (univ.image x))
    (j : Fin 4) : TailCert x 3 j :=
  tailCert_418 (EdgeViewLink.inj_of_fac24 F) j q0 s0
    (pivValid_418_of_T F hC ht hx3 hg1 q0 s0 hopen)
    (halign_418_of_T F) htie

end Minimality.T24.TailCerts
