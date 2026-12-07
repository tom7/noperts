/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailCerts

@[expose] public section

/-!
# Empty-support tail certificates: Lemma A (`03, 13, 23, 33`) and Lemma C12 (`12`)

Implements `OB1-TAIL-CERTS.md` sec. 1, 2, 5:
- **Lemma A:** metric-free cone identity `(S3 - 1)(x2 - x5) = F236 (x2 - x0) + G5 (x6 - x2) + (S5 - 1)(x6 - x3)`,
  yielding `tailCert_j3_of_cone` and `tailCert_j3_of_T` for `TailCert x i 3` (`i : Fin 4`).
- **Lemma C12:** exact `Sym3` matrix identity `c12_matrix_id` with one rank-one square `|x3 - x1|^2`
  and one OB1 off-diagonal slack `-G12`, yielding `tailCert_12_of_signs`.
- **Sign proofs (`HT97 ADDENDUM`):** `tail_r_pos` (`0 < r` from `CbarIn.omega4 > 0`) and
  `tail_L_pos` (`0 < L` from `(IL)` using `c3_gt_one`, `s_ge_one`, `hg5`, `hg6`, and `S0xFac` facet `346`),
  making `tailCert_12_of_T` completely hypothesis-free on `T`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailEmpty

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts

/-! ### 1. Frame decomposition & `TailCert` helpers -/

theorem frameY_decomp {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (k : Fin 7) :
    let Y := frameY x 1 0 2 6
    x k - x 1 = Y k 0 • (x 0 - x 1) + Y k 1 • (x 2 - x 1) + Y k 2 • (x 6 - x 1) := by
  intro Y
  have heq := frame_eq x 1 0 2 6 hE k
  ext c
  have hc := congrArg (fun v : ℝ³ => v c) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, emb,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc ⊢
  linarith

private theorem level0_nonpos_of_not_lexPosL' {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg_of_lexPosL' {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem x3_ne_x6_of_c3_gt_one {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hc3 : 1 < oblX6 x 3) : x 6 ≠ x 3 := by
  intro heq
  have hY := congrArg (fun v => v 2) (frameY_eq_obl hE 3)
  have hY6 : frameY x 1 0 2 6 6 2 = 1 := by rw [frameY_6 hE]; simp
  have h63 : frameY x 1 0 2 6 6 2 = frameY x 1 0 2 6 3 2 := by
    simp only [frameY, heq]
  linarith [show oblX6 x 3 = frameY x 1 0 2 6 3 2 by
    simpa [Matrix.cons_val] using hY.symm]

/-! ### 2. Lemma A: `tailCert_j3_of_cone`, `lemA_cone`, and `tailCert_j3_of_T` -/

/-- Sum of frame coordinates `S_k = a_k + b_k + c_k`. -/
def skSum (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  Y k 0 + Y k 1 + Y k 2

/-- Coefficient `F_{236} = a_5 (b_3 + c_3 - 1) + a_3 (1 - b_5 - c_5)` in Lemma A. -/
def F236 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 0 * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * (1 - Y 5 1 - Y 5 2)

/-- Coefficient `G_5 = (c_3 - 1)(a_5 + b_5 - 1) - c_5 (a_3 + b_3)` in Lemma A. -/
def G5_coeff (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1)

/-- Frame-free cone certificate for `j = 3` (note choices `03, 13, 23, 33`):
any positive cone representation `x 2 - x 5 = l0 • (x 2 - x 0) + l2 • (x 6 - x 2) + w • (x 6 - x 3)`
with `0 ≤ l0, 0 ≤ l2, 0 < w` and `x 6 ≠ x 3` closes `TailCert x i 3` for every `i : Fin 4`
without OB1 or L1 hypotheses. -/
theorem tailCert_j3_of_cone {x : Fin 7 → ℝ³} (i : Fin 4) {l0 l2 w : ℝ}
    (h0 : 0 ≤ l0) (h2 : 0 ≤ l2) (hw : 0 < w) (hx63 : x 6 ≠ x 3)
    (hid : x 2 - x 5 = l0 • (x 2 - x 0) + l2 • (x 6 - x 2) + w • (x 6 - x 3)) :
    TailCert x i 3 := by
  intro hE _ _ hhold2 _ hfail2
  have hB0 : 0 ≤ ⟪x 2 - x 0, x 6 - x 3⟫ := by
    have h := level0_nonneg_of_lexPosL' (hhold2 0 (by decide))
    simp only [rowL2_note, rowsL2_lex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at h
    exact h
  have hB2 : 0 ≤ ⟪x 6 - x 2, x 6 - x 3⟫ := by
    have h := level0_nonneg_of_lexPosL' (hhold2 2 (by decide))
    simp only [rowL2_note, rowsL2_lex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at h
    exact h
  have hB3 : ⟪x 2 - x 5, x 6 - x 3⟫ ≤ 0 := by
    have h := level0_nonpos_of_not_lexPosL' hfail2
    simp only [rowL2_note, rowsL2_lex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at h
    exact h
  have hpair : ⟪x 2 - x 5, x 6 - x 3⟫ =
      l0 * ⟪x 2 - x 0, x 6 - x 3⟫ + l2 * ⟪x 6 - x 2, x 6 - x 3⟫ +
      w * ‖x 6 - x 3‖ ^ 2 := by
    rw [hid, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
  have hne : x 6 - x 3 ≠ 0 := sub_ne_zero.mpr hx63
  have hsq : 0 < ‖x 6 - x 3‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  nlinarith

/-- Exact Lemma A vector identity in frame coordinates `Y = frameY x 1 0 2 6`:
`(S3 - 1)(x 2 - x 5) = F236 (x 2 - x 0) + G5 (x 6 - x 2) + (S5 - 1)(x 6 - x 3)`. -/
theorem lemA_cone {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hS3 : 1 < skSum (frameY x 1 0 2 6) 3) :
    let Y := frameY x 1 0 2 6
    x 2 - x 5 = (F236 Y / (skSum Y 3 - 1)) • (x 2 - x 0) +
      (G5_coeff Y / (skSum Y 3 - 1)) • (x 6 - x 2) +
      ((skSum Y 5 - 1) / (skSum Y 3 - 1)) • (x 6 - x 3) := by
  intro Y
  have hd3 := frameY_decomp hE 3
  have hd5 := frameY_decomp hE 5
  have hne : skSum Y 3 - 1 ≠ 0 := sub_ne_zero.mpr hS3.ne'
  ext c
  have h3c := congrArg (fun v : ℝ³ => v c) hd3
  have h5c := congrArg (fun v : ℝ³ => v c) hd5
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h3c h5c ⊢
  have hx3 : x 3 c = x 1 c + Y 3 0 * (x 0 c - x 1 c) + Y 3 1 * (x 2 c - x 1 c) +
      Y 3 2 * (x 6 c - x 1 c) := by linarith
  have hx5 : x 5 c = x 1 c + Y 5 0 * (x 0 c - x 1 c) + Y 5 1 * (x 2 c - x 1 c) +
      Y 5 2 * (x 6 c - x 1 c) := by linarith
  rw [hx3, hx5]
  simp only [skSum, F236, G5_coeff] at hne ⊢
  field_simp [hne]
  ring

private theorem skSum3_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    1 < skSum (frameY x 1 0 2 6) 3 := by
  have hE := frameE_det_ne_of_fac F
  have hY := frameY_eq_obl hE 3
  have ha3 : 0 < oblX0 x 3 := (type24OfFac F).X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := (type24OfFac F).X2_pos (v := 3) (by decide)
  have hc3 : 1 < oblX6 x 3 := c3_gt_one F hC hg5
  have heq : skSum (frameY x 1 0 2 6) 3 = oblX0 x 3 + oblX2 x 3 + oblX6 x 3 := by
    simp only [skSum, hY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [heq]; linarith

private theorem skSum5_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    1 < skSum (frameY x 1 0 2 6) 5 := by
  have hE := frameE_det_ne_of_fac F
  have h6 := det_025_w_neg F 6 (by decide)
  have heq : skSum (frameY x 1 0 2 6) 5 - 1 =
      -(Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2]).det := by
    rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
    simp only [skSum, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  dsimp only at h6; linarith

private theorem F236_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < F236 (frameY x 1 0 2 6) := by
  have hE := frameE_det_ne_of_fac F
  have h5 := det_236_w_pos F 5 (by decide)
  have heq : F236 (frameY x 1 0 2 6) =
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6]).det := by
    rw [frameY_2 hE, frameY_6 hE]
    simp only [F236, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  dsimp only at h5; rw [heq]; exact h5

private theorem G5_coeff_nonneg_of_g5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    0 ≤ G5_coeff (frameY x 1 0 2 6) := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have h1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det = -Y 5 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < Y 5 2 := by
    have hY := congrArg (fun v => v 2) (frameY_eq_obl hE 5)
    simpa [Y, Matrix.cons_val] using (by rw [hY]; exact (type24OfFac F).X6_pos (v := 5) (by decide) :
      0 < frameY x 1 0 2 6 5 2)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 6 3
    (by decide) (by decide) (by decide)
  rw [F.inner_sub] at hcr
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h63 : 0 ≤ F.f 2 (x 6) - F.f 2 (x 3) := by linarith
  have heq : G5_coeff (frameY x 1 0 2 6) =
      (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
    simp only [G5_coeff, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; rw [h1] at hcr; nlinarith

/-- **Corollary `tailCert_j3_of_T`:** discharges `TailCert x i 3` (note choices `03, 13, 23, 33`)
on `T` (`S0xFac`, `CbarIn`, `hg5`). -/
theorem tailCert_j3_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (i : Fin 4) : TailCert x i 3 := by
  have hE := frameE_det_ne_of_fac F
  have hS3 := skSum3_gt_one F hC hg5
  have hS5 := skSum5_gt_one F
  have hF := F236_pos F
  have hG := G5_coeff_nonneg_of_g5 F hg5
  have hc3 : 1 < oblX6 x 3 := c3_gt_one F hC hg5
  have hx63 : x 6 ≠ x 3 := x3_ne_x6_of_c3_gt_one hE hc3
  have hS3_pos : 0 < skSum (frameY x 1 0 2 6) 3 - 1 := by linarith
  exact tailCert_j3_of_cone i
    (div_nonneg hF.le hS3_pos.le)
    (div_nonneg hG hS3_pos.le)
    (div_pos (by linarith) hS3_pos)
    hx63 (lemA_cone hE hS3)

/-! ### 3. Lemma C12: `c12_matrix_id`, `tailCert_12_of_signs`, `tail_r_pos`, `tail_L_pos`, `tailCert_12_of_T` -/

def c12_m (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 0 + Y 3 2
def c12_r (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 2 - 1
def c12_K' (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 1 * c12_r Y - Y 4 1 * c12_m Y
def c12_K (Y : Fin 7 → Fin 3 → ℝ) : ℝ := c12_K' Y + c12_r Y
def c12_L (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 * (Y 3 2 - 1) - Y 3 0 * (Y 4 2 - 1)
def c12_D (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (skSum Y 3 + 1) * (c12_m Y - 1)
def c12_DA (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  skSum Y 3 * c12_L Y + Y 4 0 * (c12_m Y - 1) + Y 3 0 * Y 4 1

noncomputable def E11 : Fin 3 → Fin 3 → ℝ := fun a b => if a = 1 ∧ b = 1 then 1 else 0
noncomputable def E12 : Fin 3 → Fin 3 → ℝ :=
  fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then (1 / 2 : ℝ) else 0

private theorem pairG_E11 (G : Fin 3 → Fin 3 → ℝ) : pairG G E11 = G 1 1 := by
  simp only [pairG, E11, Fin.sum_univ_three]
  norm_num

private theorem pairG_E12 (G : Fin 3 → Fin 3 → ℝ) (hsymm : ∀ a b, G a b = G b a) :
    pairG G E12 = G 1 2 := by
  simp only [pairG, E12, Fin.sum_univ_three]
  have h21 : G 2 1 = G 1 2 := hsymm 2 1
  norm_num [h21]; ring

/-- Exact `Sym3` matrix identity for Lemma C12 (choice `12`):
`D A1 + c3 K B2 - DA A0 - a3 K B0 - (m - 1)(S4 - 1) (Y 3)(Y 3)^T = (S3 K' + b4) E11 - (S3 - 1) K E12`. -/
theorem c12_matrix_id {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 3) :
    let Y := frameY x 1 0 2 6
    c12_D Y * rowsL1_lex x 1 0 2 6 2 0 a b +
      Y 3 2 * c12_K Y * rowsL2_lex x 1 0 2 6 3 0 a b -
      c12_DA Y * rowsL1_lex x 1 0 2 6 0 0 a b -
      Y 3 0 * c12_K Y * rowsL2_lex x 1 0 2 6 0 0 a b -
      (c12_m Y - 1) * (skSum Y 4 - 1) * symOuter (Y 3) (Y 3) a b =
    (skSum Y 3 * c12_K' Y + Y 4 1) * E11 a b -
      (skSum Y 3 - 1) * c12_K Y * E12 a b := by
  intro Y
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  simp only [rowsL1_lex, rowsL2_lex, symOuter, skSum, c12_m, c12_r, c12_K', c12_K, c12_L,
    c12_D, c12_DA, E11, E12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply]
  rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num; ring)

/-- Sign-fact discharge of `TailCert x 1 2` (note choice `12`). -/
theorem tailCert_12_of_signs {x : Fin 7 → ℝ³}
    (hD : 0 < c12_D (frameY x 1 0 2 6))
    (hK : 0 ≤ c12_K (frameY x 1 0 2 6))
    (hDA : 0 ≤ c12_DA (frameY x 1 0 2 6))
    (ha3 : 0 ≤ frameY x 1 0 2 6 3 0)
    (hc3 : 0 ≤ frameY x 1 0 2 6 3 2)
    (hE1 : 0 ≤ skSum (frameY x 1 0 2 6) 3 * c12_K' (frameY x 1 0 2 6) + frameY x 1 0 2 6 4 1)
    (hS3 : 1 ≤ skSum (frameY x 1 0 2 6) 3)
    (hS4 : 1 < skSum (frameY x 1 0 2 6) 4)
    (hm : 1 < c12_m (frameY x 1 0 2 6)) : TailCert x 1 2 := by
  intro hE hGo hhold1 hhold2 hfail1 hfail2
  let Y := frameY x 1 0 2 6
  let G := frameGram x 1 0 2 6
  have hA0 : 0 ≤ pairG G (rowsL1_lex x 1 0 2 6 0 0) :=
    level0_nonneg_of_lexPosL' (hhold1 0 (by decide))
  have hA1 : pairG G (rowsL1_lex x 1 0 2 6 2 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL' hfail1
  have hB0 : 0 ≤ pairG G (rowsL2_lex x 1 0 2 6 0 0) :=
    level0_nonneg_of_lexPosL' (hhold2 0 (by decide))
  have hB2 : pairG G (rowsL2_lex x 1 0 2 6 3 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL' hfail2
  have hid' :
      c12_D Y * pairG G (rowsL1_lex x 1 0 2 6 2 0) +
        Y 3 2 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 3 0) -
        c12_DA Y * pairG G (rowsL1_lex x 1 0 2 6 0 0) -
        Y 3 0 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 0 0) -
        (c12_m Y - 1) * (skSum Y 4 - 1) * pairG G (symOuter (Y 3) (Y 3)) =
      (skSum Y 3 * c12_K' Y + Y 4 1) * G 1 1 -
        (skSum Y 3 - 1) * c12_K Y * G 1 2 := by
    rw [← pairG_E11 G, ← pairG_E12 G (frameGram_symm x 1 0 2 6)]
    simp only [pairG, Fin.sum_univ_three]
    have h00 := c12_matrix_id hE 0 0; have h01 := c12_matrix_id hE 0 1; have h02 := c12_matrix_id hE 0 2
    have h10 := c12_matrix_id hE 1 0; have h11 := c12_matrix_id hE 1 1; have h12 := c12_matrix_id hE 1 2
    have h20 := c12_matrix_id hE 2 0; have h21 := c12_matrix_id hE 2 1; have h22 := c12_matrix_id hE 2 2
    dsimp only [Y] at h00 h01 h02 h10 h11 h12 h20 h21 h22 ⊢
    linear_combination G 0 0 * h00 + G 0 1 * h01 + G 0 2 * h02 +
      G 1 0 * h10 + G 1 1 * h11 + G 1 2 * h12 +
      G 2 0 * h20 + G 2 1 * h21 + G 2 2 * h22
  have hx31 : x 3 ≠ x 1 := by
    intro heq
    have hY3 : Y 3 = ![0, 0, 0] := by
      ext c; simp only [Y, frameY, heq, sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero,
        Pi.zero_apply]
      fin_cases c <;> simp
    have hm0 : c12_m Y = 0 := by simp [c12_m, hY3]
    linarith
  have hsq : 0 < pairG G (symOuter (Y 3) (Y 3)) := by
    have hsy : symOuter (Y 3) (Y 3) = symOuter (Y 3 - Y 1) (Y 3 - Y 1) := by
      have hY1 : Y 1 = ![0, 0, 0] := frameY_1
      ext a b; fin_cases a <;> fin_cases b <;> simp [symOuter, hY1]
    rw [hsy, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx31))
  have hG11 : 0 ≤ G 1 1 := by
    dsimp only [G, frameGram]
    exact real_inner_self_nonneg
  have hG12 : G 1 2 ≤ 0 := hGo 1 2 (by decide)
  have hlhs_le : c12_D Y * pairG G (rowsL1_lex x 1 0 2 6 2 0) +
      Y 3 2 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 3 0) -
      c12_DA Y * pairG G (rowsL1_lex x 1 0 2 6 0 0) -
      Y 3 0 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 0 0) ≤ 0 := by
    have h1 : c12_D Y * pairG G (rowsL1_lex x 1 0 2 6 2 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le hA1
    have h2 : Y 3 2 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 3 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc3 hK) hB2
    have h3 : 0 ≤ c12_DA Y * pairG G (rowsL1_lex x 1 0 2 6 0 0) :=
      mul_nonneg hDA hA0
    have h4 : 0 ≤ Y 3 0 * c12_K Y * pairG G (rowsL2_lex x 1 0 2 6 0 0) :=
      mul_nonneg (mul_nonneg ha3 hK) hB0
    linarith
  have hsq_term : 0 < (c12_m Y - 1) * (skSum Y 4 - 1) * pairG G (symOuter (Y 3) (Y 3)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hsq
  have hrhs_ge : 0 ≤ (skSum Y 3 * c12_K' Y + Y 4 1) * G 1 1 -
      (skSum Y 3 - 1) * c12_K Y * G 1 2 := by
    have h1 : 0 ≤ (skSum Y 3 * c12_K' Y + Y 4 1) * G 1 1 := mul_nonneg hE1 hG11
    have h2 : (skSum Y 3 - 1) * c12_K Y * G 1 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hK) hG12
    linarith
  linarith

/-- **`tail_r_pos` (`HT97 ADDENDUM`):** `r = a_4 + c_4 - 1 = ω_4 b_4 > 0` from `CbarIn` and `S0xFac`. -/
theorem tail_r_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < oblX0 x 4 + oblX6 x 4 - 1 := by
  have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hr : oblX0 x 4 + oblX6 x 4 - 1 = Minimality.omega4 x * oblX2 x 4 := by
    rw [Minimality.omega4, div_mul_cancel₀ _ hb4.ne']
  rw [hr]
  exact mul_pos hC.2.1 hb4

/-- **`tail_L_pos` (`HT97 ADDENDUM`):** `L = a_4 (c_3 - 1) - a_3 (c_4 - 1) > 0` on `T`
via identity `(IL)`: `t (S3 - 1) L = t (c3 - 1) d2 + a3 t G6 + a3 (s - 1) d0`. -/
theorem tail_L_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5)) :
    0 < oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1) := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hY3 := frameY_eq_obl hE 3
  have hY4 := frameY_eq_obl hE 4
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have h32 : Y 3 2 = oblX6 x 3 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY3
    linarith
  have ha3 : 0 < Y 3 0 := by
    have := (type24OfFac F).X0_pos (v := 3) (by decide)
    have h30 : Y 3 0 = oblX0 x 3 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY3
    linarith
  have hb3 : 0 < Y 3 1 := by
    have := (type24OfFac F).X2_pos (v := 3) (by decide)
    have h31 : Y 3 1 = oblX2 x 3 := by simpa [Matrix.cons_val_one] using congrArg (fun v => v 1) hY3
    linarith
  have hs1 : 1 ≤ s := s_ge_one F hC hs ht hx3 hg5 hg6
  -- Depth `d_p = det(Y 3 - Y 6, Y 4 - Y 6, Y p - Y 6)` = `-det(Y 4 - Y 3, Y 6 - Y 3, Y p - Y 3)`
  -- Positive for `p = 0, 2` and `G6 = d_2 - d_5 ≥ 0`:
  have hd_pos : ∀ w : Fin 7, w = 0 ∨ w = 2 →
      0 < (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y w - Y 6]).det := by
    intro w hw
    have h0_eq : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have hd0_pos : 0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
      rw [h0_eq]; linarith [det_046_w_neg F 3 (by decide)]
    have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 w 4
      (by decide) (by decide) (by decide)
    rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero] at hcr
    have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have hfw : F.f 8 (x w) < 0 := by rcases hw with rfl | rfl <;> exact F.neg 8 _ (by decide)
    have e0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
        (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have ew : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y w - Y 4]).det =
        (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y w - Y 6]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e0, ew] at hcr; nlinarith
  have hd0 := hd_pos 0 (Or.inl rfl)
  have hd2 := hd_pos 2 (Or.inr rfl)
  have hG6 : 0 ≤ (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det -
      (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 5 - Y 6]).det := by
    have h0_eq : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have hd0_pos : 0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
      rw [h0_eq]; linarith [det_046_w_neg F 3 (by decide)]
    have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 2 5
      (by decide) (by decide) (by decide)
    rw [F.inner_sub] at hcr
    have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have h25 : F.f 8 (x 2) - F.f 8 (x 5) ≤ 0 := by linarith
    have e0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
        (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have e25 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 5]).det =
        (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 5 - Y 6]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e0, e25] at hcr; nlinarith
  -- Frame decomposition of `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`:
  have hy3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
    ext c
    have h : WithLp.ofLp (x 3 - x 1) - WithLp.ofLp (x 0 - x 1) =
        s • (WithLp.ofLp (x 4 - x 1) - WithLp.ofLp (x 0 - x 1)) +
        t • (WithLp.ofLp (x 5 - x 1) - WithLp.ofLp (x 0 - x 1)) := by
      ext k
      have hk := congrArg (fun v : ℝ³ => v k) hx3
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.sub_apply, Pi.add_apply, PiLp.add_apply,
        Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      linarith
    have hmul := congrArg (fun v => Matrix.mulVec (frameE x 1 0 2 6)⁻¹ v c) h
    simpa only [Y, frameY, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmul
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have id_IL : t * (skSum Y 3 - 1) * c12_L Y =
      t * (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det +
      Y 3 0 * t * ((Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det -
        (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 5 - Y 6]).det) +
      Y 3 0 * (s - 1) * (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 0 - Y 6]).det := by
    dsimp only [skSum, c12_L]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]
    rw [Y0, Y2, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hterm1 : 0 < t * (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det :=
    mul_pos (mul_pos ht (by linarith)) hd2
  have hterm2 : 0 ≤ Y 3 0 * t * ((Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det -
      (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 5 - Y 6]).det) :=
    mul_nonneg (mul_nonneg ha3.le ht.le) hG6
  have hterm3 : 0 ≤ Y 3 0 * (s - 1) * (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 0 - Y 6]).det :=
    mul_nonneg (mul_nonneg ha3.le (by linarith)) hd0.le
  have hrhs_pos : 0 < t * (skSum Y 3 - 1) * c12_L Y := by linarith
  have hS3_pos : 0 < skSum Y 3 - 1 := by dsimp only [skSum]; linarith
  have hL_Y : 0 < c12_L Y := by nlinarith [mul_pos ht hS3_pos]
  have heq_L : oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1) = c12_L Y := by
    have h30 : Y 3 0 = oblX0 x 3 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY3
    have h32 : Y 3 2 = oblX6 x 3 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY3
    have h40 : Y 4 0 = oblX0 x 4 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY4
    have h42 : Y 4 2 = oblX6 x 4 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY4
    simp only [c12_L, h30, h32, h40, h42]
  rw [heq_L]; exact hL_Y

/-- **Corollary `tailCert_12_of_T`:** discharges `TailCert x 1 2` (note choice `12`)
hypothesis-free on `T` (`S0xFac`, `CbarIn`, Lemma-M decomposition, `hg1`, `hg5`, `hg6`). -/
theorem tailCert_12_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5)) : TailCert x 1 2 := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hY3 := frameY_eq_obl hE 3
  have hY4 := frameY_eq_obl hE 4
  have ha3 : 0 < Y 3 0 := by
    have := (type24OfFac F).X0_pos (v := 3) (by decide)
    have h30 : Y 3 0 = oblX0 x 3 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY3
    linarith
  have hb3 : 0 < Y 3 1 := by
    have := (type24OfFac F).X2_pos (v := 3) (by decide)
    have h31 : Y 3 1 = oblX2 x 3 := by simpa [Matrix.cons_val_one] using congrArg (fun v => v 1) hY3
    linarith
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have h32 : Y 3 2 = oblX6 x 3 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY3
    linarith
  have ha4 : 0 < Y 4 0 := by
    have := (type24OfFac F).X0_pos (v := 4) (by decide)
    have h40 : Y 4 0 = oblX0 x 4 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY4
    linarith
  have hb4 : 0 < Y 4 1 := by
    have := (type24OfFac F).X2_pos (v := 4) (by decide)
    have h41 : Y 4 1 = oblX2 x 4 := by simpa [Matrix.cons_val_one] using congrArg (fun v => v 1) hY4
    linarith
  have hr : 0 < c12_r Y := by
    have h := tail_r_pos F hC
    have h40 : Y 4 0 = oblX0 x 4 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY4
    have h42 : Y 4 2 = oblX6 x 4 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY4
    simpa only [c12_r, h40, h42] using h
  have hL : 0 < c12_L Y := by
    have h := tail_L_pos F hC hs ht hx3 hg5 hg6
    have h30 : Y 3 0 = oblX0 x 3 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY3
    have h32 : Y 3 2 = oblX6 x 3 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY3
    have h40 : Y 4 0 = oblX0 x 4 := by simpa [Matrix.cons_val_zero] using congrArg (fun v => v 0) hY4
    have h42 : Y 4 2 = oblX6 x 4 := by simpa [Matrix.cons_val] using congrArg (fun v => v 2) hY4
    simpa only [c12_L, h30, h32, h40, h42] using h
  -- `K' ≥ r` from `hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)`
  have hK' : c12_r Y ≤ c12_K' Y := by
    have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
      dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 3 2
      (by decide) (by decide) (by decide)
    rw [F.inner_sub] at hcr
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have h32 : F.f 4 (x 3) - F.f 4 (x 2) ≤ 0 := by linarith
    have heq : c12_K' Y - c12_r Y =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      dsimp only [Y]; rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
      simp only [c12_K', c12_r, c12_m, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    have hnonneg : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      rw [h1] at hcr; nlinarith
    linarith
  have hm : 1 < c12_m Y := by dsimp only [c12_m]; linarith
  have hS3 : 1 < skSum Y 3 := by dsimp only [skSum]; linarith
  have hS4 : 1 < skSum Y 4 := by dsimp only [skSum, c12_r] at hr ⊢; linarith
  have hD : 0 < c12_D Y := mul_pos (by linarith) (by linarith)
  have hK : 0 ≤ c12_K Y := by dsimp only [c12_K]; linarith
  have hDA : 0 ≤ c12_DA Y := by
    dsimp only [c12_DA]
    have h1 : 0 ≤ skSum Y 3 * c12_L Y := mul_nonneg (by linarith) hL.le
    have h2 : 0 ≤ Y 4 0 * (c12_m Y - 1) := mul_nonneg ha4.le (by linarith)
    have h3 : 0 ≤ Y 3 0 * Y 4 1 := mul_nonneg ha3.le hb4.le
    linarith
  have hE1 : 0 ≤ skSum Y 3 * c12_K' Y + Y 4 1 := by
    have h1 : 0 ≤ skSum Y 3 * c12_K' Y := mul_nonneg (by linarith) (by linarith)
    linarith
  exact tailCert_12_of_signs hD hK hDA ha3.le (by linarith : 0 ≤ Y 3 2) hE1 hS3.le hS4 hm

end Minimality.T24.TailEmpty
