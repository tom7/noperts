/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailTies

@[expose] public section

/-!
# Type 24 tail tie sign discharge (`Type24TailTiesSigns`, HT103)

Discharges the `j ≠ 0` carried sign `Prop`s of `tail_cover_of_TH_no_tie` (`Type24TailTies`)
that hold on `T ∧ H`:
- `Tie01Signs` (`tie01Signs_of_TH`)
- `Tie31Signs` (`tie31Signs_of_TH`)

Note: `Tie11Signs`, `Tie02Signs`, `LemB01Signs`, `LemA03Signs`, and `hpiv12` (`PivValid` of `T12`)
genuinely fail on valid `T ∧ H` shapes and remain carried.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Minimality.T24.TailTiesSigns

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailEmpty
  Minimality.T24.TailS319 Minimality.T24.TailS410 Minimality.T24.TailS0S60
  Minimality.T24.TailCoverTH Minimality.T24.TailTies

section Helpers

private theorem frameE_det_ne_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]; exact T.det_ne

private theorem inv_mulVec_cancel' {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0)
    (v : Fin 3 → ℝ) : Matrix.mulVec E⁻¹ (Matrix.mulVec E v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]

private theorem frameY_0 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 0 = ![1, 0, 0] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![1, 0, 0] = WithLp.ofLp (x 0 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

private theorem frameY_1 {x : Fin 7 → ℝ³} : frameY x 1 0 2 6 1 = ![0, 0, 0] := by
  ext c; rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    simp [frameY, Matrix.mulVec_zero]

private theorem frameY_2 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 2 = ![0, 1, 0] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![0, 1, 0] = WithLp.ofLp (x 2 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

private theorem frameY_6 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 6 = ![0, 0, 1] := by
  have he : Matrix.mulVec (frameE x 1 0 2 6) ![0, 0, 1] = WithLp.ofLp (x 6 - x 1) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, inv_mulVec_cancel' hE]

private lemma y3_coords_hx3 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
  intro Y k
  have hk := congrArg (fun v => v k) (frameY_hx3 hx3)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  linarith

private lemma w4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let Y := frameY x 1 0 2 6
    0 < Y 4 0 + Y 4 1 + Y 4 2 - 1 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hdet := d046_neg F 2 (by decide)
  have hid : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det = Y 4 0 + Y 4 1 + Y 4 2 - 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  linarith

private lemma w5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let Y := frameY x 1 0 2 6
    0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hdet := d025_neg F 6 (by decide)
  have hid : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det = Y 5 0 + Y 5 1 + Y 5 2 - 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  linarith

private lemma g1_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hg := g1_det_nonneg F hg1
  have hid : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  linarith

private lemma u2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    0 < (Y 3 0 + Y 3 1 - 1) * Y 4 2 - Y 3 2 * (Y 4 0 + Y 4 1 - 1) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h3c := y3_coords_hx3 F hx3
  have hd2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hid : (Y 3 0 + Y 3 1 - 1) * Y 4 2 - Y 3 2 * (Y 4 0 + Y 4 1 - 1) =
      t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
    dsimp only [Y]
    simp only [frameY_0 hE, frameY_2 hE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
  rw [hid]; exact mul_pos ht hd2

private lemma uD_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    0 < Y 3 1 * Y 4 2 - Y 3 2 * Y 4 1 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h3c := y3_coords_hx3 F hx3
  have hd1 := d0345_pos F 1 (Or.inl rfl)
  have hid : Y 3 1 * Y 4 2 - Y 3 2 * Y 4 1 =
      t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    dsimp only [Y]
    simp only [frameY_0 hE, frameY_1, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
  rw [hid]; exact mul_pos ht hd1

private lemma v6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    0 < Y 5 1 * (Y 3 0 + Y 3 2 - 1) - Y 3 1 * (Y 5 0 + Y 5 2 - 1) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h3c := y3_coords_hx3 F hx3
  have hd5 := d046_neg F 5 (by decide)
  have hid : Y 5 1 * (Y 3 0 + Y 3 2 - 1) - Y 3 1 * (Y 5 0 + Y 5 2 - 1) =
      s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) := by
    dsimp only [Y]
    simp only [frameY_0 hE, frameY_6 hE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
  rw [hid]; exact mul_pos hs (by linarith)

private lemma q5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let Y := frameY x 1 0 2 6
    0 < Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hd5 := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det =
      Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
    dsimp only [Y]; rw [frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  linarith

end Helpers

/-- `Tie01Signs` holds on `T` (requires only `F, hC, ht, hx3, hg1, hg5`). -/
theorem tie01Signs_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    Tie01Signs (frameY x 1 0 2 6) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have hb3_gt : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1; have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq; simpa [Y] using hc.symm ▸ this
  have hc3_gt : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5; have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq; simpa [Y] using hc.symm ▸ this
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have ha4 : 0 < Y 4 0 := coord_pos_2 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hw4 : 0 < Y 4 0 + Y 4 1 + Y 4 2 - 1 := w4_pos F
  have hg1_nn : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := g1_nonneg F hg1
  have hu2 : 0 < (Y 3 0 + Y 3 1 - 1) * Y 4 2 - Y 3 2 * (Y 4 0 + Y 4 1 - 1) := u2_pos F ht hx3
  have huD : 0 < Y 3 1 * Y 4 2 - Y 3 2 * Y 4 1 := uD_pos F ht hx3
  set a3 := Y 3 0; set b3 := Y 3 1; set c3 := Y 3 2
  set db3 := b3 - 1; set dc3 := c3 - 1
  set a4 := Y 4 0; set c4 := Y 4 2
  set w4 := Y 4 0 + Y 4 1 + Y 4 2 - 1
  set g1 := (b3 - 1) * (a4 + c4 - 1) - Y 4 1 * (a3 + c3)
  set u2 := (a3 + b3 - 1) * c4 - c3 * (a4 + Y 4 1 - 1)
  have hdb3 : 0 < db3 := sub_pos.mpr hb3_gt
  have hdc3 : 0 < dc3 := sub_pos.mpr hc3_gt
  have hb3 : 0 < b3 := by linarith
  have hc3 : 0 < c3 := by linarith
  have hd01 : 0 < d_01 Y := by
    have hid : d_01 Y = db3 * w4 * (dc3 * dc3 + (a3 + b3) * dc3 + 2 * a3 * b3) := by
      simp only [d_01, db3, dc3, w4, a3, b3, c3]; ring
    rw [hid]
    exact mul_pos (mul_pos hdb3 hw4) (by positivity)
  have hc0 : 0 < c_01_0 Y := by
    have hid : c3 * c_01_0 Y = (
        dc3 * c4
      + dc3 * dc3 * u2
      + 2 * dc3 * dc3 * c4
      + dc3 * dc3 * dc3 * u2
      + dc3 * dc3 * dc3 * c4
      + 2 * db3 * dc3 * c4
      + db3 * dc3 * dc3 * u2
      + 2 * db3 * dc3 * dc3 * c4
      + db3 * db3 * dc3 * c4
      + 2 * a3 * c4
      + 2 * a3 * dc3 * u2
      + 4 * a3 * dc3 * c4
      + a3 * dc3 * dc3 * u2
      + 2 * a3 * dc3 * dc3 * c4
      + 4 * a3 * db3 * c4
      + 2 * a3 * db3 * dc3 * u2
      + 4 * a3 * db3 * dc3 * c4
      + 2 * a3 * db3 * db3 * c4
      + 2 * a3 * a3 * c4
      + a3 * a3 * dc3 * c4
      + 2 * a3 * a3 * db3 * c4) := by
      simp only [c_01_0, u2, db3, dc3, a3, b3, c3, a4, c4]; ring
    have hpos : 0 < c3 * c_01_0 Y := by rw [hid]; positivity
    exact pos_of_mul_pos_right hpos hc3.le
  have hc3_le : c_01_3 Y ≤ 0 := by
    have hL : 0 < a3 + c3 := by linarith
    have hid : (a3 + c3) * (-c_01_3 Y) = db3 * (
        dc3 * c4
      + dc3 * a4
      + dc3 * dc3
      + 2 * dc3 * dc3 * c4
      + dc3 * dc3 * g1
      + 2 * dc3 * dc3 * a4
      + 2 * dc3 * dc3 * dc3
      + dc3 * dc3 * dc3 * c4
      + dc3 * dc3 * dc3 * g1
      + dc3 * dc3 * dc3 * a4
      + dc3 * dc3 * dc3 * dc3
      + 2 * db3 * dc3 * c4
      + 2 * db3 * dc3 * a4
      + 2 * db3 * dc3 * dc3
      + 2 * db3 * dc3 * dc3 * c4
      + db3 * dc3 * dc3 * g1
      + 2 * db3 * dc3 * dc3 * a4
      + 2 * db3 * dc3 * dc3 * dc3
      + db3 * db3 * dc3 * c4
      + db3 * db3 * dc3 * a4
      + db3 * db3 * dc3 * dc3
      + 2 * a3 * c4
      + 2 * a3 * a4
      + 3 * a3 * dc3
      + 4 * a3 * dc3 * c4
      + 3 * a3 * dc3 * g1
      + 4 * a3 * dc3 * a4
      + 6 * a3 * dc3 * dc3
      + 2 * a3 * dc3 * dc3 * c4
      + 2 * a3 * dc3 * dc3 * g1
      + 2 * a3 * dc3 * dc3 * a4
      + 3 * a3 * dc3 * dc3 * dc3
      + 4 * a3 * db3 * c4
      + 4 * a3 * db3 * a4
      + 6 * a3 * db3 * dc3
      + 4 * a3 * db3 * dc3 * c4
      + 3 * a3 * db3 * dc3 * g1
      + 4 * a3 * db3 * dc3 * a4
      + 6 * a3 * db3 * dc3 * dc3
      + 2 * a3 * db3 * db3 * c4
      + 2 * a3 * db3 * db3 * a4
      + 3 * a3 * db3 * db3 * dc3
      + 2 * a3 * a3
      + 2 * a3 * a3 * c4
      + 2 * a3 * a3 * g1
      + 2 * a3 * a3 * a4
      + 6 * a3 * a3 * dc3
      + a3 * a3 * dc3 * c4
      + a3 * a3 * dc3 * g1
      + a3 * a3 * dc3 * a4
      + 3 * a3 * a3 * dc3 * dc3
      + 4 * a3 * a3 * db3
      + 2 * a3 * a3 * db3 * c4
      + 2 * a3 * a3 * db3 * g1
      + 2 * a3 * a3 * db3 * a4
      + 6 * a3 * a3 * db3 * dc3
      + 2 * a3 * a3 * db3 * db3
      + 2 * a3 * a3 * a3
      + a3 * a3 * a3 * dc3
      + 2 * a3 * a3 * a3 * db3) := by
      simp only [c_01_3, g1, db3, dc3, a3, b3, c3, a4, c4]; ring
    have hnn : 0 ≤ (a3 + c3) * (-c_01_3 Y) := by rw [hid]; positivity
    linarith [nonneg_of_mul_nonneg_right hnn hL]
  exact ⟨hd01, hc0, hc3_le⟩

/-- `Tie31Signs` holds on `T` (requires only `F, hC, hs, ht, hx3, hg1, hg5`). -/
theorem tie31Signs_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    Tie31Signs (frameY x 1 0 2 6) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have hb3_gt : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1; have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq; simpa [Y] using hc.symm ▸ this
  have hc3_gt : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5; have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq; simpa [Y] using hc.symm ▸ this
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have ha4 : 0 < Y 4 0 := coord_pos_2 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hw4 : 0 < Y 4 0 + Y 4 1 + Y 4 2 - 1 := w4_pos F
  have hw5 : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := w5_pos F
  have hg1_nn : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := g1_nonneg F hg1
  have hu2 : 0 < (Y 3 0 + Y 3 1 - 1) * Y 4 2 - Y 3 2 * (Y 4 0 + Y 4 1 - 1) := u2_pos F ht hx3
  have hv6 : 0 < Y 5 1 * (Y 3 0 + Y 3 2 - 1) - Y 3 1 * (Y 5 0 + Y 5 2 - 1) := v6_pos F hs hx3
  have hQ5 : 0 < Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := q5_pos F
  set a3 := Y 3 0; set b3 := Y 3 1; set c3 := Y 3 2
  set db3 := b3 - 1; set dc3 := c3 - 1
  set a4 := Y 4 0; set b5 := Y 5 1
  set w4 := Y 4 0 + Y 4 1 + Y 4 2 - 1
  set w5 := Y 5 0 + Y 5 1 + Y 5 2 - 1
  set g1 := (b3 - 1) * (a4 + Y 4 2 - 1) - Y 4 1 * (a3 + c3)
  set u2 := (a3 + b3 - 1) * Y 4 2 - c3 * (a4 + Y 4 1 - 1)
  set v6 := b5 * (a3 + c3 - 1) - b3 * (Y 5 0 + Y 5 2 - 1)
  set Q5 := Y 5 0 * (b3 + c3 - 1) - a3 * (b5 + Y 5 2 - 1)
  set S := b3 + c3 - 1
  set Sall := a3 + b3 + c3 - 1
  have hdb3 : 0 < db3 := sub_pos.mpr hb3_gt
  have hdc3 : 0 < dc3 := sub_pos.mpr hc3_gt
  have hb3 : 0 < b3 := by linarith
  have hS : 0 < S := by linarith
  have hSall : 0 < Sall := by linarith
  have hd31 : 0 < d_31 Y := by
    have hid : d_31 Y = db3 * S * S * w4 * v6 := by
      simp only [d_31, db3, S, w4, v6, a3, b3, c3]; ring
    rw [hid]
    exact mul_pos (mul_pos (mul_pos (mul_pos hdb3 hS) hS) hw4) hv6
  have hc1 : 0 < c_31_1 Y := by
    have hid : c_31_1 Y = S * S * u2 * (v6 + w5) := by
      simp only [c_31_1, S, u2, v6, w5, a3, b3, c3, a4, b5]; ring
    rw [hid]
    exact mul_pos (mul_pos (mul_pos hS hS) hu2) (add_pos hv6 hw5)
  have hc4_le : c_31_4 Y ≤ 0 := by
    have hid : -c_31_4 Y = db3 * S * S * (g1 + Sall) * (v6 + w5) := by
      simp only [c_31_4, db3, S, g1, Sall, v6, w5, a3, b3, c3, a4, b5]; ring
    have hnn : 0 ≤ -c_31_4 Y := by rw [hid]; positivity
    linarith
  have hc0_le : c_31_0 Y ≤ 0 := by
    have hid : Sall * Sall * b3 * (-c_31_0 Y) = S * S * (
        u2 * b5
      + 3 * dc3 * u2 * b5
      + 3 * dc3 * dc3 * u2 * b5
      + dc3 * dc3 * dc3 * u2 * b5
      + db3 * u2 * v6
      + 4 * db3 * u2 * b5
      + db3 * w4 * Q5
      + 2 * db3 * dc3 * u2 * v6
      + 9 * db3 * dc3 * u2 * b5
      + 2 * db3 * dc3 * w4 * Q5
      + db3 * dc3 * dc3 * u2 * v6
      + 6 * db3 * dc3 * dc3 * u2 * b5
      + db3 * dc3 * dc3 * w4 * Q5
      + db3 * dc3 * dc3 * dc3 * u2 * b5
      + 3 * db3 * db3 * u2 * v6
      + 6 * db3 * db3 * u2 * b5
      + 3 * db3 * db3 * w4 * Q5
      + 4 * db3 * db3 * dc3 * u2 * v6
      + 9 * db3 * db3 * dc3 * u2 * b5
      + 4 * db3 * db3 * dc3 * w4 * Q5
      + db3 * db3 * dc3 * dc3 * u2 * v6
      + 3 * db3 * db3 * dc3 * dc3 * u2 * b5
      + db3 * db3 * dc3 * dc3 * w4 * Q5
      + 3 * db3 * db3 * db3 * u2 * v6
      + 4 * db3 * db3 * db3 * u2 * b5
      + 3 * db3 * db3 * db3 * w4 * Q5
      + 2 * db3 * db3 * db3 * dc3 * u2 * v6
      + 3 * db3 * db3 * db3 * dc3 * u2 * b5
      + 2 * db3 * db3 * db3 * dc3 * w4 * Q5
      + db3 * db3 * db3 * db3 * u2 * v6
      + db3 * db3 * db3 * db3 * u2 * b5
      + db3 * db3 * db3 * db3 * w4 * Q5
      + 3 * a3 * u2 * b5
      + 6 * a3 * dc3 * u2 * b5
      + 3 * a3 * dc3 * dc3 * u2 * b5
      + 2 * a3 * db3 * u2 * v6
      + 9 * a3 * db3 * u2 * b5
      + 2 * a3 * db3 * w4 * Q5
      + 2 * a3 * db3 * dc3 * u2 * v6
      + 12 * a3 * db3 * dc3 * u2 * b5
      + 2 * a3 * db3 * dc3 * w4 * Q5
      + 3 * a3 * db3 * dc3 * dc3 * u2 * b5
      + 4 * a3 * db3 * db3 * u2 * v6
      + 9 * a3 * db3 * db3 * u2 * b5
      + 4 * a3 * db3 * db3 * w4 * Q5
      + 2 * a3 * db3 * db3 * dc3 * u2 * v6
      + 6 * a3 * db3 * db3 * dc3 * u2 * b5
      + 2 * a3 * db3 * db3 * dc3 * w4 * Q5
      + 2 * a3 * db3 * db3 * db3 * u2 * v6
      + 3 * a3 * db3 * db3 * db3 * u2 * b5
      + 2 * a3 * db3 * db3 * db3 * w4 * Q5
      + 3 * a3 * a3 * u2 * b5
      + 3 * a3 * a3 * dc3 * u2 * b5
      + a3 * a3 * db3 * u2 * v6
      + 6 * a3 * a3 * db3 * u2 * b5
      + a3 * a3 * db3 * w4 * Q5
      + 3 * a3 * a3 * db3 * dc3 * u2 * b5
      + a3 * a3 * db3 * db3 * u2 * v6
      + 3 * a3 * a3 * db3 * db3 * u2 * b5
      + a3 * a3 * db3 * db3 * w4 * Q5
      + a3 * a3 * a3 * u2 * b5
      + a3 * a3 * a3 * db3 * u2 * b5) := by
      simp only [c_31_0, Sall, S, db3, dc3, u2, v6, w4, Q5, a3, b3, c3, b5]; ring
    have hnn : 0 ≤ Sall * Sall * b3 * (-c_31_0 Y) := by rw [hid]; positivity
    have hden : 0 < Sall * Sall * b3 := mul_pos (mul_pos hSall hSall) hb3
    linarith [nonneg_of_mul_nonneg_right hnn hden]
  exact ⟨hd31, hc0_le, hc1, hc4_le⟩

end Minimality.T24.TailTiesSigns
