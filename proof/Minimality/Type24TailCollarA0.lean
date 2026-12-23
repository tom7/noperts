/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailFinal

@[expose] public section

/-!
# Type 24 `g6`-free SQ-A0 chain for the collar `g6 < 0` (`Type24TailCollarA0`)

Provides `g6`-free variants of the SQ-A0 chain from `Type24TailS0S60` and `Type24TailFinal`:
- `s0Open_of_TH'`
- `pivValid_A0_of_TH'`
- `tailA0_core'`

with `hg6` (`F.f 8 (x 2) ≤ F.f 8 (x 5)`) and `hs1` (`1 ≤ s`) removed and replaced by
- `hK : 0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det`
- `hLa : 0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

namespace Minimality.T24.TailCollarA0

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell Minimality.T24.TieFighter
  Minimality.T24.TieFighterLex Minimality.LexCell Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCover Minimality.T24.TailCerts Minimality.T24.TailHinge
  Minimality.T24.TailEmpty Minimality.T24.TailS410 Minimality.T24.TailS0S60
  Minimality.T24.TailCoverTH2 Minimality.T24.TailTies Minimality.T24.TailFinal

/-! ### Local copies of small helpers -/

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> tauto

private theorem zc4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> tauto

private theorem zw7 (w : Fin 7) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
  fin_cases w <;> tauto

private theorem zmod5_add1 :
    (0 + 1 : ZMod 5) = 1 ∧ (1 + 1 : ZMod 5) = 2 ∧ (2 + 1 : ZMod 5) = 3 ∧
      (3 + 1 : ZMod 5) = 4 ∧ (4 + 1 : ZMod 5) = 0 := by decide

private theorem zmod5_add2 :
    (0 + 2 : ZMod 5) = 2 ∧ (1 + 2 : ZMod 5) = 3 ∧ (2 + 2 : ZMod 5) = 4 ∧
      (3 + 2 : ZMod 5) = 0 ∧ (4 + 2 : ZMod 5) = 1 := by decide

private theorem zmod4_add1 :
    (0 + 1 : ZMod 4) = 1 ∧ (1 + 1 : ZMod 4) = 2 ∧ (2 + 1 : ZMod 4) = 3 ∧
      (3 + 1 : ZMod 4) = 0 := by decide

private theorem zmod4_add2 :
    (0 + 2 : ZMod 4) = 2 ∧ (1 + 2 : ZMod 4) = 3 ∧ (2 + 2 : ZMod 4) = 0 ∧
      (3 + 2 : ZMod 4) = 1 := by decide

private theorem c3_eval :
    c3 0 = 0 ∧ c3 1 = 1 ∧ c3 2 = 2 ∧ c3 3 = 3 ∧ c3 4 = 4 := by decide

private theorem c412_eval :
    c412 0 = 0 ∧ c412 1 = 5 ∧ c412 2 = 3 ∧ c412 3 = 6 := by decide

private noncomputable def vq_412 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]

private theorem det_edge_lin {k : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod k → Fin 7)
    (p : ZMod k × Fin 7) (w1 w2 : Fin 3 → ℝ) (a : ℝ) :
    (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w1 + a • w2]).det =
      (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w1]).det +
        a * (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem omega_edge_lin {k : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod k → Fin 7)
    (j : ZMod k) (w1 w2 : Fin 3 → ℝ) (a : ℝ) :
    RimCell.omega (w1 + a • w2) (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) =
      RimCell.omega w1 (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) +
        a * RimCell.omega w2 (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) := by
  simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem det_236_eq (Y : Fin 7 → Fin 3 → ℝ) (w : Fin 7) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det =
      (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y w - Y 6]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

private theorem pivValid_withSigma {Y : Fin 7 → Fin 3 → ℝ} {k : ℕ} [NeZero k]
    {cyc : ZMod k → Fin 7} {ρ σ q0 s0 σ' s0' : Fin 3 → ℝ} (h : PivValid Y cyc ρ σ q0 s0)
    (h1 : ∀ i : ZMod k, 0 ≤ RimCell.omega σ' (Y (cyc (i + 1)) - Y (cyc i))
      (Y (cyc (i + 2)) - Y (cyc i)))
    (h2 : ∀ i : ZMod k, 0 < RimCell.omega s0' (Y (cyc (i + 1)) - Y (cyc i))
      (Y (cyc (i + 2)) - Y (cyc i))) : PivValid Y cyc ρ σ' q0 s0' :=
  ⟨h.1, h.2.1, h1, h2⟩

private theorem rho3_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho3 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho3, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem qPairs5_ne :
    (qPairs5.filter fun p => p.2 ≠ c3 p.1 ∧ p.2 ≠ c3 (p.1 + 1)).Nonempty := by
  refine ⟨(0, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩

private theorem qPairs4_ne :
    (qPairs4.filter fun p => p.2 ≠ c412 p.1 ∧ p.2 ≠ c412 (p.1 + 1)).Nonempty := by
  refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩

private theorem coordFacts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    1 < frameY x 1 0 2 6 3 1 ∧ 1 < frameY x 1 0 2 6 3 2 ∧ 0 < frameY x 1 0 2 6 3 0 ∧
    0 < frameY x 1 0 2 6 5 1 ∧ 0 < frameY x 1 0 2 6 5 2 ∧ 0 < frameY x 1 0 2 6 5 0 := by
  have hE := frameE_det_ne_of_fac F
  refine ⟨?_, ?_, coord_pos_2 F 3 (Or.inl rfl), coord_pos_1 F 5 (Or.inr (Or.inr rfl)),
    coord_pos_0 F 5 (Or.inr (Or.inr rfl)), coord_pos_2 F 5 (Or.inr (Or.inr rfl))⟩
  · have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa using hc.symm ▸ this
  · have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa using hc.symm ▸ this

private theorem sig3_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0]) (h2 : Y 2 = ![0, 1, 0]) :
    sig3 Y = ![1, 0, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig3, nu3, c3, zmod5_add1, zmod5_add2, h0, h1, h2, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem rho412_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho412 Y = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho412, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring)

private theorem sig412_eq (Y : Fin 7 → Fin 3 → ℝ) :
    sig412 Y = ds412 Y • (Y 0 - Y 6) := by
  have hnu2 : nu412 Y 2 = cross3 (Y 6 - Y 3) (Y 0 - Y 3) := rfl
  have hnu3 : nu412 Y 3 = cross3 (Y 0 - Y 6) (Y 5 - Y 6) := rfl
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig412, ds412, hnu2, hnu3, cross3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]; ring)

private theorem ds412_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ds412 (frameY x 1 0 2 6) := by
  let Y := frameY x 1 0 2 6
  change 0 < ds412 Y
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hd : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0 := d046_neg F 5 (by decide)
  have hid : ds412 Y = s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) := by
    simp only [ds412, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
  rw [hid]; exact mul_pos hs (by linarith)

private theorem T3_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hr34v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho3 (frameY x 1 0 2 6)]).det)
    (hr40v6 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, rho3 (frameY x 1 0 2 6)]).det)
    (hg2 : 0 ≤ RimCell.omega (sig3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2)) :
    (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c3 i → w ≠ c3 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c3 i), rho3 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sig3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i))
      (frameY x 1 0 2 6 (c3 (i + 2)) - frameY x 1 0 2 6 (c3 i))) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
    linarith
  have hcA := cutA_of_PhiA F ht hx3 hPhiA
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hrho_eq : rho3 Y = rho410 Y := by
    rw [rho3_eq Y Y0 Y1 Y2 Y6]
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [rho410, Y0, Y1, Y2, Y6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring)
  have hr01 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 1 - Y 0, Y w - Y 0, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr12 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 2 - Y 1, Y w - Y 1, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho3 Y]).det := fun w hw => by
    rw [rho3_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 3 - Y 2, Y w - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), rho3 Y]).det
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, c3_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
    · exact hr01 3 (by linarith)
    · exact hr01 4 hc4.le
    · exact hr01 5 hc5.le
    · exact hr01 6 (by rw [Y6]; simp)
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr12 3 (by linarith)
    · exact hr12 4 hc4.le
    · exact hr12 5 hc5.le
    · exact hr12 6 (by rw [Y6]; simp)
    · exact hr23 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
    · exact hr23 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr23 4 hd236_4.le
    · exact hr23 5 hd236_5.le
    · exact hr23 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · rw [hrho_eq]; exact hcA.1
    · exact hr34v1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y2]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · rw [hrho_eq]; exact hcA.2.1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y6]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw1
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · rw [hrho_eq]; exact hcA.2.2.1
    · exact absurd rfl hw0
    · rw [hrho_eq]; exact hcA.2.2.2
    · exact hr40v6
  · intro i
    change 0 ≤ RimCell.omega (sig3 Y) (Y (c3 (i + 1)) - Y (c3 i)) (Y (c3 (i + 2)) - Y (c3 i))
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, zmod5_add2, c3_eval]
    · rw [sig3_eq Y Y0 Y1 Y2, Y0, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [sig3_eq Y Y0 Y1 Y2, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
    · exact hg2
    · rw [sig3_eq Y Y0 Y1 Y2]
      have hd1 := d0345_pos F 1 (Or.inl rfl)
      have hid : RimCell.omega ![1, 0, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
        rw [Y0, Y1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; exact mul_nonneg ht.le hd1.le
    · rw [sig3_eq Y Y0 Y1 Y2, Y0, Y1]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl

private theorem T412_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hr05v2 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0, rho412 (frameY x 1 0 2 6)]).det)
    (hr53v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 5, rho412 (frameY x 1 0 2 6)]).det) :
    (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c412 i → w ≠ c412 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c412 i), rho412 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 4, 0 ≤ RimCell.omega (sig412 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i))
      (frameY x 1 0 2 6 (c412 (i + 2)) - frameY x 1 0 2 6 (c412 i))) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
    linarith
  have hcB := cutB_of_PhiB F hs hx3 hPhiB
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hr36 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 6 - Y 3, Y w - Y 3, rho412 Y]).det := fun w hw => by
    rw [rho412_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 6 - Y 3, Y w - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  have hr60 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 0 - Y 6, Y w - Y 6, rho412 Y]).det := fun w hw => by
    rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), rho412 Y]).det
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, c412_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · exact hr05v2
    · exact hcB.1
    · exact hcB.2.1
    · exact absurd rfl hw1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
    · exact hcB.2.2.1
    · exact hr53v1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y2]
      have hid : (Matrix.of ![Y 3 - Y 5, ![0, 1, 0] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
          (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
    · exact absurd rfl hw1
    · exact hcB.2.2.2
    · exact absurd rfl hw0
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y6]
      have hid : (Matrix.of ![Y 3 - Y 5, ![0, 0, 1] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
          Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
    · exact hr36 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
    · exact hr36 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact hr36 2 (by simp [Matrix.det_fin_three])
    · exact absurd rfl hw0
    · exact hr36 4 hd236_4.le
    · exact hr36 5 hd236_5.le
    · exact absurd rfl hw1
    · exact absurd rfl hw1
    · rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; rfl
    · exact hr60 2 (by rw [Y2]; simp)
    · exact hr60 3 (by linarith)
    · exact hr60 4 hb4.le
    · exact hr60 5 hb5.le
    · exact absurd rfl hw0
  · intro i
    change 0 ≤ RimCell.omega (sig412 Y) (Y (c412 (i + 1)) - Y (c412 i))
      (Y (c412 (i + 2)) - Y (c412 i))
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, zmod4_add2, c412_eval]
    · have hid : RimCell.omega (sig412 Y) (Y 5 - Y 0) (Y 3 - Y 0) =
          s ^ 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 := by
        rw [sig412_eq Y]
        simp only [RimCell.omega, ds412, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, h3c]
        rw [Y0, Y6]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; positivity
    · have hid : RimCell.omega (sig412 Y) (Y 3 - Y 5) (Y 6 - Y 5) =
          s ^ 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 := by
        rw [sig412_eq Y]
        simp only [RimCell.omega, ds412, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, h3c]
        rw [Y0, Y6]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]; positivity
    · rw [sig412_eq Y, Y0, Y6]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; exact le_rfl
    · rw [sig412_eq Y, Y0, Y6]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; exact le_rfl

/-! ### 1. `g6`-free `s0Open_of_TH'` -/

set_option linter.unusedVariables false in
/-- The perturbed `T3` rows are strictly positive for the direction `q0_3_TH`. -/
private lemma a0_q0_3 {x : Fin 7 → ℝ³} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : 1 ≤ t)
    (hT3 : (∀ (i : ZMod 5) (w : Fin 7), w ≠ c3 i → w ≠ c3 (i + 1) → 0 ≤ (Matrix.of ![frameY x 1 0 2
      6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i), frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c3 i), rho3
      (frameY x 1 0 2 6)]).det) ∧ ∀ (i : ZMod 5), 0 ≤ omega (sig3 (frameY x 1 0 2 6)) (frameY x 1 0
      2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i)) (frameY x 1 0 2 6 (c3 (i + 2)) - frameY x 1 0 2 6
      (c3 i))) :
    let Y : Fin 7 → Fin 3 → ℝ := frameY x 1 0 2 6
    ∀ (hLa : let Y := frameY x 1 0 2 6; 0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
      (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
      (Y6 : Y 6 = ![0, 0, 1])
      (h3c : ∀ (k : Fin 3), Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
      (hc34_eq : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2) (hb3 : 1 < Y 3 1) (hc3 : 1 < Y 3 2)
      (ha3 : 0 < Y 3 0) (hb4 : 0 < Y 4 1) (hc4 : 0 < Y 4 2) (hc5 : 0 < Y 5 2)
      (hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det)
      (hg1d : have Y := frameY x 1 0 2 6; 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
      (hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det)
      (hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
      (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
      (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det),
    ∀ (i : ZMod 5) (w : Fin 7), w ≠ c3 i → w ≠ c3 (i + 1) → 0 < (Matrix.of ![Y (c3 (i + 1)) - Y (c3
      i), Y w - Y (c3 i), q0_3_TH Y]).det := by
  intro Y hLa Y0 Y1 Y2 Y6 h3c hc34_eq hb3 hc3 ha3 hb4 hc4 hc5 hd236_1 hg1d hd0345_6 hd236_0 hd236_4
    hd236_5
  have hq0_3 : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c3 i → w ≠ c3 (i + 1) →
      0 < (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), q0_3_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs5.filter fun p => p.2 ≠ c3 p.1 ∧ p.2 ≠ c3 (p.1 + 1) := by
      simp [qPairs5, hw0, hw1]
    refine strictPerturb_pos _ qPairs5_ne
      (fun p v => (Matrix.of ![Y (c3 (p.1 + 1)) - Y (c3 p.1), Y p.2 - Y (c3 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c3 p w1 w2 c)
      (rho3 Y) (Y 0 - Y 6)
      (fun p hp => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT3.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        rcases zc5 p.1 with hp1 | hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod5_add1, c3_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rw [Y0, Y1, Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos (by linarith : 0 < Y 3 1 + Y 3 2 - 1) hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos (by linarith : 0 < Y 3 1 + Y 3 2 - 1) hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · rw [Y0, Y1, Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos ha3 hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith [mul_pos ha3 hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y1, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · have heq : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 6]).det =
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact hd236_0
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_6
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det =
              t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) := by
            rw [rho3_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid, ← hc34_eq]
          exact hLa
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h1
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 0 - Y 6]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by linarith) hd0345_6
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc4]
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 0 - Y 6]).det =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hd0345_6
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 0 - Y 6]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hd0345_6
        · exfalso; apply ne_of_gt _ hz
          have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
            have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
            rw [Y0, Y2, Y6] at hg1d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'; linarith
          have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
            nlinarith [mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 2)]
          rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos (by linarith : 0 < Y 3 2) ha4c4, mul_pos hb4 (by linarith : 0 < Y 3 2)])
      (i, w) hmem
  exact hq0_3

set_option linter.unusedVariables false in
/-- The perturbed `T3` turning signs are strictly positive for the direction `s0_3_TH`. -/
private lemma a0_s0_3 {x : Fin 7 → ℝ³} (s : ℝ) {t : ℝ} (ht : 0 < t)
    (hT3 : (∀ (i : ZMod 5) (w : Fin 7), w ≠ c3 i → w ≠ c3 (i + 1) → 0 ≤ (Matrix.of ![frameY x 1 0 2
      6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i), frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c3 i), rho3
      (frameY x 1 0 2 6)]).det) ∧ ∀ (i : ZMod 5), 0 ≤ omega (sig3 (frameY x 1 0 2 6)) (frameY x 1 0
      2 6 (c3 (i + 1)) - frameY x 1 0 2 6 (c3 i)) (frameY x 1 0 2 6 (c3 (i + 2)) - frameY x 1 0 2 6
      (c3 i))) :
    let Y : Fin 7 → Fin 3 → ℝ := frameY x 1 0 2 6
    ∀ (hK : let Y := frameY x 1 0 2 6; 0 < Y 3 2 - Y 4 2 + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y
        1 - Y 0]).det) (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
      (Y6 : Y 6 = ![0, 0, 1])
      (h3c : ∀ (k : Fin 3), Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
      (hc34_eq : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2) (hc3 : 1 < Y 3 2) (hb4 : 0 < Y 4 1)
      (hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
    ∀ (i : ZMod 5), 0 < omega (s0_3_TH Y) (Y (c3 (i + 1)) - Y (c3 i)) (Y (c3 (i + 2)) - Y (c3 i)) :=
      by
  intro Y hK Y0 Y1 Y2 Y6 h3c hc34_eq hc3 hb4 hd0345_1
  have hs0_3 : ∀ i : ZMod 5, 0 < RimCell.omega (s0_3_TH Y) (Y (c3 (i + 1)) - Y (c3 i))
      (Y (c3 (i + 2)) - Y (c3 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c3 (j + 1)) - Y (c3 j)) (Y (c3 (j + 2)) - Y (c3 j)))
      (fun j w1 w2 c => omega_edge_lin Y c3 j w1 w2 c) (sig3 Y) (Y 1 - Y 6)
      (fun j _ => by simpa [Y] using hT3.2 j)
      (fun j _ hz => by
        have hs3 : sig3 Y = ![1, 0, 0] := by
          ext c; rcases z3 c with rfl | rfl | rfl <;>
            (simp only [sig3, nu3, zmod5_add1, zmod5_add2, c3_eval, Y0, Y1, Y2, cross3,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
        rcases zc5 j with rfl | rfl | rfl | rfl | rfl <;>
          simp only [zmod5_add1, zmod5_add2, c3_eval] at hz ⊢
        · rw [Y0, Y1, Y2, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [hs3, Y1, Y2]
          simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det + (s - 1) * Y 4 2 + t * Y 5 2 := by
            rw [hs3, Y0, Y1, Y2]
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          linarith [hK]
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega (sig3 Y) (Y 4 - Y 3) (Y 0 - Y 3) =
              t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            rw [hs3, Y0, Y1]
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]; exact mul_pos ht hd0345_1
        · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact hb4)
      i (Finset.mem_univ _)
  exact hs0_3

set_option linter.unusedVariables false in
/-- The perturbed `T412` rows are strictly positive for the direction `q0_412_TH`. -/
private lemma a0_q0_412 {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (ht1 : 1 ≤ t)
    (hT412 : (∀ (i : ZMod 4) (w : Fin 7), w ≠ c412 i → w ≠ c412 (i + 1) → 0 ≤ (Matrix.of ![frameY x
      1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i), frameY x 1 0 2 6 w - frameY x 1 0 2 6
      (c412 i), rho412 (frameY x 1 0 2 6)]).det) ∧ ∀ (i : ZMod 4), 0 ≤ omega (sig412 (frameY x 1 0 2
      6)) (frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i)) (frameY x 1 0 2 6 (c412 (i +
      2)) - frameY x 1 0 2 6 (c412 i))) :
    let Y : Fin 7 → Fin 3 → ℝ := frameY x 1 0 2 6
    ∀ (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
      (Y6 : Y 6 = ![0, 0, 1])
      (h3c : ∀ (k : Fin 3), Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
      (hb3 : 1 < Y 3 1) (hc3 : 1 < Y 3 2) (ha3 : 0 < Y 3 0) (hb4 : 0 < Y 4 1) (hb5 : 0 < Y 5 1)
      (hc5 : 0 < Y 5 2) (hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
      (hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det)
      (hg5d : have Y := frameY x 1 0 2 6; 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det)
      (hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
      (hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
      (hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det)
      (hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det),
    ∀ (i : ZMod 4) (w : Fin 7), w ≠ c412 i → w ≠ c412 (i + 1) → 0 < (Matrix.of ![Y (c412 (i + 1)) -
      Y (c412 i), Y w - Y (c412 i), q0_412_TH Y]).det := by
  intro Y Y0 Y1 Y2 Y6 h3c hb3 hc3 ha3 hb4 hb5 hc5 hd0345_1 hd236_1 hg5d hd0345_2 hd236_0 hd236_4
    hd236_5
  have hq0_412 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c412 i → w ≠ c412 (i + 1) →
      0 < (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), q0_412_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs4.filter fun p => p.2 ≠ c412 p.1 ∧ p.2 ≠ c412 (p.1 + 1) := by
      simp [qPairs4, hw0, hw1]
    refine strictPerturb_pos _ qPairs4_ne
      (fun p v => (Matrix.of ![Y (c412 (p.1 + 1)) - Y (c412 p.1), Y p.2 - Y (c412 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c412 p w1 w2 c)
      (rho412 Y) (vq_412 Y)
      (fun p hp => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT412.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
          dsimp only [vq_412]
          have hid : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
              -![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Y 3 0 + 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            rw [Y0, Y1, Y2]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) (sq_pos_of_pos hd0345_1)
        rcases zc4 p.1 with hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod4_add1, c412_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith
        · exfalso; apply ne_of_gt _ hz
          have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
            have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
            rw [Y0, Y2, Y6] at hg5d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'; linarith
          have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by nlinarith [mul_pos hc5 (by linarith : 0 < Y 3 0 + Y 3 1)]
          rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
        · have hid : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, vq_412 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · have hid : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, vq_412 Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
          rw [hid]; exact hvq_cut
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
          nlinarith [mul_pos hb5 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)]
        · have hid : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, vq_412 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det =
              s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [rho412_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          have hpos : 0 < (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
            mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos hs hb4) (mul_nonneg ht1' hb5.le))
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hPhiB) hpos
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 3 - Y 5, ![0, 1, 0] - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, vq_412 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -(vq_412 Y)]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (s_add_t_gt_one F hx3) hvq_cut
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · dsimp only [vq_412]
          have hid2 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
              (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid2]
          have h12 : 0 < Y 3 1 + Y 3 2 - 2 := by linarith only [hb3, hc3]
          have hp1 : 0 < (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det :=
            mul_pos (by linarith only [hb3, hc3]) hd0345_2
          have hp2 : 0 < (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
            mul_pos (add_pos (mul_pos ha3 h12) (by linarith only [hb3, hc3])) hd0345_1
          exact add_pos hp1 hp2
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) hd236_5
        · exact absurd rfl h2
        · exact absurd rfl h2
        · dsimp only [vq_412]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y2, Y6]
          linarith only [ha3, hb3, hc3]
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 3 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos (lt_trans zero_lt_one hb3) (by linarith only [ha3, hb3, hc3])
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 4 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos hb4 (by linarith only [ha3, hb3, hc3])
        · exfalso; apply ne_of_gt _ hz; rw [rho412_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
              Y 5 1 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y6]; ring
          rw [hid]; exact mul_pos hb5 (by linarith only [ha3, hb3, hc3])
        · exact absurd rfl h1)
      (i, w) hmem
  exact hq0_412

set_option linter.unusedVariables false in
/-- The perturbed `T412` turning signs are strictly positive for the direction `s0_412_TH`. -/
private lemma a0_s0_412 {x : Fin 7 → ℝ³} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : 1 ≤ t)
    (hT412 : (∀ (i : ZMod 4) (w : Fin 7), w ≠ c412 i → w ≠ c412 (i + 1) → 0 ≤ (Matrix.of ![frameY x
      1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i), frameY x 1 0 2 6 w - frameY x 1 0 2 6
      (c412 i), rho412 (frameY x 1 0 2 6)]).det) ∧ ∀ (i : ZMod 4), 0 ≤ omega (sig412 (frameY x 1 0 2
      6)) (frameY x 1 0 2 6 (c412 (i + 1)) - frameY x 1 0 2 6 (c412 i)) (frameY x 1 0 2 6 (c412 (i +
      2)) - frameY x 1 0 2 6 (c412 i))) :
    let Y : Fin 7 → Fin 3 → ℝ := frameY x 1 0 2 6
    ∀ (h3c : ∀ (k : Fin 3), Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
      (hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) (hds412 : 0 < ds412 Y),
    ∀ (i : ZMod 4), 0 < omega (s0_412_TH Y s) (Y (c412 (i + 1)) - Y (c412 i)) (Y (c412 (i + 2)) - Y
      (c412 i)) := by
  intro Y h3c hd0345_6 hds412
  have hs0_412 : ∀ i : ZMod 4, 0 < RimCell.omega (s0_412_TH Y s) (Y (c412 (i + 1)) - Y (c412 i))
      (Y (c412 (i + 2)) - Y (c412 i)) := by
    intro i
    refine strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c412 (j + 1)) - Y (c412 j)) (Y (c412 (j + 2)) - Y (c412 j)))
      (fun j w1 w2 c => omega_edge_lin Y c412 j w1 w2 c) (sig412 Y) ((Y 4 - Y 3) + s • (Y 4 - Y 0))
      (fun j _ => by simpa [Y] using hT412.2 j)
      (fun j _ hz => by
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, zmod4_add2, c412_eval] at hz ⊢
        · exfalso; apply ne_of_gt _ hz
          rw [sig412_eq Y]
          have hid : RimCell.omega (ds412 Y • (Y 0 - Y 6)) (Y 5 - Y 0) (Y 3 - Y 0) =
              ds412 Y * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
              smul_eq_mul, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hds412 (mul_pos hs hd0345_6)
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 3 - Y 5) (Y 6 - Y 5) =
              (s * t + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by nlinarith) hd0345_6
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 6 - Y 3) (Y 0 - Y 3) =
              (t + s * t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by nlinarith) hd0345_6
        · have hid : RimCell.omega ((Y 4 - Y 3) + s • (Y 4 - Y 0)) (Y 0 - Y 6) (Y 5 - Y 6) =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h3c]; ring
          rw [hid]; exact hd0345_6)
      i (Finset.mem_univ _)
  exact hs0_412

/-- **`g6`-free `s0Open_of_TH'`:** replaces `hg6` (and internal `hs1 : 1 ≤ s`) with
`hK` (`0 < c3 - c4 + t * Delta`) and `hLa` (`0 < t * PhiA + S * (c3 - c4)`). -/
theorem s0Open_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)) :
    let Y := frameY x 1 0 2 6
    S0Open Y (q0_3_TH Y) (s0_3_TH Y) (q0_412_TH Y) (s0_412_TH Y s) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have hc34_eq : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2 := by
    have h := h3c 2
    rw [Y0] at h
    simp only [Matrix.cons_val] at h
    linarith
  have ht1 : 1 ≤ t := t_ge_one F hC hs ht hx3 hg1 hg3
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := d0345_pos F 1 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := d236_pos F 1 (Or.inr (Or.inl rfl))
  have hg1d := g1_det_nonneg F hg1
  have hg5d := g5_det_nonneg F hg5
  -- 1. T3 r34v1: t * PhiA + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2) > 0
  have hr34v1 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det := by
    have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho3 Y]).det =
        t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * ((s - 1) * Y 4 2 + t * Y 5 2) := by
      rw [rho3_eq Y Y0 Y1 Y2 Y6]
      dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]
      ring
    rw [hid, ← hc34_eq]
    exact hLa.le
  -- 2. T3 r40v6
  have hr40v6 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho3 Y]).det := by
    have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
      have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
      rw [Y0, Y2, Y6] at hg1d'
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'
      linarith
    have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
      have hpos : 0 < Y 4 1 * (Y 3 0 + Y 3 2) := mul_pos hb4 (by linarith)
      nlinarith
    have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho3 Y]).det =
        ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
        Y 3 2 * (Y 4 0 + Y 4 2 - 1) + Y 4 1 * Y 3 2 := by
      rw [rho3_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]
    nlinarith [mul_pos (by linarith : 0 < Y 3 2) ha4c4, mul_pos hb4 (by linarith : 0 < Y 3 2)]
  -- 3. T3 om3: (Y 3 2 - Y 4 2) + t * d0345(1) > 0
  have hom3 : 0 ≤ RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) := by
    have hs3 : sig3 Y = ![1, 0, 0] := by
      ext c; rcases z3 c with rfl | rfl | rfl <;>
        (simp only [sig3, nu3, zmod5_add1, zmod5_add2, c3_eval, Y0, Y1, Y2, cross3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
    have hid : RimCell.omega (sig3 Y) (Y 3 - Y 2) (Y 4 - Y 2) =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det + (s - 1) * Y 4 2 + t * Y 5 2 := by
      rw [hs3, Y0, Y1, Y2]
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
    rw [hid]
    linarith [hK]
  -- 6. T412 r05v2
  have hr05v2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det := by
    have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
      have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
      rw [Y0, Y2, Y6] at hg5d'
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'
      linarith
    have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by
      have hpos : 0 < Y 5 2 * (Y 3 0 + Y 3 1) := mul_pos hc5 (by linarith)
      nlinarith
    have hid : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det =
        ((Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1)) +
        Y 3 1 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * Y 3 1 := by
      rw [rho412_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]
    nlinarith [mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
  -- 7. T412 r53v1
  have hr53v1 : 0 ≤ (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det := by
    have hid : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det =
        s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
      rw [rho412_eq Y Y0 Y1 Y2 Y6]
      dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]
      ring
    rw [hid]
    have h1 : 0 ≤ s * PhiB Y := mul_nonneg hs.le hPhiB
    have h2 : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le))
    linarith
  -- Strict witnesses via strictPerturb_pos
  have hT3 := T3_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6 hom3
  have hT412 := T412_rho_sig_nonneg F hC hs hx3 hg1 hPhiB hr05v2 hr53v1
  have hst1 : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := d236_pos F 0 (Or.inl rfl)
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hds412 : 0 < ds412 Y := ds412_pos' F hs hx3
  have hq0_3 : ∀ (i : ZMod 5) (w : Fin 7), w ≠ c3 i → w ≠ c3 (i + 1) → 0 < (Matrix.of ![Y (c3 (i + 1)) - Y (c3 i), Y w - Y (c3 i), q0_3_TH Y]).det :=
    a0_q0_3 hs ht ht1 hT3 hLa Y0 Y1 Y2 Y6 h3c hc34_eq hb3 hc3 ha3 hb4 hc4 hc5 hd236_1 hg1d hd0345_6
      hd236_0 hd236_4 hd236_5
  have hs0_3 : ∀ (i : ZMod 5), 0 < omega (s0_3_TH Y) (Y (c3 (i + 1)) - Y (c3 i)) (Y (c3 (i + 2)) - Y (c3 i)) :=
    a0_s0_3 s ht hT3 hK Y0 Y1 Y2 Y6 h3c hc34_eq hc3 hb4 hd0345_1
  have hq0_412 : ∀ (i : ZMod 4) (w : Fin 7), w ≠ c412 i → w ≠ c412 (i + 1) → 0 < (Matrix.of ![Y (c412 (i + 1)) - Y (c412 i), Y w - Y (c412 i), q0_412_TH Y]).det :=
    a0_q0_412 F hs hx3 hPhiB ht1 hT412 Y0 Y1 Y2 Y6 h3c hb3 hc3 ha3 hb4 hb5 hc5 hd0345_1 hd236_1 hg5d
      hd0345_2 hd236_0 hd236_4 hd236_5
  have hs0_412 : ∀ (i : ZMod 4), 0 < omega (s0_412_TH Y s) (Y (c412 (i + 1)) - Y (c412 i)) (Y (c412 (i + 2)) - Y (c412 i)) :=
    a0_s0_412 hs ht ht1 hT412 h3c hd0345_6 hds412
  exact ⟨hr34v1, hr40v6, hom3, hq0_3, hs0_3, hr05v2, hr53v1, hq0_412, hs0_412⟩

/-! ### 2. `g6`-free `A0_core'`, `pivValid_A0_of_TH'`, and `tailA0_core'` -/

private theorem A0_core' (Y : Fin 7 → Fin 3 → ℝ) {s t : ℝ} (ht : 0 < t)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (ha3 : 0 < Y 3 0) (hc3 : 0 < Y 3 2) (ha4 : 0 < Y 4 0) (hb4 : 0 < Y 4 1) (hc4 : 0 < Y 4 2)
    (hd1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hd2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
    (hK : 0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) :
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sigA0 Y) (Y (c3 (i + 1)) - Y (c3 i))
      (Y (c3 (i + 2)) - Y (c3 i))) ∧
    (∀ i : ZMod 5, 0 < RimCell.omega (s0_A0_TH Y) (Y (c3 (i + 1)) - Y (c3 i))
      (Y (c3 (i + 2)) - Y (c3 i))) := by
  have v0 : RimCell.omega (sigA0 Y) (Y (c3 (0 + 1)) - Y (c3 0)) (Y (c3 (0 + 2)) - Y (c3 0))
      = Y 4 2 := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    rw [Y0, Y1, Y2]; simp only [sigA0, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v1 : RimCell.omega (sigA0 Y) (Y (c3 (1 + 1)) - Y (c3 1)) (Y (c3 (1 + 2)) - Y (c3 1))
      = Y 3 2 + Y 3 0 * Y 4 2 := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    rw [Y1, Y2]; simp only [sigA0, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v2 : RimCell.omega (sigA0 Y) (Y (c3 (2 + 1)) - Y (c3 2)) (Y (c3 (2 + 2)) - Y (c3 2))
      = t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
        Y 4 0 * ((Y 3 2 - Y 4 2) +
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    simp only [sigA0, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2]
    ring
  have v3 : RimCell.omega (sigA0 Y) (Y (c3 (3 + 1)) - Y (c3 3)) (Y (c3 (3 + 2)) - Y (c3 3))
      = t * Y 4 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    simp only [sigA0, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]
    ring
  have v4 : RimCell.omega (sigA0 Y) (Y (c3 (4 + 1)) - Y (c3 4)) (Y (c3 (4 + 2)) - Y (c3 4))
      = 0 := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    rw [Y0, Y1]; simp only [sigA0, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have w4 : RimCell.omega ![0, 0, -1] (Y (c3 (4 + 1)) - Y (c3 4)) (Y (c3 (4 + 2)) - Y (c3 4))
      = Y 4 1 := by
    simp only [zmod5_add1, zmod5_add2, c3_eval]
    rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hsN : ∀ i : ZMod 5, 0 ≤ RimCell.omega (sigA0 Y) (Y (c3 (i + 1)) - Y (c3 i))
      (Y (c3 (i + 2)) - Y (c3 i)) := by
    intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl
    · rw [v0]; exact hc4.le
    · rw [v1]; exact (add_pos hc3 (mul_pos ha3 hc4)).le
    · rw [v2]; exact (add_pos (mul_pos ht hd2) (mul_pos ha4 hK)).le
    · rw [v3]; exact (mul_pos (mul_pos ht ha4) hd1).le
    · rw [v4]
  refine ⟨hsN, ?_⟩
  intro i
  unfold s0_A0_TH
  refine TailS0S60.strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c3 (j + 1)) - Y (c3 j)) (Y (c3 (j + 2)) - Y (c3 j)))
    (fun j w1 w2 c => omega_edge_lin Y c3 j w1 w2 c) (sigA0 Y) ![0, 0, -1]
    (fun j _ => hsN j) ?_ i (Finset.mem_univ _)
  intro j _ hz
  rcases zc5 j with rfl | rfl | rfl | rfl | rfl
  · rw [v0] at hz; exact absurd hz hc4.ne'
  · rw [v1] at hz; exfalso; nlinarith [mul_pos ha3 hc4]
  · rw [v2] at hz; exfalso; nlinarith [mul_pos ht hd2, mul_pos ha4 hK]
  · rw [v3] at hz; exfalso; nlinarith [mul_pos (mul_pos ht ha4) hd1]
  · rw [w4]; exact hb4

/-- **`g6`-free `pivValid_A0_of_TH'`:** replaces `hg6` with `hK` and `hLa`. -/
theorem pivValid_A0_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)) :
    PivValid (frameY x 1 0 2 6) c3 (rho3 (frameY x 1 0 2 6)) (sigA0 (frameY x 1 0 2 6))
      (q0_3_TH (frameY x 1 0 2 6)) (s0_A0_TH (frameY x 1 0 2 6)) := by
  have hopen := s0Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  have hpiv := pivValid_T3_of_TH F hC ht hx3 hg5 hPhiA _ _ _ _ hopen
  have hE := frameE_det_ne_of_fac F
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
      s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
      t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  obtain ⟨_, hc3, ha3, _, _, _⟩ := coordFacts F hC hg1 hg5
  have hcore := A0_core' (frameY x 1 0 2 6) ht
    (frameY_0 hE) frameY_1 (frameY_2 hE) h3c ha3 (by linarith)
    (coord_pos_2 F 4 (Or.inr (Or.inl rfl))) (coord_pos_1 F 4 (Or.inr (Or.inl rfl)))
    (coord_pos_0 F 4 (Or.inr (Or.inl rfl)))
    (d0345_pos F 1 (Or.inl rfl)) (d0345_pos F 2 (Or.inr (Or.inl rfl))) hK
  exact pivValid_withSigma hpiv hcore.1 hcore.2

/-- **`g6`-free `tailA0_core'`:** `A0(0) ≤ 0` is impossible on `T ∧ H` without `g6`,
given `hK` and `hLa`. -/
theorem tailA0_core' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hb0 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) ≤ 0) :
    IsRupert (univ.image x) := by
  have hopen := s0Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  have hp3 := pivValid_T3_of_TH F hC ht hx3 hg5 hPhiA _ _ _ _ hopen
  have hp412 := pivValid_T412_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen
  have hpA := pivValid_A0_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hd := ds412_pos' F hs hx3
  by_cases h1 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho3 (frameY x 1 0 2 6)) (sig3 (frameY x 1 0 2 6)))
  · exact leaf_gen24 hE hinj (by norm_num) c3 c3_inj _ _ hp3 h1
  by_cases h2 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho412 (frameY x 1 0 2 6)) (sig412 (frameY x 1 0 2 6)))
  · exact leaf_gen24 hE hinj (by norm_num) c412 c412_inj _ _ hp412 h2
  by_cases h3 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho3 (frameY x 1 0 2 6)) (sigA0 (frameY x 1 0 2 6)))
  · exact leaf_gen24 hE hinj (by norm_num) c3 c3_inj _ _ hpA h3
  push Not at h1 h2 h3
  exfalso
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  obtain ⟨hb3, hc3, ha3, hb5, hc5, ha5⟩ := coordFacts F hC hg1 hg5
  have hb4 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have key : ∀ a b, (ds412 (frameY x 1 0 2 6) * (frameY x 1 0 2 6 3 1 - 1) * frameY x 1 0 2 6 4 2 *
      (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1)) *
      pivC (rho3 (frameY x 1 0 2 6)) (sig3 (frameY x 1 0 2 6)) a b +
    (frameY x 1 0 2 6 3 2 * ((frameY x 1 0 2 6 4 2 + 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) +
      frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1)) *
      pivC (rho412 (frameY x 1 0 2 6)) (sig412 (frameY x 1 0 2 6)) a b +
    (ds412 (frameY x 1 0 2 6) * (frameY x 1 0 2 6 3 1 - 1) *
      (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1)) *
      pivC (rho3 (frameY x 1 0 2 6)) (sigA0 (frameY x 1 0 2 6)) a b +
    (ds412 (frameY x 1 0 2 6) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) *
      ((frameY x 1 0 2 6 4 2 + 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) +
        frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1)) * rowL1_note x 1 0 2 6 0 0 a b =
    ds412 (frameY x 1 0 2 6) * ((frameY x 1 0 2 6 3 1 - 1) * frameY x 1 0 2 6 4 1 *
      (rho3 (frameY x 1 0 2 6) a * rho3 (frameY x 1 0 2 6) b) +
      (frameY x 1 0 2 6 3 1 - 1) * ((frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) +
        frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1) *
        EA (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) a b) :=
    fun a b => sqA0_id hE a b
  set Y := frameY x 1 0 2 6 with hYdef
  set G := frameGram x 1 0 2 6 with hGdef
  have hS : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hDA : 0 < (Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1 := by
    have := mul_pos (by linarith : 0 < Y 4 2 + 1) hS
    have := mul_pos ha3 hb4
    linarith
  have hsym := frameGram_symm x 1 0 2 6
  have hG02 : G 0 2 ≤ 0 := hGo 0 2 (by decide)
  have hG12 : G 1 2 ≤ 0 := hGo 1 2 (by decide)
  have hG20 : G 2 0 = G 0 2 := hsym 2 0
  have hG21 : G 2 1 = G 1 2 := hsym 2 1
  have hrne : rho3 Y ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [rho3_eq Y Y0 Y1 Y2 Y6] at this
    simp at this
    linarith
  have hQ : 0 < ∑ a, ∑ b, rho3 Y a * G a b * rho3 Y b := frameGram_quad x 1 0 2 6 hE _ hrne
  have hb3m : 0 < Y 3 1 - 1 := by linarith
  have hc3' : 0 < Y 3 2 := by linarith
  have hL : pairG G (fun a b =>
      (ds412 Y * (Y 3 1 - 1) * Y 4 2 * (Y 3 1 + Y 3 2 - 1)) * pivC (rho3 Y) (sig3 Y) a b +
    (Y 3 2 * ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) *
      pivC (rho412 Y) (sig412 Y) a b +
    (ds412 Y * (Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) * pivC (rho3 Y) (sigA0 Y) a b +
    (ds412 Y * (Y 3 1 + Y 3 2 - 1) *
      ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) * rowL1_note x 1 0 2 6 0 0 a b) =
      (ds412 Y * (Y 3 1 - 1) * Y 4 2 * (Y 3 1 + Y 3 2 - 1)) *
        pairG G (pivC (rho3 Y) (sig3 Y)) +
      (Y 3 2 * ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) *
        pairG G (pivC (rho412 Y) (sig412 Y)) +
      (ds412 Y * (Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1)) * pairG G (pivC (rho3 Y) (sigA0 Y)) +
      (ds412 Y * (Y 3 1 + Y 3 2 - 1) *
        ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) *
        pairG G (rowL1_note x 1 0 2 6 0 0) := by
    simp only [pairG, Fin.sum_univ_three]; ring
  have hR : pairG G (fun a b =>
    ds412 Y * ((Y 3 1 - 1) * Y 4 1 * (rho3 Y a * rho3 Y b) +
      (Y 3 1 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1) * EA (Y 3 0) (Y 3 1 + Y 3 2 - 1) a b)) =
      ds412 Y * ((Y 3 1 - 1) * Y 4 1 * (∑ a, ∑ b, rho3 Y a * G a b * rho3 Y b) +
        (Y 3 1 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1) *
          (-(Y 3 0 * G 0 2) - (Y 3 1 + Y 3 2 - 1) * G 1 2)) := by
    simp only [pairG, Fin.sum_univ_three, TailFinal.EA, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination
      (ds412 Y * ((Y 3 1 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) * (-(Y 3 0) / 2)) * hG20 +
      (ds412 Y * ((Y 3 1 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1)) *
        (-(Y 3 1 + Y 3 2 - 1) / 2)) * hG21
  have hsum := congrArg (pairG G) (funext fun a => funext fun b => key a b)
  rw [hL, hR] at hsum
  have hR0 : 0 ≤ -(Y 3 0 * G 0 2) - (Y 3 1 + Y 3 2 - 1) * G 1 2 := by
    have e1 := mul_nonneg ha3.le (neg_nonneg.2 hG02)
    have e2 := mul_nonneg hS.le (neg_nonneg.2 hG12)
    linarith
  have hRpos : 0 < ds412 Y * ((Y 3 1 - 1) * Y 4 1 * (∑ a, ∑ b, rho3 Y a * G a b * rho3 Y b) +
        (Y 3 1 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1) *
          (-(Y 3 0 * G 0 2) - (Y 3 1 + Y 3 2 - 1) * G 1 2)) := by
    apply mul_pos hd
    have := mul_pos (mul_pos hb3m hb4) hQ
    have := mul_nonneg (mul_nonneg hb3m.le (add_nonneg hS.le (mul_pos ha3 hb4).le)) hR0
    linarith
  have hK1 : 0 ≤ ds412 Y * (Y 3 1 - 1) * Y 4 2 * (Y 3 1 + Y 3 2 - 1) := by positivity
  have hK2 : 0 ≤ Y 3 2 * ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1) :=
    (mul_pos hc3' hDA).le
  have hK3 : 0 ≤ ds412 Y * (Y 3 1 - 1) * (Y 3 1 + Y 3 2 - 1) := by positivity
  have hK4 : 0 ≤ ds412 Y * (Y 3 1 + Y 3 2 - 1) *
      ((Y 4 2 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 4 1) := by positivity
  have t1 := mul_nonpos_of_nonneg_of_nonpos hK1 h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos hK2 h2
  have t3 := mul_nonpos_of_nonneg_of_nonpos hK3 h3
  have t4 := mul_nonpos_of_nonneg_of_nonpos hK4 hb0
  linarith

end Minimality.T24.TailCollarA0
