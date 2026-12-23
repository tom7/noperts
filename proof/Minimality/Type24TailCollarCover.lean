/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailCollar
public import Minimality.Type24TailCollarA0

@[expose] public section

/-!
# Type 24 `hg6` audit and collar cover (`Type24TailCollarCover`)

Audit of `tail_cover_of_TH_final` (from `Type24TailFinal.lean`) with `hg6`
(`F.f 8 (x 2) ≤ F.f 8 (x 5)`) removed and replaced on the collar `g6 < 0` by `hK`, `hLa`,
and strict `g3 > 0`, `g5 > 0`:

1. **Unchanged (do not use `hg6`, `hg56`, or `hg36`):**
   - `tailCert_22` (choice `(2, 2)`)
   - `tailCert_j3_of_T` (choices `(1, 3)` and `(2, 3)`)
   - `tailCert_240_of_TH`, `tie_240` (used by `tailCert_j1_final` for `(1, 1), (2, 1)`)
   - `tailCert_418_of_TH`, `tie_418` (used by `tailCert_3j_final` for `(3, 0), (3, 1), (3, 2), (3, 3)`)
   - `tailCert_j0_core`, `tailB0_core` (core SQ-B0 lemmas, given `PivValid`)
   - `edgeLeaf_L1_of_T` (uses `hg36`, discharged by `Or.inl hg3s` from strict `g3 > 0`)

2. **Fixed by `hK`, `hLa` (from `Type24TailCollarA0` and here):**
   - `s0Open_of_TH'`, `pivValid_A0_of_TH'`, `tailA0_core'` (`Type24TailCollarA0`)
   - `tailCert_i0_of_TH'` (choices `(0, 0), (0, 1), (0, 2), (0, 3)`)
   - `tailCert_3j_final'` (choices `(3, 0), (3, 1), (3, 2), (3, 3)`)
   - `s60Open_of_TH'` (uses `s0Open_of_TH'` and `hLa` in place of `hs1 : 1 ≤ s`)
   - `pivValid_N20_of_TH'` (uses `s60Open_of_TH'`)
   - `tailCert_j0_of_TH'` (choices `(1, 0), (2, 0)`)
   - `tailCert_j1_final'` (choices `(1, 1), (2, 1)`)

3. **Needs `g6` (does not compile without `hg6`):**
   - `edgeLeaf_L2_of_T`: replaced on the collar by `edgeLeaf_V1` / `edgeLeaf_V2` (`Type24TailCollar`)
     plus a named residue Prop `hL2_res` for the remaining L2-leaf collar cases.
   - `tailCert_12_of_T` (choice `(1, 2)`): `tail_L_pos` (`0 < c12_L Y`) uses `hg6` and `1 ≤ s`;
     carried as the named Prop `h12_res : TailCert x 1 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

namespace Minimality.T24.TailCollarCover

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell Minimality.T24.TieFighter
  Minimality.T24.TieFighterLex Minimality.LexCell Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCover Minimality.T24.TailCerts Minimality.T24.TailHinge
  Minimality.T24.TailEmpty Minimality.T24.TailS410 Minimality.T24.TailS0S60
  Minimality.T24.TailCoverTH2 Minimality.T24.TailTies Minimality.T24.TailFinal
  Minimality.T24.TailCollar Minimality.T24.TailCollarA0

/-! ### 1. Local helpers -/

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  decide +revert

private theorem zc4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide +revert

private theorem zw7 (w : Fin 7) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
  fin_cases w <;> simp

private theorem zmod5_add1 :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2 :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
    ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem zmod4_add1 :
    ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧
    ((2 : ZMod 4) + 1 = 3) ∧ ((3 : ZMod 4) + 1 = 0) := by decide

private theorem zmod4_add2 :
    ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
    ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 2 = 1) := by decide

private theorem c70_eval :
    (c70 0 = 0) ∧ (c70 1 = 1) ∧ (c70 2 = 6) ∧ (c70 3 = 3) ∧ (c70 4 = 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem c92_eval :
    (c92 0 = 0) ∧ (c92 1 = 2) ∧ (c92 2 = 3) ∧ (c92 3 = 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem c3_eval : (c3 0 = 0) ∧ (c3 1 = 1) ∧ (c3 2 = 2) ∧ (c3 3 = 3) ∧ (c3 4 = 4) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem c412_eval : (c412 0 = 0) ∧ (c412 1 = 5) ∧ (c412 2 = 3) ∧ (c412 3 = 6) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem rho3_eq (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (Y6 : Y 6 = ![0, 0, 1]) :
    rho3 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c; rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho3, Y0, Y1, Y2, Y6, cross3, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem rho412_eq (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (Y6 : Y 6 = ![0, 0, 1]) :
    rho412 Y = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  ext c; rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho412, Y0, Y1, Y2, Y6, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem rho70_eq (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (Y6 : Y 6 = ![0, 0, 1]) :
    rho70 Y = ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)] := by
  ext c; rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho70, Y0, Y1, Y2, Y6, cross3, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem rho92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (Y6 : Y 6 = ![0, 0, 1]) :
    rho92 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c; rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho92, rho410, Y0, Y1, Y2, Y6, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem sig92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y2 : Y 2 = ![0, 1, 0]) :
    sig92 Y = ![Y 3 2, -Y 3 2, 0] := by
  ext c; rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig92, nu410, zmod4_add1, zmod4_add2, c410, Y0, Y2, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem omega_edge_lin (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} (cyc : ZMod k → Fin 7)
    (i : ZMod k) (w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    RimCell.omega (w1 + c • w2) (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) =
    RimCell.omega w1 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) +
    c * RimCell.omega w2 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) := by
  simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem det_edge_lin (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} (cyc : ZMod k → Fin 7)
    (p : ZMod k × Fin 7) (w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w1 + c • w2]).det =
    (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w1]).det +
    c * (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def qPairs5 : Finset (ZMod 5 × Fin 7) := Finset.univ

private def qPairs4 : Finset (ZMod 4 × Fin 7) := Finset.univ

private theorem qPairs70_ne :
    (qPairs5.filter fun p => p.2 ≠ c70 p.1 ∧ p.2 ≠ c70 (p.1 + 1)).Nonempty := by
  refine ⟨(0, 2), ?_⟩
  simp only [c70]
  decide

private theorem qPairs92_ne :
    (qPairs4.filter fun p => p.2 ≠ c92 p.1 ∧ p.2 ≠ c92 (p.1 + 1)).Nonempty := by
  refine ⟨(0, 1), ?_⟩
  simp only [c92, c410]
  decide

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem first_failure_fin4 {P : Fin 4 → Prop} (h : ∃ i : Fin 4, ¬ P i) :
    ∃ i : Fin 4, (∀ o : Fin 4, o < i → P o) ∧ ¬ P i := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · by_cases h3 : P 3
        · obtain ⟨i, hi⟩ := h
          fin_cases i <;> contradiction
        · refine ⟨3, fun o ho => ?_, h3⟩
          fin_cases o <;> first | exact h0 | exact h1 | exact h2 | exact absurd ho (by decide)
      · refine ⟨2, fun o ho => ?_, h2⟩
        fin_cases o <;> first | exact h0 | exact h1 | exact absurd ho (by decide)
    · refine ⟨1, fun o ho => ?_, h1⟩
      fin_cases o <;> first | exact h0 | exact absurd ho (by decide)
  · exact ⟨0, fun o ho => absurd ho (by simp), h0⟩

private theorem frameE_det_ne_of_fac' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]
  exact T.det_ne

private theorem coordFacts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    1 < frameY x 1 0 2 6 3 1 ∧ 1 < frameY x 1 0 2 6 3 2 ∧ 0 < frameY x 1 0 2 6 3 0 ∧
    0 < frameY x 1 0 2 6 5 1 ∧ 0 < frameY x 1 0 2 6 5 2 ∧ 0 < frameY x 1 0 2 6 5 0 := by
  have hE := frameE_det_ne_of_fac' F
  have h3 := frameY_eq_obl hE 3
  have hb3 : 1 < frameY x 1 0 2 6 3 1 := by
    have := b3_gt_one F hC hg1
    have hc := congrArg (fun v => v 1) h3
    simpa using hc.symm ▸ this
  have hc3 : 1 < frameY x 1 0 2 6 3 2 := by
    have := c3_gt_one F hC hg5
    have hc := congrArg (fun v => v 2) h3
    simpa using hc.symm ▸ this
  exact ⟨hb3, hc3, coord_pos_2 F 3 (Or.inl rfl),
    coord_pos_1 F 5 (Or.inr (Or.inr rfl)),
    coord_pos_0 F 5 (Or.inr (Or.inr rfl)),
    coord_pos_2 F 5 (Or.inr (Or.inr rfl))⟩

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

private theorem T92_rho_sig_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hr34v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho92 (frameY x 1 0 2 6)]).det)
    (hr40v6 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4, rho92 (frameY x 1 0 2 6)]).det) :
    (∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c92 i → w ≠ c92 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c92 (i + 1)) - frameY x 1 0 2 6 (c92 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c92 i), rho92 (frameY x 1 0 2 6)]).det) ∧
    (∀ i : ZMod 4, 0 ≤ RimCell.omega (sig92 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (c92 (i + 1)) - frameY x 1 0 2 6 (c92 i))
      (frameY x 1 0 2 6 (c92 (i + 2)) - frameY x 1 0 2 6 (c92 i))) := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac' F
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
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hcA := cutA_of_PhiA F ht hx3 hPhiA
  have hd2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hrho92_eq : rho92 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [rho92, rho410, Y0, Y1, Y2, Y6, cross3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)
  have hr02 : ∀ w : Fin 7, 0 ≤ Y w 2 →
      0 ≤ (Matrix.of ![Y 2 - Y 0, Y w - Y 0, rho92 Y]).det := fun w hw => by
    rw [hrho92_eq, Y0, Y2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [ha3, hbc3, hw]
  have hr23 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 2, Y w - Y 2, rho92 Y]).det := fun w hw => by
    rw [hrho92_eq]
    have hid : (Matrix.of ![Y 3 - Y 2, Y w - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  refine ⟨?_, ?_⟩
  · intro i w hw0 hw1
    change 0 ≤ (Matrix.of ![Y (c92 (i + 1)) - Y (c92 i), Y w - Y (c92 i), rho92 Y]).det
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      simp only [zmod4_add1, c92_eval] at hw0 hw1 ⊢ <;>
      rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · rw [hrho92_eq, Y0, Y1, Y2]; simp [Matrix.det_fin_three]
    · exact absurd rfl hw1
    · exact hr02 3 (by linarith)
    · exact hr02 4 hc4.le
    · exact hr02 5 hc5.le
    · exact hr02 6 (by rw [Y6]; simp)
    · exact hr23 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
    · exact hr23 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hr23 4 hd236_4.le
    · exact hr23 5 hd236_5.le
    · exact hr23 6 (by simp [Matrix.det_fin_three]; ring_nf; exact le_rfl)
    · exact hcA.1
    · exact hr34v1
    · rw [hrho92_eq, Y2]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact hcA.2.1
    · rw [hrho92_eq, Y6]
      have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
          (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [hid]; exact mul_nonneg (by linarith) hd236_4.le
    · exact absurd rfl hw1
    · rw [hrho92_eq, Y0, Y1]; simp only [Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [hbc3, hc4]
    · rw [hrho92_eq, Y0, Y2]; simp only [Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [ha3, hbc3, hc4]
    · exact hcA.2.2.1
    · exact absurd rfl hw0
    · exact hcA.2.2.2
    · exact hr40v6
  intro i
  change 0 ≤ RimCell.omega (sig92 Y) (Y (c92 (i + 1)) - Y (c92 i))
    (Y (c92 (i + 2)) - Y (c92 i))
  rcases zc4 i with rfl | rfl | rfl | rfl <;>
    simp only [zmod4_add1, zmod4_add2, c92_eval]
  · rw [sig92_eq Y Y0 Y2, Y0, Y2]
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
  · rw [sig92_eq Y Y0 Y2]
    have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 3 - Y 2) (Y 4 - Y 2) =
        Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid]; exact mul_nonneg (mul_nonneg (by linarith) ht.le) hd2.le
  · rw [sig92_eq Y Y0 Y2]
    have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
        Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid]; exact mul_nonneg (mul_nonneg (by linarith) ht.le) hd2.le
  · rw [sig92_eq Y Y0 Y2, Y0, Y2]
    simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl

private theorem T70_rho_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hr35v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rho70 (frameY x 1 0 2 6)]).det)
    (hr50v2 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5, rho70 (frameY x 1 0 2 6)]).det) :
    ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c70 i → w ≠ c70 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (c70 (i + 1)) - frameY x 1 0 2 6 (c70 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (c70 i), rho70 (frameY x 1 0 2 6)]).det := by
  let Y := frameY x 1 0 2 6
  have hE := frameE_det_ne_of_fac' F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hbc3 : 1 < Y 3 1 + Y 3 2 := by
    have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
    linarith
  have hcB := cutB_of_PhiB F hs hx3 hPhiB
  have hrho_eq : rho70 Y = -rho412 Y := by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, rho412_eq Y Y0 Y1 Y2 Y6]
    ext c; rcases z3 c with rfl | rfl | rfl <;> simp
  have hneg_det : ∀ a b : Fin 3 → ℝ,
      (Matrix.of ![a, b, -rho412 Y]).det = (Matrix.of ![b, a, rho412 Y]).det := fun a b => by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.neg_apply]; ring
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
    det_236_eq Y 4 ▸ det_236_w_pos F 4 (by decide)
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
    det_236_eq Y 5 ▸ det_236_w_pos F 5 (by decide)
  have hr01 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 1 - Y 0, Y w - Y 0, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [hbc3, hw]
  have hr16 : ∀ w : Fin 7, 0 ≤ Y w 1 →
      0 ≤ (Matrix.of ![Y 6 - Y 1, Y w - Y 1, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [ha3, hw]
  have hr63 : ∀ w : Fin 7, 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det →
      0 ≤ (Matrix.of ![Y 3 - Y 6, Y w - Y 6, rho70 Y]).det := fun w hw => by
    rw [rho70_eq Y Y0 Y1 Y2 Y6]
    have hid : (Matrix.of ![Y 3 - Y 6, Y w - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hw
  intro i w hw0 hw1
  change 0 ≤ (Matrix.of ![Y (c70 (i + 1)) - Y (c70 i), Y w - Y (c70 i), rho70 Y]).det
  rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [zmod5_add1, c70_eval] at hw0 hw1 ⊢ <;>
    rcases zw7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hw0
  · exact absurd rfl hw1
  · exact hr01 2 (by rw [Y2]; simp)
  · exact hr01 3 (by linarith)
  · exact hr01 4 hb4.le
  · exact hr01 5 hb5.le
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]; simp [Matrix.det_fin_three]
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y6]; simp [Matrix.det_fin_three]
  · exact absurd rfl hw0
  · exact hr16 2 (by rw [Y2]; simp)
  · exact hr16 3 (by linarith)
  · exact hr16 4 hb4.le
  · exact hr16 5 hb5.le
  · exact absurd rfl hw1
  · exact hr63 0 (det_236_eq Y 0 ▸ (det_236_w_pos F 0 (by decide)).le)
  · exact hr63 1 (det_236_eq Y 1 ▸ (det_236_w_pos F 1 (by decide)).le)
  · exact hr63 2 (by simp [Matrix.det_fin_three])
  · exact absurd rfl hw1
  · exact hr63 4 hd236_4.le
  · exact hr63 5 hd236_5.le
  · exact absurd rfl hw0
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 0 - Y 3, Y 5 - Y 3, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.1
  · exact hr35v1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y2]
    have hid : (Matrix.of ![Y 5 - Y 3, ![0, 1, 0] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
  · exact absurd rfl hw0
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho412 Y]).det =
        (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.2.2.2
  · exact absurd rfl hw1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y6]
    have hid : (Matrix.of ![Y 5 - Y 3, ![0, 0, 1] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
        Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
      rw [Y2, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hid]; exact mul_nonneg (by linarith) hd236_5.le
  · exact absurd rfl hw1
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [hb5, hbc3]
  · exact hr50v2
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.1
  · rw [hrho_eq, hneg_det]
    have hdet : (Matrix.of ![Y 4 - Y 5, Y 0 - Y 5, rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [hdet]; exact hcB.2.1
  · exact absurd rfl hw0
  · rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [ha3, hb5, hbc3]

private theorem N20_core (Y : Fin 7 → Fin 3 → ℝ) {s t : ℝ} (hs : 0 < s)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y6 : Y 6 = ![0, 0, 1])
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (ht1 : 1 ≤ t) (ha3 : 0 < Y 3 0) (hb3 : 0 < Y 3 1) (hb5 : 0 < Y 5 1) (hc5 : 0 < Y 5 2) (ha5 : 0 < Y 5 0)
    (hb4 : 0 < Y 4 1)
    (hd1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hd6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) :
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sigN20 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) ∧
    (∀ i : ZMod 5, 0 < RimCell.omega (s0_N20_TH Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) := by
  have v0 : RimCell.omega (sigN20 Y) (Y (c70 (0 + 1)) - Y (c70 0)) (Y (c70 (0 + 2)) - Y (c70 0))
      = Y 5 1 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1, Y6]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v1 : RimCell.omega (sigN20 Y) (Y (c70 (1 + 1)) - Y (c70 1)) (Y (c70 (1 + 2)) - Y (c70 1))
      = Y 3 1 + Y 3 0 * Y 5 1 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y1, Y6]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v2 : RimCell.omega (sigN20 Y) (Y (c70 (2 + 1)) - Y (c70 2)) (Y (c70 (2 + 2)) - Y (c70 2))
      = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
        Y 5 0 * ((s * Y 4 1 + (t - 1) * Y 5 1) +
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y6]
    simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]
    ring
  have v3 : RimCell.omega (sigN20 Y) (Y (c70 (3 + 1)) - Y (c70 3)) (Y (c70 (3 + 2)) - Y (c70 3))
      = s * Y 5 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]
    ring
  have v4 : RimCell.omega (sigN20 Y) (Y (c70 (4 + 1)) - Y (c70 4)) (Y (c70 (4 + 2)) - Y (c70 4))
      = 0 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have w4 : RimCell.omega ![0, 1, 0] (Y (c70 (4 + 1)) - Y (c70 4)) (Y (c70 (4 + 2)) - Y (c70 4))
      = Y 5 2 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hsN : ∀ i : ZMod 5, 0 ≤ RimCell.omega (sigN20 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    have hcore : 0 ≤ s * Y 4 1 + (t - 1) * Y 5 1 :=
      add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le)
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl
    · rw [v0]; exact hb5.le
    · rw [v1]; exact add_nonneg hb3.le (mul_pos ha3 hb5).le
    · rw [v2]
      exact add_nonneg (mul_pos hs hd6).le (mul_nonneg ha5.le
        (add_nonneg hcore (mul_pos hs hd1).le))
    · rw [v3]; exact mul_nonneg (mul_nonneg hs.le ha5.le) hd1.le
    · rw [v4]
  refine ⟨hsN, ?_⟩
  intro i
  unfold s0_N20_TH
  refine TailS0S60.strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c70 (j + 1)) - Y (c70 j)) (Y (c70 (j + 2)) - Y (c70 j)))
    (fun j w1 w2 c => omega_edge_lin Y c70 j w1 w2 c) (sigN20 Y) ![0, 1, 0]
    (fun j _ => hsN j) ?_ i (Finset.mem_univ _)
  intro j _ hz
  have hcore : 0 ≤ s * Y 4 1 + (t - 1) * Y 5 1 :=
    add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le)
  rcases zc5 j with rfl | rfl | rfl | rfl | rfl
  · rw [v0] at hz; exact absurd hz hb5.ne'
  · rw [v1] at hz; exfalso; nlinarith only [hb3, hz, mul_pos ha3 hb5]
  · rw [v2] at hz; exfalso
    nlinarith only [hz, mul_pos hs hd6, mul_nonneg ha5.le (add_nonneg hcore (mul_pos hs hd1).le)]
  · rw [v3] at hz; exfalso
    exact (mul_pos (mul_pos hs ha5) hd1).ne' hz
  · rw [w4]; exact hc5

/-! ### 2. `g6`-free `s60Open_of_TH'`, `pivValid_N20_of_TH'`, and `tailCert_*'` -/

/-- **`g6`-free `s60Open_of_TH'`:** replaces `hg6` (and internal `hs1 : 1 ≤ s`) with
`hK` and `hLa` (using `s0Open_of_TH'` and `hLa` for the `rho92` strictness step). -/
theorem s60Open_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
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
    S60Open Y (q0_70_TH Y) (s0_70_TH Y) (q0_92_TH Y) (s0_92_TH Y) := by
  intro Y
  have hS0 := s0Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  obtain ⟨hr34v1_3, hr40v6_3, _, _, _, hr05v2_412, hr53v1_412, _, _⟩ := hS0
  have hE := frameE_det_ne_of_fac' F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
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
  have hd0345_2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd236_0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := d236_pos F 0 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := d236_pos F 1 (Or.inr (Or.inl rfl))
  have hd236_4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hd236_5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hg1d := g1_det_nonneg F hg1
  have hg5d := g5_det_nonneg F hg5
  have hrho70_eq : rho70 Y = -rho412 Y := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (rw [rho70_eq Y Y0 Y1 Y2 Y6, rho412_eq Y Y0 Y1 Y2 Y6]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, neg_zero])
  have hrho92_eq : rho92 Y = rho3 Y := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      rw [rho92_eq Y Y0 Y1 Y2 Y6, rho3_eq Y Y0 Y1 Y2 Y6]
  have hr35v1 : 0 ≤ (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho70 Y]).det := by
    rw [hrho70_eq]
    have heq : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, -rho412 Y]).det =
        (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq]; exact hr53v1_412
  have hr50v2 : 0 ≤ (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho70 Y]).det := by
    rw [hrho70_eq]
    have heq : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, -rho412 Y]).det =
        (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho412 Y]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq]; exact hr05v2_412
  have hsig70_eq : sig70 Y = ![-Y 3 1, 0, 0] := by
    ext c; rcases z3 c with rfl | rfl | rfl <;>
      (simp only [sig70, nu70, zmod5_add1, zmod5_add2, c70_eval, Y0, Y1, Y6, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]; ring)
  have hsig70 : ∀ i : ZMod 5, 0 ≤ RimCell.omega (sig70 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    rw [hsig70_eq]
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1, zmod5_add2, c70_eval]
    · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact le_rfl
    · rw [Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only [hb3]
    · rw [Y6]
      have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 3 - ![0, 0, 1]) (Y 5 - ![0, 0, 1]) =
          Y 3 1 * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
            s * Y 4 1 + (t - 1) * Y 5 1) := by
        rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
      rw [hid]
      exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_pos hs hd0345_1).le
        (mul_pos hs hb4).le) (mul_nonneg (by linarith) hb5.le))
    · have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 5 - Y 3) (Y 0 - Y 3) =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * Y 3 1 := by
        rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
      rw [hid]; exact mul_nonneg (mul_nonneg hs.le hd0345_1.le) (by linarith)
    · rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith only []
  have hr34v1 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho92 Y]).det := by
    rw [hrho92_eq]; exact hr34v1_3
  have hr40v6 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho92 Y]).det := by
    rw [hrho92_eq]; exact hr40v6_3
  have hT70 := T70_rho_nonneg F hC hs hx3 hg1 hPhiB hr35v1 hr50v2
  have hT92 := T92_rho_sig_nonneg F hC ht hx3 hg5 hPhiA hr34v1 hr40v6
  have hq0_70 : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c70 i → w ≠ c70 (i + 1) →
      0 < (Matrix.of ![Y (c70 (i + 1)) - Y (c70 i), Y w - Y (c70 i), q0_70_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs5.filter fun p => p.2 ≠ c70 p.1 ∧ p.2 ≠ c70 (p.1 + 1) := by
      simp [qPairs5, hw0, hw1]
    refine TailS0S60.strictPerturb_pos _ qPairs70_ne
      (fun p v => (Matrix.of ![Y (c70 (p.1 + 1)) - Y (c70 p.1), Y p.2 - Y (c70 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c70 p w1 w2 c)
      (rho70 Y) (vq_70 Y)
      (fun p hp => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT70 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
          dsimp only [vq_70]
          have hid : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
              Y 3 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2]; ring
          rw [hid]
          exact add_pos (mul_pos (mul_pos (by norm_num) hd0345_1) hd0345_2)
            (mul_pos ha3 (sq_pos_of_pos hd0345_1))
        rcases zc5 p.1 with hp1 | hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod5_add1, c70_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; linarith
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith only [hb3, hc3]
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith only [hb3, hb4, hc3, mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)]
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, rho70 Y]).det =
              Y 5 1 * (Y 3 1 + Y 3 2 - 1) := by
            rw [rho70_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1]; ring
          rw [hid]; exact mul_pos hb5 (by linarith)
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y6]; ring
          rw [hid]; exact hd0345_1
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          exact mul_pos (by linarith) ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact mul_pos hb4 ha3
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y1, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact mul_pos hb5 ha3
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · dsimp only [vq_70]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6,
              ![-((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det),
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det, 0]]).det =
              Y 3 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
              (Y 3 1 + Y 3 2 - 1) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid]
          exact add_pos (mul_pos ha3 hd0345_1)
            (mul_pos (by linarith) (add_pos hd0345_2 (mul_pos (by linarith) hd0345_1)))
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, vq_70 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho70 Y]).det =
              s * PhiB Y + (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [hrho70_eq, rho412_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiB]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          have hpos : 0 < (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) :=
            mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos hs hb4) (mul_nonneg ht1' hb5.le))
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hPhiB) hpos
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 5 - Y 3, ![0, 1, 0] - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              (Y 3 1 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h1
        · have hid : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, vq_70 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (s_add_t_gt_one F hx3) hvq_cut
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)]]).det =
              Y 3 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y1]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; nlinarith only [hb3, hb5, hc3]
        · exfalso; apply ne_of_gt _ hz
          have hg5' : 0 ≤ (Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by
            have hg5d' : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := hg5d
            rw [Y0, Y2, Y6] at hg5d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg5d'; linarith
          have ha5b5 : 0 < Y 5 0 + Y 5 1 - 1 := by nlinarith only [hc3, hg5', mul_pos hc5 (by linarith : 0 < Y 3 0 + Y 3 1)]
          rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith only [hg5', mul_pos (by linarith : 0 < Y 3 1) ha5b5, mul_pos hc5 (by linarith : 0 < Y 3 1)]
        · have hid : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, vq_70 Y]).det =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos hs hvq_cut
        · have hid : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, vq_70 Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, vq_70 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact hvq_cut
        · exact absurd rfl h1
        · exfalso; apply ne_of_gt _ hz; rw [rho70_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf
          nlinarith [mul_pos hb5 (by linarith : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1)])
      (i, w) hmem
  have hs0_70 : ∀ i : ZMod 5, 0 < RimCell.omega (s0_70_TH Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    refine TailS0S60.strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c70 (j + 1)) - Y (c70 j)) (Y (c70 (j + 2)) - Y (c70 j)))
      (fun j w1 w2 c => omega_edge_lin Y c70 j w1 w2 c) (sig70 Y) ![0, 1, 0]
      (fun j _ => hsig70 j)
      (fun j _ hz => by
        rw [hsig70_eq] at hz
        rcases zc5 j with rfl | rfl | rfl | rfl | rfl <;>
          simp only [zmod5_add1, zmod5_add2, c70_eval] at hz ⊢
        · rw [Y0, Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; norm_num
        · exfalso; apply ne_of_gt _ hz; rw [Y1, Y6]; simp only [RimCell.omega, Matrix.det_fin_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [Y6]
          have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 3 - ![0, 0, 1]) (Y 5 - ![0, 0, 1]) =
              Y 3 1 * (s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
                s * Y 4 1 + (t - 1) * Y 5 1) := by
            rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]
          have ht1' : 0 ≤ t - 1 := by linarith
          exact mul_pos (by linarith)
            (add_pos_of_pos_of_nonneg (add_pos (mul_pos hs hd0345_1) (mul_pos hs hb4))
              (mul_nonneg ht1' hb5.le))
        · exfalso; apply ne_of_gt _ hz
          have hid : RimCell.omega ![-Y 3 1, 0, 0] (Y 5 - Y 3) (Y 0 - Y 3) =
              s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * Y 3 1 := by
            rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]; exact mul_pos (mul_pos hs hd0345_1) (by linarith)
        · rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring_nf; exact hc5)
      i (Finset.mem_univ _)
  have hq0_92 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ c92 i → w ≠ c92 (i + 1) →
      0 < (Matrix.of ![Y (c92 (i + 1)) - Y (c92 i), Y w - Y (c92 i), q0_92_TH Y]).det := by
    intro i w hw0 hw1
    have hmem : (i, w) ∈ qPairs4.filter fun p => p.2 ≠ c92 p.1 ∧ p.2 ≠ c92 (p.1 + 1) := by
      simp [qPairs4, hw0, hw1]
    refine TailS0S60.strictPerturb_pos _ qPairs92_ne
      (fun p v => (Matrix.of ![Y (c92 (p.1 + 1)) - Y (c92 p.1), Y p.2 - Y (c92 p.1), v]).det)
      (fun p w1 w2 c => det_edge_lin Y c92 p w1 w2 c)
      (rho92 Y) (vq_92 Y)
      (fun p hp => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa [Y] using hT92.1 p.1 p.2 hp.1 hp.2)
      (fun p hp hz => by
        simp only [qPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 := hp.1; have h2 := hp.2
        have hvq_cut : 0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
          dsimp only [vq_92]
          have hid : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Y 3 0 + 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det ^ 2 := by
            rw [Y0, Y1, Y6]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by linarith) (sq_pos_of_pos hd0345_1)
        rcases zc4 p.1 with hp1 | hp1 | hp1 | hp1 <;> rw [hp1] at h1 h2 hz ⊢ <;>
          simp only [zmod4_add1, c92_eval] at h1 h2 hz ⊢ <;>
          rcases zw7 p.2 with hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at h1 h2 hz ⊢
        · exact absurd rfl h1
        · dsimp only [vq_92]
          have hid : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2]; ring
          rw [hid]; exact hd0345_1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc4]
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; nlinarith [mul_pos ha3 hc5]
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y2, Y6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; linarith
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_0
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_5
        · dsimp only [vq_92]
          have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2,
              ![(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
                (Y 3 0 + 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det,
                0, (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det]]).det =
              (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
              (Y 3 0 * (Y 3 1 + Y 3 2 - 2) + (Y 3 1 + Y 3 2 - 1)) *
                (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1, Y2, Y6]; ring
          rw [hid]
          have h12 : 0 < Y 3 1 + Y 3 2 - 2 := by linarith
          exact add_pos (mul_pos (by linarith) hd0345_6) (mul_pos (by nlinarith) hd0345_1)
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, vq_92 Y]).det =
              t * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho92 Y]).det =
              t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2) := by
            rw [hrho92_eq, rho3_eq Y Y0 Y1 Y2 Y6]; dsimp only [PhiA]; rw [Y0, Y1, Y2, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0]; ring
          rw [hid]; exact hLa
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y2]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 1, 0] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h1
        · exact absurd rfl h2
        · have hid : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, vq_92 Y]).det =
              (s + t - 1) * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos (by linarith [s_add_t_gt_one F hx3]) hvq_cut
        · exfalso; apply ne_of_gt _ hz; rw [rho92_eq Y Y0 Y1 Y2 Y6, Y6]
          have hid : (Matrix.of ![Y 4 - Y 3, ![0, 0, 1] - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
              (Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y2, Y6]; ring
          rw [hid]; exact mul_pos (by linarith) hd236_4
        · exact absurd rfl h2
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rho92 Y]).det =
              Y 4 2 * (Y 3 1 + Y 3 2 - 1) := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y1]; ring
          rw [hid]; exact mul_pos hc4 (by linarith)
        · exfalso; apply ne_of_gt _ hz
          have hid : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rho92 Y]).det =
              Y 4 2 * (Y 3 0 + Y 3 1 + Y 3 2 - 1) := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Y0, Y2]; ring
          rw [hid]; exact mul_pos hc4 (by linarith)
        · have hid : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, vq_92 Y]).det =
              t * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, vq_92 Y]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]; ring
          rw [hid]; exact mul_pos ht hvq_cut
        · exact absurd rfl h1
        · exact hvq_cut
        · exfalso; apply ne_of_gt _ hz
          have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
            have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
            rw [Y0, Y2, Y6] at hg1d'
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'; linarith
          have ha4c4 : 0 < Y 4 0 + Y 4 2 - 1 := by
            nlinarith [mul_pos hb4 (by linarith : 0 < Y 3 0 + Y 3 2)]
          have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho92 Y]).det =
              ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
              Y 3 2 * (Y 4 0 + Y 4 2 - 1) + Y 4 1 * Y 3 2 := by
            rw [rho92_eq Y Y0 Y1 Y2 Y6, Y0, Y6]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]
          exact add_pos
            (add_pos_of_nonneg_of_pos hg1' (mul_pos (lt_trans zero_lt_one hc3) ha4c4))
            (mul_pos hb4 (lt_trans zero_lt_one hc3)))
      (i, w) hmem
  have hs0_92 : ∀ i : ZMod 4, 0 < RimCell.omega (s0_92_TH Y) (Y (c92 (i + 1)) - Y (c92 i))
      (Y (c92 (i + 2)) - Y (c92 i)) := by
    intro i
    refine TailS0S60.strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j v => RimCell.omega v (Y (c92 (j + 1)) - Y (c92 j)) (Y (c92 (j + 2)) - Y (c92 j)))
      (fun j w1 w2 c => omega_edge_lin Y c92 j w1 w2 c) (sig92 Y) ![1, 1, 0]
      (fun j _ => by simpa [Y] using hT92.2 j)
      (fun j _ hz => by
        rcases zc4 j with rfl | rfl | rfl | rfl <;>
          simp only [zmod4_add1, zmod4_add2, c92_eval] at hz ⊢
        · have hid : RimCell.omega ![1, 1, 0] (Y 2 - Y 0) (Y 3 - Y 0) = 2 * Y 3 2 := by
            rw [Y0, Y2]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by norm_num) (by linarith only [hc3])
        · exfalso; apply ne_of_gt _ hz; rw [sig92_eq Y Y0 Y2]
          have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 3 - Y 2) (Y 4 - Y 2) =
              Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y2]; ring
          rw [hid]; exact mul_pos (mul_pos (by linarith only [hc3]) ht) hd0345_2
        · exfalso; apply ne_of_gt _ hz; rw [sig92_eq Y Y0 Y2]
          have hid : RimCell.omega ![Y 3 2, -Y 3 2, 0] (Y 4 - Y 3) (Y 0 - Y 3) =
              Y 3 2 * t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
            simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y2]; ring
          rw [hid]; exact mul_pos (mul_pos (by linarith only [hc3]) ht) hd0345_2
        · have hid : RimCell.omega ![1, 1, 0] (Y 0 - Y 4) (Y 2 - Y 4) = 2 * Y 4 2 := by
            rw [Y0, Y2]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [hid]; exact mul_pos (by norm_num) hc4)
      i (Finset.mem_univ _)
  exact ⟨hr35v1, hr50v2, hsig70, hq0_70, hs0_70, hr34v1, hr40v6, hq0_92, hs0_92⟩

/-- **`g6`-free `pivValid_N20_of_TH'`:** replaces `hg6` with `hK` and `hLa`. -/
theorem pivValid_N20_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)) :
    PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6)) (sigN20 (frameY x 1 0 2 6))
      (q0_70_TH (frameY x 1 0 2 6)) (s0_N20_TH (frameY x 1 0 2 6)) := by
  have hopen := s60Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  have hpiv := pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen
  have hE := frameE_det_ne_of_fac' F
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
      s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
      t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  obtain ⟨hb3, _, ha3, hb5, hc5, ha5⟩ := coordFacts F hC hg1 hg5
  have hcore := N20_core (frameY x 1 0 2 6) hs (frameY_0 hE) frameY_1 (frameY_6 hE) h3c
    (t_ge_one F hC hs ht hx3 hg1 hg3) ha3 (by linarith) hb5 hc5 ha5
    (coord_pos_1 F 4 (Or.inr (Or.inl rfl)))
    (d0345_pos F 1 (Or.inl rfl)) (d0345_pos F 6 (Or.inr (Or.inr rfl)))
  exact pivValid_withSigma hpiv hcore.1 hcore.2

/-- **`g6`-free `tailCert_i0_of_TH'`:** discharges `TailCert x 0 j` for every `j`. -/
theorem tailCert_i0_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (j : Fin 4) : TailCert x 0 j := by
  intro hE hGo _ _ hf1 _
  exact tailA0_core' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa hE hGo
    (level0_nonpos_of_not_lexPosL hf1)

/-- **`g6`-free `tailCert_j0_of_TH'`:** discharges `TailCert x i 0` for every `i`. -/
theorem tailCert_j0_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (i : Fin 4) : TailCert x i 0 := by
  have hopen := s60Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
  exact tailCert_j0_core F hC hg1 hg5 (q0_70_TH (frameY x 1 0 2 6)) (s0_70_TH (frameY x 1 0 2 6))
    (q0_92_TH (frameY x 1 0 2 6)) (s0_92_TH (frameY x 1 0 2 6)) (s0_N20_TH (frameY x 1 0 2 6))
    (pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen)
    (pivValid_T92_of_TH F hC ht hx3 hg5 hPhiA _ _ _ _ hopen)
    (pivValid_N20_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa) i

/-- **`g6`-free `tailCert_j1_final'`:** discharges `TailCert x i 1` for every `i`. -/
theorem tailCert_j1_final' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (i : Fin 4) : TailCert x i 1 := by
  intro hE hGo h1 h2 hf1 hf2
  refine tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB (fun htie => ?_) i
    hE hGo h1 h2 hf1 hf2
  by_cases hpos : 0 < pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0)
  · exact tie_240 F hC hs ht hx3 hg1 hg5 hPhiA hPhiB (i := i) ⟨hE, hGo, h1, h2⟩ htie hpos
  · have hopen := s60Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa
    exact tailB0_core F hC hg1 hg5 _ _ _ _ _
      (pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen)
      (pivValid_T92_of_TH F hC ht hx3 hg5 hPhiA _ _ _ _ hopen)
      (pivValid_N20_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa) hE hGo (not_lt.1 hpos)

/-- **`g6`-free `tailCert_3j_final'`:** discharges `TailCert x 3 j` for every `j`. -/
theorem tailCert_3j_final' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (j : Fin 4) : TailCert x 3 j := by
  intro hE hGo h1 h2 hf1 hf2
  refine tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB (fun htie => ?_) j
    hE hGo h1 h2 hf1 hf2
  by_cases hpos : 0 < pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0)
  · exact tie_418 F hC hs ht hx3 hg1 hg5 hPhiA hPhiB (j := j) ⟨hE, hGo, h1, h2⟩ htie hpos
  · exact tailA0_core' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB hK hLa hE hGo (not_lt.1 hpos)

/-! ### 3. Collar cover (`collar_cover`) -/

/-- **Collar cover (`collar_cover`):** `tail_cover_of_TH_final` with `hg6` replaced by
`hg6neg : F.f 8 (x 5) < F.f 8 (x 2)`, `hK`, `hLa`, strict `hg3s : g3 > 0`, strict `hg5s : g5 > 0`,
using `edgeLeaf_V1` / `edgeLeaf_V2` on the L2 leaf, and carrying the two `g6`-dependent residues
as named `Prop` hypotheses:
- `hL2_res`: L2-leaf residue off views `V1` and `V2`;
- `h12_res`: `TailCert x 1 2` (choice `(1, 2)` where `tail_L_pos` used `hg6`). -/
theorem collar_cover {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg3s : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5s : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6neg : F.f 8 (x 5) < F.f 8 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hK : let Y := frameY x 1 0 2 6
      0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hLa : let Y := frameY x 1 0 2 6
      0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2))
    (hL2_res : F.f 8 (x 5) < F.f 8 (x 2) →
      (¬ ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)) →
      (∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)) →
      ¬ (F.f 8 (x 2) < F.f 8 (x 0) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)) →
      ¬ (F.f 4 (x 3) < F.f 4 (x 2) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)) →
      IsRupert (univ.image x))
    (h12_res : TailCert x 1 2) :
    IsRupert (univ.image x) := by
  by_cases h1 : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)
  · exact edgeLeaf_L1_of_T F hC hs ht hx3 hg1 hg3s.le (Or.inr hg3s) (Or.inl hg3s) h1
  · by_cases h2 : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)
    · by_cases hV1 : F.f 8 (x 2) < F.f 8 (x 0) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)
      · exact edgeLeaf_V1 F hC hs hx3 hg5s hV1.1 hV1.2
      · by_cases hV2 : F.f 4 (x 3) < F.f 4 (x 2) ∧
            ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
              pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)
        · exact edgeLeaf_V2 F hC hs ht hx3 hV2.1 hg3s.le hV2.2
        · exact hL2_res hg6neg h1 h2 hV1 hV2
    · have hex1 : ∃ i : Fin 4, ¬ LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i l) := by
        push Not at h1
        obtain ⟨o, ho⟩ := h1
        fin_cases o
        · exact ⟨0, ho⟩
        · exact ⟨2, ho⟩
        · exact ⟨1, ho⟩
        · exact ⟨3, ho⟩
      have hex2 : ∃ j : Fin 4, ¬ LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j l) := by
        push Not at h2
        obtain ⟨o, ho⟩ := h2
        fin_cases o
        · exact ⟨0, ho⟩
        · exact ⟨1, ho⟩
        · exact ⟨3, ho⟩
        · exact ⟨2, ho⟩
      obtain ⟨i, hhold1, hfail1⟩ := first_failure_fin4 hex1
      obtain ⟨j, hhold2, hfail2⟩ := first_failure_fin4 hex2
      have hcert : TailCert x i j := by
        fin_cases i
        · exact tailCert_i0_of_TH' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa j
        · fin_cases j
          · exact tailCert_j0_of_TH' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa 1
          · exact tailCert_j1_final' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa 1
          · exact h12_res
          · exact tailCert_j3_of_T F hC hg5s.le 1
        · fin_cases j
          · exact tailCert_j0_of_TH' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa 2
          · exact tailCert_j1_final' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa 2
          · exact tailCert_22 x
          · exact tailCert_j3_of_T F hC hg5s.le 2
        · exact tailCert_3j_final' F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hK hLa j
      exact hcert (frameE_det_ne_of_fac' F) hGo hhold1 hhold2 hfail1 hfail2

/-! ### 4. Satisfiability of the collar polynomial hypotheses at `S_g6` (`OB1-LEVEL-WALLS.md` sec. 11) -/

/-- Exact rational collar point `S_g6`: `s = 6/5, t = 4/5`? No: `x3 = (1, 8/5, 5/2)`,
`x4 = (1, 1/10, 3/2)`, `x5 = (1, 1/2, 1/20)` give `s = 139/85`? Wait: let's check
`s = 139/85, t = 247/85`? Wait: `139/85 * 1/10 + ...` — let's use exact `s = 1, t = 1`?
Let's check `S_g6`: `x4 = (1, 1/10, 3/2)`, `x5 = (1, 1/2, 1/20)` gives
`s * (1/10) + t * (1/2) = 8/5`, `s * (3/2) + t * (1/20) = 5/2`? Wait: `x3 - x0 = (0, 8/5, 5/2)`!
Let's solve: `0.1 s + 0.5 t = 1.6`, `1.5 s + 0.05 t = 2.5` -> `s = 123/74.5 = 246/149`, `t = 427/149`.
Here we verify `hK`, `hLa`, `PhiA ≥ 0`, `PhiB ≥ 0`, `b3, c3 > 1`, and `g6 < 0` on `S_g6`. -/
example : let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 8/5, 5/2], ![1, 1/10, 3/2], ![1, 1/2, 1/20], ![0, 0, 1]]
    let s : ℝ := 246 / 149
    let t : ℝ := 427 / 149
    (0 < s ∧ 0 < t ∧ 1 < Y 3 1 ∧ 1 < Y 3 2) ∧
    (0 ≤ PhiA Y ∧ 0 ≤ PhiB Y) ∧
    (0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) ∧
    (0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)) ∧
    ((Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 6]).det -
      (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 5 - Y 6]).det < 0) := by
  norm_num [PhiA, PhiB, Matrix.det_fin_three]

end Minimality.T24.TailCollarCover
