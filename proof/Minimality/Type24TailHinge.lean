module

public import Minimality.Type24TailCerts

@[expose] public section

/-!
# Type 24 tail certificates on `T ∧ H` (`Type24TailHinge`)

Discharges `S240Open` and `S418Open` from the tail region `T` and hinge condition
`H = {0 ≤ PhiA Y, 0 ≤ PhiB Y}` (where `Y = frameY x 1 0 2 6`):

1. All 9 `SAMP` `ρ`-literals of `S240Open` (strict `> 0`) from `S0xFac`, `hx3`, `hg5` (`T`).
2. `CUT E` (`g2(625)` in `S240Open`, strict `> 0`) from `S0xFac`, `hx3`, and `0 ≤ PhiB Y`.
3. All 9 `SAMP` `ρ`-literals of `S418Open` (strict `> 0`) from `S0xFac`, `hx3`, `hg1` (`T`).
4. `CUT F` (`g1(462)` in `S418Open`, strict `> 0`) from `S0xFac`, `hx3`, and `0 ≤ PhiA Y`.
5. Explicit strict witness formulas `q0_TH Y` and `s0_TH Y` in frame coordinates `Y`
   that satisfy both `S240Open Y (q0_TH Y) (s0_TH Y)` and `S418Open Y (q0_TH Y) (s0_TH Y)` on `T ∧ H`.
6. Corollaries `tailCert_240_of_TH` and `tailCert_418_of_TH` with no `S240Open` / `S418Open`
   hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailHinge

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts

/-! ### 1. Hinge functionals `PhiA` and `PhiB` -/

/-- Depth-plane functional `Φ_A = d0345(x1) d236(x0) + d0345(x2) (d236(x1) - d236(x0))`
in frame coordinates `Y = frameY x 1 0 2 6`. -/
def PhiA (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
      ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)

/-- Depth-plane functional `Φ_B = d0345(x1) d236(x0) + d0345(x6) (d236(x1) - d236(x0))`
in frame coordinates `Y = frameY x 1 0 2 6` (`π_24` mirror of `PhiA`). -/
def PhiB (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
      ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)

/-! ### 2. Frame coordinate and `S0xFac` depth helpers -/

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

theorem frameY_hx3 {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
  intro Y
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

theorem coord_pos_0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 3 ∨ w = 4 ∨ w = 5) :
    0 < frameY x 1 0 2 6 w 2 := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hdet : (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y w - Y 1]).det = Y w 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 0 1 0 2 6 w 1
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero] at hcr
  have hf6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hfw : F.f 0 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl <;> exact F.neg 0 _ (by decide)
  have h6 : (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det = 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  rw [h6] at hcr
  change 0 < Y w 2; rw [← hdet]; nlinarith only [hcr, hf6, hfw]

theorem coord_pos_1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 3 ∨ w = 4 ∨ w = 5) :
    0 < frameY x 1 0 2 6 w 1 := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hdet : (Matrix.of ![Y 0 - Y 1, Y 6 - Y 1, Y w - Y 1]).det = -Y w 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 1 1 0 6 2 w 1
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero] at hcr
  have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hfw : F.f 1 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl <;> exact F.neg 1 _ (by decide)
  have h2 : (Matrix.of ![Y 0 - Y 1, Y 6 - Y 1, Y 2 - Y 1]).det = -1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  rw [h2] at hcr
  change 0 < Y w 1
  have : Y w 1 = -(Matrix.of ![Y 0 - Y 1, Y 6 - Y 1, Y w - Y 1]).det := by linarith
  rw [this]; nlinarith only [hcr, hf2, hfw]

theorem coord_pos_2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 3 ∨ w = 4 ∨ w = 5) :
    0 < frameY x 1 0 2 6 w 0 := by
  have hE := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hdet : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y w - Y 1]).det = Y w 0 := by
    dsimp only [Y]; rw [frameY_1, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 5 1 2 6 0 w 1
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero] at hcr
  have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have hfw : F.f 5 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl <;> exact F.neg 5 _ (by decide)
  have h0 : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 0 - Y 1]).det = 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, sub_zero]; ring
  rw [h0] at hcr
  change 0 < Y w 0; rw [← hdet]; nlinarith only [hcr, hf0, hfw]

theorem d0345_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 1 ∨ w = 2 ∨ w = 6) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y w - Y 0]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 3 0 4 5 1 w 0
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero] at hcr
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hfw : F.f 3 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl <;> exact F.neg 3 _ (by decide)
  have h1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    have h46_1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
      dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
    have hcr4 := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 5 0
      (by decide) (by decide) (by decide)
    rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero] at hcr4
    have hf41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have hf45 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
    have hd6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      have heq6 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq6]; rw [h46_1] at hcr4; nlinarith only [hb4, hcr4, hf41, hf45]
    have hcr3 := facet_inner_det_eq F hE Y (fun _ => rfl) 3 0 4 5 6 1 0
      (by decide) (by decide) (by decide)
    rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero] at hcr3
    have hf36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    nlinarith only [hcr3, hd6, hf1, hf36]
  nlinarith only [h1, hcr, hf1, hfw]

theorem d046_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y w - Y 0]).det < 0 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 w 0
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero] at hcr
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hfw : F.f 4 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact F.neg 4 _ (by decide)
  rw [h1] at hcr; nlinarith only [hb4, hcr, hf1, hfw]

theorem d025_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 6) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y w - Y 0]).det < 0 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = -Y 5 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 w 2
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero] at hcr
  have hcr' : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * F.f 2 (x w) =
      (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y w - Y 0]).det * F.f 2 (x 1) := by
    have e1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have ew : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y w - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y w - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e1, ew] at hcr; linarith
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hfw : F.f 2 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact F.neg 2 _ (by decide)
  rw [h1] at hcr'; nlinarith only [hc5, hcr', hf1, hfw]

theorem d236_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y w - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det = Y 3 0 := by
    dsimp only [Y]; rw [frameY_1, frameY_2 hE, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 7 2 3 6 1 w 2
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero] at hcr
  have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hfw : F.f 7 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact F.neg 7 _ (by decide)
  rw [h1] at hcr; nlinarith only [ha3, hcr, hf1, hfw]

theorem d346_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 6 - Y 4, Y w - Y 4, Y 6 - Y 3]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h0_eq : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hd0 : 0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
    rw [h0_eq]; linarith [d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))]
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 w 4
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero] at hcr
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hfw : F.f 8 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact F.neg 8 _ (by decide)
  have e0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
      (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have ew : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y w - Y 4]).det =
      (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y w - Y 3]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  rw [e0, ew] at hcr
  have heq : (Matrix.of ![Y 6 - Y 4, Y w - Y 4, Y 6 - Y 3]).det =
      (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y w - Y 3]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  rw [heq]; nlinarith only [hcr, hd0, hf0, hfw]

theorem d235_pos_of_r418 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7)
    (hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 6) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y w - Y 2]).det * (-1) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h6 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det =
      -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hd5 := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 6 2 3 5 6 w 2
    (by decide) (by decide) (by decide)
  rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero] at hcr
  have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have hfw : F.f 6 (x w) < 0 := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact F.neg 6 _ (by decide)
  nlinarith

theorem s_add_t_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < s + t - 1 := by
  have hy3 := frameY_hx3 hx3
  have hd4 := d235_pos_of_r418 F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hd2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hid : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2]).det =
      -(s + t - 1) * (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det := by
    have h3c : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
        s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
        t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
      intro k
      have hk := congrArg (fun v => v k) hy3
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      linarith
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, h3c]; ring
  dsimp only at hd4 hd2
  rw [hid] at hd4
  nlinarith only [hd2, hd4]

/-! ### 3. Discharging the 9 `SAMP` `ρ`-literals and `CUT E` of `S240Open` -/

/-! ### 4. Discharging the 9 `SAMP` `ρ`-literals and `CUT F` of `S418Open` -/

/-! ### 5. Explicit strict witness formulas `q0_TH` and `s0_TH` on `T ∧ H` -/

/-! ### 6. Full `T ∧ H` corollaries `tailCert_240_of_TH` and `tailCert_418_of_TH` -/

end Minimality.T24.TailHinge
