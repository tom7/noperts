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

theorem g5_det_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = -Y 5 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 6 3
    (by decide) (by decide) (by decide)
  have hcr' : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * ⟪F.N 2, x 6 - x 3⟫ =
      (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det * F.f 2 (x 1) := by
    have e1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have e2 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e1, e2] at hcr; linarith
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h63 : 0 ≤ ⟪F.N 2, x 6 - x 3⟫ := by rw [F.inner_sub]; linarith
  rw [h1] at hcr'; nlinarith only [h63, hc5, hcr', hf1]

theorem g1_det_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 3 2
    (by decide) (by decide) (by decide)
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h32 : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  rw [h1] at hcr; nlinarith only [h32, hb4, hcr, hf1]

/-! ### 3. Discharging the 9 `SAMP` `ρ`-literals and `CUT E` of `S240Open` -/

theorem s240_samp_and_cutE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho240 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho240 Y]).det ∧
    0 < RimCell.omega (sig240 Y) (Y 2 - Y 6) (Y 5 - Y 6) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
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
  have hd0345_1 := d0345_pos F 1 (Or.inl rfl)
  have hd0345_2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd046_1 := d046_neg F 1 (Or.inl rfl)
  have hd046_2 := d046_neg F 2 (Or.inr (Or.inl rfl))
  have hd025_6 := d025_neg F 6 (Or.inr (Or.inr (Or.inr rfl)))
  have hd236_5 := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have ha5 : 0 < Y 5 0 := coord_pos_2 F 5 (Or.inr (Or.inr rfl))
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hg5_det := g5_det_nonneg F hg5
  have hst1 := s_add_t_gt_one F hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r04v1: d046(1) + t * d0345(1) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id1 : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 6 - Y 3]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det +
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id1]; exact mul_pos hdr (by nlinarith)
  · -- r04v2: d046(2) + t * d0345(2) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id2 : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 6 - Y 3]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det +
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id2]; exact mul_pos hdr (by nlinarith)
  · -- r04v5: d0345(6) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id3 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id3]; exact mul_pos hdr hd0345_6
  · -- r25v1: (-d025(6)) * det = c5 * d236(5) + a5 * g5 > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id4 : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 6 - Y 3]).det =
        Y 5 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det +
        Y 5 0 * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hpos : 0 < (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 6 - Y 3]).det := by nlinarith
    exact mul_pos hdr hpos
  · -- r25v4: s * det = (s + t - 1) * g5 + d236(5) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id5 : s * (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 6 - Y 3]).det =
        (s + t - 1) * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det +
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hpos : 0 < (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 6 - Y 3]).det := by nlinarith
    exact mul_pos hdr hpos
  · -- r50v1: (-d025(6)) * det = s * c5 * d0345(6) + b5 * g5 > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id6 : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 6 - Y 3]).det =
        s * Y 5 2 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
        Y 5 1 * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hm := mul_pos (mul_pos hs hc5) hd0345_6
    have hpos : 0 < (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 6 - Y 3]).det := by nlinarith
    exact mul_pos hdr hpos
  · -- r50v3: s * d0345(6) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id7 : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 6 - Y 3]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id7]; exact mul_pos hdr (mul_pos hs hd0345_6)
  · -- r50v4: d0345(6) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id8 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 3]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id8]; exact mul_pos hdr hd0345_6
  · -- r50v6: s * d0345(6) > 0
    rw [rho240_eq_smul Y, hdet_smul]
    have id9 : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 6 - Y 3]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id9]; exact mul_pos hdr (mul_pos hs hd0345_6)
  · -- CUT E: g2(625) > 0 from 0 ≤ PhiB Y
    rw [sig240_eq_smul Y, hom_smul]
    set cutE := (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 0 - Y 4]).det
    have heq : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 4 - Y 0]).det = -cutE := by
      simp only [cutE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    have hcutE : 0 < cutE := by
      by_contra hle
      push Not at hle
      set d046_2 := -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
      set d025_6 := -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
      have idE : Y 5 1 * (d046_2 - cutE) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det +
          d025_6 * PhiB Y =
          (Y 5 1 * cutE - Y 4 1 * d025_6) * (s * (d046_2 - cutE) + d025_6) := by
        dsimp only [d046_2, d025_6, cutE, PhiB]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
        rw [Y0, Y1, Y2, Y6]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hW : 0 < d046_2 - cutE := by linarith
      have hlhs : 0 < Y 5 1 * (d046_2 - cutE) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det +
          d025_6 * PhiB Y := by
        have h1 : 0 < Y 5 1 * (d046_2 - cutE) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
          mul_pos (mul_pos hb5 hW) hd236_5
        have h2 : 0 ≤ d025_6 * PhiB Y := mul_nonneg (by linarith) hPhiB
        linarith
      have hrhs : (Y 5 1 * cutE - Y 4 1 * d025_6) * (s * (d046_2 - cutE) + d025_6) < 0 :=
        mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
      linarith
    rw [heq]; exact mul_pos_of_neg_of_neg hds (neg_lt_zero.mpr hcutE)

/-! ### 4. Discharging the 9 `SAMP` `ρ`-literals and `CUT F` of `S418Open` -/

theorem s418_samp_and_cutF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho418 Y]).det ∧
    0 < (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho418 Y]).det ∧
    0 < RimCell.omega (sig418 Y) (Y 6 - Y 4) (Y 2 - Y 4) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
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
  have hd0345_1 := d0345_pos F 1 (Or.inl rfl)
  have hd0345_2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have hd0345_6 := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have hd046_2 := d046_neg F 2 (Or.inr (Or.inl rfl))
  have hd025_1 := d025_neg F 1 (Or.inl rfl)
  have hd025_6 := d025_neg F 6 (Or.inr (Or.inr (Or.inr rfl)))
  have hd236_4 := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have ha4 : 0 < Y 4 0 := coord_pos_2 F 4 (Or.inr (Or.inl rfl))
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < Y 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hg1_det := g1_det_nonneg F hg1
  have hst1 := s_add_t_gt_one F hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r04v1: (-d046(2)) * det = t * b4 * d0345(2) + c4 * g1 > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id1 : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det *
        (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 2 - Y 3]).det =
        t * Y 4 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
        Y 4 2 * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hm := mul_pos (mul_pos ht hb4) hd0345_2
    have hpos : 0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 2 - Y 3]).det := by nlinarith
    have heq : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 2 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; nlinarith only [hdr, hpos]
  · -- r04v2: t * d0345(2) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id2 : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det =
        -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id2, show -dr418 Y * -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) =
        dr418 Y * (t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) by ring]
    exact mul_pos hdr (mul_pos ht hd0345_2)
  · -- r04v3: t * d0345(2) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id3 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det =
        -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id3, show -dr418 Y * -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) =
        dr418 Y * (t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) by ring]
    exact mul_pos hdr (mul_pos ht hd0345_2)
  · -- r04v5: d0345(2) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id4 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id4]; nlinarith
  · -- r46v1: (-d046(2)) * det = b4 * d236(4) + a4 * g1 > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id5 : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det *
        (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 2 - Y 3]).det =
        Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det +
        Y 4 0 * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y1, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hpos : 0 < (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 2 - Y 3]).det := by nlinarith
    have heq : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 2 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; nlinarith
  · -- r46v5: t * det = (s + t - 1) * g1 + d236(4) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id6 : t * (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 2 - Y 3]).det =
        (s + t - 1) * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y2, Y6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hpos : 0 < (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 2 - Y 3]).det := by nlinarith
    have heq : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 2 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; nlinarith
  · -- r50v1: d025(1) + s * d0345(1) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id7 : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 3 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]
      rw [Y0, Y1, Y2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [id7]
    have hpos : 0 < -((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
      have hm := mul_pos hs hd0345_1
      linarith
    have heq' : -dr418 Y * ((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) =
        dr418 Y * (-((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)) := by ring
    rw [heq']; exact mul_pos hdr hpos
  · -- r50v4: d0345(2) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id8 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id8]; nlinarith
  · -- r50v6: d025(6) + s * d0345(6) > 0
    rw [rho418_eq_smul Y, hdet_smul]
    have id9 : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 3 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, h3c]; ring
    rw [id9]
    have hpos : 0 < -((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
      have hm := mul_pos hs hd0345_6
      linarith
    have heq' : -dr418 Y * ((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) =
        dr418 Y * (-((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det)) := by ring
    rw [heq']; exact mul_pos hdr hpos
  · -- CUT F: g1(462) > 0 from 0 ≤ PhiA Y
    rw [sig418_eq_smul Y, hom_smul]
    set cutF := (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 0 - Y 5]).det
    have heq : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 5 - Y 0]).det = -cutF := by
      simp only [cutF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    have hcutF : 0 < cutF := by
      by_contra hle
      push Not at hle
      set d025_6 := -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
      set d046_2 := -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
      have idF : Y 4 2 * (d025_6 - cutF) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det +
          d046_2 * PhiA Y =
          (Y 4 2 * cutF - Y 5 2 * d046_2) * (t * (d025_6 - cutF) + d046_2) := by
        dsimp only [d025_6, d046_2, cutF, PhiA]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c]
        rw [Y0, Y1, Y2, Y6]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hW : 0 < d025_6 - cutF := by linarith
      have hlhs : 0 < Y 4 2 * (d025_6 - cutF) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det +
          d046_2 * PhiA Y := by
        have h1 : 0 < Y 4 2 * (d025_6 - cutF) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det :=
          mul_pos (mul_pos hc4 hW) hd236_4
        have h2 : 0 ≤ d046_2 * PhiA Y := mul_nonneg (by linarith) hPhiA
        linarith
      have hrhs : (Y 4 2 * cutF - Y 5 2 * d046_2) * (t * (d025_6 - cutF) + d046_2) < 0 :=
        mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
      linarith
    rw [heq]; exact mul_pos_of_neg_of_neg hds (neg_lt_zero.mpr hcutF)

/-! ### 5. Explicit strict witness formulas `q0_TH` and `s0_TH` on `T ∧ H` -/

noncomputable def lqDet (Y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) (w : Fin 7) (v : Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), v]).det

noncomputable def lsOm (Y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) (v : Fin 3 → ℝ) : ℝ :=
  RimCell.omega v (Y (c04625 (i + 1)) - Y (c04625 i)) (Y (c04625 (i + 2)) - Y (c04625 i))

noncomputable def qBase (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  rho240 Y + rho418 Y

noncomputable def sBase (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  sig240 Y + sig418 Y

noncomputable def qPairs : Finset (ZMod 5 × Fin 7) :=
  Finset.univ.filter fun p : ZMod 5 × Fin 7 =>
    p.2 ≠ c04625 p.1 ∧ p.2 ≠ c04625 (p.1 + 1) ∧ ¬(p.1 = 2 ∧ p.2 = 3)

noncomputable def sIndices : Finset (ZMod 5) :=
  Finset.univ.filter fun i : ZMod 5 => i ≠ 4

/-- Explicit strict witness `q0` in frame coordinates `Y = frameY x 1 0 2 6`:
`rho240 Y + rho418 Y + ε_q • (Y 0 - Y 6)` where `ε_q = m_q / (2 * (1 + M_q))`. -/
noncomputable def q0_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let mq := Finset.inf' qPairs ⟨(0, 1), by decide⟩ fun p => lqDet Y p.1 p.2 (qBase Y)
  let Mq := Finset.sup' qPairs ⟨(0, 1), by decide⟩ fun p => |lqDet Y p.1 p.2 (Y 0 - Y 6)|
  qBase Y + (mq / (2 * (1 + Mq))) • (Y 0 - Y 6)

/-- Explicit strict witness `s0` in frame coordinates `Y = frameY x 1 0 2 6`:
`sig240 Y + sig418 Y + ε_s • (Y 1 - Y 0)` where `ε_s = m_s / (2 * (1 + M_s))`. -/
noncomputable def s0_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ms := Finset.inf' sIndices ⟨0, by decide⟩ fun i => lsOm Y i (sBase Y)
  let Ms := Finset.sup' sIndices ⟨0, by decide⟩ fun i => |lsOm Y i (Y 1 - Y 0)|
  sBase Y + (ms / (2 * (1 + Ms))) • (Y 1 - Y 0)

private theorem lqDet_add (Y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) (w : Fin 7)
    (u v : Fin 3 → ℝ) (c : ℝ) :
    lqDet Y i w (u + c • v) = lqDet Y i w u + c * lqDet Y i w v := by
  simp only [lqDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem lsOm_add (Y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) (u v : Fin 3 → ℝ) (c : ℝ) :
    lsOm Y i (u + c • v) = lsOm Y i u + c * lsOm Y i v := by
  simp only [lsOm, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem zc5'' (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem c04625_eval' :
    c04625 0 = 0 ∧ c04625 1 = 4 ∧ c04625 2 = 6 ∧ c04625 3 = 2 ∧ c04625 4 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem zmod5_add1'' :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2'' :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

theorem q0_TH_strict {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ c04625 i → w ≠ c04625 (i + 1) →
      0 < (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), q0_TH Y]).det := by
  intro Y
  have hs240 := s240_samp_and_cutE F hC hs ht hx3 hg5 hPhiB
  have hs418 := s418_samp_and_cutF F hs ht hx3 hg1 hPhiA
  rcases hs240 with ⟨hr01_2, hr02_2, hr05_2, hr21_2, hr24_2, hr51_2, hr53_2, hr54_2, hr56_2, _⟩
  rcases hs418 with ⟨hr01_4, hr02_4, hr03_4, hr05_4, hr11_4, hr15_4, hr51_4, hr54_4, hr56_4, _⟩
  have hdr2 := dr240_pos F hC ht hx3
  have hdr4 := dr418_pos F
  have hdet_smul : ∀ (u v w : Fin 3 → ℝ) (k : ℝ),
      (Matrix.of ![u, v, k • w]).det = k * (Matrix.of ![u, v, w]).det := fun u v w k => by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
  have hbase_pos : ∀ p ∈ qPairs, 0 < lqDet Y p.1 p.2 (qBase Y) := by
    intro ⟨i, w⟩ hp
    simp only [qPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hwi, hwi1, hnot23⟩
    have hsum : lqDet Y i w (qBase Y) =
        (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), rho240 Y]).det +
        (Matrix.of ![Y (c04625 (i + 1)) - Y (c04625 i), Y w - Y (c04625 i), rho418 Y]).det := by
      simp only [lqDet, qBase, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring
    rw [hsum]
    rcases zc5'' i with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1'', c04625_eval'] at hwi hwi1 hnot23 ⊢
    all_goals try exact absurd rfl hwi
    all_goals try exact absurd rfl hwi1
    all_goals try contradiction
    all_goals try with_reducible exact add_pos hr01_2 hr01_4
    all_goals try with_reducible exact add_pos hr02_2 hr02_4
    all_goals try with_reducible exact add_pos hr05_2 hr05_4
    all_goals try with_reducible exact add_pos hr51_2 hr51_4
    all_goals try with_reducible exact add_pos hr54_2 hr54_4
    all_goals try with_reducible exact add_pos hr56_2 hr56_4
    · -- i=0, w=3 (r04v3): rho240 > 0, rho418 > 0
      have hd3 := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
      have heq2 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho240 Y]).det =
          dr240 Y * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) := by
        rw [rho240_eq_smul Y, hdet_smul]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have h2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho240 Y]).det := by rw [heq2]; nlinarith
      exact add_pos h2 hr03_4
    · -- i=0, w=6 (r04v6): rho240 > 0, rho418 ≥ 0
      have hd3 := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
      have heq2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho240 Y]).det =
          dr240 Y * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) := by
        rw [rho240_eq_smul Y, hdet_smul]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have h2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho240 Y]).det := by rw [heq2]; nlinarith
      have hg1d := g1_det_nonneg F hg1
      have heq4 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho418 Y]).det =
          dr418 Y * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
        rw [rho418_eq_smul Y, hdet_smul]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have h4 : 0 ≤ (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho418 Y]).det := by rw [heq4]; nlinarith
      linarith
    · -- i=1, w=0 (r46v0): rho240 > 0, rho418 ≥ 0
      have hd3 := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
      have heq2 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho240 Y]).det =
          dr240 Y * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) := by
        rw [rho240_eq_smul Y, hdet_smul]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have h2 : 0 < (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho240 Y]).det := by rw [heq2]; nlinarith
      have hg1d := g1_det_nonneg F hg1
      have heq4 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho418 Y]).det =
          dr418 Y * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
        rw [rho418_eq_smul Y, hdet_smul]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have h4 : 0 ≤ (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho418 Y]).det := by rw [heq4]; nlinarith
      linarith
    · -- i=1, w=1 (r46v1): rho240 > 0, rho418 > 0
      have hd := d346_pos F 1 (Or.inr (Or.inl rfl))
      rw [rho240_eq_smul Y, hdet_smul]
      exact add_pos (mul_pos hdr2 hd) hr11_4
    · -- i=1, w=2 (r46v2): rho240 > 0, rho418 > 0
      have hd2 := d346_pos F 2 (Or.inr (Or.inr (Or.inl rfl)))
      have hd4 := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq4 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq4]; nlinarith
    · -- i=1, w=3 (r46v3): rho240 = 0, rho418 > 0
      have hd4 := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 6 - Y 3]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=1, w=5 (r46v5): rho240 > 0, rho418 > 0
      have hd := d346_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
      rw [rho240_eq_smul Y, hdet_smul]
      exact add_pos (mul_pos hdr2 hd) hr15_4
    · -- i=2, w=0 (r62v0): rho240 > 0, rho418 > 0
      have hd2 := d236_pos F 0 (Or.inl rfl)
      have hd4 := d235_pos_of_r418 F 0 (Or.inl rfl)
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=2, w=1 (r62v1): rho240 > 0, rho418 > 0
      have hd2 := d236_pos F 1 (Or.inr (Or.inl rfl))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=2, w=4 (r62v4): rho240 > 0, rho418 > 0
      have hd2 := d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=2, w=5 (r62v5): rho240 > 0, rho418 > 0
      have hd2 := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 3 - Y 2]).det =
          -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=3, w=0 (r25v0): rho240 ≥ 0, rho418 > 0
      have hg5d := g5_det_nonneg F hg5
      have hd025_3 := d025_neg F 3 (Or.inr (Or.inl rfl))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det =
          (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4]; nlinarith
    · -- i=3, w=1 (r25v1): rho240 > 0, rho418 > 0
      have hd := d235_pos_of_r418 F 1 (Or.inr (Or.inl rfl))
      rw [rho418_eq_smul Y, hdet_smul]
      have heq4 : (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 3 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq4, show (-dr418 Y) * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det =
          dr418 Y * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)) by ring]
      exact add_pos hr21_2 (mul_pos hdr4 hd)
    · -- i=3, w=3 (r25v3): rho240 > 0, rho418 = 0
      have hd := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 3 - Y 2]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4, mul_zero, add_zero]
      exact mul_pos hdr2 hd
    · -- i=3, w=4 (r25v4): rho240 > 0, rho418 > 0
      have hd := d235_pos_of_r418 F 4 (Or.inr (Or.inr (Or.inl rfl)))
      rw [rho418_eq_smul Y, hdet_smul]
      have heq4 : (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 3 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq4, show (-dr418 Y) * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det =
          dr418 Y * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * (-1)) by ring]
      exact add_pos hr24_2 (mul_pos hdr4 hd)
    · -- i=3, w=6 (r25v6): rho240 > 0, rho418 > 0
      have hd2 := d236_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
      have hd4 := d235_pos_of_r418 F 6 (Or.inr (Or.inr (Or.inr rfl)))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 6 - Y 3]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 3 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4, show (-dr418 Y) * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det =
          dr418 Y * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1)) by ring]
      exact add_pos (mul_pos hdr2 hd2) (mul_pos hdr4 hd4)
    · -- i=4, w=2 (r50v2): rho240 ≥ 0, rho418 > 0
      have hg5d := g5_det_nonneg F hg5
      have hd025_3 := d025_neg F 3 (Or.inr (Or.inl rfl))
      rw [rho240_eq_smul Y, rho418_eq_smul Y, hdet_smul, hdet_smul]
      have heq2 : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 6 - Y 3]).det =
          (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq4 : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 3 - Y 2]).det =
          (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq2, heq4, show (-dr418 Y) * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det =
          dr418 Y * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det) by ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hdr2.le hg5d) (mul_pos hdr4 (neg_pos.mpr hd025_3))
    · -- i=4, w=3 (r50v3): rho240 > 0, rho418 > 0
      have hd := d235_pos_of_r418 F 0 (Or.inl rfl)
      rw [rho418_eq_smul Y, hdet_smul]
      have heq4 : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 3 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq4, show (-dr418 Y) * (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det =
          dr418 Y * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1)) by ring]
      exact add_pos hr53_2 (mul_pos hdr4 hd)
  set mq := Finset.inf' qPairs ⟨(0, 1), by decide⟩ fun p => lqDet Y p.1 p.2 (qBase Y)
  set Mq := Finset.sup' qPairs ⟨(0, 1), by decide⟩ fun p => |lqDet Y p.1 p.2 (Y 0 - Y 6)|
  have hmq : 0 < mq := (Finset.lt_inf'_iff _).mpr hbase_pos
  have hMq : 0 ≤ Mq := by
    have hmem : ((0 : ZMod 5), (1 : Fin 7)) ∈ qPairs := by decide
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun p : ZMod 5 × Fin 7 =>
      |lqDet Y p.1 p.2 (Y 0 - Y 6)|) hmem)
  have heps : 0 < mq / (2 * (1 + Mq)) := div_pos hmq (by linarith)
  intro i w hwi hwi1
  change 0 < lqDet Y i w (q0_TH Y)
  dsimp only [q0_TH]
  rw [lqDet_add]
  by_cases h23 : i = 2 ∧ w = 3
  · rcases h23 with ⟨rfl, rfl⟩
    have h0 : lqDet Y 2 3 (qBase Y) = 0 := by
      simp only [lqDet, qBase, zmod5_add1'', c04625_eval', rho240_eq_smul Y, rho418_eq_smul Y,
        Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hd : lqDet Y 2 3 (Y 0 - Y 6) = (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      simp only [lqDet, zmod5_add1'', c04625_eval', Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h0, zero_add, hd]
    exact mul_pos heps (d236_pos F 0 (Or.inl rfl))
  · have hmem : (i, w) ∈ qPairs := by
      simp only [qPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hwi, hwi1, h23⟩
    have hle_base : mq ≤ lqDet Y i w (qBase Y) :=
      Finset.inf'_le (fun p : ZMod 5 × Fin 7 => lqDet Y p.1 p.2 (qBase Y)) hmem
    have hle_pert : |lqDet Y i w (Y 0 - Y 6)| ≤ Mq :=
      Finset.le_sup' (fun p : ZMod 5 × Fin 7 => |lqDet Y p.1 p.2 (Y 0 - Y 6)|) hmem
    have hbound : -(1 + Mq) ≤ lqDet Y i w (Y 0 - Y 6) := by
      have := neg_abs_le (lqDet Y i w (Y 0 - Y 6))
      linarith
    have hmul : -(mq / 2) ≤ (mq / (2 * (1 + Mq))) * lqDet Y i w (Y 0 - Y 6) := by
      have h1 : (mq / (2 * (1 + Mq))) * (-(1 + Mq)) = -(mq / 2) := by
        field_simp [show (1 + Mq) ≠ 0 by linarith]
      have := mul_le_mul_of_nonneg_left hbound heps.le
      linarith
    linarith

theorem s0_TH_strict {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    ∀ i : ZMod 5, 0 < RimCell.omega (s0_TH Y) (Y (c04625 (i + 1)) - Y (c04625 i))
      (Y (c04625 (i + 2)) - Y (c04625 i)) := by
  intro Y
  have hs240 := s240_samp_and_cutE F hC hs ht hx3 hg5 hPhiB
  have hs418 := s418_samp_and_cutF F hs ht hx3 hg1 hPhiA
  rcases hs240 with ⟨_, _, _, _, _, _, _, _, _, hg2_2⟩
  rcases hs418 with ⟨_, _, _, _, _, _, _, _, _, hg1_4⟩
  have hbase_pos : ∀ i ∈ sIndices, 0 < lsOm Y i (sBase Y) := by
    intro i hi
    simp only [sIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hsum : lsOm Y i (sBase Y) =
        RimCell.omega (sig240 Y) (Y (c04625 (i + 1)) - Y (c04625 i))
          (Y (c04625 (i + 2)) - Y (c04625 i)) +
        RimCell.omega (sig418 Y) (Y (c04625 (i + 1)) - Y (c04625 i))
          (Y (c04625 (i + 2)) - Y (c04625 i)) := by
      simp only [lsOm, sBase, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring
    rw [hsum]
    rcases zc5'' i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [zmod5_add1'', zmod5_add2'', c04625_eval'] at hi ⊢
    · -- i=0: sig240 = 0, sig418 > 0
      have hds4 := ds418_neg F
      have hd6 := d0345_pos F 6 (Or.inr (Or.inr rfl))
      have heq2 : RimCell.omega (sig240 Y) (Y 4 - Y 0) (Y 6 - Y 0) = 0 := by
        rw [sig240_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have heq4 : RimCell.omega (sig418 Y) (Y 4 - Y 0) (Y 6 - Y 0) =
          ds418 Y * (-(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
        rw [sig418_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq2, heq4, zero_add]
      exact mul_pos_of_neg_of_neg hds4 (neg_lt_zero.mpr hd6)
    · -- i=1: sig240 > 0, sig418 > 0 (hg1_4)
      have hds2 := ds240_neg F
      have hd2 := d046_neg F 2 (Or.inr (Or.inl rfl))
      have heq2 : RimCell.omega (sig240 Y) (Y 6 - Y 4) (Y 2 - Y 4) =
          ds240 Y * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
        rw [sig240_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have hpos2 : 0 < RimCell.omega (sig240 Y) (Y 6 - Y 4) (Y 2 - Y 4) := by
        rw [heq2]; exact mul_pos_of_neg_of_neg hds2 hd2
      exact add_pos hpos2 hg1_4
    · -- i=2: sig240 > 0 (hg2_2), sig418 > 0
      have hds4 := ds418_neg F
      have hd6 := d025_neg F 6 (Or.inr (Or.inr (Or.inr rfl)))
      have heq4 : RimCell.omega (sig418 Y) (Y 2 - Y 6) (Y 5 - Y 6) =
          ds418 Y * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        rw [sig418_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have hpos4 : 0 < RimCell.omega (sig418 Y) (Y 2 - Y 6) (Y 5 - Y 6) := by
        rw [heq4]; exact mul_pos_of_neg_of_neg hds4 hd6
      exact add_pos hg2_2 hpos4
    · -- i=3: sig240 > 0, sig418 = 0
      have hds2 := ds240_neg F
      have hd2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
      have heq2 : RimCell.omega (sig240 Y) (Y 5 - Y 2) (Y 0 - Y 2) =
          ds240 Y * (-(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
        rw [sig240_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have heq4 : RimCell.omega (sig418 Y) (Y 5 - Y 2) (Y 0 - Y 2) = 0 := by
        rw [sig418_eq_smul Y]
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq2, heq4, add_zero]
      exact mul_pos_of_neg_of_neg hds2 (neg_lt_zero.mpr hd2)
    · exact absurd rfl hi
  set ms := Finset.inf' sIndices ⟨0, by decide⟩ fun i => lsOm Y i (sBase Y)
  set Ms := Finset.sup' sIndices ⟨0, by decide⟩ fun i => |lsOm Y i (Y 1 - Y 0)|
  have hms : 0 < ms := (Finset.lt_inf'_iff _).mpr hbase_pos
  have hMs : 0 ≤ Ms := by
    have hmem : (0 : ZMod 5) ∈ sIndices := by decide
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i : ZMod 5 => |lsOm Y i (Y 1 - Y 0)|) hmem)
  have heps : 0 < ms / (2 * (1 + Ms)) := div_pos hms (by linarith)
  intro i
  change 0 < lsOm Y i (s0_TH Y)
  dsimp only [s0_TH]
  rw [lsOm_add]
  by_cases hi4 : i = 4
  · subst hi4
    have h0 : lsOm Y 4 (sBase Y) = 0 := by
      simp only [lsOm, sBase, zmod5_add1'', zmod5_add2'', c04625_eval', sig240_eq_smul Y,
        sig418_eq_smul Y, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]; ring
    have hd : lsOm Y 4 (Y 1 - Y 0) = (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [lsOm, zmod5_add1'', zmod5_add2'', c04625_eval', RimCell.omega,
        Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [h0, zero_add, hd]
    exact mul_pos heps (d0345_pos F 1 (Or.inl rfl))
  · have hmem : i ∈ sIndices := by
      simp only [sIndices, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi4
    have hle_base : ms ≤ lsOm Y i (sBase Y) :=
      Finset.inf'_le (fun j : ZMod 5 => lsOm Y j (sBase Y)) hmem
    have hle_pert : |lsOm Y i (Y 1 - Y 0)| ≤ Ms :=
      Finset.le_sup' (fun j : ZMod 5 => |lsOm Y j (Y 1 - Y 0)|) hmem
    have hbound : -(1 + Ms) ≤ lsOm Y i (Y 1 - Y 0) := by
      have := neg_abs_le (lsOm Y i (Y 1 - Y 0))
      linarith
    have hmul : -(ms / 2) ≤ (ms / (2 * (1 + Ms))) * lsOm Y i (Y 1 - Y 0) := by
      have h1 : (ms / (2 * (1 + Ms))) * (-(1 + Ms)) = -(ms / 2) := by
        field_simp [show (1 + Ms) ≠ 0 by linarith]
      have := mul_le_mul_of_nonneg_left hbound heps.le
      linarith
    linarith

/-! ### 6. Full `T ∧ H` corollaries `tailCert_240_of_TH` and `tailCert_418_of_TH` -/

/-- `S240Open` holds for `(q0_TH Y, s0_TH Y)` on `T ∧ H`. -/
theorem s240Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    S240Open Y (q0_TH Y) (s0_TH Y) := by
  have hs240 := s240_samp_and_cutE F hC hs ht hx3 hg5 hPhiB
  rcases hs240 with ⟨hr01, hr02, hr05, hr21, hr24, hr51, hr53, hr54, hr56, hg2⟩
  exact ⟨hr01.le, hr02.le, hr05.le, hr21.le, hr24.le, hr51.le, hr53.le, hr54.le, hr56.le,
    hg2.le, q0_TH_strict F hC hs ht hx3 hg1 hg5 hPhiA hPhiB,
    s0_TH_strict F hC hs ht hx3 hg1 hg5 hPhiA hPhiB⟩

/-- `S418Open` holds for `(q0_TH Y, s0_TH Y)` on `T ∧ H`. -/
theorem s418Open_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    S418Open Y (q0_TH Y) (s0_TH Y) := by
  have hs418 := s418_samp_and_cutF F hs ht hx3 hg1 hPhiA
  rcases hs418 with ⟨hr01, hr02, hr03, hr05, hr11, hr15, hr51, hr54, hr56, hg1'⟩
  exact ⟨hr01.le, hr02.le, hr03.le, hr05.le, hr11.le, hr15.le, hr51.le, hr54.le, hr56.le,
    hg1'.le, q0_TH_strict F hC hs ht hx3 hg1 hg5 hPhiA hPhiB,
    s0_TH_strict F hC hs ht hx3 hg1 hg5 hPhiA hPhiB⟩

/-- **Corollary `tailCert_240_of_TH`:** discharges `TailCert x i 1` (note choices `01, 11, 21`)
using only `S0xFac`, `CbarIn`, Lemma-M decomposition, `T` (`hg1, hg5`), `H` (`PhiA, PhiB ≥ 0`),
and the `dd ≥ 1` tie fallback `htie`. -/
theorem tailCert_240_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x))
    (i : Fin 4) : TailCert x i 1 :=
  tailCert_240_of_T F hC ht hx3 hg5 (q0_TH (frameY x 1 0 2 6)) (s0_TH (frameY x 1 0 2 6))
    (s240Open_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB) htie i

/-- **Corollary `tailCert_418_of_TH`:** discharges `TailCert x 3 j` (note choices `31, 32`)
using only `S0xFac`, `CbarIn`, Lemma-M decomposition, `T` (`hg1, hg5`), `H` (`PhiA, PhiB ≥ 0`),
and the `dd ≥ 1` tie fallback `htie`. -/
theorem tailCert_418_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) = 0 →
      IsRupert (univ.image x))
    (j : Fin 4) : TailCert x 3 j :=
  tailCert_418_of_T F hC ht hx3 hg1 (q0_TH (frameY x 1 0 2 6)) (s0_TH (frameY x 1 0 2 6))
    (s418Open_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB) htie j

end Minimality.T24.TailHinge
