/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge

@[expose] public section

/-!
# Type 24 `T \ H` cell `A+`: planar plane-016 certificate family A (`Type24TMH`)

Implements Steps 1–4 of `OB1-TMH-HT` for the planar plane-016 family `A1 = {R1, R2, R3}` and
`A2 = {R1, R2, R3'}` on `T \ H` (`PhiA < 0` and `d0345(x6) < d0345(x1)`):
- **Step 1 (`tmh_planar`):** pure cofactor identity zeroing `(0,0), (0,1), (1,0), (1,1), (1,2), (2,1)`.
- **Step 2 (`dualOK_of_tmh`, `tmhCert_A_of_signs`):** `DualOK` from two signs (`0 < sgn * M 2 2`,
  `sgn * M 0 2 ≤ 0`) and `ob1_frame_cover` with `pivLeaf_poly`.
- **Step 3:** `phiA_neg_depth` / `phiB_neg_depth` (`PhiA < 0 → d0345(x1) < d0345(x2)` and mirror),
  and `R1_r23v6_eq` / `R1_r23v6_iff` (`det(y3 - y2, y6 - y2, ρ1) = -t * PhiA`).
- **Step 4 (`tmh_A1_signs`, `tmhCert_A1_of_T`, `tmh_A2_signs`, `tmhCert_A2_of_T`):**
  proves `lam1 ≤ 0`, `lam2 ≤ 0`, `lam3 < 0`, `M 2 2 < 0`, `0 < M 0 2` (so `-lam_t ≥ 0` gives
  `DualOK`) directly from `S0xFac`, `CbarIn`, `hx3`, `hg1`, `hq`, and the `R3` / `R3'` `r36v1`
  validity literal, closing `IsRupert (univ.image x)` on `A+`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TMH

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCerts Minimality.T24.TailHinge

/-! ### 0. Cross product, plane normals, and triples `R1, R2, R3, R3'` -/

/-- Explicit 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Plane normal `(Y b - Y a) × (Y c - Y a)`. -/
def nrm (Y : Fin 7 → Fin 3 → ℝ) (a b c : Fin 7) : Fin 3 → ℝ :=
  cross3 (Y b - Y a) (Y c - Y a)

/-- Cycle `(0, 2, 3, 4)` for `R1`. -/
def cR1 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

/-- Cycle `(0, 2, 3, 5)` for `R2`. -/
def cR2 : ZMod 4 → Fin 7 := ![0, 2, 3, 5]

/-- Cycle `(0, 5, 3, 6)` for `R3` and `R3'`. -/
def cR3 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem cR1_inj : Function.Injective cR1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR1]

theorem cR2_inj : Function.Injective cR2 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR2]

theorem cR3_inj : Function.Injective cR3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR3]

/-- `R1` normal vector `ρ₁ = -(n012 × n0345)` where `n0345 = n(0, 3, 4)`. -/
def rhoR1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 2) (nrm Y 0 3 4)

/-- `R1` support direction `σ₁ = -(n016 × n023)`. -/
def sigR1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 2 3)

/-- `R2` normal vector `ρ₂ = -(n025 × n0345)`. -/
def rhoR2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 2 5) (nrm Y 0 3 4)

/-- `R2` support direction `σ₂ = +(n016 × n023) = -σ₁`. -/
def sigR2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nrm Y 0 1 6) (nrm Y 0 2 3)

/-- `R3` normal vector `ρ₃ = -(n016 × n235)`. -/
def rhoR3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 2 3 5)

/-- `R3'` normal vector `ρ₃' = -(n016 × n025)`. -/
def rhoR3p (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 2 5)

/-- `R3` and `R3'` support direction `σ₃ = -(n016 × n0345)`. -/
def sigR3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 3 4)

/-! ### 1. Step 1: Pure cofactor identity `tmh_planar` -/

/-- Cofactor multiplier `λ₁ = C₂₀₀ C₃₀₁ - C₃₀₀ C₂₀₁`. -/
def tmhLam1 (C1 C2 C3 : Fin 3 → Fin 3 → ℝ) : ℝ :=
  C2 0 0 * C3 0 1 - C3 0 0 * C2 0 1

/-- Cofactor multiplier `λ₂ = C₃₀₀ C₁₀₁ - C₁₀₀ C₃₀₁`. -/
def tmhLam2 (C1 C2 C3 : Fin 3 → Fin 3 → ℝ) : ℝ :=
  C3 0 0 * C1 0 1 - C1 0 0 * C3 0 1

/-- Cofactor multiplier `λ₃ = C₁₀₀ C₂₀₁ - C₂₀₀ C₁₀₁`. -/
def tmhLam3 (C1 C2 C3 : Fin 3 → Fin 3 → ℝ) : ℝ :=
  C1 0 0 * C2 0 1 - C2 0 0 * C1 0 1

/-- Cofactor combination `M = λ₁ C₁ + λ₂ C₂ + λ₃ C₃`. -/
noncomputable def tmhMat (rho1 rho2 rho3 sigma1 sigma3 : Fin 3 → ℝ) (kappa : ℝ) :
    Fin 3 → Fin 3 → ℝ :=
  let C1 := pivC rho1 sigma1
  let C2 := pivC rho2 (kappa • sigma1)
  let C3 := pivC rho3 sigma3
  let l1 := tmhLam1 C1 C2 C3
  let l2 := tmhLam2 C1 C2 C3
  let l3 := tmhLam3 C1 C2 C3
  fun a b => l1 * C1 a b + l2 * C2 a b + l3 * C3 a b

/-- **Step 1 (`tmh_planar`):** when `σ₁`, `σ₃`, and `ρ₃` lie in plane `{y = 0}` (index `1` = 0)
and `σ₂ = κ • σ₁`, the cofactor matrix `M` has `M₀₀ = M₀₁ = M₁₀ = M₁₁ = M₁₂ = M₂₁ = 0`. -/
theorem tmh_planar (rho1 rho2 rho3 sigma1 sigma3 : Fin 3 → ℝ) (kappa : ℝ)
    (hσ1 : sigma1 1 = 0) (hσ3 : sigma3 1 = 0) (hρ3 : rho3 1 = 0) :
    let M := tmhMat rho1 rho2 rho3 sigma1 sigma3 kappa
    M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 := by
  intro M
  dsimp only [M, tmhMat, tmhLam1, tmhLam2, tmhLam3, pivC, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hσ1, hσ3, hρ3] <;> ring

/-! ### 2. Step 2: `DualOK` from two signs and `ob1_frame_cover` (`tmhCert_A_of_signs`) -/

/-- `DualOK` for `sgn • M` when `M` is planar (`M₀₀ = M₀₁ = M₁₀ = M₁₁ = M₁₂ = M₂₁ = 0`,
`M 2 0 = M 0 2`), `0 < sgn * M 2 2`, and `sgn * M 0 2 ≤ 0`. -/
theorem dualOK_of_tmh (M : Fin 3 → Fin 3 → ℝ) (sgn : ℝ)
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (h11 : M 1 1 = 0) (h12 : M 1 2 = 0) (h21 : M 2 1 = 0)
    (h20 : M 2 0 = M 0 2)
    (hM22 : 0 < sgn * M 2 2) (hM02 : sgn * M 0 2 ≤ 0) :
    DualOK (fun a b => sgn * M a b) := by
  apply dualOK_of_sq
  · intro a
    fin_cases a
    · simp [h00]
    · simp [h11]
    · exact hM22.le
  · exact ⟨2, hM22⟩
  · intro a b hab
    have hM20 : sgn * M 2 0 ≤ 0 := by rw [h20]; exact hM02
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact Or.inl (by simp [h01, h10, h12, h21, hM02, hM20])

/-- **Step 2 (`tmhCert_A_of_signs`):** closes `IsRupert (univ.image x)` via `ob1_frame_cover`
from `tmh_planar` and `dualOK_of_tmh` for any three valid triples `(cyc_t, rho_t, sig_t)`
whose `σ₁, σ₃, ρ₃` lie in `{y = 0}` and `σ₂ = κ • σ₁`, given either `0 ≤ λ_t` with `0 < M₂₂`,
`M₀₂ ≤ 0` or `λ_t ≤ 0` with `M₂₂ < 0`, `0 ≤ M₀₂`. -/
theorem tmhCert_A_of_signs {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hinj : Function.Injective x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (cyc1 cyc2 cyc3 : ZMod 4 → Fin 7)
    (hc1 : Function.Injective cyc1) (hc2 : Function.Injective cyc2) (hc3 : Function.Injective cyc3)
    (rho1 rho2 rho3 sigma1 sigma3 : Fin 3 → ℝ) (kappa : ℝ)
    (hσ1 : sigma1 1 = 0) (hσ3 : sigma3 1 = 0) (hρ3 : rho3 1 = 0)
    (q01 s01 q02 s02 q03 s03 : Fin 3 → ℝ)
    (hρ1 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc1 i → w ≠ cyc1 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cyc1 (i + 1)) - frameY x 1 0 2 6 (cyc1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc1 i), rho1]).det)
    (hq01 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc1 i → w ≠ cyc1 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cyc1 (i + 1)) - frameY x 1 0 2 6 (cyc1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc1 i), q01]).det)
    (hσ1v : ∀ i : ZMod 4, 0 ≤ omega sigma1 (frameY x 1 0 2 6 (cyc1 (i + 1)) - frameY x 1 0 2 6 (cyc1 i))
      (frameY x 1 0 2 6 (cyc1 (i + 2)) - frameY x 1 0 2 6 (cyc1 i)))
    (hs01 : ∀ i : ZMod 4, 0 < omega s01 (frameY x 1 0 2 6 (cyc1 (i + 1)) - frameY x 1 0 2 6 (cyc1 i))
      (frameY x 1 0 2 6 (cyc1 (i + 2)) - frameY x 1 0 2 6 (cyc1 i)))
    (hρ2 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc2 i → w ≠ cyc2 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cyc2 (i + 1)) - frameY x 1 0 2 6 (cyc2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc2 i), rho2]).det)
    (hq02 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc2 i → w ≠ cyc2 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cyc2 (i + 1)) - frameY x 1 0 2 6 (cyc2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc2 i), q02]).det)
    (hσ2v : ∀ i : ZMod 4, 0 ≤ omega (kappa • sigma1)
      (frameY x 1 0 2 6 (cyc2 (i + 1)) - frameY x 1 0 2 6 (cyc2 i))
      (frameY x 1 0 2 6 (cyc2 (i + 2)) - frameY x 1 0 2 6 (cyc2 i)))
    (hs02 : ∀ i : ZMod 4, 0 < omega s02 (frameY x 1 0 2 6 (cyc2 (i + 1)) - frameY x 1 0 2 6 (cyc2 i))
      (frameY x 1 0 2 6 (cyc2 (i + 2)) - frameY x 1 0 2 6 (cyc2 i)))
    (hρ3v : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc3 i → w ≠ cyc3 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cyc3 (i + 1)) - frameY x 1 0 2 6 (cyc3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc3 i), rho3]).det)
    (hq03 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cyc3 i → w ≠ cyc3 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cyc3 (i + 1)) - frameY x 1 0 2 6 (cyc3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cyc3 i), q03]).det)
    (hσ3v : ∀ i : ZMod 4, 0 ≤ omega sigma3 (frameY x 1 0 2 6 (cyc3 (i + 1)) - frameY x 1 0 2 6 (cyc3 i))
      (frameY x 1 0 2 6 (cyc3 (i + 2)) - frameY x 1 0 2 6 (cyc3 i)))
    (hs03 : ∀ i : ZMod 4, 0 < omega s03 (frameY x 1 0 2 6 (cyc3 (i + 1)) - frameY x 1 0 2 6 (cyc3 i))
      (frameY x 1 0 2 6 (cyc3 (i + 2)) - frameY x 1 0 2 6 (cyc3 i)))
    (hsigns :
      let C1 := pivC rho1 sigma1
      let C2 := pivC rho2 (kappa • sigma1)
      let C3 := pivC rho3 sigma3
      let l1 := tmhLam1 C1 C2 C3
      let l2 := tmhLam2 C1 C2 C3
      let l3 := tmhLam3 C1 C2 C3
      let M := tmhMat rho1 rho2 rho3 sigma1 sigma3 kappa
      (0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 < M 2 2 ∧ M 0 2 ≤ 0) ∨
      (l1 ≤ 0 ∧ l2 ≤ 0 ∧ l3 ≤ 0 ∧ M 2 2 < 0 ∧ 0 ≤ M 0 2)) :
    IsRupert (univ.image x) := by
  let C1 := pivC rho1 sigma1
  let C2 := pivC rho2 (kappa • sigma1)
  let C3 := pivC rho3 sigma3
  let M := tmhMat rho1 rho2 rho3 sigma1 sigma3 kappa
  have hpl := tmh_planar rho1 rho2 rho3 sigma1 sigma3 kappa hσ1 hσ3 hρ3
  have h20 : M 2 0 = M 0 2 := by
    dsimp only [M, tmhMat, pivC]; ring
  refine ob1_frame_cover (ι := Fin 3) (κ := Empty) (ν := Empty)
    (IsRupert (univ.image x)) x 1 0 2 6 hE hGo
    (fun _ => 0) (fun i => i.elim)
    ![C1, C2, C3] ?_ (fun _ => Empty) (fun j => j.elim) (fun j => j.elim) ?_
  · intro t
    fin_cases t
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cyc1 hc1 rho1 sigma1 q01 s01
        hρ1 hq01 hσ1v hs01
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cyc2 hc2 rho2 (kappa • sigma1)
        q02 s02 hρ2 hq02 hσ2v hs02
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cyc3 hc3 rho3 sigma3 q03 s03
        hρ3v hq03 hσ3v hs03
  · intro _
    rcases hsigns with ⟨hl1, hl2, hl3, hM22, hM02⟩ | ⟨hl1, hl2, hl3, hM22, hM02⟩
    · refine ⟨![tmhLam1 C1 C2 C3, tmhLam2 C1 C2 C3, tmhLam3 C1 C2 C3],
        fun j => j.elim, fun i => i.elim, ?_, fun j => j.elim, fun i => i.elim, ?_⟩
      · intro t; fin_cases t <;> assumption
      · have hD := dualOK_of_tmh M 1 hpl.1 hpl.2.1 hpl.2.2.1 hpl.2.2.2.1 hpl.2.2.2.2.1
          hpl.2.2.2.2.2 h20 (by linarith) (by linarith)
        simpa [M, tmhMat, Fin.sum_univ_three] using hD
    · refine ⟨![-tmhLam1 C1 C2 C3, -tmhLam2 C1 C2 C3, -tmhLam3 C1 C2 C3],
        fun j => j.elim, fun i => i.elim, ?_, fun j => j.elim, fun i => i.elim, ?_⟩
      · intro t; fin_cases t <;> [exact neg_nonneg.mpr hl1; exact neg_nonneg.mpr hl2; exact neg_nonneg.mpr hl3]
      · have hD := dualOK_of_tmh M (-1) hpl.1 hpl.2.1 hpl.2.2.1 hpl.2.2.2.1 hpl.2.2.2.2.1
          hpl.2.2.2.2.2 h20 (by linarith) (by linarith)
        convert hD using 1
        ext a b
        simp only [Fin.sum_univ_three, Fin.isEmpty, Fintype.sum_empty, add_zero, sub_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, M, tmhMat, C1, C2, C3]
        ring

/-! ### 3. Step 3: Depth consequences of `Φ_A < 0` / `Φ_B < 0` and `R1`'s `r23v6 ↔ Φ_A ≤ 0` -/

/-- **Step 3(a) (`phiA_neg_depth`):** on `T`, `Φ_A < 0` implies `d0345(x1) < d0345(x2)`. -/
theorem phiA_neg_depth {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPA : PhiA (frameY x 1 0 2 6) < 0) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det <
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hc3 : 0 < Y 3 2 := coord_pos_0 F 3 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det :=
    d236_pos F 1 (Or.inr (Or.inl rfl))
  have hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
    d0345_pos F 1 (Or.inl rfl)
  have hdiff : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
    dsimp only [Y]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    linarith
  have hPA' : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det <
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
        ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det) := by
    dsimp only [PhiA] at hPA
    linarith
  nlinarith

/-- **Step 3(a) mirror (`phiB_neg_depth`):** on `T`, `Φ_B < 0` implies `d0345(x1) < d0345(x6)`. -/
theorem phiB_neg_depth {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPB : PhiB (frameY x 1 0 2 6) < 0) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det <
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hc3 : 1 < Y 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa [Y] using hc.symm ▸ this
  have hb3 : 0 < Y 3 1 := coord_pos_1 F 3 (Or.inl rfl)
  have hd236_1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det :=
    d236_pos F 1 (Or.inr (Or.inl rfl))
  have hd0345_1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
    d0345_pos F 1 (Or.inl rfl)
  have hdiff : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
    dsimp only [Y]
    rw [Y0, Y1, Y2, Y6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    linarith
  have hPB' : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det <
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det) := by
    dsimp only [PhiB] at hPB
    linarith
  nlinarith

/-- **Step 3(b) identity (`R1_r23v6_eq`):** under `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`,
`R1`'s literal `r23v6 = det(y3 - y2, y6 - y2, ρ₁)` equals `-t * PhiA Y`. -/
theorem R1_r23v6_eq {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rhoR1 Y]).det = -t * PhiA Y := by
  intro Y
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have h := congrFun hy3 0; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h
    linarith
  have h31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have h := congrFun hy3 1; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have h32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have h := congrFun hy3 2; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  dsimp only [Y] at h30 h31 h32
  dsimp only [Y, PhiA, rhoR1, nrm, cross3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]
  rw [Y0, Y1, Y2, Y6, h30, h31, h32]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Step 3(b) sign equivalence (`R1_r23v6_iff`):** for `0 < t`,
`0 ≤ det(y3 - y2, y6 - y2, ρ₁) ↔ PhiA Y ≤ 0`. -/
theorem R1_r23v6_iff {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rhoR1 Y]).det ↔ PhiA Y ≤ 0 := by
  intro Y
  rw [R1_r23v6_eq hE hx3]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ### 4. Step 4: Signs and certificates on cell `A+` (`A1 = {R1, R2, R3}` and `A2 = {R1, R2, R3'}`) -/

private theorem tmh_in_plane_016 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    let Y := frameY x 1 0 2 6
    sigR1 Y 1 = 0 ∧ sigR3 Y 1 = 0 ∧ rhoR3 Y 1 = 0 ∧ rhoR3p Y 1 = 0 ∧ sigR2 Y = (-1 : ℝ) • sigR1 Y := by
  intro Y
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y6 := frameY_6 hE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Y, sigR1, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, sigR3, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, rhoR3, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, rhoR3p, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · ext i
    dsimp only [Y, sigR1, sigR2, nrm, cross3]
    simp only [Pi.smul_apply, Pi.neg_apply]
    ring

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem tmh_vecs {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    let Y := frameY x 1 0 2 6
    rhoR1 Y = ![-Y 3 2 * (Y 4 0 - 1) + Y 4 2 * (Y 3 0 - 1), Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2, 0] ∧
    sigR1 Y = ![Y 3 0 + Y 3 1 - 1, 0, Y 3 2] ∧
    rhoR2 Y =
      ![Y 5 2 * (Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1)) -
          (Y 3 2 * (Y 4 0 - 1) - Y 4 2 * (Y 3 0 - 1)) * (Y 5 0 + Y 5 1 - 1),
        -Y 5 2 * (Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1)) +
          (Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2) * (Y 5 0 + Y 5 1 - 1),
        Y 5 2 * (Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2 - Y 3 2 * (Y 4 0 - 1) + Y 4 2 * (Y 3 0 - 1))] ∧
    rhoR3 Y = ![-Y 3 0 * (Y 5 1 - 1) + Y 5 0 * (Y 3 1 - 1), 0,
      -Y 3 2 * (Y 5 1 - 1) + Y 5 2 * (Y 3 1 - 1)] ∧
    rhoR3p Y = ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2] ∧
    sigR3 Y = ![Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1), 0, Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2] := by
  intro Y
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
    · dsimp only [Y, rhoR1, sigR1, rhoR2, rhoR3, rhoR3p, sigR3, nrm, cross3]
      simp only [Pi.neg_apply, Pi.sub_apply, Y0, Y1, Y2, Y6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- **Step 4 (`tmh_A1_signs`):** on `T` with `hq : d0345(x6) < d0345(x1)` and `R3`'s literal
`r36v1 ≥ 0`, all three multipliers `λ_t ≤ 0`, `M 2 2 < 0`, and `0 ≤ M 0 2` (so `-λ_t ≥ 0`
gives `DualOK`). -/
theorem tmh_A1_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hq : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det <
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0]).det)
    (hr36v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rhoR3 (frameY x 1 0 2 6)]).det) :
    let Y := frameY x 1 0 2 6
    let C1 := pivC (rhoR1 Y) (sigR1 Y)
    let C2 := pivC (rhoR2 Y) ((-1 : ℝ) • sigR1 Y)
    let C3 := pivC (rhoR3 Y) (sigR3 Y)
    let l1 := tmhLam1 C1 C2 C3
    let l2 := tmhLam2 C1 C2 C3
    let l3 := tmhLam3 C1 C2 C3
    let M := tmhMat (rhoR1 Y) (rhoR2 Y) (rhoR3 Y) (sigR1 Y) (sigR3 Y) (-1)
    l1 ≤ 0 ∧ l2 ≤ 0 ∧ l3 ≤ 0 ∧ M 2 2 < 0 ∧ 0 ≤ M 0 2 := by
  intro Y C1 C2 C3 l1 l2 l3 M
  have hE := frameE_det_ne_of_fac F
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have h := congrFun hy3 0; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h
    linarith
  have h31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have h := congrFun hy3 1; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have h32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have h := congrFun hy3 2; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
    d0345_pos F 1 (Or.inl rfl)
  have hd2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det :=
    d0345_pos F 2 (Or.inr (Or.inl rfl))
  -- Polynomial abbreviations in frame coordinates of Y 4, Y 5:
  set d1 := Y 5 1 * Y 4 2 - Y 4 1 * Y 5 2
  set d2 := (Y 5 0 - 1) * Y 4 2 - (Y 4 0 - 1) * Y 5 2 + Y 5 1 * Y 4 2 - Y 4 1 * Y 5 2
  set qd := Y 4 0 * Y 5 1 - Y 5 0 * Y 4 1 + Y 4 1 - Y 5 1
  set r3f := Y 3 0 * Y 5 1 - Y 3 0 - Y 5 0 * Y 3 1 + Y 5 0
  have hd1_pos : 0 < d1 := by
    dsimp only [d1, Y] at hd1 ⊢
    rw [Y0, Y1] at hd1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hd1
    linarith
  have hd2_pos : 0 < d2 := by
    dsimp only [d2, Y] at hd2 ⊢
    rw [Y0, Y2] at hd2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hd2
    linarith
  have hqd_neg : qd < 0 := by
    dsimp only [qd, Y] at hq ⊢
    rw [Y0, Y1, Y6] at hq
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hq
    linarith
  have hv := tmh_vecs hE
  dsimp only [Y] at h30 h31 h32
  have hr3f_nonpos : r3f ≤ 0 := by
    have hdet : -(Y 3 1 * r3f) =
        (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, rhoR3 Y]).det := by
      dsimp only [r3f, Y]
      rw [hv.2.2.2.1, Y1, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
      ring
    have hnonneg : 0 ≤ -(Y 3 1 * r3f) := hdet ▸ hr36v1
    nlinarith
  have hl1_eq : l1 = Y 5 1 * t ^ 2 * qd * (-d2) * (Y 3 0 + Y 3 1 - 1) * r3f / 2 := by
    dsimp only [l1, tmhLam1, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, r3f, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl2_eq : l2 = t ^ 2 * (-d1) * qd * (Y 3 0 + Y 3 1 - 1) * r3f / 2 := by
    dsimp only [l2, tmhLam2, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d1, qd, r3f, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl3_eq : l3 = -Y 5 2 * t ^ 2 * qd * (-d2) * (Y 3 0 + Y 3 1 - 1) ^ 2 / 2 := by
    dsimp only [l3, tmhLam3, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hM22_eq : M 2 2 =
      -Y 5 2 * s * t ^ 3 * (-d1) * (Y 3 1 - 1) * qd * (-d2) ^ 2 * (Y 3 0 + Y 3 1 - 1) / 2 := by
    dsimp only [M, tmhMat, tmhLam1, tmhLam2, tmhLam3, pivC, Pi.smul_apply, smul_eq_mul, d1, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hM02_eq : M 0 2 =
      Y 5 2 * s * t ^ 3 * (Y 3 1 - 1) * qd ^ 2 * (-d2) ^ 2 * (Y 3 0 + Y 3 1 - 1) / 4 := by
    dsimp only [M, tmhMat, tmhLam1, tmhLam2, tmhLam3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hab3 : 0 < Y 3 0 + Y 3 1 - 1 := by linarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have hqd_d2 : 0 < qd * (-d2) := mul_pos_of_neg_of_neg hqd_neg (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl1_eq]
    have hp : 0 ≤ Y 5 1 * t ^ 2 * (qd * (-d2)) * (Y 3 0 + Y 3 1 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb5.le ht2.le) hqd_d2.le) hab3.le
    have hnum : Y 5 1 * t ^ 2 * qd * (-d2) * (Y 3 0 + Y 3 1 - 1) * r3f ≤ 0 := by
      rw [show Y 5 1 * t ^ 2 * qd * (-d2) * (Y 3 0 + Y 3 1 - 1) * r3f =
        (Y 5 1 * t ^ 2 * (qd * (-d2)) * (Y 3 0 + Y 3 1 - 1)) * r3f by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hp hr3f_nonpos
    linarith
  · rw [hl2_eq]
    have hp : 0 ≤ t ^ 2 * ((-d1) * qd) * (Y 3 0 + Y 3 1 - 1) :=
      mul_nonneg (mul_nonneg ht2.le (mul_pos_of_neg_of_neg (by linarith) hqd_neg).le) hab3.le
    have hnum : t ^ 2 * (-d1) * qd * (Y 3 0 + Y 3 1 - 1) * r3f ≤ 0 := by
      rw [show t ^ 2 * (-d1) * qd * (Y 3 0 + Y 3 1 - 1) * r3f =
        (t ^ 2 * ((-d1) * qd) * (Y 3 0 + Y 3 1 - 1)) * r3f by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hp hr3f_nonpos
    linarith
  · rw [hl3_eq]
    have hp : 0 ≤ Y 5 2 * t ^ 2 * (qd * (-d2)) * (Y 3 0 + Y 3 1 - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hc5.le ht2.le) hqd_d2.le) (sq_nonneg _)
    linarith
  · rw [hM22_eq]
    have hprod : 0 < Y 5 2 * s * t ^ 3 * d1 * (Y 3 1 - 1) * (-qd) * (-d2) ^ 2 *
        (Y 3 0 + Y 3 1 - 1) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        hc5 hs) ht3) hd1_pos) (sub_pos.mpr hb3)) (neg_pos.mpr hqd_neg))
        (sq_pos_of_ne_zero (neg_ne_zero.mpr hd2_pos.ne'))) hab3
    rw [show -Y 5 2 * s * t ^ 3 * (-d1) * (Y 3 1 - 1) * qd * (-d2) ^ 2 * (Y 3 0 + Y 3 1 - 1) / 2 =
      -(Y 5 2 * s * t ^ 3 * d1 * (Y 3 1 - 1) * (-qd) * (-d2) ^ 2 * (Y 3 0 + Y 3 1 - 1)) / 2 by ring]
    linarith
  · rw [hM02_eq]
    have hp : 0 ≤ Y 5 2 * s * t ^ 3 * (Y 3 1 - 1) * qd ^ 2 * (-d2) ^ 2 * (Y 3 0 + Y 3 1 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        hc5.le hs.le) ht3.le) (sub_pos.mpr hb3).le) (sq_nonneg qd)) (sq_nonneg (-d2))) hab3.le
    linarith

/-- **Step 4 (`tmhCert_A1_of_T`):** closes `IsRupert (univ.image x)` on cell `A+` via `A1 = {R1, R2, R3}`
modulo strict witnesses `q0, s0` and validity literals of `R1, R2, R3`. -/
theorem tmhCert_A1_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hq : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det <
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0]).det)
    (q01 s01 q02 s02 q03 s03 : Fin 3 → ℝ)
    (hρ1 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR1 i → w ≠ cR1 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR1 i), rhoR1 (frameY x 1 0 2 6)]).det)
    (hq01 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR1 i → w ≠ cR1 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR1 i), q01]).det)
    (hσ1v : ∀ i : ZMod 4, 0 ≤ omega (sigR1 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i))
      (frameY x 1 0 2 6 (cR1 (i + 2)) - frameY x 1 0 2 6 (cR1 i)))
    (hs01 : ∀ i : ZMod 4, 0 < omega s01 (frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i))
      (frameY x 1 0 2 6 (cR1 (i + 2)) - frameY x 1 0 2 6 (cR1 i)))
    (hρ2 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR2 i → w ≠ cR2 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR2 i), rhoR2 (frameY x 1 0 2 6)]).det)
    (hq02 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR2 i → w ≠ cR2 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR2 i), q02]).det)
    (hσ2v : ∀ i : ZMod 4, 0 ≤ omega (sigR2 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)))
    (hs02 : ∀ i : ZMod 4, 0 < omega s02 (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)))
    (hρ3v : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR3 i), rhoR3 (frameY x 1 0 2 6)]).det)
    (hq03 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR3 i), q03]).det)
    (hσ3v : ∀ i : ZMod 4, 0 ≤ omega (sigR3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i))
      (frameY x 1 0 2 6 (cR3 (i + 2)) - frameY x 1 0 2 6 (cR3 i)))
    (hs03 : ∀ i : ZMod 4, 0 < omega s03 (frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i))
      (frameY x 1 0 2 6 (cR3 (i + 2)) - frameY x 1 0 2 6 (cR3 i))) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hpl := tmh_in_plane_016 hE
  have hr36v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rhoR3 (frameY x 1 0 2 6)]).det := by
    have h23 : (2 + 1 : ZMod 4) = 3 := by decide
    simpa [cR3, h23] using hρ3v 2 1 (by decide) (by decide)
  have hsgn := tmh_A1_signs F hC hs ht hx3 hg1 hq hr36v1
  have hσ2v' : ∀ i : ZMod 4, 0 ≤ omega ((-1 : ℝ) • sigR1 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)) := by
    intro i
    rw [show ((-1 : ℝ) • sigR1 (frameY x 1 0 2 6)) = sigR2 (frameY x 1 0 2 6) from hpl.2.2.2.2.symm]
    exact hσ2v i
  exact tmhCert_A_of_signs hE hinj hGo cR1 cR2 cR3 cR1_inj cR2_inj cR3_inj
    (rhoR1 (frameY x 1 0 2 6)) (rhoR2 (frameY x 1 0 2 6)) (rhoR3 (frameY x 1 0 2 6))
    (sigR1 (frameY x 1 0 2 6)) (sigR3 (frameY x 1 0 2 6)) (-1)
    hpl.1 hpl.2.1 hpl.2.2.1 q01 s01 q02 s02 q03 s03
    hρ1 hq01 hσ1v hs01 hρ2 hq02 hσ2v' hs02 hρ3v hq03 hσ3v hs03 (Or.inr hsgn)

/-- **Step 4 (`tmh_A2_signs`):** on `T` with `hq : d0345(x6) < d0345(x1)` and `R3'`'s literal
`r36v1 ≥ 0`, all three multipliers `λ_t ≤ 0`, `M 2 2 < 0`, and `0 ≤ M 0 2`. -/
theorem tmh_A2_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hq : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det <
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0]).det)
    (hr36v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rhoR3p (frameY x 1 0 2 6)]).det) :
    let Y := frameY x 1 0 2 6
    let C1 := pivC (rhoR1 Y) (sigR1 Y)
    let C2 := pivC (rhoR2 Y) ((-1 : ℝ) • sigR1 Y)
    let C3 := pivC (rhoR3p Y) (sigR3 Y)
    let l1 := tmhLam1 C1 C2 C3
    let l2 := tmhLam2 C1 C2 C3
    let l3 := tmhLam3 C1 C2 C3
    let M := tmhMat (rhoR1 Y) (rhoR2 Y) (rhoR3p Y) (sigR1 Y) (sigR3 Y) (-1)
    l1 ≤ 0 ∧ l2 ≤ 0 ∧ l3 ≤ 0 ∧ M 2 2 < 0 ∧ 0 ≤ M 0 2 := by
  intro Y C1 C2 C3 l1 l2 l3 M
  have hE := frameE_det_ne_of_fac F
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have h := congrFun hy3 0; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h
    linarith
  have h31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have h := congrFun hy3 1; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have h32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have h := congrFun hy3 2; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have ha3 : 0 < Y 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have hb3 : 1 < Y 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa [Y] using hc.symm ▸ this
  have hb5 : 0 < Y 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hd1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det :=
    d0345_pos F 1 (Or.inl rfl)
  have hd2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det :=
    d0345_pos F 2 (Or.inr (Or.inl rfl))
  set d1 := Y 5 1 * Y 4 2 - Y 4 1 * Y 5 2
  set d2 := (Y 5 0 - 1) * Y 4 2 - (Y 4 0 - 1) * Y 5 2 + Y 5 1 * Y 4 2 - Y 4 1 * Y 5 2
  set qd := Y 4 0 * Y 5 1 - Y 5 0 * Y 4 1 + Y 4 1 - Y 5 1
  have hd1_pos : 0 < d1 := by
    dsimp only [d1, Y] at hd1 ⊢
    rw [Y0, Y1] at hd1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hd1
    linarith
  have hd2_pos : 0 < d2 := by
    dsimp only [d2, Y] at hd2 ⊢
    rw [Y0, Y2] at hd2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hd2
    linarith
  have hqd_neg : qd < 0 := by
    dsimp only [qd, Y] at hq ⊢
    rw [Y0, Y1, Y6] at hq
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hq
    linarith
  have hv := tmh_vecs hE
  dsimp only [Y] at h30 h31 h32
  have ha5b5 : 0 ≤ Y 5 0 + Y 5 1 - 1 := by
    have hdet : Y 3 1 * (Y 5 0 + Y 5 1 - 1) =
        (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, rhoR3p Y]).det := by
      dsimp only [Y]
      rw [hv.2.2.2.2.1, Y1, Y6]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
      ring
    have hnonneg : 0 ≤ Y 3 1 * (Y 5 0 + Y 5 1 - 1) := hdet ▸ hr36v1
    nlinarith
  have hl1_eq : l1 = -Y 5 1 * t ^ 2 * (-qd) * d2 * (Y 3 0 + Y 3 1 - 1) * (Y 5 0 + Y 5 1 - 1) / 2 := by
    dsimp only [l1, tmhLam1, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl2_eq : l2 = -t ^ 2 * d1 * (-qd) * (Y 3 0 + Y 3 1 - 1) * (Y 5 0 + Y 5 1 - 1) / 2 := by
    dsimp only [l2, tmhLam2, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d1, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl3_eq : l3 = -Y 5 2 * t ^ 2 * (-qd) * d2 * (Y 3 0 + Y 3 1 - 1) ^ 2 / 2 := by
    dsimp only [l3, tmhLam3, C1, C2, C3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hM22_eq : M 2 2 = -Y 5 2 * s * t ^ 3 * d1 * (-qd) * d2 ^ 2 * (Y 3 0 + Y 3 1 - 1) / 2 := by
    dsimp only [M, tmhMat, tmhLam1, tmhLam2, tmhLam3, pivC, Pi.smul_apply, smul_eq_mul, d1, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hM02_eq : M 0 2 = Y 5 2 * s * t ^ 3 * (-qd) ^ 2 * d2 ^ 2 * (Y 3 0 + Y 3 1 - 1) / 4 := by
    dsimp only [M, tmhMat, tmhLam1, tmhLam2, tmhLam3, pivC, Pi.smul_apply, smul_eq_mul, d2, qd, Y]
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, h30, h31, h32,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hab3 : 0 < Y 3 0 + Y 3 1 - 1 := by linarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl1_eq]
    have hp : 0 ≤ Y 5 1 * t ^ 2 * (-qd) * d2 * (Y 3 0 + Y 3 1 - 1) * (Y 5 0 + Y 5 1 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb5.le ht2.le) (by linarith))
        hd2_pos.le) hab3.le) ha5b5
    linarith
  · rw [hl2_eq]
    have hp : 0 ≤ t ^ 2 * d1 * (-qd) * (Y 3 0 + Y 3 1 - 1) * (Y 5 0 + Y 5 1 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht2.le hd1_pos.le) (by linarith)) hab3.le) ha5b5
    linarith
  · rw [hl3_eq]
    have hp : 0 ≤ Y 5 2 * t ^ 2 * (-qd) * d2 * (Y 3 0 + Y 3 1 - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc5.le ht2.le) (by linarith)) hd2_pos.le)
        (sq_nonneg _)
    linarith
  · rw [hM22_eq]
    have hp : 0 < Y 5 2 * s * t ^ 3 * d1 * (-qd) * d2 ^ 2 * (Y 3 0 + Y 3 1 - 1) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hc5 hs) ht3) hd1_pos) (by linarith))
        (sq_pos_of_pos hd2_pos)) hab3
    linarith
  · rw [hM02_eq]
    have hp : 0 ≤ Y 5 2 * s * t ^ 3 * (-qd) ^ 2 * d2 ^ 2 * (Y 3 0 + Y 3 1 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc5.le hs.le) ht3.le)
        (sq_nonneg _)) (sq_nonneg _)) hab3.le
    linarith

/-- **Step 4 (`tmhCert_A2_of_T`):** closes `IsRupert (univ.image x)` on cell `A+` via `A2 = {R1, R2, R3'}`
modulo strict witnesses `q0, s0` and validity literals of `R1, R2, R3'`. -/
theorem tmhCert_A2_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hq : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det <
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0]).det)
    (q01 s01 q02 s02 q03 s03 : Fin 3 → ℝ)
    (hρ1 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR1 i → w ≠ cR1 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR1 i), rhoR1 (frameY x 1 0 2 6)]).det)
    (hq01 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR1 i → w ≠ cR1 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR1 i), q01]).det)
    (hσ1v : ∀ i : ZMod 4, 0 ≤ omega (sigR1 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i))
      (frameY x 1 0 2 6 (cR1 (i + 2)) - frameY x 1 0 2 6 (cR1 i)))
    (hs01 : ∀ i : ZMod 4, 0 < omega s01 (frameY x 1 0 2 6 (cR1 (i + 1)) - frameY x 1 0 2 6 (cR1 i))
      (frameY x 1 0 2 6 (cR1 (i + 2)) - frameY x 1 0 2 6 (cR1 i)))
    (hρ2 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR2 i → w ≠ cR2 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR2 i), rhoR2 (frameY x 1 0 2 6)]).det)
    (hq02 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR2 i → w ≠ cR2 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR2 i), q02]).det)
    (hσ2v : ∀ i : ZMod 4, 0 ≤ omega (sigR2 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)))
    (hs02 : ∀ i : ZMod 4, 0 < omega s02 (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)))
    (hρ3v : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 ≤ (Matrix.of ![frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR3 i), rhoR3p (frameY x 1 0 2 6)]).det)
    (hq03 : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 < (Matrix.of ![frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i),
        frameY x 1 0 2 6 w - frameY x 1 0 2 6 (cR3 i), q03]).det)
    (hσ3v : ∀ i : ZMod 4, 0 ≤ omega (sigR3 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i))
      (frameY x 1 0 2 6 (cR3 (i + 2)) - frameY x 1 0 2 6 (cR3 i)))
    (hs03 : ∀ i : ZMod 4, 0 < omega s03 (frameY x 1 0 2 6 (cR3 (i + 1)) - frameY x 1 0 2 6 (cR3 i))
      (frameY x 1 0 2 6 (cR3 (i + 2)) - frameY x 1 0 2 6 (cR3 i))) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hpl := tmh_in_plane_016 hE
  have hr36v1 : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3, rhoR3p (frameY x 1 0 2 6)]).det := by
    have h23 : (2 + 1 : ZMod 4) = 3 := by decide
    simpa [cR3, h23] using hρ3v 2 1 (by decide) (by decide)
  have hsgn := tmh_A2_signs F hC hs ht hx3 hg1 hq hr36v1
  have hσ2v' : ∀ i : ZMod 4, 0 ≤ omega ((-1 : ℝ) • sigR1 (frameY x 1 0 2 6))
      (frameY x 1 0 2 6 (cR2 (i + 1)) - frameY x 1 0 2 6 (cR2 i))
      (frameY x 1 0 2 6 (cR2 (i + 2)) - frameY x 1 0 2 6 (cR2 i)) := by
    intro i
    rw [show ((-1 : ℝ) • sigR1 (frameY x 1 0 2 6)) = sigR2 (frameY x 1 0 2 6) from hpl.2.2.2.2.symm]
    exact hσ2v i
  exact tmhCert_A_of_signs hE hinj hGo cR1 cR2 cR3 cR1_inj cR2_inj cR3_inj
    (rhoR1 (frameY x 1 0 2 6)) (rhoR2 (frameY x 1 0 2 6)) (rhoR3p (frameY x 1 0 2 6))
    (sigR1 (frameY x 1 0 2 6)) (sigR3 (frameY x 1 0 2 6)) (-1)
    hpl.1 hpl.2.1 hpl.2.2.2.1 q01 s01 q02 s02 q03 s03
    hρ1 hq01 hσ1v hs01 hρ2 hq02 hσ2v' hs02 hρ3v hq03 hσ3v hs03 (Or.inr hsgn)

end Minimality.T24.TMH
