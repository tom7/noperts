module

public import Minimality.SeamView53

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam311

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297

/-! ### Part 1: pattern P1_h21 = {h5, h60, ha5, h43, OB02, h21} (Carbon A263 part 1) -/

noncomputable def h21DP (D : P1Data) : ℝ := (D.s - 1) * D.α * spr D + D.t * sL1 D
noncomputable def h21N (D : P1Data) : ℝ := -(D.s - 1) * D.α * D.U23 - D.t * D.U22
noncomputable def h21m21 (D : P1Data) : ℝ := h21N D / h21DP D
noncomputable def h21m43 (D : P1Data) : ℝ := (-(spr D) * D.U22 + sL1 D * D.U23) / h21DP D
noncomputable def h21m60 (D : P1Data) : ℝ :=
  D.T12 - (D.s - 1) * D.β * h21m43 D + (D.L0 + D.L2) * D.e * D.nu - sdf D * h21m21 D

/-- Sign literals of P1_h21 (all polynomial inequalities in the frame data). -/
def H21Lits (D : P1Data) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < h21DP D ∧ 0 ≤ h21m21 D ∧ 0 ≤ h21m43 D ∧ 0 < h21m60 D

theorem h21_slots (D : P1Data) (he : D.e ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hP : h21DP D ≠ 0) :
    D.T11 = -(D.e ^ 2 * D.nu) ∧
    D.T22 = -(D.s - 1) * D.α * h21m43 D - sL1 D * h21m21 D - D.L0 * D.L2 * D.nu ∧
    D.T33 = (D.d0 - D.dl) * D.mha - D.q1 ^ 2 * D.nu ∧
    D.T12 = h21m60 D + (D.s - 1) * D.β * h21m43 D - (D.L0 + D.L2) * D.e * D.nu
      + sdf D * h21m21 D ∧
    D.T23 = D.c3 * D.mha + D.t * h21m43 D - spr D * h21m21 D
      + (D.L0 + D.L2) * D.q1 * D.nu := by
  have hnu : D.e ^ 2 * D.nu = (D.s - 1) * D.β * D.c6 := by unfold P1Data.nu; field_simp
  have hmha : (D.d0 - D.dl) * D.mha = D.t * D.d0 + D.q1 ^ 2 * D.nu := by
    unfold P1Data.mha; field_simp
  have hm43 : h21DP D * h21m43 D = -(spr D) * D.U22 + sL1 D * D.U23 := by
    unfold h21m43; field_simp
  have hm21 : h21DP D * h21m21 D = -(D.s - 1) * D.α * D.U23 - D.t * D.U22 := by
    unfold h21m21 h21N; field_simp
  have hDPd : h21DP D = (D.s - 1) * D.α * spr D + D.t * sL1 D := rfl
  have hU22 : D.U22 = D.T22 + D.L0 * D.L2 * D.nu := rfl
  have hU23 : D.U23 = D.T23 - D.c3 * D.mha - (D.L0 + D.L2) * D.q1 * D.nu := rfl
  have hT11 : D.T11 = -(D.s - 1) * D.β * D.c6 := rfl
  have hT33 : D.T33 = D.t * D.d0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hnu + hT11
  · apply mul_left_cancel₀ hP
    linear_combination ((D.s - 1) * D.α) * hm43 + sL1 D * hm21 - h21DP D * hU22 + D.U22 * hDPd
  · linear_combination (-1) * hmha + hT33
  · unfold h21m60; ring
  · apply mul_left_cancel₀ hP
    linear_combination (-D.t) * hm43 + spr D * hm21 - h21DP D * hU23 + D.U23 * hDPd

theorem h21_ident (D : P1Data) (he : D.e ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hP : h21DP D ≠ 0)
    (H11 H22 H33 H12 H23 : ℝ) :
    D.Tf H11 H22 H33 H12 H23 =
      h21m60 D * H12 + D.mha * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + h21m43 D * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + D.nu * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + h21m21 D * (sdf D * H12 - sL1 D * H22 - spr D * H23) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h21_slots D he hd hP
  unfold P1Data.Tf
  linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5

theorem h21_pos (D : P1Data) (hL : H21Lits D) (hs : 1 < D.s) (ht : 0 < D.t) (hβ : 0 < D.β) (he : 0 < D.e)
    (hc6 : 0 < D.c6) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12) (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (r21 : 0 ≤ sdf D * H12 - sL1 D * H22 - spr D * H23) :
    0 < D.Tf H11 H22 H33 H12 H23 ∧
    (D.dl ≤ h21m43 D → 0 < D.Tf H11 H22 H33 H12 H23
      - D.dl * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)) := by
  obtain ⟨hdl, hdd, hDP, h21, h43, h60⟩ := hL
  have hd0 : 0 < D.d0 := hdl.trans hdd
  have hnu : 0 < D.nu := by
    unfold P1Data.nu
    exact div_pos (mul_pos (mul_pos (sub_pos.2 hs) hβ) hc6) (pow_pos he 2)
  have hmha : 0 ≤ D.mha := by
    unfold P1Data.mha
    exact div_nonneg (add_nonneg (mul_nonneg ht.le hd0.le)
      (mul_nonneg (sq_nonneg _) hnu.le)) (sub_pos.2 hdd).le
  have hid := h21_ident D he.ne' (sub_pos.2 hdd).ne' hDP.ne' H11 H22 H33 H12 H23
  have p1 := mul_pos h60 r60
  have p2 := mul_nonneg hmha rha
  have p3 := mul_nonneg h43 r43
  have p4 := mul_nonneg hnu.le rOB
  have p5 := mul_nonneg h21 r21
  refine ⟨by rw [hid]; linarith, fun h => ?_⟩
  have p6 := mul_nonneg (sub_nonneg.2 h) r43
  rw [hid]; nlinarith

/-! ### Part 2: pattern P1c = {h5, h60, ha5, ha56, OB02, Bc} (REPORT304 section 1) -/

noncomputable def p1T (D : P1Data) : TS where
  T11 := D.T11
  T22 := D.T22
  T33 := D.T33
  T12 := D.T12
  T23 := D.T23

noncomputable def pcO (D : P1Data) (T : TS) : ℝ :=
  (D.s - 1) * (-T.T11 * D.α ^ 2 + D.β ^ 2 * T.T22) /
    ((D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)))
noncomputable def pcB (D : P1Data) (T : TS) : ℝ :=
  (-D.e ^ 2 * T.T22 + D.L0 * D.L2 * T.T11) /
    ((D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)))
noncomputable def pch (D : P1Data) (T : TS) : ℝ :=
  (T.T33 + D.q1 ^ 2 * pcO D T - D.t * pcB D T) / (D.d0 - D.dl)
noncomputable def pc56 (D : P1Data) (T : TS) : ℝ :=
  T.T23 - D.c3 * pch D T - (D.L0 + D.L2) * D.q1 * pcO D T - skB D * D.α * pcB D T
noncomputable def pc60 (D : P1Data) (T : TS) : ℝ :=
  T.T12 + (D.L0 + D.L2) * D.e * pcO D T - 2 * (D.s - 1) * D.α * D.β * pcB D T

/-- Sign literals of P1c. -/
def PcLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2) ∧
    0 ≤ pcO D T ∧ 0 ≤ pcB D T ∧ 0 ≤ pch D T ∧ 0 ≤ pc56 D T ∧ 0 < pc60 D T

theorem pc_slots (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hK : D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2) ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) :
    T.T11 = -(D.e ^ 2) * pcO D T - (D.s - 1) * D.β ^ 2 * pcB D T ∧
    T.T22 = -(D.L0 * D.L2) * pcO D T - (D.s - 1) * D.α ^ 2 * pcB D T ∧
    T.T33 = (D.d0 - D.dl) * pch D T - D.q1 ^ 2 * pcO D T + D.t * pcB D T ∧
    T.T12 = pc60 D T - (D.L0 + D.L2) * D.e * pcO D T + 2 * (D.s - 1) * D.α * D.β * pcB D T ∧
    T.T23 = D.c3 * pch D T + pc56 D T + (D.L0 + D.L2) * D.q1 * pcO D T
      + skB D * D.α * pcB D T := by
  have hdt : (D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)) ≠ 0 := mul_ne_zero hs hK
  have hO : (D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)) * pcO D T
      = (D.s - 1) * (-T.T11 * D.α ^ 2 + D.β ^ 2 * T.T22) := by
    unfold pcO; rw [mul_comm]; exact div_mul_cancel₀ _ hdt
  have hB : (D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)) * pcB D T
      = (-D.e ^ 2 * T.T22 + D.L0 * D.L2 * T.T11) := by
    unfold pcB; rw [mul_comm]; exact div_mul_cancel₀ _ hdt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hdt
    linear_combination (D.e ^ 2) * hO + ((D.s - 1) * D.β ^ 2) * hB
  · apply mul_left_cancel₀ hdt
    linear_combination (D.L0 * D.L2) * hO + ((D.s - 1) * D.α ^ 2) * hB
  · unfold pch; field_simp; ring
  · unfold pc60; ring
  · unfold pc56; ring

theorem pc_pos (D : P1Data) (T : TS) (hs : 1 < D.s) (hL : PcLits D T)
    (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12) (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33) (r56 : 0 ≤ H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rBc : 0 ≤ -((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, hK, hO, hB, hh, h56, h60⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  obtain ⟨s1, s2, s3, s4, s5⟩ := pc_slots D T hs' hK.ne' (sub_pos.2 hdd).ne'
  have key : TfS T H11 H22 H33 H12 H23 = pc60 D T * H12 + pch D T * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + pc56 D T * H23
      + pcO D T * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + pcB D T * (-((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)) := by
    unfold TfS
    simp only [skB] at s5
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_pos h60 r60, mul_nonneg hh rha, mul_nonneg h56 r56, mul_nonneg hO rOB,
    mul_nonneg hB rBc]

/-! ### Part 3: case C' pattern {h5, ha5, h21, h43, C, OB02, G22}, nu_OB = 0 (A263 part 3) -/

noncomputable def cpC11 (D : P1Data) : ℝ := (D.s - 1) * D.β * (1 - (D.s - 1) * D.β)
noncomputable def cpmC (D : P1Data) (T : TS) : ℝ := T.T11 / cpC11 D
noncomputable def cpmha (D : P1Data) (T : TS) : ℝ :=
  (T.T33 + D.t ^ 2 * cpmC D T) / (D.d0 - D.dl)
noncomputable def cpK (D : P1Data) : ℝ := sKe D / sKf D
noncomputable def cpm0 (D : P1Data) (T : TS) : ℝ :=
  (-T.T22 - (D.s - 1) ^ 2 * D.α ^ 2 * cpmC D T) / ((D.s - 1) * D.α)
noncomputable def cpm1 (D : P1Data) : ℝ := -(D.L2 + sL1 D * cpK D) / ((D.s - 1) * D.α)
noncomputable def cpDC (D : P1Data) : ℝ := D.q1 - spr D * cpK D + D.t * cpm1 D
noncomputable def cpN (D : P1Data) (T : TS) : ℝ :=
  T.T23 - D.t * cpm0 D T - 2 * D.t * (D.s - 1) * D.α * cpmC D T - D.c3 * cpmha D T
noncomputable def cpnu2 (D : P1Data) (T : TS) : ℝ := cpN D T / cpDC D
noncomputable def cpmG (D : P1Data) (T : TS) : ℝ := cpnu2 D T / D.dl
noncomputable def cpm21 (D : P1Data) (T : TS) : ℝ := cpK D * cpnu2 D T
noncomputable def cpm43 (D : P1Data) (T : TS) : ℝ := cpm0 D T + cpm1 D * cpnu2 D T

/-- Sign literals of case C' (`(s-1) beta < 1` makes `C11 > 0`). -/
def CpLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKe D ∧ 0 < sKf D ∧ (D.s - 1) * D.β < 1 ∧ 0 < cpnu2 D T ∧
    0 ≤ cpm43 D T ∧ 0 ≤ cpmha D T

theorem cp_slots (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (h1 : 1 - (D.s - 1) * D.β ≠ 0) (hKf : sKf D ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hl : D.dl ≠ 0)
    (hDC : cpDC D ≠ 0)
    (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0) :
    T.T11 = cpC11 D * cpmC D T + D.e ^ 2 * (cpmG D T - cpmG D T) ∧
    T.T22 = -(D.s - 1) ^ 2 * D.α ^ 2 * cpmC D T - (D.s - 1) * D.α * cpm43 D T
      - sL1 D * cpm21 D T - D.L0 * D.L2 * cpmG D T + D.L2 ^ 2 * cpmG D T ∧
    T.T33 = (D.d0 - D.dl) * cpmha D T - D.t ^ 2 * cpmC D T ∧
    T.T12 = (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * cpmC D T
      + (D.s - 1) * D.β * cpm43 D T + sdf D * cpm21 D T
      - (D.L0 + D.L2) * D.e * cpmG D T + 2 * D.e * D.L2 * cpmG D T ∧
    T.T23 = D.c3 * cpmha D T + 2 * D.t * (D.s - 1) * D.α * cpmC D T + D.t * cpm43 D T
      - spr D * cpm21 D T + (D.L0 + D.L2) * D.q1 * cpmG D T - 2 * D.L2 * D.q1 * cpmG D T := by
  have hC11 : cpC11 D ≠ 0 := by unfold cpC11; exact mul_ne_zero (mul_ne_zero hs hβ) h1
  have hmC : cpC11 D * cpmC D T = T.T11 := by unfold cpmC; field_simp
  have hmha : (D.d0 - D.dl) * cpmha D T = T.T33 + D.t ^ 2 * cpmC D T := by
    unfold cpmha; field_simp
  have hm0 : (D.s - 1) * D.α * cpm0 D T = -T.T22 - (D.s - 1) ^ 2 * D.α ^ 2 * cpmC D T := by
    unfold cpm0; field_simp
  have hm1 : (D.s - 1) * D.α * cpm1 D = -(D.L2 + sL1 D * cpK D) := by
    unfold cpm1; field_simp
  have hK : cpK D * sKf D = sKe D := by unfold cpK; field_simp
  have hg : D.dl * cpmG D T = cpnu2 D T := by unfold cpmG; field_simp
  have hn0 : cpDC D * cpnu2 D T = cpN D T := by unfold cpnu2; field_simp
  simp only [cpDC, cpN] at hn0
  have hL0 : D.L0 = D.L2 + D.dl := rfl
  have hC11d : cpC11 D = (D.s - 1) * D.β * (1 - (D.s - 1) * D.β) := rfl
  have hKf' : cpK D * (D.α * sdf D - D.β * sL1 D) = D.α * D.e + D.β * D.L2 := by
    have := hK; simp only [sKf, sKe] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1) * hmC
  · simp only [cpm43, cpm21, hL0]
    linear_combination hm0 + cpnu2 D T * hm1 + D.L2 * hg
  · linear_combination (-1) * hmha
  · apply mul_left_cancel₀ (mul_ne_zero hα hβ)
    simp only [cpm43, cpm21, hL0]
    linear_combination hT - D.β ^ 2 * hm0 - D.β ^ 2 * cpnu2 D T * hm1 + D.α ^ 2 * hmC
      + D.α * D.β * D.e * hg - D.β * cpnu2 D T * hKf' - D.α ^ 2 * cpmC D T * hC11d
  · simp only [cpm43, cpm21, hL0]
    linear_combination (-1) * hn0 - D.q1 * hg

theorem cpr_pos (D : P1Data) (T : TS) (hs : 1 < D.s) (hβ : 0 < D.β) (hα : 0 < D.α)
    (hT11 : 0 ≤ T.T11) (hL : CpLits D T)
    (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0)
    (H11 H22 H33 H12 H23 : ℝ)
    (rC : 0 ≤ cpC11 D * H11 + (-(D.s - 1) ^ 2 * D.α ^ 2) * H22 + (-D.t ^ 2) * H33
      + (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * H12 + 2 * D.t * (D.s - 1) * D.α * H23)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (r21 : 0 ≤ sdf D * H12 - sL1 D * H22 - spr D * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, hKe, hKf, hsb, hnu, h43, hha⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  have h1 : 0 < 1 - (D.s - 1) * D.β := sub_pos.2 hsb
  have hC11 : 0 < cpC11 D := mul_pos (mul_pos (sub_pos.2 hs) hβ) h1
  have hDC : cpDC D ≠ 0 := by
    intro h0
    have : cpnu2 D T = 0 := by simp only [cpnu2, h0, div_zero]
    linarith
  obtain ⟨s1, s2, s3, s4, s5⟩ := cp_slots D T hs' hβ.ne' hα.ne' h1.ne' hKf.ne'
    (sub_pos.2 hdd).ne' hdl.ne' hDC hT
  have hmC : 0 ≤ cpmC D T := div_nonneg hT11 hC11.le
  have hK : 0 < cpK D := div_pos hKe hKf
  have hG : 0 < cpmG D T := div_pos hnu hdl
  have h21 : 0 ≤ cpm21 D T := mul_nonneg hK.le hnu.le
  have key : TfS T H11 H22 H33 H12 H23 =
      cpmC D T * (cpC11 D * H11 + (-(D.s - 1) ^ 2 * D.α ^ 2) * H22 + (-D.t ^ 2) * H33
        + (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * H12 + 2 * D.t * (D.s - 1) * D.α * H23)
      + cpmha D T * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + cpm43 D T * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + cpm21 D T * (sdf D * H12 - sL1 D * H22 - spr D * H23)
      + cpmG D T * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + cpmG D T * (D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) := by
    unfold TfS
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_nonneg hmC rC, mul_nonneg hha rha, mul_nonneg h43 r43, mul_nonneg h21 r21,
    mul_nonneg hG.le rOB, mul_pos hG rG]

/-! ### Vector layer -/

section vec2
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

include hv1 hv2 hv3 in
theorem vec_E1_v2 :
    fDl p q r d e f * ⟪E1, v2⟫ = -(d + f - 1) * ⟪v1, v2⟫ + fL1 p r d f * ⟪v2, v2⟫
      + (p + r) * ⟪v3, v2⟫ := by
  have t1 : fDl p q r d e f • E1 = (-(d + f - 1)) • v1 + fL1 p r d f • v2 + (p + r) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL1; module
  have c := congrArg (fun z => ⟪z, v2⟫) t1
  simp only [inner_add_left, real_inner_smul_left] at c
  linear_combination c
end vec2

/-- `Δ ⟪x6 - x2, x4 - x3⟫ = Tf` for the frame data of the seam. -/
theorem z_eq_Tf {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ} (S : SeamFacts x p q r d e f s t α β) :
    fDl p q r d e f * ⟪x 6 - x 2, x 4 - x 3⟫ =
      (ofFrame p q r d e f s t β α).Tf ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫
        ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫ ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vz := vec_z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.u34
  rw [show (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 by abel] at vz
  rw [vz]
  simp only [P1Data.Tf, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, ofFrame]
  ring

/-- `Δ ⟪x0 - x6, x4 - x3⟫` in the H-basis. -/
theorem v0_eq {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ} (S : SeamFacts x p q r d e f s t α β) :
    ⟪x 0 - x 6, x 4 - x 3⟫ = (1 - s) * β * ⟪x 3 - x 2, x 0 - x 6⟫
      + (s - 1) * α * ⟪x 0 - x 6, x 0 - x 6⟫ + (-t) * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vv := vec_v2 _ _ _ _ _ _ _ S.u34
  rw [vv]

/-- The rows common to all three patterns. -/
theorem rows_common {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hΔ : 0 < fDl p q r d e f)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) :
    0 ≤ (fL1 p r d f - fL0 q r e f) * ⟪x 0 - x 6, x 5 - x 0⟫
        + (p + q + r - 1 - fDl p q r d e f) * ⟪x 5 - x 0, x 5 - x 0⟫ ∧
    0 ≤ -(e ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫ + (fL0 q r e f + fL2 p q d e) * e * ⟪x 3 - x 2, x 0 - x 6⟫
      + fL0 q r e f * fL2 p q d e * ⟪x 0 - x 6, x 0 - x 6⟫ + (q - 1) ^ 2 * ⟪x 5 - x 0, x 5 - x 0⟫
      - (fL0 q r e f + fL2 p q d e) * (q - 1) * ⟪x 0 - x 6, x 5 - x 0⟫) := by
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  have vha := vec_ha5 _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.hw5
  have hh : ⟪x 5 - x 0, x 5 - x 2⟫ * fDl p q r d e f ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha5 hΔ.le
  have hOBn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl p q r d e f)) S.g02
  have c23 : ⟪x 0 - x 6, x 5 - x 0⟫ = ⟪x 5 - x 0, x 0 - x 6⟫ := real_inner_comm _ _
  constructor
  · nlinarith [vha, hh, c23, real_inner_comm (x 0 - x 6) (x 5 - x 0)]
  · nlinarith [vOB, hOBn]

theorem row43 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    0 ≤ (s - 1) * β * ⟪x 3 - x 2, x 0 - x 6⟫ - (s - 1) * α * ⟪x 0 - x 6, x 0 - x 6⟫
      + t * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have c2 : x 0 - x 6 = (0 : ℝ) • (x 3 - x 2) + (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0) := by
    module
  have e43 := seam_inner3 S.h13 S.u43 c2
  have h43' : 0 ≤ ⟪x 3 - x 4, x 0 - x 6⟫ := by rw [inner_sub_left]; linarith
  nlinarith [e43, h43']

theorem row21 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hΔ : 0 < fDl p q r d e f)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫) :
    0 ≤ (d + f - 1) * ⟪x 3 - x 2, x 0 - x 6⟫ - fL1 p r d f * ⟪x 0 - x 6, x 0 - x 6⟫
      - (p + r) * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vE := vec_E1_v2 _ _ _ _ _ _ p q r d e f S.hv1 S.hv2 S.hv3
  have h1 : ⟪x 2 - x 1, x 0 - x 6⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have hh := mul_nonpos_of_nonneg_of_nonpos hΔ.le h1
  have c : ⟪x 5 - x 0, x 0 - x 6⟫ = ⟪x 0 - x 6, x 5 - x 0⟫ := real_inner_comm _ _
  rw [c] at vE
  nlinarith [vE, hh]

theorem rowG22 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hΔ : 0 < fDl p q r d e f) :
    0 < e ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫ + 2 * e * fL2 p q d e * ⟪x 3 - x 2, x 0 - x 6⟫
      + fL2 p q d e ^ 2 * ⟪x 0 - x 6, x 0 - x 6⟫ + (q - 1) ^ 2 * ⟪x 5 - x 0, x 5 - x 0⟫
      - 2 * fL2 p q d e * (q - 1) * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vG := vec_G _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  have hGp := mul_pos (pow_pos hΔ 2) S.g22
  nlinarith [vG, hGp]

theorem row60 {x : Fin 7 → ℝ³}
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) : 0 < ⟪x 3 - x 2, x 0 - x 6⟫ := by
  rw [real_inner_comm, inner_sub_left]; linarith

theorem row56 {x : Fin 7 → ℝ³} (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) :
    0 ≤ ⟪x 0 - x 6, x 5 - x 0⟫ := by
  rw [show x 0 - x 6 = -(x 6 - x 0) by abel, inner_neg_left, real_inner_comm]; linarith

theorem rowB {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (hBc : ⟪x 5, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫) :
    0 ≤ -((s - 1) * β ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫
      - 2 * (s - 1) * α * β * ⟪x 3 - x 2, x 0 - x 6⟫
      + (s - 1) * α ^ 2 * ⟪x 0 - x 6, x 0 - x 6⟫ - (t - s + 1) * α * ⟪x 0 - x 6, x 5 - x 0⟫
      - t * ⟪x 5 - x 0, x 5 - x 0⟫) := by
  have eB := seam_inner3 S.h13 S.u54 S.u34
  have hB' : ⟪x 5 - x 4, x 4 - x 3⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  nlinarith [eB, hB']

theorem rowCp {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫) :
    0 ≤ (s - 1) * β * (1 - (s - 1) * β) * ⟪x 3 - x 2, x 3 - x 2⟫
      + (-(s - 1) ^ 2 * α ^ 2) * ⟪x 0 - x 6, x 0 - x 6⟫ + (-t ^ 2) * ⟪x 5 - x 0, x 5 - x 0⟫
      + (s - 1) * α * (2 * (s - 1) * β - 1) * ⟪x 3 - x 2, x 0 - x 6⟫
      + 2 * t * (s - 1) * α * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have hu2 : x 2 - x 4 = ((s - 1) * β - 1) • (x 3 - x 2) + (-((s - 1) * α)) • (x 0 - x 6)
      + t • (x 5 - x 0) := by
    rw [show x 2 - x 4 = -(x 4 - x 3) - (x 3 - x 2) by abel, S.u34]; module
  have eC := seam_inner3 S.h13 hu2 S.u34
  have hC' : 0 ≤ ⟪x 2 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  nlinarith [eC, hC']

/-! ### Frame-level assemblies -/

theorem seam34_h21_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (ht : 0 < t) (hβ : 0 < β)
    (he : 0 < e) (hf : 0 < f) (hd : 1 < d)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (hL : H21Lits (ofFrame p q r d e f s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ ∧
    ((ofFrame p q r d e f s t β α).dl ≤ h21m43 (ofFrame p q r d e f s t β α) →
      ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫) := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have hc6 : 0 < (ofFrame p q r d e f s t β α).c6 := by simp only [ofFrame]; linarith
  have key := h21_pos (ofFrame p q r d e f s t β α) hL hs1 ht hβ he hc6
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ (row60 h60)
    (by simp only [ofFrame]; linarith)
    (by simpa only [ofFrame] using row43 S h43)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by
      have := row21 S hΔ h21
      simp only [ofFrame, sdf, sL1, spr, P1Data.L0, fL0_eq]; linarith)
  have hz := z_eq_Tf S
  have hsplit : ⟪x 0 - x 2, x 4 - x 3⟫ = ⟪x 6 - x 2, x 4 - x 3⟫ + ⟪x 0 - x 6, x 4 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  refine ⟨?_, fun hm => ?_⟩
  · have h : 0 < fDl p q r d e f * ⟪x 6 - x 2, x 4 - x 3⟫ := by rw [hz]; exact key.1
    have : 0 < ⟪x 6 - x 2, x 4 - x 3⟫ := by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
    rw [inner_sub_left] at this; linarith
  · have k2 := key.2 hm
    simp only [ofFrame] at k2
    have h : 0 < fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ := by
      rw [hsplit, mul_add, hz, v0_eq S]
      simp only [ofFrame] at k2 ⊢
      linarith [k2]
    have : 0 < ⟪x 0 - x 2, x 4 - x 3⟫ := by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
    rw [inner_sub_left] at this; linarith

theorem seam34_pc_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hBc : ⟪x 5, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫)
    (hL : PcLits (ofFrame p q r d e f s t β α) (p1T (ofFrame p q r d e f s t β α))) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have key := pc_pos (ofFrame p q r d e f s t β α) _ hs1 hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ (row60 h60)
    (by simp only [ofFrame]; linarith) (row56 ha56)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by simpa only [ofFrame] using rowB S hBc)
  have hz := z_eq_Tf S
  have h : 0 < fDl p q r d e f * ⟪x 6 - x 2, x 4 - x 3⟫ := by
    rw [hz]; exact key
  have : 0 < ⟪x 6 - x 2, x 4 - x 3⟫ := by
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
  rw [inner_sub_left] at this; linarith

theorem seam53_cp_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β a b c : ℝ} {w : ℝ³}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (hα : 0 < α) (hβ : 0 < β)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫) (ha : 0 ≤ a)
    (hw : w = a • (x 3 - x 2) + b • (x 0 - x 6) + c • (x 5 - x 0))
    (hL : CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) a b c)) :
    0 < ⟪w, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have eT := seam_inner3 S.h13 hw S.u53
  have key := cpr_pos (ofFrame p q r d e f s t β α) _ hs1 hβ hα
    (by simp only [p2T, ofFrame]; exact mul_nonneg ha (mul_nonneg (by linarith) hβ.le)) hL
    (by simp only [p2T]; ring)
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫
    (by simpa only [ofFrame, cpC11] using rowCp S hC)
    (by simp only [ofFrame]; linarith)
    (by simpa only [ofFrame] using row43 S h43)
    (by
      have := row21 S hΔ h21
      simp only [ofFrame, sdf, sL1, spr, P1Data.L0, fL0_eq]; linarith)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by simpa only [ofFrame] using rowG22 S hΔ)
  rw [eT]
  simp only [TfS, p2T, ofFrame] at key
  linarith

/-! ### Seam theorems -/

/-- **P1_h21** (view 34, fact `z2 < z6`): pattern `{h5, h60, ha5, h43, OB02, h21}`. -/
theorem seam34_z2_lt_z6_h21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      H21Lits (D53 x s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  obtain ⟨_, _, _, he, hf, _⟩ := setup F hO
  exact (seam34_h21_aux S hs1 ht hβ he hf hd h60 ha5 h43 h21 (lits α β hq)).1

/-- **P1_h21** (view 34, fact `z2 < z0`): as above plus the literal `Δ ≤ mu_43`. -/
theorem seam34_z2_lt_z0_h21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      H21Lits (D53 x s t β α) ∧ (D53 x s t β α).dl ≤ h21m43 (D53 x s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  obtain ⟨_, _, _, he, hf, _⟩ := setup F hO
  exact (seam34_h21_aux S hs1 ht hβ he hf hd h60 ha5 h43 h21 (lits α β hq).1).2 (lits α β hq).2

/-- **P1c** (view 34, fact `z2 < z6`, case A'): pattern `{h5, h60, ha5, ha56, OB02, Bc}`,
`Bc : z^34_5 ≤ z^34_4`. -/
theorem seam34_z2_lt_z6_c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hBc : ⟪x 5, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      PcLits (D53 x s t β α) (p1T (D53 x s t β α))) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  exact seam34_pc_aux S hs1 h60 ha5 ha56 hBc (lits α β hq)

/-- **Case C'** (view 53, fact `z6 < z4`; `z^34_5 < z^34_4 ≤ z^34_2`), `nu_OB = 0`. -/
theorem seam53_z6_lt_z4_Cp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      CpLits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)) :
    ⟪x 6, x 3 - x 5⟫ < ⟪x 4, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have := seam53_cp_aux S hs1 hα hβ ha5 h43 h21 hC hβ.le S.u46 (lits α β hq)
  rw [inner_sub_left] at this; linarith

/-- **Case C'** (view 53, fact `z6 < z3`). -/
theorem seam53_z6_lt_z3_Cp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      CpLits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)) :
    ⟪x 6, x 3 - x 5⟫ < ⟪x 3, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have := seam53_cp_aux S hs1 hα hβ ha5 h43 h21 hC (by have := sub_pos.2 hs1; positivity) S.u36
    (lits α β hq)
  rw [inner_sub_left] at this; linarith

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- P1_h21 (z2<z6 and z2<z0) s208seamR6P9001_000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    H21Lits (ofFrame p q r d e f s t β α) ∧ (ofFrame p q r d e f s t β α).dl ≤ h21m43 (ofFrame p q r d e f s t β α) := by
  intro p q r a b c d e f s t β α
  simp only [H21Lits, h21DP, h21N, h21m21, h21m43, h21m60, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- P1c s208seamR6P9001_000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    PcLits (ofFrame p q r d e f s t β α) (p1T (ofFrame p q r d e f s t β α)) := by
  intro p q r a b c d e f s t β α
  simp only [PcLits, p1T, pcO, pcB, pch, pc56, pc60, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- Cp P2a s208seamR6P9001_000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) β (1 - α) 0) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, p2T, cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- Cp P2b s208seamR6P9001_000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (s * β) (1 - s * α) t) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, p2T, cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num


end Minimality.Seam311
