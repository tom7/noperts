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
noncomputable def cpm43 (D : P1Data) (T : TS) : ℝ := cpm0 D T + cpm1 D * cpnu2 D T

/-- Sign literals of case C' (`(s-1) beta < 1` makes `C11 > 0`). -/
def CpLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKe D ∧ 0 < sKf D ∧ (D.s - 1) * D.β < 1 ∧ 0 < cpnu2 D T ∧
    0 ≤ cpm43 D T ∧ 0 ≤ cpmha D T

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

/-! ### Frame-level assemblies -/

/-! ### Seam theorems -/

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
