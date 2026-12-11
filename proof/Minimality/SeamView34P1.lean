module

public import Minimality.SeamView34H

@[expose] public section

set_option autoImplicit false

namespace Minimality.Seam295

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS

/-! ### Abstract core: the closed-form multipliers of pattern P1 (Carbon A261, checked by s293) -/

structure P1Data where
  s : ℝ
  t : ℝ
  β : ℝ
  α : ℝ
  e : ℝ
  q1 : ℝ
  L2 : ℝ
  dl : ℝ
  c3 : ℝ
  c6 : ℝ
  d0 : ℝ
  d5 : ℝ

namespace P1Data
variable (D : P1Data)

noncomputable def L0 : ℝ := D.L2 + D.dl
noncomputable def T11 : ℝ := -(D.s - 1) * D.β * D.c6
noncomputable def T22 : ℝ := -(D.s - 1) * D.α * (D.d0 - D.d5)
noncomputable def T33 : ℝ := D.t * D.d0
noncomputable def T12 : ℝ := (D.s - 1) * (D.β * (D.d0 - D.d5) + D.α * D.c6)
noncomputable def T23 : ℝ := D.t * (D.d0 - D.d5) - (D.s - 1) * D.α * D.d0
noncomputable def Tf (H11 H22 H33 H12 H23 : ℝ) : ℝ :=
  D.T11 * H11 + D.T22 * H22 + D.T33 * H33 + D.T12 * H12 + D.T23 * H23
noncomputable def nu : ℝ := (D.s - 1) * D.β * D.c6 / D.e ^ 2
noncomputable def mha : ℝ := (D.t * D.d0 + D.q1 ^ 2 * D.nu) / (D.d0 - D.dl)
noncomputable def U22 : ℝ := D.T22 + D.L0 * D.L2 * D.nu
noncomputable def U23 : ℝ := D.T23 - D.c3 * D.mha - (D.L0 + D.L2) * D.q1 * D.nu
noncomputable def DP : ℝ := D.t * D.L2 - (D.s - 1) * D.α * D.q1
noncomputable def m43 : ℝ := (D.q1 * D.U22 + D.L2 * D.U23) / D.DP
noncomputable def nu2 : ℝ := (-(D.s - 1) * D.α * D.U23 - D.t * D.U22) / D.DP
noncomputable def mG : ℝ := D.nu2 / D.dl
noncomputable def mOB : ℝ := D.nu + D.mG
noncomputable def m60 : ℝ :=
  D.T12 - (D.s - 1) * D.β * D.m43 + (D.L0 + D.L2) * D.e * D.nu + D.e * D.nu2

/-- The sign literals: the only sign conditions on the closed-form multipliers that are not
derived (all are polynomial inequalities in the frame data). -/
def Lits : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ D.DP < 0 ∧ 0 < D.mG ∧ 0 ≤ D.m43 ∧ 0 ≤ D.m60

theorem slots (he : D.e ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hP : D.DP ≠ 0) (hl : D.dl ≠ 0) :
    D.e ^ 2 * (D.mG - D.mOB) = D.T11 ∧
    -(D.s - 1) * D.α * D.m43 - D.L0 * D.L2 * D.mOB + D.L2 ^ 2 * D.mG = D.T22 ∧
    (D.d0 - D.dl) * D.mha + D.q1 ^ 2 * (D.mG - D.mOB) = D.T33 ∧
    D.m60 + (D.s - 1) * D.β * D.m43 - (D.L0 + D.L2) * D.e * D.mOB + 2 * D.e * D.L2 * D.mG
      = D.T12 ∧
    D.c3 * D.mha + D.t * D.m43 + (D.L0 + D.L2) * D.q1 * D.mOB - 2 * D.L2 * D.q1 * D.mG
      = D.T23 := by
  have hnu : D.e ^ 2 * D.nu = (D.s - 1) * D.β * D.c6 := by unfold nu; field_simp
  have hmha : (D.d0 - D.dl) * D.mha = D.t * D.d0 + D.q1 ^ 2 * D.nu := by unfold mha; field_simp
  have hm43 : D.DP * D.m43 = D.q1 * D.U22 + D.L2 * D.U23 := by unfold m43; field_simp
  have hnu2 : D.DP * D.nu2 = -(D.s - 1) * D.α * D.U23 - D.t * D.U22 := by unfold nu2; field_simp
  have hmG : D.dl * D.mG = D.nu2 := by unfold mG; field_simp
  have hDP : D.DP = D.t * D.L2 - (D.s - 1) * D.α * D.q1 := rfl
  have hL0 : D.L0 = D.L2 + D.dl := rfl
  have hOB : D.mOB = D.nu + D.mG := rfl
  have hU22 : D.U22 = D.T22 + D.L0 * D.L2 * D.nu := rfl
  have hU23 : D.U23 = D.T23 - D.c3 * D.mha - (D.L0 + D.L2) * D.q1 * D.nu := rfl
  have hm60 : D.m60 = D.T12 - (D.s - 1) * D.β * D.m43 + (D.L0 + D.L2) * D.e * D.nu
      + D.e * D.nu2 := rfl
  have hT11 : D.T11 = -(D.s - 1) * D.β * D.c6 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hOB, hT11]; linear_combination -hnu
  · have h : D.DP * ((D.s - 1) * D.α * D.m43 + D.L2 * D.nu2 + D.U22) = 0 := by
      rw [hDP] at hm43 hnu2 ⊢
      linear_combination ((D.s - 1) * D.α) * hm43 + D.L2 * hnu2
    have h' := (mul_eq_zero.1 h).resolve_left hP
    rw [hU22] at h'
    rw [hOB]; simp only [hL0] at h' ⊢
    linear_combination (-1) * h' + (-D.L2) * hmG
  · have hT33 : D.T33 = D.t * D.d0 := rfl
    rw [hOB, hT33]; linear_combination hmha
  · have hh : D.m60 + (D.s - 1) * D.β * D.m43 = D.T12 + (D.L0 + D.L2) * D.e * D.nu + D.e * D.nu2 := by
      rw [hm60]; ring
    rw [hOB]; simp only [hL0] at hh ⊢
    linear_combination hh + (-D.e) * hmG
  · have h : D.DP * (D.t * D.m43 + D.q1 * D.nu2 - D.U23) = 0 := by
      rw [hDP] at hm43 hnu2 ⊢
      linear_combination D.t * hm43 + D.q1 * hnu2
    have h' := (mul_eq_zero.1 h).resolve_left hP
    rw [hOB]; rw [hU23] at h'; simp only [hL0] at h' ⊢
    linear_combination h' + D.q1 * hmG


theorem ident (he : D.e ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hP : D.DP ≠ 0) (hl : D.dl ≠ 0)
    (H11 H22 H33 H12 H23 : ℝ) :
    D.Tf H11 H22 H33 H12 H23 =
      D.m60 * H12 + D.mha * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + D.m43 * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + D.mOB * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + D.mG * (D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := D.slots he hd hP hl
  unfold Tf
  linear_combination (-H11) * s1 + (-H22) * s2 + (-H33) * s3 + (-H12) * s4 + (-H23) * s5

theorem pos_of_lits (hL : D.Lits) (hs : 1 < D.s) (ht : 0 < D.t) (hβ : 0 < D.β) (he : 0 < D.e)
    (hc6 : 0 < D.c6) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 ≤ H12) (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) :
    0 < D.Tf H11 H22 H33 H12 H23 ∧
    (D.dl ≤ D.m43 → 0 < D.Tf H11 H22 H33 H12 H23
      - D.dl * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)) := by
  obtain ⟨hdl, hdd, hDP, hG, h43, h60⟩ := hL
  have hd0 : 0 < D.d0 := hdl.trans hdd
  have hnu : 0 < D.nu := by
    unfold nu
    exact div_pos (mul_pos (mul_pos (sub_pos.2 hs) hβ) hc6) (pow_pos he 2)
  have hmha : 0 ≤ D.mha := by
    unfold mha
    exact div_nonneg (add_nonneg (mul_nonneg ht.le hd0.le) (mul_nonneg (sq_nonneg _) hnu.le))
      (sub_pos.2 hdd).le
  have hOB : 0 ≤ D.mOB := by unfold mOB; linarith
  have hid := D.ident he.ne' (sub_pos.2 hdd).ne' hDP.ne hdl.ne' H11 H22 H33 H12 H23
  have p1 := mul_nonneg h60 r60
  have p2 := mul_nonneg hmha rha
  have p3 := mul_nonneg h43 r43
  have p4 := mul_nonneg hOB rOB
  have p5 := mul_pos hG rG
  refine ⟨by rw [hid]; linarith, fun h => ?_⟩
  have p6 := mul_nonneg (sub_nonneg.2 h) r43
  rw [hid]; nlinarith

/-- `d0 ≥ Δ` is automatic from the seam rows: `(d0 - Δ) H33 = ha5row - c3 H23`. -/
theorem d0_ge (hc3 : D.c3 ≤ 0) (H33 H23 : ℝ) (h33 : 0 < H33) (h23 : 0 ≤ H23)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33) : D.dl ≤ D.d0 := by
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 hc3) h23, mul_pos (sub_pos.2 h) h33]

end P1Data

/-! ### Vector layer -/

noncomputable def fDl (p q r d e f : ℝ) : ℝ := e * (p + r) - (q - 1) * (d + f - 1)
noncomputable def fL0 (q r e f : ℝ) : ℝ := r * e - f * (q - 1)
noncomputable def fL2 (p q d e : ℝ) : ℝ := (q - 1) * (d - 1) - e * p
noncomputable def fL1 (p r d f : ℝ) : ℝ := p * f - r * (d - 1)

/-- The frame data of pattern P1 at frame coordinates `x3 = (p,q,r)`, `x5 = (d,e,f)`. -/
noncomputable def ofFrame (p q r d e f s t β α : ℝ) : P1Data where
  s := s
  t := t
  β := β
  α := α
  e := e
  q1 := q - 1
  L2 := fL2 p q d e
  dl := fDl p q r d e f
  c3 := fL1 p r d f - fL0 q r e f
  c6 := d + e + f - 1
  d0 := p + q + r - 1
  d5 := (p + q + r - 1) - (fL1 p r d f - fL2 p q d e)

section vec
variable (E0 E1 E2 v1 v2 v3 w u : ℝ³) (p q r d e f A B C : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

include hv1 hv2 hv3 h13 in
theorem vec_OB :
    fDl p q r d e f ^ 2 * ⟪E0, E2⟫ = e ^ 2 * ⟪v1, v1⟫
      + (fL0 q r e f + fL2 p q d e) * e * ⟪v1, v2⟫ + fL0 q r e f * fL2 p q d e * ⟪v2, v2⟫
      + (q - 1) ^ 2 * ⟪v3, v3⟫ - (fL0 q r e f + fL2 p q d e) * (q - 1) * ⟪v2, v3⟫ := by
  have t0 : fDl p q r d e f • E0 = e • v1 + fL0 q r e f • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL0; module
  have t2 : fDl p q r d e f • E2 = e • v1 + fL2 p q d e • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL2; module
  have k : ⟪fDl p q r d e f • E0, fDl p q r d e f • E2⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E0, E2⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 e (fL0 q r e f) (-(q - 1)) e (fL2 p q d e) (-(q - 1))
  rw [← t0, ← t2, k] at c
  linear_combination c + (e * (-(q - 1)) + (-(q - 1)) * e) * h13

include hv1 hv2 hv3 h13 in
theorem vec_G :
    fDl p q r d e f ^ 2 * ⟪E2, E2⟫ = e ^ 2 * ⟪v1, v1⟫
      + 2 * e * fL2 p q d e * ⟪v1, v2⟫ + fL2 p q d e ^ 2 * ⟪v2, v2⟫
      + (q - 1) ^ 2 * ⟪v3, v3⟫ - 2 * fL2 p q d e * (q - 1) * ⟪v2, v3⟫ := by
  have t2 : fDl p q r d e f • E2 = e • v1 + fL2 p q d e • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL2; module
  have k : ⟪fDl p q r d e f • E2, fDl p q r d e f • E2⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E2, E2⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 e (fL2 p q d e) (-(q - 1)) e (fL2 p q d e) (-(q - 1))
  rw [← t2, k] at c
  linear_combination c + (e * (-(q - 1)) + (-(q - 1)) * e) * h13

include hv1 hv2 hv3 h13 in
theorem vec_ha5 (hw : w = v3 + E0 - E1) :
    fDl p q r d e f * ⟪v3, w⟫ = (fL0 q r e f - fL1 p r d f) * ⟪v2, v3⟫
      + (fDl p q r d e f - (p + q + r - 1)) * ⟪v3, v3⟫ := by
  have tw : fDl p q r d e f • w = (d + e + f - 1) • v1 + (fL0 q r e f - fL1 p r d f) • v2
      + (fDl p q r d e f - (p + q + r - 1)) • v3 := by
    subst hv1 hv2 hv3 hw; unfold fDl fL0 fL1; module
  have c := inner_comb v1 v2 v3 0 0 1 (d + e + f - 1) (fL0 q r e f - fL1 p r d f)
    (fDl p q r d e f - (p + q + r - 1))
  rw [show (0 : ℝ) • v1 + (0 : ℝ) • v2 + (1 : ℝ) • v3 = v3 by module, ← tw,
    real_inner_smul_right] at c
  linear_combination c + (d + e + f - 1) * h13

include hv1 hv2 hv3 h13 in
theorem vec_z (hu : u = A • v1 + B • v2 + C • v3) :
    fDl p q r d e f * ⟪E2 - E1, u⟫ = (d + e + f - 1) * A * ⟪v1, v1⟫
      + ((d + e + f - 1) * B + (fL2 p q d e - fL1 p r d f) * A) * ⟪v1, v2⟫
      + (fL2 p q d e - fL1 p r d f) * B * ⟪v2, v2⟫
      + ((fL2 p q d e - fL1 p r d f) * C + (-(p + q + r - 1)) * B) * ⟪v2, v3⟫
      + (-(p + q + r - 1)) * C * ⟪v3, v3⟫ := by
  have td : fDl p q r d e f • (E2 - E1) = (d + e + f - 1) • v1
      + (fL2 p q d e - fL1 p r d f) • v2 + (-(p + q + r - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL2 fL1; module
  have c := inner_comb v1 v2 v3 (d + e + f - 1) (fL2 p q d e - fL1 p r d f) (-(p + q + r - 1))
    A B C
  rw [← td, ← hu, real_inner_smul_left] at c
  linear_combination c + ((d + e + f - 1) * C + (-(p + q + r - 1)) * A) * h13

theorem vec_v2 (hu : u = A • v1 + B • v2 + C • v3) :
    ⟪v2, u⟫ = A * ⟪v1, v2⟫ + B * ⟪v2, v2⟫ + C * ⟪v2, v3⟫ := by
  have c := inner_comb v1 v2 v3 0 1 0 A B C
  rw [show (0 : ℝ) • v1 + (1 : ℝ) • v2 + (0 : ℝ) • v3 = v2 by module, ← hu] at c
  linear_combination c

end vec

theorem fL0_eq (p q r d e f : ℝ) : fL2 p q d e + fDl p q r d e f = fL0 q r e f := by
  unfold fL2 fDl fL0; ring

/-- Frame-level core: P1 with all rows in the `H`-basis. -/
theorem p1_frame (p q r d e f s t β α H11 H22 H33 H12 H23 : ℝ)
    (hL : (ofFrame p q r d e f s t β α).Lits) (hs : 1 < s) (ht : 0 < t) (hβ : 0 < β)
    (he : 0 < e) (hf : 0 < f) (hd : 1 < d)
    (r60 : 0 ≤ H12)
    (rha : 0 ≤ -((fL0 q r e f - fL1 p r d f) * H23 + (fDl p q r d e f - (p + q + r - 1)) * H33))
    (r43 : 0 ≤ -((1 - s) * β * H12 + (s - 1) * α * H22 + (-t) * H23))
    (rOB : 0 ≤ -(e ^ 2 * H11 + (fL0 q r e f + fL2 p q d e) * e * H12
      + fL0 q r e f * fL2 p q d e * H22 + (q - 1) ^ 2 * H33
      - (fL0 q r e f + fL2 p q d e) * (q - 1) * H23))
    (rG : 0 < e ^ 2 * H11 + 2 * e * fL2 p q d e * H12 + fL2 p q d e ^ 2 * H22
      + (q - 1) ^ 2 * H33 - 2 * fL2 p q d e * (q - 1) * H23) :
    let z := (d + e + f - 1) * ((1 - s) * β) * H11
      + ((d + e + f - 1) * ((s - 1) * α) + (fL2 p q d e - fL1 p r d f) * ((1 - s) * β)) * H12
      + (fL2 p q d e - fL1 p r d f) * ((s - 1) * α) * H22
      + ((fL2 p q d e - fL1 p r d f) * (-t) + (-(p + q + r - 1)) * ((s - 1) * α)) * H23
      + (-(p + q + r - 1)) * (-t) * H33
    0 < z ∧ ((ofFrame p q r d e f s t β α).dl ≤ (ofFrame p q r d e f s t β α).m43 →
      0 < z - fDl p q r d e f * (-((1 - s) * β * H12 + (s - 1) * α * H22 + (-t) * H23))) := by
  intro z
  have hc6 : 0 < (ofFrame p q r d e f s t β α).c6 := by simp only [ofFrame]; linarith
  have h := P1Data.pos_of_lits (ofFrame p q r d e f s t β α) hL hs ht hβ he hc6
    H11 H22 H33 H12 H23 r60
    (by simp only [ofFrame]; linarith) (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame, P1Data.L0]; rw [fL0_eq]; linarith)
    (by simp only [ofFrame]; linarith)
  have e1 : z = (ofFrame p q r d e f s t β α).Tf H11 H22 H33 H12 H23 := by
    simp only [z, P1Data.Tf, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, ofFrame]
    ring
  refine ⟨e1 ▸ h.1, fun hm => ?_⟩
  have := h.2 hm
  rw [e1]
  simp only [ofFrame] at this ⊢
  linarith


theorem seam34_aux {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x)
    {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) {α β : ℝ} (hβ : 0 < β)
    (hq : x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2))
    (hL : (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).Lits) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ ∧
    ((ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).dl ≤
     (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).m43 →
      ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫) := by
  have hE := frameE_det_ne F
  have dd := frame_decomp209 hE
  obtain ⟨_, g22, g02, he, hf, _⟩ := setup F hO
  have he' : 0 < frameY x 1 0 2 6 5 1 := he
  have hf' : 0 < frameY x 1 0 2 6 5 2 := hf
  have g22' : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := g22
  have g02' : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := g02
  have hv1 : x 3 - x 2 = frameY x 1 0 2 6 3 0 • (x 0 - x 1)
      + (frameY x 1 0 2 6 3 1 - 1) • (x 2 - x 1) + frameY x 1 0 2 6 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, dd 3]; module
  have hv2 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have hv3 : x 5 - x 0 = (frameY x 1 0 2 6 5 0 - 1) • (x 0 - x 1)
      + frameY x 1 0 2 6 5 1 • (x 2 - x 1) + frameY x 1 0 2 6 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, dd 5]; module
  have hw : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 1) - (x 2 - x 1) := by abel
  have e1 : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    calc x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have hu : x 4 - x 3 = ((1 - s) * β) • (x 3 - x 2) + ((s - 1) * α) • (x 0 - x 6)
      + (-t) • (x 5 - x 0) := by
    rw [e1, hq]; module
  have h13 : ⟪x 3 - x 2, x 5 - x 0⟫ = 0 := by
    have : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_comm]; exact this
  have hΔ : 0 < fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) := hL.1
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ hv1 hv2 hv3 h13
  have vG := vec_G _ _ _ _ _ _ _ _ _ _ _ _ hv1 hv2 hv3 h13
  have vha := vec_ha5 _ _ _ _ _ _ _ _ _ _ _ _ _ hv1 hv2 hv3 h13 hw
  have vz := vec_z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv1 hv2 hv3 h13 hu
  have vv := vec_v2 _ _ _ _ _ _ _ hu
  set Y3 := frameY x 1 0 2 6 3 0 with hY3
  have r60 : 0 ≤ ⟪x 3 - x 2, x 0 - x 6⟫ := by
    rw [real_inner_comm, inner_sub_left]; linarith
  have hh : ⟪x 5 - x 0, x 5 - x 2⟫ * fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1)
      (frameY x 1 0 2 6 3 2) (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1)
      (frameY x 1 0 2 6 5 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha5 hΔ.le
  have c43 : ⟪x 0 - x 6, x 4 - x 3⟫ ≤ 0 := by
    rw [real_inner_comm, inner_sub_left]; linarith
  have hOBn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl (frameY x 1 0 2 6 3 0)
    (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2) (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1)
    (frameY x 1 0 2 6 5 2))) g02'
  have hGp := mul_pos (pow_pos hΔ 2) g22'
  have key := p1_frame _ _ _ _ _ _ s t β α ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫
    ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫ ⟪x 0 - x 6, x 5 - x 0⟫ hL hs1 ht hβ he' hf' hd
    r60 (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 by abel] at vz
  have hsplit : ⟪x 0 - x 2, x 4 - x 3⟫ = ⟪x 6 - x 2, x 4 - x 3⟫ + ⟪x 0 - x 6, x 4 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  refine ⟨?_, fun hm => ?_⟩
  · have h : 0 < fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1)
        (frameY x 1 0 2 6 3 2) (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1)
        (frameY x 1 0 2 6 5 2) * ⟪x 6 - x 2, x 4 - x 3⟫ := by rw [vz]; exact key.1
    have : 0 < ⟪x 6 - x 2, x 4 - x 3⟫ := by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
    rw [inner_sub_left] at this; linarith
  · have k2 := key.2 hm
    have h : 0 < fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1)
        (frameY x 1 0 2 6 3 2) (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1)
        (frameY x 1 0 2 6 5 2) * ⟪x 0 - x 2, x 4 - x 3⟫ := by
      rw [hsplit, mul_add, vz, vv]
      convert k2 using 1
      ring
    have : 0 < ⟪x 0 - x 2, x 4 - x 3⟫ := by
      by_contra hc; push Not at hc
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
    rw [inner_sub_left] at this; linarith

/-- **L1** (view 34, fact `z2 < z6`): seam hypotheses `h5, h60, ha5` (`MidG0SeamR6'`), `OB1`, `g = 0`,
`x3 - x0 = s (x4 - x0) + t (x5 - x0)`, `1 < s`, `1 < d`; the six sign literals `Lits` of pattern P1. -/
theorem seam34_z2_lt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).Lits) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  exact (seam34_aux F hO hs1 ht hx3 h5 h60 ha5 h43 hd hβ hq (lits α β hq)).1

/-- **L2** (view 34, fact `z2 < z0`): as L1, plus the literal `Δ ≤ mu_43(P1b)`. -/
theorem seam34_z2_lt_z0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).Lits ∧
      (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).dl ≤
      (ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α).m43) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  exact (seam34_aux F hO hs1 ht hx3 h5 h60 ha5 h43 hd hβ hq (lits α β hq).1).2 (lits α β hq).2

/-! ### Satisfiability at the exact shape s208seamR6P14_049486 (frame coordinates) -/

example :
    let p : ℝ := 27940093795971961990763 / 27751117371500000000000
    let q : ℝ := 8133002549583110869363 / 5550223474300000000000
    let r : ℝ := 5703397983478409727701 / 3468889671437500000000
    let a : ℝ := 896251 / 1000000
    let b : ℝ := 48451 / 200000
    let c : ℝ := 185477 / 125000
    let d : ℝ := 105013 / 100000
    let e : ℝ := 135433 / 250000
    let f : ℝ := 57597 / 1000000
    let s : ℝ := 510391 / 500000
    let t : ℝ := 124794000000 / 55502234743
    let β : ℝ := 360764525829500000 / 692991434205288669
    let α : ℝ := 435118387655000000 / 692991434205288669
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (ofFrame p q r d e f s t β α).Lits ∧
    (ofFrame p q r d e f s t β α).dl ≤ (ofFrame p q r d e f s t β α).m43 := by
  intro p q r a b c d e f s t β α
  simp only [p, q, r, a, b, c, d, e, f, s, t, β, α, P1Data.Lits, P1Data.DP, P1Data.mG, P1Data.nu2,
    P1Data.U22, P1Data.U23, P1Data.m43, P1Data.mha, P1Data.nu, P1Data.m60, P1Data.L0, P1Data.T22,
    P1Data.T23, P1Data.T12, ofFrame, fDl, fL0, fL1, fL2]
  norm_num

end Minimality.Seam295

