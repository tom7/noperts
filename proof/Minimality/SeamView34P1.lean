module

public import Minimality.MidG0SeamS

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

end vec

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

