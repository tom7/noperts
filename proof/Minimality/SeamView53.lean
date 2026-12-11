module

public import Minimality.SeamView34P1

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace Minimality.Seam297
open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295

structure TS where
  T11 : ℝ
  T22 : ℝ
  T33 : ℝ
  T12 : ℝ
  T23 : ℝ

noncomputable def sa1 (D : P1Data) : ℝ := D.α * D.e + D.β * D.L0
noncomputable def skB (D : P1Data) : ℝ := D.t - D.s + 1
noncomputable def sKe (D : P1Data) : ℝ := D.α * D.e + D.β * D.L2
noncomputable def sL1 (D : P1Data) : ℝ := D.c3 + D.L0
noncomputable def sdf (D : P1Data) : ℝ := D.c6 - D.e
noncomputable def sKf (D : P1Data) : ℝ := D.α * sdf D - D.β * sL1 D
noncomputable def spr (D : P1Data) : ℝ := D.d0 - D.q1
noncomputable def p2b0 (D : P1Data) (T : TS) : ℝ := T.T11 / ((D.s - 1) * D.β ^ 2)
noncomputable def p2b1 (D : P1Data) : ℝ := -D.e ^ 2 / ((D.s - 1) * D.β * sa1 D)
noncomputable def p2m0 (D : P1Data) (T : TS) : ℝ :=
  (-T.T22 + (D.s - 1) * D.α ^ 2 * p2b0 D T) / ((D.s - 1) * D.α)
noncomputable def p2m1 (D : P1Data) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * p2b1 D + (D.β * D.L0 / sa1 D - 1) * D.L2) / ((D.s - 1) * D.α)
noncomputable def p2D (D : P1Data) : ℝ :=
  D.c3 * (-D.t * p2b1 D + D.q1 ^ 2 * (D.β / sa1 D))
    - (D.d0 - D.dl) * (D.t * p2m1 D - skB D * D.α * p2b1 D
      + D.q1 * (1 - (D.L0 + D.L2) * D.β / sa1 D))
noncomputable def p2N (D : P1Data) (T : TS) : ℝ :=
  D.c3 * (T.T33 + D.t * p2b0 D T)
    - (D.d0 - D.dl) * (T.T23 - D.t * p2m0 D T + skB D * D.α * p2b0 D T)
noncomputable def p2nu2 (D : P1Data) (T : TS) : ℝ := p2N D T / p2D D
noncomputable def p2mG (D : P1Data) (T : TS) : ℝ := p2nu2 D T / D.dl
noncomputable def p2mOB (D : P1Data) (T : TS) : ℝ := (sa1 D - D.β * D.dl) / sa1 D * p2mG D T
noncomputable def p2mB (D : P1Data) (T : TS) : ℝ := p2b0 D T + p2b1 D * p2nu2 D T
noncomputable def p2m43 (D : P1Data) (T : TS) : ℝ := p2m0 D T + p2m1 D * p2nu2 D T
noncomputable def p2mha (D : P1Data) (T : TS) : ℝ :=
  (T.T33 + D.t * p2mB D T - D.q1 ^ 2 * (D.β / sa1 D) * p2nu2 D T) / (D.d0 - D.dl)


theorem p2_s11 (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (ha : sa1 D ≠ 0)
    (hl : D.dl ≠ 0) :
    T.T11 = (D.s - 1) * D.β ^ 2 * p2mB D T - D.e ^ 2 * (p2mOB D T - p2mG D T) := by
  simp only [p2mOB, p2mG, p2mB, p2b0, p2b1, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p2_s22 (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (ha : sa1 D ≠ 0) (hl : D.dl ≠ 0) :
    T.T22 = -(D.s - 1) * D.α * p2m43 D T + (D.s - 1) * D.α ^ 2 * p2mB D T
      - D.L0 * D.L2 * p2mOB D T + D.L2 ^ 2 * p2mG D T := by
  simp only [p2mOB, p2mG, p2mB, p2m43, p2m0, p2m1, p2b0, p2b1, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p2_s33 (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0)
    (ha : sa1 D ≠ 0) (hl : D.dl ≠ 0) (hd : D.d0 - D.dl ≠ 0) :
    T.T33 = (D.d0 - D.dl) * p2mha D T - D.t * p2mB D T - D.q1 ^ 2 * (p2mOB D T - p2mG D T) := by
  simp only [p2mOB, p2mG, p2mB, p2mha, p2b0, p2b1, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p2_s12 (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (ha : sa1 D ≠ 0) (hl : D.dl ≠ 0)
    (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0) :
    T.T12 = (D.s - 1) * D.β * p2m43 D T - 2 * (D.s - 1) * D.α * D.β * p2mB D T
      - (D.L0 + D.L2) * D.e * p2mOB D T + 2 * D.e * D.L2 * p2mG D T := by
  have e : ((D.s - 1) * D.β * p2m43 D T - 2 * (D.s - 1) * D.α * D.β * p2mB D T
      - (D.L0 + D.L2) * D.e * p2mOB D T + 2 * D.e * D.L2 * p2mG D T) - T.T12
      = -(1 / (D.α * D.β)) * (D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22) := by
    simp only [p2mOB, p2mG, p2mB, p2m43, p2m0, p2m1, p2b0, p2b1, skB, P1Data.L0]
    field_simp
    try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
    ring
  rw [hT] at e
  linarith

theorem p2_s23 (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (ha : sa1 D ≠ 0) (hl : D.dl ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hP : p2D D ≠ 0) :
    T.T23 = D.c3 * p2mha D T + D.t * p2m43 D T - skB D * D.α * p2mB D T
      + (D.L0 + D.L2) * D.q1 * p2mOB D T - 2 * D.L2 * D.q1 * p2mG D T := by
  have hn : p2D D * p2nu2 D T = p2N D T := by unfold p2nu2; field_simp
  have e : (D.c3 * p2mha D T + D.t * p2m43 D T - skB D * D.α * p2mB D T
      + (D.L0 + D.L2) * D.q1 * p2mOB D T - 2 * D.L2 * D.q1 * p2mG D T) - T.T23
      = -(1 / (D.d0 - D.dl)) * (p2D D * p2nu2 D T - p2N D T) := by
    simp only [p2mOB, p2mG, p2mB, p2m43, p2mha, p2D, p2N, p2m0, p2m1, p2b0, p2b1, skB, P1Data.L0]
    field_simp
    try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
    ring
  rw [hn] at e
  linarith

/-! P3 -/
noncomputable def p3N (D : P1Data) : ℝ :=
  sKf D ^ 2 * D.α * (-(D.s - 1) * (D.t - 1) * D.q1 * D.α - D.s * D.t * D.L2)
noncomputable def p3D (D : P1Data) : ℝ :=
  (D.s - 1) * D.α ^ 2 * (spr D ^ 2 * sa1 D * sKe D - D.q1 ^ 2 * sKf D ^ 2)
    + D.t * (sL1 D ^ 2 * sa1 D * sKe D - D.L0 * D.L2 * sKf D ^ 2)
noncomputable def p3mOB (D : P1Data) : ℝ := p3N D / p3D D
noncomputable def p3mG (D : P1Data) : ℝ := sa1 D * sKe D / sKf D ^ 2 * p3mOB D
noncomputable def p3mB (D : P1Data) : ℝ :=
  ((D.t - 1) * D.q1 + (spr D ^ 2 * sa1 D * sKe D / sKf D ^ 2 - D.q1 ^ 2) * p3mOB D) / D.t
noncomputable def p3m30 (D : P1Data) : ℝ :=
  (D.s * D.β * D.e - (D.s - 1) * D.β ^ 2 * p3mB D + D.e ^ 2 * p3mOB D
    - sdf D ^ 2 * p3mG D) / (D.s * D.β)
noncomputable def p3m56 (D : P1Data) : ℝ :=
  (D.t - 1) * D.L2 + D.s * D.α * D.q1 + skB D * D.α * p3mB D
    - (D.L0 + D.L2) * D.q1 * p3mOB D - 2 * sL1 D * spr D * p3mG D

section p3
variable (D : P1Data) (hs : D.s ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0) (ht : D.t ≠ 0)
  (hf : sKf D ≠ 0) (hP : p3D D ≠ 0)
include hs hβ hα ht hf

theorem p3_s11 : D.s * D.β * D.e = D.s * D.β * p3m30 D + (D.s - 1) * D.β ^ 2 * p3mB D
    - D.e ^ 2 * p3mOB D + sdf D ^ 2 * p3mG D := by
  simp only [p3m30, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p3_s33 : -(D.t - 1) * D.q1 = -D.t * p3mB D - D.q1 ^ 2 * p3mOB D + spr D ^ 2 * p3mG D := by
  simp only [p3mB, p3mG, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p3_s22 (hP : p3D D ≠ 0) : -D.s * D.α * D.L2 = (D.s - 1) * D.α ^ 2 * p3mB D
    - D.L0 * D.L2 * p3mOB D + sL1 D ^ 2 * p3mG D := by
  have hn : p3D D * p3mOB D = p3N D := by unfold p3mOB; field_simp
  have e : ((D.s - 1) * D.α ^ 2 * p3mB D - D.L0 * D.L2 * p3mOB D + sL1 D ^ 2 * p3mG D)
      - (-D.s * D.α * D.L2) = (1 / (D.t * sKf D ^ 2)) * (p3D D * p3mOB D - p3N D) := by
    simp only [p3mB, p3mG, p3D, p3N, skB, P1Data.L0]
    field_simp
    try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
    ring
  rw [hn] at e
  linarith

theorem p3_s12 (hP : p3D D ≠ 0) : D.s * (D.β * D.L2 - D.α * D.e) = -D.s * D.α * p3m30 D
    - 2 * (D.s - 1) * D.α * D.β * p3mB D - (D.L0 + D.L2) * D.e * p3mOB D
    - 2 * sdf D * sL1 D * p3mG D := by
  have hn : p3D D * p3mOB D = p3N D := by unfold p3mOB; field_simp
  have e : (-D.s * D.α * p3m30 D
    - 2 * (D.s - 1) * D.α * D.β * p3mB D - (D.L0 + D.L2) * D.e * p3mOB D
    - 2 * sdf D * sL1 D * p3mG D) - D.s * (D.β * D.L2 - D.α * D.e)
      = (-D.β / (D.α * D.t * sKf D ^ 2)) * (p3D D * p3mOB D - p3N D) := by
    simp only [p3m30, p3mB, p3mG, p3D, p3N, skB, P1Data.L0]
    field_simp
    try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
    ring
  rw [hn] at e
  linarith

theorem p3_s23 : (D.t - 1) * D.L2 + D.s * D.α * D.q1 = p3m56 D - skB D * D.α * p3mB D
    + (D.L0 + D.L2) * D.q1 * p3mOB D + 2 * sL1 D * spr D * p3mG D := by
  simp only [p3m56, skB, P1Data.L0]
  ring
end p3

/-! P4 -/
noncomputable def p4T (D : P1Data) : TS where
  T11 := D.s * D.β * D.c6
  T22 := D.s * D.α * (D.d0 - D.d5)
  T33 := -(D.t - 1) * D.d0
  T12 := -D.s * (D.β * (D.d0 - D.d5) + D.α * D.c6)
  T23 := D.s * D.α * D.d0 - (D.t - 1) * (D.d0 - D.d5)
noncomputable def p4N (D : P1Data) : ℝ :=
  D.α * (D.s + D.t - 1) * (D.t * (D.d0 - D.d5) + (D.s - 1) * D.α * D.d0)
noncomputable def p4D (D : P1Data) : ℝ :=
  D.t * (D.s - 1) * D.α * D.q1 * (D.L0 + D.L2) - (D.s - 1) ^ 2 * D.α ^ 2 * D.q1 ^ 2
    - D.t ^ 2 * D.L0 * D.L2
noncomputable def p4mOB (D : P1Data) : ℝ := p4N D / p4D D
noncomputable def p4mB (D : P1Data) : ℝ := ((D.t - 1) * D.d0 - D.q1 ^ 2 * p4mOB D) / D.t
noncomputable def p4m43 (D : P1Data) : ℝ :=
  ((p4T D).T23 + skB D * D.α * p4mB D - (D.L0 + D.L2) * D.q1 * p4mOB D) / D.t
noncomputable def p4m30 (D : P1Data) : ℝ :=
  ((p4T D).T11 - (D.s - 1) * D.β ^ 2 * p4mB D + D.e ^ 2 * p4mOB D) / (D.s * D.β)
noncomputable def p4m60 (D : P1Data) : ℝ :=
  (p4T D).T12 + D.s * D.α * p4m30 D - (D.s - 1) * D.β * p4m43 D
    + 2 * (D.s - 1) * D.α * D.β * p4mB D + (D.L0 + D.L2) * D.e * p4mOB D

section p4
variable (D : P1Data) (hs : D.s ≠ 0) (hβ : D.β ≠ 0) (ht : D.t ≠ 0)
include hs hβ ht

theorem p4_s11 : (p4T D).T11 = D.s * D.β * p4m30 D + (D.s - 1) * D.β ^ 2 * p4mB D
    - D.e ^ 2 * p4mOB D := by
  simp only [p4m30, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p4_s33 : (p4T D).T33 = -D.t * p4mB D - D.q1 ^ 2 * p4mOB D := by
  simp only [p4mB, p4T, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p4_s23 : (p4T D).T23 = D.t * p4m43 D - skB D * D.α * p4mB D
    + (D.L0 + D.L2) * D.q1 * p4mOB D := by
  simp only [p4m43, skB, P1Data.L0]
  field_simp
  try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
  ring

theorem p4_s12 : (p4T D).T12 = p4m60 D - D.s * D.α * p4m30 D + (D.s - 1) * D.β * p4m43 D
    - 2 * (D.s - 1) * D.α * D.β * p4mB D - (D.L0 + D.L2) * D.e * p4mOB D := by
  simp only [p4m60, skB, P1Data.L0]
  ring

theorem p4_s22 (hP : p4D D ≠ 0) : (p4T D).T22 = -(D.s - 1) * D.α * p4m43 D
    + (D.s - 1) * D.α ^ 2 * p4mB D - D.L0 * D.L2 * p4mOB D := by
  have hn : p4D D * p4mOB D = p4N D := by unfold p4mOB; field_simp
  have e : (-(D.s - 1) * D.α * p4m43 D
    + (D.s - 1) * D.α ^ 2 * p4mB D - D.L0 * D.L2 * p4mOB D) - (p4T D).T22
      = (1 / D.t ^ 2) * (p4D D * p4mOB D - p4N D) := by
    simp only [p4m43, p4mB, p4D, p4N, p4T, skB, P1Data.L0]
    field_simp
    try simp only [sa1, sKe, sKf, sL1, spr, sdf, P1Data.L0]
    ring
  rw [hn] at e
  linarith
end p4

/-! ### Positivity cores -/

noncomputable def TfS (T : TS) (H11 H22 H33 H12 H23 : ℝ) : ℝ :=
  T.T11 * H11 + T.T22 * H22 + T.T33 * H33 + T.T12 * H12 + T.T23 * H23

/-- Target slots of `<w, x3 - x5>` for `w = a v1 + b v2 + c v3`, `x3 - x5 = s β v1 - s α v2 + (t-1) v3`. -/
noncomputable def p2T (D : P1Data) (a b c : ℝ) : TS where
  T11 := a * (D.s * D.β)
  T22 := b * (-(D.s * D.α))
  T33 := c * (D.t - 1)
  T12 := a * (-(D.s * D.α)) + b * (D.s * D.β)
  T23 := b * (D.t - 1) + c * (-(D.s * D.α))

/-- Sign literals of P2 (z6 < z4, z6 < z3 at view 53). -/
def P2Lits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sa1 D ∧ D.β * D.dl ≤ sa1 D ∧ 0 < p2mG D T ∧ 0 ≤ p2mB D T ∧
    0 ≤ p2m43 D T ∧ 0 ≤ p2mha D T

theorem p2_pos (D : P1Data) (T : TS) (hs : 1 < D.s) (hβ : 0 < D.β) (hα : 0 < D.α)
    (hL : P2Lits D T) (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0)
    (H11 H22 H33 H12 H23 : ℝ)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
      + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
      - 2 * D.L2 * D.q1 * H23) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, ha, hK, hG, hB, h43, hha⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  have hd : D.d0 - D.dl ≠ 0 := (sub_pos.2 hdd).ne'
  have hP : p2D D ≠ 0 := by
    intro h0
    have : p2mG D T = 0 := by simp only [p2mG, p2nu2, h0, div_zero, zero_div]
    linarith
  have s11 := p2_s11 D T hs' hβ.ne' ha.ne' hdl.ne'
  have s22 := p2_s22 D T hs' hβ.ne' hα.ne' ha.ne' hdl.ne'
  have s33 := p2_s33 D T hs' hβ.ne' ha.ne' hdl.ne' hd
  have s12 := p2_s12 D T hs' hβ.ne' hα.ne' ha.ne' hdl.ne' hT
  have s23 := p2_s23 D T hs' hβ.ne' hα.ne' ha.ne' hdl.ne' hd hP
  simp only [skB] at s23
  have hOB : 0 ≤ p2mOB D T := mul_nonneg (div_nonneg (sub_nonneg.2 hK) ha.le) hG.le
  have key : TfS T H11 H22 H33 H12 H23 =
      p2mha D T * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + p2m43 D T * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + p2mB D T * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + p2mOB D T * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
        + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + p2mG D T * (D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
        - 2 * D.L2 * D.q1 * H23) := by
    unfold TfS
    linear_combination H11 * s11 + H22 * s22 + H33 * s33 + H12 * s12 + H23 * s23
  rw [key]
  linarith [mul_nonneg hha rha, mul_nonneg h43 r43, mul_nonneg hB rB, mul_nonneg hOB rOB,
    mul_pos hG rG]

/-- P3 target (`Δ <x6 - x1, x3 - x5>`). -/
noncomputable def p3T (D : P1Data) : TS where
  T11 := D.s * D.β * D.e
  T22 := -D.s * D.α * D.L2
  T33 := -(D.t - 1) * D.q1
  T12 := D.s * (D.β * D.L2 - D.α * D.e)
  T23 := (D.t - 1) * D.L2 + D.s * D.α * D.q1

def P3Lits (D : P1Data) : Prop :=
  0 < D.dl ∧ 0 < sa1 D ∧ 0 < sKe D ∧ 0 < sKf D ∧ 0 < p3mOB D ∧ 0 ≤ p3mB D ∧ 0 ≤ p3m30 D ∧
    0 ≤ p3m56 D

theorem p3_pos (D : P1Data) (hs : 1 < D.s) (hβ : 0 < D.β) (hα : 0 < D.α) (ht : 0 < D.t)
    (hL : P3Lits D) (H11 H22 H33 H12 H23 : ℝ)
    (r56 : 0 ≤ H23) (r30 : 0 ≤ D.s * D.β * H11 - D.s * D.α * H12)
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
      + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < sdf D ^ 2 * H11 + sL1 D ^ 2 * H22 + spr D ^ 2 * H33 - 2 * sdf D * sL1 D * H12
      + 2 * sL1 D * spr D * H23) :
    0 < TfS (p3T D) H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, ha, hKe, hKf, hOB, hB, h30, h56⟩ := hL
  have hP : p3D D ≠ 0 := by
    intro h0
    have : p3mOB D = 0 := by simp only [p3mOB, h0, div_zero]
    linarith
  have hG : 0 < p3mG D := mul_pos (div_pos (mul_pos ha hKe) (pow_pos hKf 2)) hOB
  have s11 := p3_s11 D (by linarith) hβ.ne' hα.ne' ht.ne' hKf.ne'
  have s33 := p3_s33 D (by linarith) hβ.ne' hα.ne' ht.ne' hKf.ne'
  have s22 := p3_s22 D (by linarith) hβ.ne' hα.ne' ht.ne' hKf.ne' hP
  have s12 := p3_s12 D (by linarith) hβ.ne' hα.ne' ht.ne' hKf.ne' hP
  have s23 := p3_s23 D (by linarith) hβ.ne' hα.ne' ht.ne' hKf.ne'
  simp only [skB] at s23
  have key : TfS (p3T D) H11 H22 H33 H12 H23 =
      p3m56 D * H23 + p3m30 D * (D.s * D.β * H11 - D.s * D.α * H12)
      + p3mB D * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + p3mOB D * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
        + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + p3mG D * (sdf D ^ 2 * H11 + sL1 D ^ 2 * H22 + spr D ^ 2 * H33
        - 2 * sdf D * sL1 D * H12 + 2 * sL1 D * spr D * H23) := by
    unfold TfS p3T
    linear_combination H11 * s11 + H22 * s22 + H33 * s33 + H12 * s12 + H23 * s23
  rw [key]
  linarith [mul_nonneg h56 r56, mul_nonneg h30 r30, mul_nonneg hB rB, mul_nonneg hOB.le rOB,
    mul_pos hG rG]

def P4Lits (D : P1Data) : Prop :=
  0 < D.dl ∧ p4D D ≠ 0 ∧ 0 ≤ p4mOB D ∧ 0 ≤ p4mB D ∧ 0 ≤ p4m43 D ∧ 0 ≤ p4m30 D ∧ 0 < p4m60 D

theorem p4_pos (D : P1Data) (hs : 1 < D.s) (hβ : 0 < D.β) (ht : 0 < D.t)
    (hL : P4Lits D) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12) (r30 : 0 ≤ D.s * D.β * H11 - D.s * D.α * H12)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
      + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23)) :
    0 < TfS (p4T D) H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hP, hOB, hB, h43, h30, h60⟩ := hL
  have s11 := p4_s11 D (by linarith) hβ.ne' ht.ne'
  have s33 := p4_s33 D (by linarith) hβ.ne' ht.ne'
  have s22 := p4_s22 D (by linarith) hβ.ne' ht.ne' hP
  have s12 := p4_s12 D (by linarith) hβ.ne' ht.ne'
  have s23 := p4_s23 D (by linarith) hβ.ne' ht.ne'
  simp only [skB, p4T] at s11 s22 s33 s12 s23
  have key : TfS (p4T D) H11 H22 H33 H12 H23 =
      p4m60 D * H12 + p4m30 D * (D.s * D.β * H11 - D.s * D.α * H12)
      + p4m43 D * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + p4mB D * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + p4mOB D * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
        + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23)) := by
    unfold TfS
    simp only [p4T]
    linear_combination H11 * s11 + H22 * s22 + H33 * s33 + H12 * s12 + H23 * s23
  rw [key]
  linarith [mul_pos h60 r60, mul_nonneg h30 r30, mul_nonneg h43 r43, mul_nonneg hB rB,
    mul_nonneg hOB rOB]

/-! ### Vector layer -/

theorem seam_inner3 {v1 v2 v3 : ℝ³} (h13 : ⟪v1, v3⟫ = 0) {u w : ℝ³} {A B C A' B' C' : ℝ}
    (hu : u = A • v1 + B • v2 + C • v3) (hw : w = A' • v1 + B' • v2 + C' • v3) :
    ⟪u, w⟫ = A * A' * ⟪v1, v1⟫ + (A * B' + B * A') * ⟪v1, v2⟫ + B * B' * ⟪v2, v2⟫
      + (B * C' + C * B') * ⟪v2, v3⟫ + C * C' * ⟪v3, v3⟫ := by
  subst hu hw
  rw [inner_comb]
  linear_combination (A * C' + C * A') * h13

section vec
variable (E0 E1 E2 v1 v2 v3 u : ℝ³) (p q r d e f A B C : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

include hv1 hv2 hv3 h13 in
theorem vec_E2 (hu : u = A • v1 + B • v2 + C • v3) :
    fDl p q r d e f * ⟪E2, u⟫ = e * A * ⟪v1, v1⟫ + (e * B + fL2 p q d e * A) * ⟪v1, v2⟫
      + fL2 p q d e * B * ⟪v2, v2⟫ + (fL2 p q d e * C + (-(q - 1)) * B) * ⟪v2, v3⟫
      + (-(q - 1)) * C * ⟪v3, v3⟫ := by
  have t2 : fDl p q r d e f • E2 = e • v1 + fL2 p q d e • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL2; module
  have c := inner_comb v1 v2 v3 e (fL2 p q d e) (-(q - 1)) A B C
  rw [← t2, ← hu, real_inner_smul_left] at c
  linear_combination c + (e * C + (-(q - 1)) * A) * h13

include hv1 hv2 hv3 h13 in
theorem vec_G11 :
    fDl p q r d e f ^ 2 * ⟪E1, E1⟫ = (d + f - 1) ^ 2 * ⟪v1, v1⟫ + fL1 p r d f ^ 2 * ⟪v2, v2⟫
      + (p + r) ^ 2 * ⟪v3, v3⟫ - 2 * (d + f - 1) * fL1 p r d f * ⟪v1, v2⟫
      + 2 * fL1 p r d f * (p + r) * ⟪v2, v3⟫ := by
  have t1 : fDl p q r d e f • E1 = (-(d + f - 1)) • v1 + fL1 p r d f • v2 + (p + r) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL1; module
  have k : ⟪fDl p q r d e f • E1, fDl p q r d e f • E1⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E1, E1⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 (-(d + f - 1)) (fL1 p r d f) (p + r) (-(d + f - 1))
    (fL1 p r d f) (p + r)
  rw [← t1, k] at c
  linear_combination c + (2 * (-(d + f - 1)) * (p + r)) * h13
end vec

structure SeamFacts (x : Fin 7 → ℝ³) (p q r d e f s t α β : ℝ) : Prop where
  hv1 : x 3 - x 2 = p • (x 0 - x 1) + (q - 1) • (x 2 - x 1) + r • (x 6 - x 1)
  hv2 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1)
  hv3 : x 5 - x 0 = (d - 1) • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1)
  hw5 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 1) - (x 2 - x 1)
  h13 : ⟪x 3 - x 2, x 5 - x 0⟫ = 0
  u34 : x 4 - x 3 = ((1 - s) * β) • (x 3 - x 2) + ((s - 1) * α) • (x 0 - x 6) + (-t) • (x 5 - x 0)
  u43 : x 3 - x 4 = ((s - 1) * β) • (x 3 - x 2) + (-((s - 1) * α)) • (x 0 - x 6) + t • (x 5 - x 0)
  u54 : x 5 - x 4 = (-β) • (x 3 - x 2) + α • (x 0 - x 6) + (1 : ℝ) • (x 5 - x 0)
  u53 : x 3 - x 5 = (s * β) • (x 3 - x 2) + (-(s * α)) • (x 0 - x 6) + (t - 1) • (x 5 - x 0)
  u30 : x 3 - x 0 = (s * β) • (x 3 - x 2) + (-(s * α)) • (x 0 - x 6) + t • (x 5 - x 0)
  u46 : x 4 - x 6 = β • (x 3 - x 2) + (1 - α) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0)
  u36 : x 3 - x 6 = (s * β) • (x 3 - x 2) + (1 - s * α) • (x 0 - x 6) + t • (x 5 - x 0)
  g22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫
  g02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0
  g11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫

theorem seam_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x)
    {s t α β : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hq : x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2)) :
    SeamFacts x (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t α β := by
  have hE := frameE_det_ne F
  have dd := frame_decomp209 hE
  obtain ⟨_, g22, g02, _, _, _⟩ := setup F hO
  have hx := EdgeViewLink.inj_of_fac24 F
  have n21 : x 2 - x 1 ≠ 0 :=
    sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  refine ⟨?_, by abel, ?_, by abel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g22, g02,
    real_inner_self_pos.2 n21⟩
  · rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, dd 3]; module
  · rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, dd 5]; module
  · have : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_comm]; exact this
  · calc x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      _ = _ := by rw [hx3, hq]; module
  · calc x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      _ = _ := by rw [hx3, hq]; module
  · calc x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
      _ = _ := by rw [hq]; module
  · calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3, hq]; module
  · rw [hx3, hq]; module
  · calc x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
      _ = _ := by rw [hq]; module
  · calc x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
      _ = _ := by rw [hx3, hq]; module

/-! ### Frame-level assemblies -/

theorem seam53_aux2 {x : Fin 7 → ℝ³} {p q r d e f s t α β a b c : ℝ} {w : ℝ³}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (hα : 0 < α) (hβ : 0 < β)
    (hw : w = a • (x 3 - x 2) + b • (x 0 - x 6) + c • (x 5 - x 0))
    (hL : P2Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) a b c)) :
    0 < ⟪w, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  have I : ∀ (u w' : ℝ³) (A B C A' B' C' : ℝ),
      u = A • (x 3 - x 2) + B • (x 0 - x 6) + C • (x 5 - x 0) →
      w' = A' • (x 3 - x 2) + B' • (x 0 - x 6) + C' • (x 5 - x 0) →
      ⟪u, w'⟫ = A * A' * ⟪x 3 - x 2, x 3 - x 2⟫ + (A * B' + B * A') * ⟪x 3 - x 2, x 0 - x 6⟫
        + B * B' * ⟪x 0 - x 6, x 0 - x 6⟫ + (B * C' + C * B') * ⟪x 0 - x 6, x 5 - x 0⟫
        + C * C' * ⟪x 5 - x 0, x 5 - x 0⟫ :=
    fun u w' A B C A' B' C' hu hw' => seam_inner3 S.h13 hu hw'
  have c2 : x 0 - x 6 = (0 : ℝ) • (x 3 - x 2) + (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0) := by
    module
  have e43 := I _ _ _ _ _ _ _ _ S.u43 c2
  have eB := I _ _ _ _ _ _ _ _ S.u54 S.u34
  have eT := I _ _ _ _ _ _ _ _ hw S.u53
  have h43' : 0 ≤ ⟪x 3 - x 4, x 0 - x 6⟫ := by rw [inner_sub_left]; linarith
  have hB' : 0 ≤ ⟪x 5 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  have vG := vec_G _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  have vha := vec_ha5 _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.hw5
  rw [← fL0_eq p q r d e f] at vOB vha
  have hh : ⟪x 5 - x 0, x 5 - x 2⟫ * fDl p q r d e f ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha5 hΔ.le
  have hOBn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl p q r d e f)) S.g02
  have hGp := mul_pos (pow_pos hΔ 2) S.g22
  have key := p2_pos (ofFrame p q r d e f s t β α) _ hs1 hβ hα hL (by simp only [p2T]; ring)
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫
    (by simp only [ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
    (by simp only [ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
  rw [eT]
  simp only [TfS, p2T, ofFrame] at key
  linarith

theorem seam53_aux3 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (ht : 0 < t)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (hα : 0 < α) (hβ : 0 < β)
    (hL : P3Lits (ofFrame p q r d e f s t β α)) :
    ⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  have I : ∀ (u w' : ℝ³) (A B C A' B' C' : ℝ),
      u = A • (x 3 - x 2) + B • (x 0 - x 6) + C • (x 5 - x 0) →
      w' = A' • (x 3 - x 2) + B' • (x 0 - x 6) + C' • (x 5 - x 0) →
      ⟪u, w'⟫ = A * A' * ⟪x 3 - x 2, x 3 - x 2⟫ + (A * B' + B * A') * ⟪x 3 - x 2, x 0 - x 6⟫
        + B * B' * ⟪x 0 - x 6, x 0 - x 6⟫ + (B * C' + C * B') * ⟪x 0 - x 6, x 5 - x 0⟫
        + C * C' * ⟪x 5 - x 0, x 5 - x 0⟫ :=
    fun u w' A B C A' B' C' hu hw' => seam_inner3 S.h13 hu hw'
  have c1 : x 3 - x 2 = (1 : ℝ) • (x 3 - x 2) + (0 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0) := by
    module
  have e30 := I _ _ _ _ _ _ _ _ S.u30 c1
  have h30' : 0 ≤ ⟪x 3 - x 0, x 3 - x 2⟫ := by rw [inner_sub_left]; linarith
  have h56 : 0 ≤ ⟪x 0 - x 6, x 5 - x 0⟫ := by
    rw [show x 0 - x 6 = -(x 6 - x 0) by abel, inner_neg_left, real_inner_comm]; linarith
  have hB' : 0 ≤ ⟪x 5 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  have eB := I _ _ _ _ _ _ _ _ S.u54 S.u34
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  rw [← fL0_eq p q r d e f] at vOB
  have vE2 := vec_E2 _ _ _ _ _ _ _ p q r d e f _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.u53
  have vG1 := vec_G11 _ _ _ _ _ _ p q r d e f S.hv1 S.hv2 S.hv3 S.h13
  have hOBn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl p q r d e f)) S.g02
  have hGp := mul_pos (pow_pos hΔ 2) S.g11
  have key := p3_pos (ofFrame p q r d e f s t β α) hs1 hβ hα ht hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ h56
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
    (by simp only [sdf, sL1, spr, ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
  have hpos : 0 < fDl p q r d e f * ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [vE2]
    simp only [TfS, p3T, ofFrame] at key
    linarith
  have : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
    by_contra hc; push Not at hc
    exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
  rw [inner_sub_left] at this; linarith

theorem seam53_aux4 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (ht : 0 < t) (hβ : 0 < β)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hL : P4Lits (ofFrame p q r d e f s t β α)) :
    ⟪x 2, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  have I : ∀ (u w' : ℝ³) (A B C A' B' C' : ℝ),
      u = A • (x 3 - x 2) + B • (x 0 - x 6) + C • (x 5 - x 0) →
      w' = A' • (x 3 - x 2) + B' • (x 0 - x 6) + C' • (x 5 - x 0) →
      ⟪u, w'⟫ = A * A' * ⟪x 3 - x 2, x 3 - x 2⟫ + (A * B' + B * A') * ⟪x 3 - x 2, x 0 - x 6⟫
        + B * B' * ⟪x 0 - x 6, x 0 - x 6⟫ + (B * C' + C * B') * ⟪x 0 - x 6, x 5 - x 0⟫
        + C * C' * ⟪x 5 - x 0, x 5 - x 0⟫ :=
    fun u w' A B C A' B' C' hu hw' => seam_inner3 S.h13 hu hw'
  have c1 : x 3 - x 2 = (1 : ℝ) • (x 3 - x 2) + (0 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0) := by
    module
  have e30 := I _ _ _ _ _ _ _ _ S.u30 c1
  have h30' : 0 ≤ ⟪x 3 - x 0, x 3 - x 2⟫ := by rw [inner_sub_left]; linarith
  have h43' : 0 ≤ ⟪x 3 - x 4, x 0 - x 6⟫ := by rw [inner_sub_left]; linarith
  have c2 : x 0 - x 6 = (0 : ℝ) • (x 3 - x 2) + (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 5 - x 0) := by
    module
  have e43 := I _ _ _ _ _ _ _ _ S.u43 c2
  have r60 : 0 < ⟪x 3 - x 2, x 0 - x 6⟫ := by rw [real_inner_comm, inner_sub_left]; linarith
  have hB' : 0 ≤ ⟪x 5 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  have eB := I _ _ _ _ _ _ _ _ S.u54 S.u34
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  rw [← fL0_eq p q r d e f] at vOB
  have vz := vec_z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.u53
  rw [show (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 by abel] at vz
  have hOBn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl p q r d e f)) S.g02
  have key := p4_pos (ofFrame p q r d e f s t β α) hs1 hβ ht hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ r60
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame]; linarith)
    (by simp only [ofFrame, P1Data.L0, ← fL0_eq p q r d e f]; nlinarith)
  have hpos : 0 < fDl p q r d e f * ⟪x 6 - x 2, x 3 - x 5⟫ := by
    rw [vz]
    simp only [TfS, p4T, ofFrame] at key
    linarith
  have : 0 < ⟪x 6 - x 2, x 3 - x 5⟫ := by
    by_contra hc; push Not at hc
    exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
  rw [inner_sub_left] at this; linarith

/-! ### Seam theorems (view 53, case B) -/

noncomputable abbrev D53 (x : Fin 7 → ℝ³) (s t β α : ℝ) : P1Data :=
  ofFrame (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
    (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α

/-- **L3a** (view 53, fact `z6 < z4`; case B `z^34_4 ≤ z^34_5`). -/
theorem seam53_z6_lt_z4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      P2Lits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)) :
    ⟪x 6, x 3 - x 5⟫ < ⟪x 4, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have := seam53_aux2 S hs1 ha5 h43 hB hα hβ S.u46 (lits α β hq)
  rw [inner_sub_left] at this; linarith

/-- **L3b** (view 53, fact `z6 < z3`). -/
theorem seam53_z6_lt_z3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      P2Lits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)) :
    ⟪x 6, x 3 - x 5⟫ < ⟪x 3, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have := seam53_aux2 S hs1 ha5 h43 hB hα hβ S.u36 (lits α β hq)
  rw [inner_sub_left] at this; linarith

/-- **L3c** (view 53, fact `z1 < z6`). -/
theorem seam53_z1_lt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P3Lits (D53 x s t β α)) :
    ⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  exact seam53_aux3 S hs1 ht ha56 h30 hB hα hβ (lits α β hq)

/-- **L3d** (view 53, fact `z2 < z6`). -/
theorem seam53_z2_lt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P4Lits (D53 x s t β α)) :
    ⟪x 2, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  exact seam53_aux4 S hs1 ht hβ h60 h30 h43 hB (lits α β hq)


/-! ### Satisfiability at the exact case-B shape s208seamR6P14_029040 (frame coordinates).
Frame data: `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)` over `x1 = 0, x0 = e0, x2 = e1, x6 = e2`. -/

example :
    let p : ℝ := 1723878382566639126817927 / 1705014067185500000000000
    let q : ℝ := 5513178134461739041501187 / 1705014067185500000000000
    let r : ℝ := 5554729850600430456368953 / 852507033592750000000000
    let a : ℝ := 980847 / 1000000
    let b : ℝ := 1733707 / 1000000
    let c : ℝ := 2930833 / 500000
    let d : ℝ := 507269 / 500000
    let e : ℝ := 2951 / 5000
    let f : ℝ := 7509 / 1000000
    let s : ℝ := 554371 / 500000
    let t : ℝ := 7576220000000 / 3410028134371
    let β : ℝ := 1705014067185500000 / 2196544206879385641
    let α : ℝ := 1765948793761000000 / 2196544206879385641
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) := by
  intro p q r a b c d e f s t β α
  simp only [p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

example : -- P2a
    let p : ℝ := 1723878382566639126817927 / 1705014067185500000000000
    let q : ℝ := 5513178134461739041501187 / 1705014067185500000000000
    let r : ℝ := 5554729850600430456368953 / 852507033592750000000000
    let d : ℝ := 507269 / 500000
    let e : ℝ := 2951 / 5000
    let f : ℝ := 7509 / 1000000
    let s : ℝ := 554371 / 500000
    let t : ℝ := 7576220000000 / 3410028134371
    let β : ℝ := 1705014067185500000 / 2196544206879385641
    let α : ℝ := 1765948793761000000 / 2196544206879385641
    P2Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) β (1 - α) 0) := by
  intro p q r d e f s t β α
  simp only [P2Lits, P3Lits, P4Lits, P1Data.L0, ofFrame, fDl, fL0, fL1, fL2, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23, skB, sa1, sKe, sKf, sL1, sdf, spr, p2T, p2b0, p2b1, p2m0, p2m1, p2D, p2N, p2nu2, p2mG, p2mOB, p2mB, p2m43, p2mha, p3N, p3D, p3mOB, p3mG, p3mB, p3m30, p3m56, p4T, p4N, p4D, p4mOB, p4mB, p4m43, p4m30, p4m60, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- P2b
    let p : ℝ := 1723878382566639126817927 / 1705014067185500000000000
    let q : ℝ := 5513178134461739041501187 / 1705014067185500000000000
    let r : ℝ := 5554729850600430456368953 / 852507033592750000000000
    let d : ℝ := 507269 / 500000
    let e : ℝ := 2951 / 5000
    let f : ℝ := 7509 / 1000000
    let s : ℝ := 554371 / 500000
    let t : ℝ := 7576220000000 / 3410028134371
    let β : ℝ := 1705014067185500000 / 2196544206879385641
    let α : ℝ := 1765948793761000000 / 2196544206879385641
    P2Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (s * β) (1 - s * α) t) := by
  intro p q r d e f s t β α
  simp only [P2Lits, P3Lits, P4Lits, P1Data.L0, ofFrame, fDl, fL0, fL1, fL2, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23, skB, sa1, sKe, sKf, sL1, sdf, spr, p2T, p2b0, p2b1, p2m0, p2m1, p2D, p2N, p2nu2, p2mG, p2mOB, p2mB, p2m43, p2mha, p3N, p3D, p3mOB, p3mG, p3mB, p3m30, p3m56, p4T, p4N, p4D, p4mOB, p4mB, p4m43, p4m30, p4m60, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- P3
    let p : ℝ := 1723878382566639126817927 / 1705014067185500000000000
    let q : ℝ := 5513178134461739041501187 / 1705014067185500000000000
    let r : ℝ := 5554729850600430456368953 / 852507033592750000000000
    let d : ℝ := 507269 / 500000
    let e : ℝ := 2951 / 5000
    let f : ℝ := 7509 / 1000000
    let s : ℝ := 554371 / 500000
    let t : ℝ := 7576220000000 / 3410028134371
    let β : ℝ := 1705014067185500000 / 2196544206879385641
    let α : ℝ := 1765948793761000000 / 2196544206879385641
    P3Lits (ofFrame p q r d e f s t β α) := by
  intro p q r d e f s t β α
  simp only [P2Lits, P3Lits, P4Lits, P1Data.L0, ofFrame, fDl, fL0, fL1, fL2, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23, skB, sa1, sKe, sKf, sL1, sdf, spr, p2T, p2b0, p2b1, p2m0, p2m1, p2D, p2N, p2nu2, p2mG, p2mOB, p2mB, p2m43, p2mha, p3N, p3D, p3mOB, p3mG, p3mB, p3m30, p3m56, p4T, p4N, p4D, p4mOB, p4mB, p4m43, p4m30, p4m60, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- P4
    let p : ℝ := 1723878382566639126817927 / 1705014067185500000000000
    let q : ℝ := 5513178134461739041501187 / 1705014067185500000000000
    let r : ℝ := 5554729850600430456368953 / 852507033592750000000000
    let d : ℝ := 507269 / 500000
    let e : ℝ := 2951 / 5000
    let f : ℝ := 7509 / 1000000
    let s : ℝ := 554371 / 500000
    let t : ℝ := 7576220000000 / 3410028134371
    let β : ℝ := 1705014067185500000 / 2196544206879385641
    let α : ℝ := 1765948793761000000 / 2196544206879385641
    P4Lits (ofFrame p q r d e f s t β α) := by
  intro p q r d e f s t β α
  simp only [P2Lits, P3Lits, P4Lits, P1Data.L0, ofFrame, fDl, fL0, fL1, fL2, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23, skB, sa1, sKe, sKf, sL1, sdf, spr, p2T, p2b0, p2b1, p2m0, p2m1, p2D, p2N, p2nu2, p2mG, p2mOB, p2mB, p2m43, p2mha, p3N, p3D, p3mOB, p3mG, p3mB, p3m30, p3m56, p4T, p4N, p4D, p4mOB, p4mB, p4m43, p4m30, p4m60, p, q, r, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam297
