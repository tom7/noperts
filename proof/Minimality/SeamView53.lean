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

/-! ### Vector layer -/

section vec
variable (E0 E1 E2 v1 v2 v3 u : ℝ³) (p q r d e f A B C : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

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

/-! ### Frame-level assemblies -/

/-! ### Seam theorems (view 53, case B) -/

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
