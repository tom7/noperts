module

public import Minimality.Type24OffOB1K0S3

/-!
# Type 24 `K0`: on the `S2` chord 62 the quad plane `6 4 5 2` is orthogonal to facet 3 (2026-12-01)

Carbon A120 (P1) and the corrected (I2b-a) of the A120 CHECK (nopert229 notes/RISK-OFFOB1-1201.md).  With `kJ = 0` and
`x6 - x2 ⟂ x4 - x0, x5 - x0`, `x6 - x2` is parallel to `N 3`, so the quad plane is `span (e45, N 3)` and
`L45 ⟨N3,N3⟩ (x6 - x4) = ⟨x6 - x4, e45⟩ ⟨N3,N3⟩ e45 + L45 f3(x6) N3` (`k0_decomp62`); (P1) and (I2b-a) follow by dotting.
Proof written by the Haiku control arm of the Lean-MCP pilot round 3 (no Lean hand proof existed).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

-- Pure real core of the `kJ = 0` decomposition. `e = b - a`, `q = x6 - x2`, `w = x6 - x4`, `n = N3`, `m = N2`.
set_option maxHeartbeats 1000000 in
theorem k0d_core (n0 n1 n2 a0 a1 a2 b0 b1 b2 q0 q1 q2 w0 w1 w2 m0 m1 m2 F6 : ℝ)
    (hna : n0*a0 + n1*a1 + n2*a2 = 0) (hnb : n0*b0 + n1*b1 + n2*b2 = 0)
    (hnw : n0*w0 + n1*w1 + n2*w2 = F6)
    (hqa : q0*a0 + q1*a1 + q2*a2 = 0) (hqb : q0*b0 + q1*b1 + q2*b2 = 0)
    (hma : m0*a0 + m1*a1 + m2*a2 ≠ 0) (hmb : m0*b0 + m1*b1 + m2*b2 = 0)
    (hbb : b0*b0 + b1*b1 + b2*b2 ≠ 0) (hqq : q0*q0 + q1*q1 + q2*q2 ≠ 0)
    (hkJ : (b0-a0)*(q1*w2-q2*w1) + (b1-a1)*(q2*w0-q0*w2) + (b2-a2)*(q0*w1-q1*w0) = 0) :
    ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*(n0*n0+n1*n1+n2*n2)*w0
        = (n0*n0+n1*n1+n2*n2)*(w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*(b0-a0)
          + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*F6*n0 ∧
    ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*(n0*n0+n1*n1+n2*n2)*w1
        = (n0*n0+n1*n1+n2*n2)*(w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*(b1-a1)
          + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*F6*n1 ∧
    ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*(n0*n0+n1*n1+n2*n2)*w2
        = (n0*n0+n1*n1+n2*n2)*(w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*(b2-a2)
          + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*F6*n2 := by
  have hV0 : (a2*b0-a0*b2)*q2 - (a0*b1-a1*b0)*q1 = 0 := by linear_combination b0*hqa - a0*hqb
  have hV1 : (a0*b1-a1*b0)*q0 - (a1*b2-a2*b1)*q2 = 0 := by linear_combination b1*hqa - a1*hqb
  have hV2 : (a1*b2-a2*b1)*q1 - (a2*b0-a0*b2)*q0 = 0 := by linear_combination b2*hqa - a2*hqb
  have sq0 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*q0
      = ((a1*b2-a2*b1)*q0+(a2*b0-a0*b2)*q1+(a0*b1-a1*b0)*q2)*(a1*b2-a2*b1) := by
    linear_combination (-(a2*b0-a0*b2))*hV2 + (a0*b1-a1*b0)*hV1
  have sq1 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*q1
      = ((a1*b2-a2*b1)*q0+(a2*b0-a0*b2)*q1+(a0*b1-a1*b0)*q2)*(a2*b0-a0*b2) := by
    linear_combination (-(a0*b1-a1*b0))*hV0 + (a1*b2-a2*b1)*hV2
  have sq2 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*q2
      = ((a1*b2-a2*b1)*q0+(a2*b0-a0*b2)*q1+(a0*b1-a1*b0)*q2)*(a0*b1-a1*b0) := by
    linear_combination (-(a1*b2-a2*b1))*hV1 + (a2*b0-a0*b2)*hV0
  have hW0 : (a2*b0-a0*b2)*n2 - (a0*b1-a1*b0)*n1 = 0 := by linear_combination b0*hna - a0*hnb
  have hW1 : (a0*b1-a1*b0)*n0 - (a1*b2-a2*b1)*n2 = 0 := by linear_combination b1*hna - a1*hnb
  have hW2 : (a1*b2-a2*b1)*n1 - (a2*b0-a0*b2)*n0 = 0 := by linear_combination b2*hna - a2*hnb
  have tn0 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*n0
      = ((a1*b2-a2*b1)*n0+(a2*b0-a0*b2)*n1+(a0*b1-a1*b0)*n2)*(a1*b2-a2*b1) := by
    linear_combination (-(a2*b0-a0*b2))*hW2 + (a0*b1-a1*b0)*hW1
  have tn1 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*n1
      = ((a1*b2-a2*b1)*n0+(a2*b0-a0*b2)*n1+(a0*b1-a1*b0)*n2)*(a2*b0-a0*b2) := by
    linear_combination (-(a0*b1-a1*b0))*hW0 + (a1*b2-a2*b1)*hW2
  have tn2 : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*n2
      = ((a1*b2-a2*b1)*n0+(a2*b0-a0*b2)*n1+(a0*b1-a1*b0)*n2)*(a0*b1-a1*b0) := by
    linear_combination (-(a1*b2-a2*b1))*hW1 + (a2*b0-a0*b2)*hW0
  have hCC : (a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2 ≠ 0 := by
    intro h0
    have s0 : (a1*b2-a2*b1)^2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a2*b0-a0*b2), sq_nonneg (a0*b1-a1*b0), sq_nonneg (a1*b2-a2*b1)]) (sq_nonneg _)
    have s1 : (a2*b0-a0*b2)^2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a2*b0-a0*b2), sq_nonneg (a0*b1-a1*b0), sq_nonneg (a1*b2-a2*b1)]) (sq_nonneg _)
    have s2 : (a0*b1-a1*b0)^2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a2*b0-a0*b2), sq_nonneg (a0*b1-a1*b0), sq_nonneg (a1*b2-a2*b1)]) (sq_nonneg _)
    have c0 : a1*b2-a2*b1 = 0 := (pow_eq_zero_iff two_ne_zero).mp s0
    have c1 : a2*b0-a0*b2 = 0 := (pow_eq_zero_iff two_ne_zero).mp s1
    have c2 : a0*b1-a1*b0 = 0 := (pow_eq_zero_iff two_ne_zero).mp s2
    have P : (b0*b0+b1*b1+b2*b2)*(m0*a0+m1*a1+m2*a2) = 0 := by
      linear_combination (m0*b1-m1*b0)*c2 + (m2*b0-m0*b2)*c1 + (m1*b2-m2*b1)*c0 + (a0*b0+a1*b1+a2*b2)*hmb
    exact mul_ne_zero hbb hma P
  have hCQ : (a1*b2-a2*b1)*q0+(a2*b0-a0*b2)*q1+(a0*b1-a1*b0)*q2 ≠ 0 := by
    intro h0
    apply mul_ne_zero hCC hqq
    linear_combination q0*sq0 + q1*sq1 + q2*sq2
      + (q0*(a1*b2-a2*b1)+q1*(a2*b0-a0*b2)+q2*(a0*b1-a1*b0))*h0
  have hD : ((a1*b2-a2*b1)*q0+(a2*b0-a0*b2)*q1+(a0*b1-a1*b0)*q2) *
      ((b0-a0)*((a2*b0-a0*b2)*w2-(a0*b1-a1*b0)*w1)+(b1-a1)*((a0*b1-a1*b0)*w0-(a1*b2-a2*b1)*w2)
        +(b2-a2)*((a1*b2-a2*b1)*w1-(a2*b0-a0*b2)*w0)) = 0 := by
    linear_combination ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2)*hkJ
      - (w1*(b2-a2)-w2*(b1-a1))*sq0 - (w2*(b0-a0)-w0*(b2-a2))*sq1 - (w0*(b1-a1)-w1*(b0-a0))*sq2
  have hD' := (mul_eq_zero.mp hD).resolve_left hCQ
  have hDn : ((a1*b2-a2*b1)^2+(a2*b0-a0*b2)^2+(a0*b1-a1*b0)^2) *
      ((b0-a0)*(n1*w2-n2*w1)+(b1-a1)*(n2*w0-n0*w2)+(b2-a2)*(n0*w1-n1*w0)) = 0 := by
    linear_combination ((a1*b2-a2*b1)*n0+(a2*b0-a0*b2)*n1+(a0*b1-a1*b0)*n2)*hD'
      + (w1*(b2-a2)-w2*(b1-a1))*tn0 + (w2*(b0-a0)-w0*(b2-a2))*tn1 + (w0*(b1-a1)-w1*(b0-a0))*tn2
  have hdn := (mul_eq_zero.mp hDn).resolve_left hCC
  have hen : (b0-a0)*n0 + (b1-a1)*n1 + (b2-a2)*n2 = 0 := by linear_combination hnb - hna
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((b1-a1)*n2-(b2-a2)*n1)*hdn
      + (((b0-a0)*n0+(b1-a1)*n1+(b2-a2)*n2)*w0 - (w0*n0+w1*n1+w2*n2)*(b0-a0)
          - (w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*n0)*hen
      + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*n0*hnw
  · linear_combination ((b2-a2)*n0-(b0-a0)*n2)*hdn
      + (((b0-a0)*n0+(b1-a1)*n1+(b2-a2)*n2)*w1 - (w0*n0+w1*n1+w2*n2)*(b1-a1)
          - (w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*n1)*hen
      + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*n1*hnw
  · linear_combination ((b0-a0)*n1-(b1-a1)*n0)*hdn
      + (((b0-a0)*n0+(b1-a1)*n1+(b2-a2)*n2)*w2 - (w0*n0+w1*n1+w2*n2)*(b2-a2)
          - (w0*(b0-a0)+w1*(b1-a1)+w2*(b2-a2))*n2)*hen
      + ((b0-a0)^2+(b1-a1)^2+(b2-a2)^2)*n2*hnw

theorem k0d_hN (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (y z : Fin 7) :
    F.f t (x y) - F.f t (x z) = F.N t 0 * (x y 0 - x z 0) + F.N t 1 * (x y 1 - x z 1)
      + F.N t 2 * (x y 2 - x z 2) := by
  rw [F.hN, k0s3_inner]
  simp only [PiLp.sub_apply]

theorem k0d_sq (u : ℝ³) (hu : u ≠ 0) : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 ≠ 0 := by
  intro h
  apply hu
  have e0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  have e1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  have e2 : u 2 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  ext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

theorem k0d_vec (u v : ℝ³) (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

set_option maxHeartbeats 1000000 in
theorem k0d_all (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
        (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3 ∧
    (‖x 5 - x 4‖ ^ 2 * ⟪x 6 - x 4, x 4 - x 0⟫ = ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 5 - x 4, x 4 - x 0⟫ ∧
      ‖x 5 - x 4‖ ^ 2 * ⟪x 6 - x 4, x 5 - x 0⟫ = ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 5 - x 4, x 5 - x 0⟫) ∧
    ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 0 - x 1, x 6 - x 4⟫ =
      ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 0 - x 1, x 5 - x 4⟫
        - ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 1) * F.f 3 (x 6) := by
  have hinj := Minimality.EdgeViewLink.inj_of_fac24 F
  have z30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z34 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have z35 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have z36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have z20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have z24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hn0 : F.N 3 ≠ 0 := by
    intro h
    have h1 := F.hN 3 (x 6) (x 0)
    rw [h, inner_zero_left] at h1
    linarith
  have hNN : F.N 3 0 * F.N 3 0 + F.N 3 1 * F.N 3 1 + F.N 3 2 * F.N 3 2 ≠ 0 := by
    have h2 : ⟪F.N 3, F.N 3⟫ ≠ 0 := inner_self_ne_zero.mpr hn0
    rwa [k0s3_inner] at h2
  have hne50 : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hinj h) (by decide))
  have hne26 : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hinj h) (by decide))
  have hbb : (x 5 0 - x 0 0) * (x 5 0 - x 0 0) + (x 5 1 - x 0 1) * (x 5 1 - x 0 1)
      + (x 5 2 - x 0 2) * (x 5 2 - x 0 2) ≠ 0 := by
    have := k0d_sq (x 5 - x 0) hne50
    simpa only [PiLp.sub_apply] using this
  have hqq : (x 6 0 - x 2 0) * (x 6 0 - x 2 0) + (x 6 1 - x 2 1) * (x 6 1 - x 2 1)
      + (x 6 2 - x 2 2) * (x 6 2 - x 2 2) ≠ 0 := by
    have := k0d_sq (x 6 - x 2) hne26
    simpa only [PiLp.sub_apply] using this
  have hk := hkJ
  unfold det3 at hk
  rw [k0s3_inner] at hk
  simp [cross, PiLp.sub_apply] at hk
  have hk40 := k0d_hN F 3 4 0
  have hk50 := k0d_hN F 3 5 0
  have hk64 := k0d_hN F 3 6 4
  have hk01 := k0d_hN F 3 0 1
  have hm40 := k0d_hN F 2 4 0
  have hm50 := k0d_hN F 2 5 0
  have hna : F.N 3 0 * (x 4 0 - x 0 0) + F.N 3 1 * (x 4 1 - x 0 1) + F.N 3 2 * (x 4 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hk40 + z34 - z30
  have hnb : F.N 3 0 * (x 5 0 - x 0 0) + F.N 3 1 * (x 5 1 - x 0 1) + F.N 3 2 * (x 5 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hk50 + z35 - z30
  have hnw : F.N 3 0 * (x 6 0 - x 4 0) + F.N 3 1 * (x 6 1 - x 4 1) + F.N 3 2 * (x 6 2 - x 4 2)
      = F.f 3 (x 6) := by
    linear_combination (-1 : ℝ) * hk64 - z34
  have hnv : F.N 3 0 * (x 0 0 - x 1 0) + F.N 3 1 * (x 0 1 - x 1 1) + F.N 3 2 * (x 0 2 - x 1 2)
      = - F.f 3 (x 1) := by
    linear_combination (-1 : ℝ) * hk01 + z30
  have hqa : (x 6 0 - x 2 0) * (x 4 0 - x 0 0) + (x 6 1 - x 2 1) * (x 4 1 - x 0 1)
      + (x 6 2 - x 2 2) * (x 4 2 - x 0 2) = 0 := by
    have := h4
    rw [k0s3_inner] at this
    simp only [PiLp.sub_apply] at this
    linear_combination this
  have hqb : (x 6 0 - x 2 0) * (x 5 0 - x 0 0) + (x 6 1 - x 2 1) * (x 5 1 - x 0 1)
      + (x 6 2 - x 2 2) * (x 5 2 - x 0 2) = 0 := by
    have := h5
    rw [k0s3_inner] at this
    simp only [PiLp.sub_apply] at this
    linear_combination this
  have hma : F.N 2 0 * (x 4 0 - x 0 0) + F.N 2 1 * (x 4 1 - x 0 1) + F.N 2 2 * (x 4 2 - x 0 2) ≠ 0 := by
    intro h
    linarith
  have hmb : F.N 2 0 * (x 5 0 - x 0 0) + F.N 2 1 * (x 5 1 - x 0 1) + F.N 2 2 * (x 5 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hm50 + z25 - z20
  obtain ⟨K0, K1, K2⟩ := k0d_core (F.N 3 0) (F.N 3 1) (F.N 3 2)
    (x 4 0 - x 0 0) (x 4 1 - x 0 1) (x 4 2 - x 0 2)
    (x 5 0 - x 0 0) (x 5 1 - x 0 1) (x 5 2 - x 0 2)
    (x 6 0 - x 2 0) (x 6 1 - x 2 1) (x 6 2 - x 2 2)
    (x 6 0 - x 4 0) (x 6 1 - x 4 1) (x 6 2 - x 4 2)
    (F.N 2 0) (F.N 2 1) (F.N 2 2) (F.f 3 (x 6))
    hna hnb hnw hqa hqb hma hmb hbb hqq (by linear_combination hk)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← real_inner_self_eq_norm_sq]
    simp only [k0s3_inner]
    apply k0d_vec
    · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination K0
    · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination K1
    · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination K2
  · rw [← real_inner_self_eq_norm_sq]
    apply mul_left_cancel₀ hNN
    simp only [k0s3_inner, PiLp.sub_apply]
    linear_combination (x 4 0 - x 0 0) * K0 + (x 4 1 - x 0 1) * K1 + (x 4 2 - x 0 2) * K2
      + (((x 5 0 - x 4 0)^2 + (x 5 1 - x 4 1)^2 + (x 5 2 - x 4 2)^2) * F.f 3 (x 6)) * hna
  · rw [← real_inner_self_eq_norm_sq]
    apply mul_left_cancel₀ hNN
    simp only [k0s3_inner, PiLp.sub_apply]
    linear_combination (x 5 0 - x 0 0) * K0 + (x 5 1 - x 0 1) * K1 + (x 5 2 - x 0 2) * K2
      + (((x 5 0 - x 4 0)^2 + (x 5 1 - x 4 1)^2 + (x 5 2 - x 4 2)^2) * F.f 3 (x 6)) * hnb
  · rw [← real_inner_self_eq_norm_sq]
    simp only [k0s3_inner, PiLp.sub_apply]
    linear_combination (x 0 0 - x 1 0) * K0 + (x 0 1 - x 1 1) * K1 + (x 0 2 - x 1 2) * K2
      + (((x 5 0 - x 4 0)^2 + (x 5 1 - x 4 1)^2 + (x 5 2 - x 4 2)^2) * F.f 3 (x 6)) * hnv

/-- (I2b-ish) decomposition: `x6 - x4` lies in the span of `e45` and `N 3`. -/
theorem k0_decomp62 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3 :=
  (k0d_all F hkJ h4 h5).1

/-- (P1) for `w = x6 - x4`, `u = x4 - x0` and `u = x5 - x0`. -/
theorem k0_P1_62 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0) :
    ‖x 5 - x 4‖ ^ 2 * ⟪x 6 - x 4, x 4 - x 0⟫ = ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 5 - x 4, x 4 - x 0⟫ ∧
    ‖x 5 - x 4‖ ^ 2 * ⟪x 6 - x 4, x 5 - x 0⟫ = ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 5 - x 4, x 5 - x 0⟫ :=
  (k0d_all F hkJ h4 h5).2.1

/-- (I2b-a), division-free: `z'0 - z'1 = th6 w0 - f3(x1) f3(x6) / ⟨N3, N3⟩` with `z'u = ⟨xu, x6 - x4⟩`,
`th6 = ⟨x6 - x4, e45⟩ / L45`, `w0 = ⟨x0 - x1, e45⟩`. -/
theorem k0_I2ba_62 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0) :
    ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 0 - x 1, x 6 - x 4⟫ =
      ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪x 0 - x 1, x 5 - x 4⟫
        - ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 1) * F.f 3 (x 6) :=
  (k0d_all F hkJ h4 h5).2.2

end Minimality.T24.OSpec
