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

end Minimality.T24.OSpec
