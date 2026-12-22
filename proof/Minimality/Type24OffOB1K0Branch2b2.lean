module

public import Minimality.Type24OffOB1K0Branch2b1

/-!
# Type 24 `K0`: Branch 2b2 of the K0 closer, view `5:203` (job K0MAIN part 5, 2026-12-01)

`k0_dec2`: from `kJ = 0` and the K0 decomposition of `x6 - x4`, the same decomposition of `x2 - x4` along `e45` and `N 3`.
`lexAny_of_v5203_2b2` (Carbon A120 Subbranch 2b2): `Delta_K < 0`, `b5 > 1`, `th2 > 1`, `max(w0, w3) > w5` (no condition on `c4`):
the view `5:203` = lex `(x2 - x5, x5 - x0, x5 - x3)`, rim `0 6 3 5`, closes by mixed diagonals, using
`L NN (z_u - z_5) = NN (<x2 - x4, e> - L)(w_u - w_5)` (u = 0, 3) and Radon `min(w0, w3) < w5`.  Proof by a Haiku agent (trial round 4).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure coordinate core: `y` with `N ⟂ e`, `det(e,y,u) = 0`, `N·u ≠ 0` and the decomposition of `u`
gives the decomposition of `y`. -/
theorem k0p5_core (e0 e1 e2 N0 N1 N2 y0 y1 y2 u0 u1 u2 L P F uE yE G : ℝ)
    (hL : L = e0*e0 + e1*e1 + e2*e2) (hP : P = N0*N0 + N1*N1 + N2*N2)
    (hF : F = N0*u0 + N1*u1 + N2*u2) (huE : uE = u0*e0 + u1*e1 + u2*e2)
    (hyE : yE = y0*e0 + y1*e1 + y2*e2) (hG : G = N0*y0 + N1*y1 + N2*y2)
    (hen : e0*N0 + e1*N1 + e2*N2 = 0) (hLne : L ≠ 0) (hFne : F ≠ 0)
    (hdet : (e1*y2 - e2*y1)*u0 + (e2*y0 - e0*y2)*u1 + (e0*y1 - e1*y0)*u2 = 0)
    (hu0 : L*P*u0 = uE*P*e0 + L*F*N0) (hu1 : L*P*u1 = uE*P*e1 + L*F*N1)
    (hu2 : L*P*u2 = uE*P*e2 + L*F*N2) :
    L*P*y0 = yE*P*e0 + L*G*N0 ∧ L*P*y1 = yE*P*e1 + L*G*N1 ∧ L*P*y2 = yE*P*e2 + L*G*N2 := by
  subst hL hP hF huE hyE hG
  have h1 : ((e0*e0 + e1*e1 + e2*e2) * (N0*u0 + N1*u1 + N2*u2)) *
      ((e1*N2 - e2*N1)*y0 + (e2*N0 - e0*N2)*y1 + (e0*N1 - e1*N0)*y2) = 0 := by
    linear_combination (e1*y2 - e2*y1) * hu0 + (e2*y0 - e0*y2) * hu1 + (e0*y1 - e1*y0) * hu2
      - ((e0*e0 + e1*e1 + e2*e2) * (N0*N0 + N1*N1 + N2*N2)) * hdet
  have hyc : (e1*N2 - e2*N1)*y0 + (e2*N0 - e0*N2)*y1 + (e0*N1 - e1*N0)*y2 = 0 :=
    (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hLne hFne)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (e1*N2 - e2*N1) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y0
      - (N0*y0 + N1*y1 + N2*y2)*e0 - (y0*e0 + y1*e1 + y2*e2)*N0) * hen
  · linear_combination (e2*N0 - e0*N2) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y1
      - (N0*y0 + N1*y1 + N2*y2)*e1 - (y0*e0 + y1*e1 + y2*e2)*N1) * hen
  · linear_combination (e0*N1 - e1*N0) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y2
      - (N0*y0 + N1*y1 + N2*y2)*e2 - (y0*e0 + y1*e1 + y2*e2)*N2) * hen

/-- `N3 ⟂ x5 - x4` (facet 3 contains `x4`, `x5`). -/
theorem k0p5_N3e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 4⟫ = 0 := by
  rw [← F.hN, F.zero 3 5 (by decide), F.zero 3 4 (by decide), sub_self]

/-- The decomposition of `x2 - x4` along `e` and `N 3` (from `kJ = 0` and the decomposition of `x6 - x4`). -/
theorem k0_dec2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 2 - x 4) =
      (⟪x 2 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 2)) • F.N 3 := by
  have hLpos : 0 < ‖x 5 - x 4‖ ^ 2 := pow_pos (norm_pos_iff.2 (k0p3_ne F 5 4 (by decide))) 2
  have hf6 : F.f 3 (x 6) = ⟪F.N 3, x 6 - x 4⟫ := by rw [← F.hN, F.zero 3 4 (by decide), sub_zero]
  have hf2 : F.f 3 (x 2) = ⟪F.N 3, x 2 - x 4⟫ := (k0p2_facet3_two_eq F).symm
  have hFne : ⟪F.N 3, x 6 - x 4⟫ ≠ 0 := by rw [← hf6]; exact (k0p2_facet3_six_neg F).ne
  have hLn : ‖x 5 - x 4‖ ^ 2 = ⟪x 5 - x 4, x 5 - x 4⟫ := (real_inner_self_eq_norm_sq _).symm
  have hdetc : det3 (x 5 - x 4) (x 2 - x 4) (x 6 - x 4) = 0 := by
    unfold det3 at hkJ ⊢
    rw [k0s3_inner] at hkJ ⊢
    simp [cross, PiLp.sub_apply] at hkJ ⊢
    linear_combination -hkJ
  have hdet : (((x 5 1 - x 4 1) * (x 2 2 - x 4 2) - (x 5 2 - x 4 2) * (x 2 1 - x 4 1)) * (x 6 0 - x 4 0)
      + ((x 5 2 - x 4 2) * (x 2 0 - x 4 0) - (x 5 0 - x 4 0) * (x 2 2 - x 4 2)) * (x 6 1 - x 4 1)
      + ((x 5 0 - x 4 0) * (x 2 1 - x 4 1) - (x 5 1 - x 4 1) * (x 2 0 - x 4 0)) * (x 6 2 - x 4 2)) = 0 := by
    have h := hdetc
    unfold det3 at h
    simp [cross, PiLp.sub_apply, k0s3_inner] at h
    linear_combination h
  have hen : (x 5 0 - x 4 0) * F.N 3 0 + (x 5 1 - x 4 1) * F.N 3 1 + (x 5 2 - x 4 2) * F.N 3 2 = 0 := by
    have h := k0p5_N3e F
    simp only [k0s3_inner, PiLp.sub_apply] at h
    linear_combination h
  have hdk := congrArg (fun v => v 0) hdecK
  have hdk1 := congrArg (fun v => v 1) hdecK
  have hdk2 := congrArg (fun v => v 2) hdecK
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hdk hdk1 hdk2
  rw [hf6] at hdk hdk1 hdk2
  obtain ⟨h0, h1, h2⟩ := k0p5_core (x 5 0 - x 4 0) (x 5 1 - x 4 1) (x 5 2 - x 4 2)
    (F.N 3 0) (F.N 3 1) (F.N 3 2) (x 2 0 - x 4 0) (x 2 1 - x 4 1) (x 2 2 - x 4 2)
    (x 6 0 - x 4 0) (x 6 1 - x 4 1) (x 6 2 - x 4 2)
    (‖x 5 - x 4‖ ^ 2) ⟪F.N 3, F.N 3⟫ ⟪F.N 3, x 6 - x 4⟫ ⟪x 6 - x 4, x 5 - x 4⟫ ⟪x 2 - x 4, x 5 - x 4⟫
    ⟪F.N 3, x 2 - x 4⟫
    (by rw [hLn]; simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    hen hLpos.ne' hFne hdet
    (by linear_combination hdk) (by linear_combination hdk1) (by linear_combination hdk2)
  rw [hf2]
  apply k0d_vec
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h0
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h1
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h2

/-! ### Facet signs of the view `5:203` -/

/-! ### The view `5:203` = lex `(x2 - x5, x5 - x0, x5 - x3)` at vertex 5, rim `0 6 3 5` -/

end Minimality.T24.OSpec
