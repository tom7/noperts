module

public import Minimality.A46

@[expose] public section

set_option autoImplicit false

/-!
# A46b: Astra A46 secs. 2-3, the tangent view to `0345` on `Res236W` (case `N3.V126 >= 0`)
-/

namespace Minimality.A46b

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### 1. the four rims `2-1-6-[4]-3-[5]` (facet 5 up) -/

def rimA : ZMod 6 → Fin 7 := ![2, 1, 6, 4, 3, 5]
theorem rimA_inj : Function.Injective rimA := by decide
theorem rimA_cyc : S0xCycUD s0x_S24 rimA {5, 6, 8} {0, 1, 2, 3, 4} := by decide +kernel
def rimB : ZMod 5 → Fin 7 := ![2, 1, 6, 3, 5]
theorem rimB_cyc : S0xCycUD s0x_S24 rimB {5, 6, 7} {0, 1, 2, 3, 8} := by decide +kernel
def rimC : ZMod 5 → Fin 7 := ![2, 1, 6, 4, 3]
theorem rimC_inj : Function.Injective rimC := by decide
theorem rimC_cyc : S0xCycUD s0x_S24 rimC {5, 7, 8} {0, 1, 3, 4, 6} := by decide +kernel
def rimD : ZMod 4 → Fin 7 := ![2, 1, 6, 3]
theorem rimD_inj : Function.Injective rimD := by decide
theorem rimD_cyc : S0xCycUD s0x_S24 rimD {5, 7} {0, 1, 6, 8} := by decide +kernel

/-! ### 2. the transverse signs `nu, rho > 0` (A46 (5), (6)) -/

theorem cap_e20 (x : Fin 7 → ℝ³) : x 2 - x 0 = capView x (-1) 1 0 := by simp only [capView]; module
theorem cap_e26 (x : Fin 7 → ℝ³) : x 2 - x 6 = capView x 0 1 (-1) := by simp only [capView]; module
theorem cap_e60 (x : Fin 7 → ℝ³) : x 6 - x 0 = capView x (-1) 0 1 := by simp only [capView]; module

/-- Both strict cap consequences: `j < X + i`, `i < Y + j` (`A8.pkg2` caps + `HoleRows`). -/
theorem gram_strict (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    -Gm x 0 2 < Gm x 1 1 + -Gm x 0 1 ∧ -Gm x 0 1 < Gm x 2 2 + -Gm x 0 2 := by
  have hO : OB1 x := hCR.1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have e3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
    have y := TailK1aClose.yf_obl F 3
    rw [y.1, y.2.1, y.2.2]; linarith [(M4.type24OfFac F).eq3]
  have c1 := A46.cap_first hCR hq hr e3
  have c2 := A46.cap_second hCR hq hr e3
  obtain ⟨g11, g00, g01, g02, g12⟩ := A46.a46_gram F hO
  have r0 := HR.1
  have r2 := HR.2.2.1
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg hw.le (sub_nonneg.2 h)]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg hw.le (sub_nonneg.2 h)]

theorem chi_eq (x : Fin 7 → ℝ³) :
    ⟪x 2 - x 0, x 2 - x 6⟫ = Gm x 1 1 - Gm x 1 2 - Gm x 0 1 + Gm x 0 2 := by
  rw [cap_e20, cap_e26, inner_cap_cap]; ring

theorem psi_eq (x : Fin 7 → ℝ³) :
    ⟪x 6 - x 0, x 2 - x 6⟫ = Gm x 1 2 - Gm x 2 2 - Gm x 0 1 + Gm x 0 2 := by
  rw [cap_e60, cap_e26, inner_cap_cap]; ring

/-- `nu = (x5 - x0) . (x2 - x6) > 0` (Astra (5), (6)); uses `N7.(x5 - x0) > 0` (named hypothesis). -/
theorem nu_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < ⟪F.N 7, x 5 - x 0⟫) : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have Tt := M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hw : 0 < omega3 x := hC.1
  have hm : 0 < omega5 x := hC.2.2.1
  have e3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [Tt.eq3]
  have e5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by unfold omega5; exact (div_mul_cancel₀ _ hf.ne').symm
  obtain ⟨g1, -⟩ := gram_strict F hCR hq hr
  obtain ⟨-, -, -, -, g12⟩ := A46.a46_gram F hCR.1
  have hχ : 0 < ⟪x 2 - x 0, x 2 - x 6⟫ := by rw [chi_eq]; linarith
  have hDD : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hden : 0 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 := by have := mul_pos hp hw; linarith
  have hnum : 0 < oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by have := mul_pos hm hf; linarith
  obtain ⟨F5, hF5⟩ : ∃ F5 : ℝ, F5 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) =
      oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := ⟨_ / _, div_mul_cancel₀ _ hden.ne'⟩
  have hF5p : 0 < F5 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hden.le]
  have tie := footVec_tie (C := x 3) (hx.ne (show (2 : Fin 7) ≠ 6 by decide))
  have hVc := footVec_cap F
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  have hn2V : 0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ := hR.1
  set lam := footLam (x 2) (x 6) (x 3) with hlam
  set V := footVec (x 2) (x 6) (x 3) with hV
  have hVD : ⟪V, x 2 - x 6⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm (x 2) V, real_inner_comm (x 6) V]; linarith [tie]
  have hcn : x 5 - x 0 = capView x (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) := by
    have h := Res236K.hrep' F 5
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  obtain ⟨B5, hB5d⟩ : ∃ B5 : ℝ, B5 = 1 - oblX0 x 5 + oblX0 x 3 * F5 := ⟨_, rfl⟩
  obtain ⟨K5, hK5d⟩ : ∃ K5 : ℝ, K5 = F5 * (oblX6 x 3 - lam) - oblX6 x 5 := ⟨_, rfl⟩
  have hid : x 5 - x 0 = F5 • (-V) + B5 • (x 2 - x 0) + K5 • (x 2 - x 6) := by
    rw [hcn, hVc, cap_e20, cap_e26]
    simp only [capView]
    have hA : oblX0 x 5 - 1 = F5 * oblX0 x 3 - B5 := by rw [hB5d]; ring
    have hB : oblX2 x 5 = F5 * (oblX2 x 3 - 1 + lam) + B5 + K5 := by
      rw [hB5d, hK5d]; linear_combination (-1 : ℝ) * hF5
    have hC' : oblX6 x 5 = F5 * (oblX6 x 3 - lam) - K5 := by rw [hK5d]; ring
    linear_combination (norm := module) hA • (x 0 - x 1) + hB • (x 2 - x 1) + hC' • (x 6 - x 1)
  have n7D : ⟪F.N 7, x 2 - x 6⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n7A : ⟪F.N 7, x 2 - x 0⟫ = -F.f 7 (x 0) := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have hf70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have h7 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) hid
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, hperp7, n7D, n7A] at h7
  have hB5p : 0 < B5 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_pos.2 hf70).le]
  have n2N : ⟪F.N 2, x 5 - x 0⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n2A : ⟪F.N 2, x 2 - x 0⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n2D : ⟪F.N 2, x 2 - x 6⟫ = -F.f 2 (x 6) := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have hf26 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have h2 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) hid
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, n2N, n2A, n2D] at h2
  have hK5p : 0 < K5 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hF5p hn2V, mul_nonneg (neg_nonneg.2 h) (neg_pos.2 hf26).le]
  rw [hid]
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, hVD]
  nlinarith [mul_pos hB5p hχ, mul_pos hK5p hDD]

/-- `rho = -(x4 - x0) . (x2 - x6) > 0` (mirror of `nu_pos`); uses `N7.(x4 - x0) > 0`. -/
theorem rho_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB4 : 0 < ⟪F.N 7, x 4 - x 0⟫) : 0 < -⟪x 4 - x 0, x 2 - x 6⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have Tt := M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hw : 0 < omega3 x := hC.1
  have hm : 0 < omega4 x := hC.2.1
  have e3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [Tt.eq3]
  have e4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by unfold omega4; exact (div_mul_cancel₀ _ hb.ne').symm
  obtain ⟨-, g2⟩ := gram_strict F hCR hq hr
  obtain ⟨-, -, -, -, g12⟩ := A46.a46_gram F hCR.1
  have hψ : ⟪x 6 - x 0, x 2 - x 6⟫ < 0 := by rw [psi_eq]; linarith
  have hDD : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hden : 0 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 := by have := mul_pos hp hw; linarith
  have hnum : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by have := mul_pos hm hb; linarith
  obtain ⟨F4, hF4⟩ : ∃ F4 : ℝ, F4 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := ⟨_ / _, div_mul_cancel₀ _ hden.ne'⟩
  have hF4p : 0 < F4 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hden.le]
  have tie := footVec_tie (C := x 3) (hx.ne (show (2 : Fin 7) ≠ 6 by decide))
  have hVc := footVec_cap F
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  have hn4V : 0 < ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ := hR.2.1
  set lam := footLam (x 2) (x 6) (x 3) with hlam
  set V := footVec (x 2) (x 6) (x 3) with hV
  have hVD : ⟪V, x 2 - x 6⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm (x 2) V, real_inner_comm (x 6) V]; linarith [tie]
  have hcm : x 4 - x 0 = capView x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) := by
    have h := Res236K.hrep' F 4
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  obtain ⟨B4, hB4d⟩ : ∃ B4 : ℝ, B4 = 1 - oblX0 x 4 + oblX0 x 3 * F4 := ⟨_, rfl⟩
  obtain ⟨K4, hK4d⟩ : ∃ K4 : ℝ, K4 = oblX2 x 4 - F4 * (oblX2 x 3 - 1 + lam) := ⟨_, rfl⟩
  have hid : x 4 - x 0 = F4 • (-V) + B4 • (x 6 - x 0) + K4 • (x 2 - x 6) := by
    rw [hcm, hVc, cap_e60, cap_e26]
    simp only [capView]
    have hA : oblX0 x 4 - 1 = F4 * oblX0 x 3 - B4 := by rw [hB4d]; ring
    have hB : oblX2 x 4 = F4 * (oblX2 x 3 - 1 + lam) + K4 := by rw [hK4d]; ring
    have hC' : oblX6 x 4 = F4 * (oblX6 x 3 - lam) + B4 - K4 := by
      rw [hB4d, hK4d]; linear_combination (-1 : ℝ) * hF4
    linear_combination (norm := module) hA • (x 0 - x 1) + hB • (x 2 - x 1) + hC' • (x 6 - x 1)
  have n7D : ⟪F.N 7, x 2 - x 6⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n7C : ⟪F.N 7, x 6 - x 0⟫ = -F.f 7 (x 0) := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have hf70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have h7 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) hid
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, hperp7, n7D, n7C] at h7
  have hB4p : 0 < B4 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_pos.2 hf70).le]
  have n4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n4C : ⟪F.N 4, x 6 - x 0⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have n4D : ⟪F.N 4, x 2 - x 6⟫ = F.f 4 (x 2) := by
    rw [F.inner_sub, F.zero 4 6 (by decide)]; ring
  have hf42 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have h4 := congrArg (fun v : ℝ³ => ⟪F.N 4, v⟫) hid
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, n4M, n4C, n4D] at h4
  have hK4n : K4 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hF4p hn4V, mul_nonneg h (neg_pos.2 hf42).le]
  rw [hid]
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, hVD]
  nlinarith [mul_pos hB4p (neg_pos.2 hψ), mul_pos (neg_pos.2 hK4n) hDD]

/-! ### 3. the tangent view `T = nu M + rho N` and the ordered closer -/

end Minimality.A46b
