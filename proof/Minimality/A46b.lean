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
theorem rimB_inj : Function.Injective rimB := by decide
theorem rimB_cyc : S0xCycUD s0x_S24 rimB {5, 6, 7} {0, 1, 2, 3, 8} := by decide +kernel
def rimC : ZMod 5 → Fin 7 := ![2, 1, 6, 4, 3]
theorem rimC_inj : Function.Injective rimC := by decide
theorem rimC_cyc : S0xCycUD s0x_S24 rimC {5, 7, 8} {0, 1, 3, 4, 6} := by decide +kernel
def rimD : ZMod 4 → Fin 7 := ![2, 1, 6, 3]
theorem rimD_inj : Function.Injective rimD := by decide
theorem rimD_cyc : S0xCycUD s0x_S24 rimD {5, 7} {0, 1, 6, 8} := by decide +kernel

/-- **The tangent closer** (Astra A46 sec. 2, rule (4) with `alpha < 0`), as the lex view `(b, d, tau)`:
`b` has facets `0,1,2,4` negative, `7` positive, `3` tied, `5` nonnegative; the tie of `3` is broken by `d`
(`N3.d < 0`) and the tie of `5` (if any) by `d` (`N5.d > 0`); the depths of `b` relative to `x1`:
`z2 = z6 < z4, z5, z3`, `z1 < z2`, and `z3 > min(z4, z5)`. -/
theorem tangent_closer (F : S0xFac 9 s0x_S24 x) (b d : ℝ³)
    (n0 : ⟪F.N 0, b⟫ < 0) (n1 : ⟪F.N 1, b⟫ < 0) (n2 : ⟪F.N 2, b⟫ < 0) (n4 : ⟪F.N 4, b⟫ < 0)
    (n7 : 0 < ⟪F.N 7, b⟫) (n3 : ⟪F.N 3, b⟫ = 0) (n5 : 0 ≤ ⟪F.N 5, b⟫)
    (d3 : ⟪F.N 3, d⟫ < 0) (d5 : 0 < ⟪F.N 5, d⟫)
    (z26 : ⟪x 2 - x 1, b⟫ = ⟪x 6 - x 1, b⟫) (z12 : 0 < ⟪x 2 - x 1, b⟫)
    (z24 : ⟪x 2 - x 1, b⟫ < ⟪x 4 - x 1, b⟫) (z25 : ⟪x 2 - x 1, b⟫ < ⟪x 5 - x 1, b⟫)
    (z23 : ⟪x 2 - x 1, b⟫ < ⟪x 3 - x 1, b⟫)
    (z34 : ⟪x 4 - x 1, b⟫ < ⟪x 3 - x 1, b⟫ ∨ ⟪x 5 - x 1, b⟫ < ⟪x 3 - x 1, b⟫) :
    Gen.LexAny F := by
  obtain ⟨T, t6, t8, -⟩ := Lem256.generic3 (F.N 6) (F.N 8) (F.N 7) (T24.ViewGen.N_ne_zero F 6)
    (T24.ViewGen.N_ne_zero F 8) (T24.ViewGen.N_ne_zero F 7)
  have sh : ∀ v w : Fin 7, ⟪x v - x 1, b⟫ < ⟪x w - x 1, b⟫ → B17.LL x b d T v w := by
    intro v w h
    refine B17.ll_of_lt ?_
    rw [inner_sub_left, inner_sub_left] at h; linarith
  have ll12 : B17.LL x b d T 1 2 := B17.ll_of_lt (by rw [inner_sub_left] at z12; linarith)
  have ll16 : B17.LL x b d T 1 6 := B17.ll_of_lt (by simp only [inner_sub_left] at z12 z26 ⊢; linarith)
  have ll64 : B17.LL x b d T 6 4 := sh 6 4 (by rw [← z26]; exact z24)
  have ll63 : B17.LL x b d T 6 3 := sh 6 3 (by rw [← z26]; exact z23)
  have ll25 : B17.LL x b d T 2 5 := sh 2 5 z25
  have ll23 : B17.LL x b d T 2 3 := sh 2 3 z23
  have fd0 : B17.FD F b d T 0 := B17.lp_neg n0
  have fd1 : B17.FD F b d T 1 := B17.lp_neg n1
  have fd2 : B17.FD F b d T 2 := B17.lp_neg n2
  have fd4 : B17.FD F b d T 4 := B17.lp_neg n4
  have fd3 : B17.FD F b d T 3 := B17.lp_tie (by rw [n3]; simp) (by linarith)
  have fu7 : B17.FU F b d T 7 := B17.lp_pos n7
  have fu5 : B17.FU F b d T 5 := by
    rcases n5.lt_or_eq with h | h
    · exact B17.lp_pos h
    · exact B17.lp_tie h.symm d5
  have cl6 := Lem256.lexG F b d T 6 t6
  have cl8 := Lem256.lexG F b d T 8 t8
  rcases cl6 with u6 | d6 <;> rcases cl8 with u8 | d8
  · rcases z34 with h | h
    · have ll43 : B17.LL x b d T 4 3 := sh 4 3 h
      refine B17.gen_closer F rimA (by norm_num) rimA_inj _ _ rimA_cyc b d T ?_ ?_
        [(1, 0), (1, 2), (2, 3), (0, 5), (3, 4)] ?_ (by decide)
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ll12
        · exact ll16
        · exact ll64
        · exact ll25
        · exact ll43
    · have ll53 : B17.LL x b d T 5 3 := sh 5 3 h
      refine B17.gen_closer F rimA (by norm_num) rimA_inj _ _ rimA_cyc b d T ?_ ?_
        [(1, 0), (1, 2), (2, 3), (0, 5), (5, 4)] ?_ (by decide)
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ll12
        · exact ll16
        · exact ll64
        · exact ll25
        · exact ll53
  · refine B17.gen_closer F rimB (by norm_num) rimB_inj _ _ rimB_cyc b d T ?_ ?_
      [(1, 0), (1, 2), (2, 3), (0, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ll12
      · exact ll16
      · exact ll63
      · exact ll25
  · refine B17.gen_closer F rimC (by norm_num) rimC_inj _ _ rimC_cyc b d T ?_ ?_
      [(1, 0), (1, 2), (2, 3), (0, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ll12
      · exact ll16
      · exact ll64
      · exact ll23
  · refine B17.gen_closer F rimD (by norm_num) rimD_inj _ _ rimD_cyc b d T ?_ ?_
      [(1, 0), (1, 2), (2, 3), (0, 3)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ll12
      · exact ll16
      · exact ll63
      · exact ll23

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

theorem H_pos_pure {G01 G02 G11 G12 G22 α β γ H ω : ℝ} (hG11 : 0 < G11) (hG22 : 0 < G22)
    (hS : 0 < G11 * G22 - G12 ^ 2) (g01 : G01 ≤ 0) (g02 : G02 ≤ 0) (g12 : G12 ≤ 0)
    (hβ : 0 < β) (hγ : 0 < γ) (e1 : H = G01 * α + G11 * β + G12 * γ)
    (e2 : H = G02 * α + G12 * β + G22 * γ) (n7 : 0 < -ω * α + β + γ)
    (hQ : (G22 - G12) * (-G01) + (G11 - G12) * (-G02) ≤ ω * (G11 * G22 - G12 ^ 2)) : 0 < H := by
  have key : (G11 + G22 - 2 * G12) * H = (G11 * G22 - G12 ^ 2) * (β + γ) -
      ((G22 - G12) * (-G01) + (G11 - G12) * (-G02)) * α := by
    linear_combination (G22 - G12) * e1 + (G11 - G12) * e2
  have hden : 0 < G11 + G22 - 2 * G12 := by linarith
  have hA : 0 ≤ G22 - G12 := by linarith
  have hB : 0 ≤ G11 - G12 := by linarith
  have hQ0 : 0 ≤ (G22 - G12) * (-G01) + (G11 - G12) * (-G02) :=
    add_nonneg (mul_nonneg hA (by linarith)) (mul_nonneg hB (by linarith))
  rcases le_or_gt α 0 with ha | ha
  · have : 0 < (G11 + G22 - 2 * G12) * H := by
      rw [key]; nlinarith [mul_pos hS (add_pos hβ hγ), mul_nonneg hQ0 (neg_nonneg.2 ha)]
    exact pos_of_mul_pos_right this hden.le
  · have : 0 < (G11 + G22 - 2 * G12) * H := by
      rw [key]; nlinarith [mul_pos hS n7, mul_nonneg ha.le (sub_nonneg.2 hQ)]
    exact pos_of_mul_pos_right this hden.le

theorem depth_formula (F : S0xFac 9 s0x_S24 x) (Z : ℝ³) (h2 : ⟪x 2 - x 1, Z⟫ = 1)
    (h6 : ⟪x 6 - x 1, Z⟫ = 1) (v : Fin 7) :
    ⟪x v - x 1, Z⟫ = oblX0 x v * ⟪x 0 - x 1, Z⟫ + oblX2 x v + oblX6 x v := by
  rw [Res236K.hrep' F v]
  simp only [capView, inner_add_left, real_inner_smul_left]
  rw [h2, h6]; ring

theorem mu_lt_omega (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (h5 : 1 ≤ h126 x 5) :
    mu126 x < omega3 x := by
  obtain ⟨-, -, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have e3 := h126_eq F hM.ne' 3
  have e5 := h126_eq F hM.ne' 5
  have y3 := TailK1aClose.yf_obl F 3
  have y5 := TailK1aClose.yf_obl F 5
  rw [y3.1, y3.2.1, y3.2.2] at e3
  rw [y5.1, y5.2.1, y5.2.2] at e5
  have ac := Res236K.apex_c F (y := 5) (by decide)
  have hd : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := p3_pos F
  have eq3 := (M4.type24OfFac F).eq3
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left h hd.le]

/-- The tangent view `T = nu (x4 - x0) + rho (x5 - x0)`: facets `0,1,2,4` negative, `7` positive, `3` tied,
`x2, x6` at equal positive depth below `x1` (Astra (5)-(7)). -/
theorem tangent_view (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB4 : 0 < ⟪F.N 7, x 4 - x 0⟫) (hB5 : 0 < ⟪F.N 7, x 5 - x 0⟫) (h5 : 1 ≤ h126 x 5) :
    ∃ T : ℝ³, ⟪F.N 0, T⟫ < 0 ∧ ⟪F.N 1, T⟫ < 0 ∧ ⟪F.N 2, T⟫ < 0 ∧ ⟪F.N 4, T⟫ < 0 ∧
      0 < ⟪F.N 7, T⟫ ∧ ⟪F.N 3, T⟫ = 0 ∧ ⟪x 2 - x 1, T⟫ = ⟪x 6 - x 1, T⟫ ∧ 0 < ⟪x 2 - x 1, T⟫ := by
  have hO : OB1 x := hCR.1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have Tt := M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨hA, hB, hM, hmu0⟩ := v126_pos_of_ob1 F hO
  have hmu := mu_lt_omega F hO h5
  have hν := nu_pos F hCR hq hr hR hB5
  have hρ := rho_pos F hCR hq hr hR hB4
  obtain ⟨ν, hνd⟩ : ∃ ν : ℝ, ν = ⟪x 5 - x 0, x 2 - x 6⟫ := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = -⟪x 4 - x 0, x 2 - x 6⟫ := ⟨_, rfl⟩
  rw [← hνd] at hν
  rw [← hρd] at hρ
  obtain ⟨T, hT⟩ : ∃ T : ℝ³, T = ν • (x 4 - x 0) + ρ • (x 5 - x 0) := ⟨_, rfl⟩
  have iT : ∀ u : ℝ³, ⟪u, T⟫ = ν * ⟪u, x 4 - x 0⟫ + ρ * ⟪u, x 5 - x 0⟫ := by
    intro u; rw [hT]; simp only [inner_add_right, real_inner_smul_right]
  have hTD : ⟪x 2 - x 6, T⟫ = 0 := by
    rw [iT, hνd, hρd, real_inner_comm (x 2 - x 6) (x 4 - x 0), real_inner_comm (x 2 - x 6) (x 5 - x 0)]
    ring
  have d0 : ∀ (t : Fin 9) (v : Fin 7), (0 : Fin 7) ∈ s0x_S24 t → ⟪F.N t, x v - x 0⟫ = F.f t (x v) := by
    intro t v h0; rw [F.inner_sub, F.zero t 0 h0]; ring
  have nT : ∀ t : Fin 9, ⟪F.N t, T⟫ = ν * ⟪F.N t, x 4 - x 0⟫ + ρ * ⟪F.N t, x 5 - x 0⟫ :=
    fun t => iT (F.N t)
  have nT0 : ⟪F.N 0, T⟫ < 0 := by
    rw [nT, d0 0 4 (by decide), d0 0 5 (by decide)]
    linarith [mul_neg_of_pos_of_neg hν (F.neg 0 4 (by decide)),
      mul_neg_of_pos_of_neg hρ (F.neg 0 5 (by decide))]
  have nT1 : ⟪F.N 1, T⟫ < 0 := by
    rw [nT, d0 1 4 (by decide), d0 1 5 (by decide)]
    linarith [mul_neg_of_pos_of_neg hν (F.neg 1 4 (by decide)),
      mul_neg_of_pos_of_neg hρ (F.neg 1 5 (by decide))]
  have nT2 : ⟪F.N 2, T⟫ < 0 := by
    rw [nT, d0 2 4 (by decide), kfacet_perp F (p := 5) (q := 0) (by decide) (by decide)]
    linarith [mul_neg_of_pos_of_neg hν (F.neg 2 4 (by decide))]
  have nT4 : ⟪F.N 4, T⟫ < 0 := by
    rw [nT, d0 4 5 (by decide), kfacet_perp F (p := 4) (q := 0) (by decide) (by decide)]
    linarith [mul_neg_of_pos_of_neg hρ (F.neg 4 5 (by decide))]
  have nT3 : ⟪F.N 3, T⟫ = 0 := by
    rw [nT, kfacet_perp F (p := 4) (q := 0) (by decide) (by decide),
      kfacet_perp F (p := 5) (q := 0) (by decide) (by decide)]
    ring
  have nT7 : 0 < ⟪F.N 7, T⟫ := by
    rw [nT]; linarith [mul_pos hν hB4, mul_pos hρ hB5]
  have hcm : x 4 - x 0 = capView x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) := by
    have h := Res236K.hrep' F 4
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  have hcn : x 5 - x 0 = capView x (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) := by
    have h := Res236K.hrep' F 5
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  have hTc : T = capView x (ν * (oblX0 x 4 - 1) + ρ * (oblX0 x 5 - 1)) (ν * oblX2 x 4 + ρ * oblX2 x 5)
      (ν * oblX6 x 4 + ρ * oblX6 x 5) := by
    rw [hT, hcm, hcn]; simp only [capView]; module
  have hb4 : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have he5 : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf5 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hβ : 0 < ν * oblX2 x 4 + ρ * oblX2 x 5 := add_pos (mul_pos hν hb4) (mul_pos hρ he5)
  have hγ : 0 < ν * oblX6 x 4 + ρ * oblX6 x 5 := add_pos (mul_pos hν hc4) (mul_pos hρ hf5)
  have hTe : ⟪x 2 - x 1, T⟫ = ⟪x 6 - x 1, T⟫ := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left] at hTD; linarith
  obtain ⟨g11, g00, g01, g02, g12⟩ := A46.a46_gram F hO
  have hg22 : 0 < Gm x 2 2 := by
    have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h61
  have hQ : (Gm x 2 2 - Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 - Gm x 1 2) * (-Gm x 0 2) ≤
      omega3 x * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) := by
    have := (div_lt_iff₀ hM).1 hmu
    unfold A126 B126 M00_126 at this
    linarith
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hS : 0 < Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by
    have := hM; unfold M00_126 at this; exact this
  refine ⟨T, nT0, nT1, nT2, nT4, nT7, nT3, hTe, ?_⟩
  refine H_pos_pure (α := ν * (oblX0 x 4 - 1) + ρ * (oblX0 x 5 - 1)) (β := ν * oblX2 x 4 + ρ * oblX2 x 5)
      (γ := ν * oblX6 x 4 + ρ * oblX6 x 5) (ω := omega3 x) g11 hg22 hS g01 g02 g12 hβ hγ ?_ ?_ ?_ hQ
  · rw [hTc, inner_e2_cap]
  · rw [hTe, hTc, inner_e6_cap]
  · have h7 := nT7
    rw [hTc, Res236K.inner_cap7] at h7
    have := (mul_pos_iff_of_pos_left hκ).1 h7
    linarith

theorem n3_alg {M nV nP a5 as n3Z : ℝ} (hM : 0 < M) (hnV : 0 ≤ nV) (hα5 : a5 ≤ 0)
    (e5 : M * n3Z = nV + a5 * nP) (n3 : n3Z < 0) (es : 0 = nV + as * nP) :
    0 < nP ∧ a5 < as ∧ as ≤ 0 := by
  have h1 : nV + a5 * nP < 0 := by rw [← e5]; exact mul_neg_of_pos_of_neg hM n3
  have hP : 0 < nP := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hα5 h]
  refine ⟨hP, ?_, ?_⟩
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hP.le]
  · by_contra h
    push Not at h
    nlinarith [mul_pos h hP]

theorem z0_alg {M det h0 H5 z0s a5 as : ℝ} (hM : 0 < M) (hdet : 0 < det)
    (hz5 : M * H5 = M * h0 + a5 * det) (hzs : M * z0s = M * h0 + as * det) (hlt : a5 < as)
    (hle : as ≤ 0) : H5 < z0s ∧ z0s ≤ h0 := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg hM.le (sub_nonneg.2 h), mul_pos (sub_pos.2 hlt) hdet]
  · by_contra h
    push Not at h
    nlinarith [mul_pos hM (sub_pos.2 h), mul_nonneg (neg_nonneg.2 hle) hdet.le]

theorem z3_alg {s t z0 z3 z4 z5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h0 : z0 < 1)
    (u4 : 1 < z4) (u5 : 1 < z5) (e : z3 - z0 = s * (z4 - z0) + t * (z5 - z0)) :
    1 < z3 ∧ (z4 < z3 ∨ z5 < z3) := by
  have h1 : 1 < z3 := by
    nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 h0), mul_pos hs (sub_pos.2 u4),
      mul_pos ht (sub_pos.2 u5)]
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h4, h5⟩ := h
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 h4), mul_nonneg ht.le (sub_nonneg.2 h5),
    mul_pos (sub_pos.2 hst) (show 0 < z3 - z0 by linarith)]

theorem depth_alg {d e f h5 z : ℝ} (hd : 0 < d) (hh : d * h5 = 1 - e - f) (hz : h5 < z) :
    1 < d * z + e + f := by
  nlinarith [mul_pos hd (sub_pos.2 hz)]

theorem z0_id (hM : M00_126 x ≠ 0) (Z : ℝ³) (α : ℝ)
    (hid : M00_126 x • Z = V126 x + α • P0_126 x) :
    M00_126 x * ⟪x 0 - x 1, Z⟫ = M00_126 x * h126 x 0 + α * (Gm x).det := by
  have h := congrArg (fun v => ⟪x 0 - x 1, v⟫) hid
  simp only [real_inner_smul_right, inner_add_right] at h
  have hP : ⟪x 0 - x 1, P0_126 x⟫ = (Gm x).det := by
    rw [e0_cap, P0_126, inner_cap_cap]
    obtain ⟨s01, s02, s12⟩ := Gm_symm' x
    rw [Matrix.det_fin_three, s01, s02, s12]
    unfold M00_126
    ring
  have hV : ⟪x 0 - x 1, V126 x⟫ = M00_126 x * h126 x 0 := by
    unfold h126; field_simp
  rw [h, hV, hP]

/-- **(2) The ordered closer** (Astra A46 secs. 2-3).  `Z` = the pencil view with `z0 = H5` (`z2 = z6 = 1`)
at which K3 fails as `N5.Z >= 0`; ordered `H4 <= H5`; `N3.Z < 0`; `N3.V126 >= 0` (else `closer_neg_n3`).
Uses `N7.(x4 - x0) > 0`, `N7.(x5 - x0) > 0` (named hypotheses `hB4`, `hB5`). -/
theorem ordered_closer_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB4 : 0 < ⟪F.N 7, x 4 - x 0⟫) (hB5 : 0 < ⟪F.N 7, x 5 - x 0⟫) (Z : ℝ³)
    (hZ5 : (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 ≤ ⟪x 0 - x 1, Z⟫)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : 0 ≤ ⟪F.N 5, Z⟫)
    (n3 : ⟪F.N 3, Z⟫ < 0) (hnV : 0 ≤ ⟪F.N 3, V126 x⟫)
    (hH : (1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4 ≤ ⟪x 0 - x 1, Z⟫) :
    Gen.LexAny F := by
  have hO : OB1 x := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have Tt := M4.type24OfFac F
  obtain ⟨hA, hB, hM, hmu0⟩ := v126_pos_of_ob1 F hO
  have hDet := det_Gm_pos F
  have hst : 1 < s + t := by linarith [(T24.ResidueRows.facts_of_fac F hs ht hx3).hst]
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have ha : 0 < oblX0 x 4 := Tt.X0_pos (v := 4) (by decide)
  have hdH5 : oblX0 x 5 * ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) = 1 - oblX2 x 5 - oblX6 x 5 := by
    rw [mul_comm]; exact div_mul_cancel₀ _ hd.ne'
  have hdH4 : oblX0 x 4 * ((1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4) = 1 - oblX2 x 4 - oblX6 x 4 := by
    rw [mul_comm]; exact div_mul_cancel₀ _ ha.ne'
  obtain ⟨α5, β5, γ5, hZ5c⟩ := Res236K.exists_cap F Z
  have hid5 := Z_identity x α5 β5 γ5 (hZ5c ▸ h2) (hZ5c ▸ h6)
  rw [← hZ5c] at hid5
  have hα5 : α5 ≤ 0 := by
    rw [hZ5c, Res236K.inner_cap5] at hK3
    by_contra hn
    push Not at hn
    nlinarith [F.neg 5 0 (by decide), mul_pos hn (neg_pos.2 (F.neg 5 0 (by decide)))]
  have hz5 := z0_id hM.ne' Z α5 hid5
  have h0eq := (h126_260 F hM.ne').2.2
  have hzle : ⟪x 0 - x 1, Z⟫ ≤ h126 x 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hM (sub_pos.2 h), mul_nonneg (neg_nonneg.2 hα5) hDet.le]
  have h5 : 1 ≤ h126 x 5 := by
    have e5 := h126_eq F hM.ne' 5
    have y5 := TailK1aClose.yf_obl F 5
    rw [y5.1, y5.2.1, y5.2.2] at e5
    rw [e5]
    nlinarith [mul_le_mul_of_nonneg_left (hZ5.trans hzle) hd.le]
  have hmu := mu_lt_omega F hO h5
  obtain ⟨T, nT0, nT1, nT2, nT4, nT7, nT3, hTe, hHpos⟩ :=
    tangent_view F hCR hq hr hR hB4 hB5 h5
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = ⟪x 2 - x 1, T⟫ := ⟨_, rfl⟩
  rw [← hHh] at hHpos
  have hH6 : ⟪x 6 - x 1, T⟫ = Hh := by rw [hHh]; exact hTe.symm
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℝ³, Zs = Hh⁻¹ • T := ⟨_, rfl⟩
  have hHinv : 0 < Hh⁻¹ := inv_pos.2 hHpos
  have s2 : ⟪x 2 - x 1, Zs⟫ = 1 := by
    rw [hZs, real_inner_smul_right, ← hHh]; exact inv_mul_cancel₀ hHpos.ne'
  have s6 : ⟪x 6 - x 1, Zs⟫ = 1 := by
    rw [hZs, real_inner_smul_right, hH6]; exact inv_mul_cancel₀ hHpos.ne'
  have nZ : ∀ u : ℝ³, ⟪u, Zs⟫ = Hh⁻¹ * ⟪u, T⟫ := fun u => by rw [hZs, real_inner_smul_right]
  have m0 : ⟪F.N 0, Zs⟫ < 0 := by rw [nZ]; exact mul_neg_of_pos_of_neg hHinv nT0
  have m1 : ⟪F.N 1, Zs⟫ < 0 := by rw [nZ]; exact mul_neg_of_pos_of_neg hHinv nT1
  have m2 : ⟪F.N 2, Zs⟫ < 0 := by rw [nZ]; exact mul_neg_of_pos_of_neg hHinv nT2
  have m4 : ⟪F.N 4, Zs⟫ < 0 := by rw [nZ]; exact mul_neg_of_pos_of_neg hHinv nT4
  have m7 : 0 < ⟪F.N 7, Zs⟫ := by rw [nZ]; exact mul_pos hHinv nT7
  have m3 : ⟪F.N 3, Zs⟫ = 0 := by rw [nZ, nT3]; ring
  -- the pencil identities for `Zs` and `Z`
  obtain ⟨αs, βs, γs, hZc⟩ := Res236K.exists_cap F Zs
  have hidS := Z_identity x αs βs γs (hZc ▸ s2) (hZc ▸ s6)
  rw [← hZc] at hidS
  have e5 := congrArg (fun v => ⟪F.N 3, v⟫) hid5
  simp only [real_inner_smul_right, inner_add_right] at e5
  have eS := congrArg (fun v => ⟪F.N 3, v⟫) hidS
  simp only [real_inner_smul_right, inner_add_right, m3] at eS
  obtain ⟨hP, hlt, hαs⟩ := n3_alg hM hnV hα5 e5 n3 (by linarith)
  -- heights
  have hzs := z0_id hM.ne' Zs αs hidS
  obtain ⟨hlt0, hle0⟩ := z0_alg hM hDet hz5 hzs hlt hαs
  have hz0 : ⟪x 0 - x 1, Zs⟫ < 1 := by rw [h0eq] at hle0; linarith
  -- depths of `Zs`
  have dS := depth_formula F Zs s2 s6
  have u5 : 1 < ⟪x 5 - x 1, Zs⟫ := by
    rw [dS 5]; exact depth_alg hd hdH5 (lt_of_le_of_lt hZ5 hlt0)
  have u4 : 1 < ⟪x 4 - x 1, Zs⟫ := by
    rw [dS 4]; exact depth_alg ha hdH4 (lt_of_le_of_lt hH hlt0)
  have hxs : ⟪x 3 - x 1, Zs⟫ - ⟪x 0 - x 1, Zs⟫ =
      s * (⟪x 4 - x 1, Zs⟫ - ⟪x 0 - x 1, Zs⟫) + t * (⟪x 5 - x 1, Zs⟫ - ⟪x 0 - x 1, Zs⟫) := by
    have h := congrArg (fun v => ⟪v, Zs⟫) hx3
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at h ⊢
    linarith
  obtain ⟨u3, z34⟩ := z3_alg hs ht hst hz0 u4 u5 hxs
  have n5Z : 0 ≤ ⟪F.N 5, Zs⟫ := by
    rw [hZc, Res236K.inner_cap5]
    exact mul_nonneg_of_nonpos_of_nonpos hαs (F.neg 5 0 (by decide)).le
  have d3 : ⟪F.N 3, -P0_126 x⟫ < 0 := by rw [inner_neg_right]; linarith
  have d5 : 0 < ⟪F.N 5, -P0_126 x⟫ := by
    rw [inner_neg_right, P0_126, Res236K.inner_cap5]
    exact neg_pos.2 (mul_neg_of_pos_of_neg hM (F.neg 5 0 (by decide)))
  refine tangent_closer F Zs (-P0_126 x) m0 m1 m2 m4 m7 m3 n5Z d3 d5 (by rw [s2, s6]) (by rw [s2]; norm_num)
    (by rw [s2]; exact u4) (by rw [s2]; exact u5) (by rw [s2]; exact u3) z34

/-- **(2) The ordered closer**, as stated in the spec: `Z` at `z0 = H5`, `H4 <= H5`. -/
theorem ordered_closer (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB4 : 0 < ⟪F.N 7, x 4 - x 0⟫) (hB5 : 0 < ⟪F.N 7, x 5 - x 0⟫) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : 0 ≤ ⟪F.N 5, Z⟫)
    (n3 : ⟪F.N 3, Z⟫ < 0) (hnV : 0 ≤ ⟪F.N 3, V126 x⟫)
    (hH : (1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4 ≤ (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) :
    Gen.LexAny F :=
  ordered_closer_gen F hCR hq hr hR hB4 hB5 Z hZ0.ge h2 h6 hK3 n3 hnV (hZ0 ▸ hH)

/-- **The leaf `Res236W` from three named remaining cases** (`hB`, `hK3`, `hRem`); everything else is
`A46.closer_neg_n3` (`N3.V126 < 0`) and `ordered_closer_gen` at the height `max (H4, H5)`. -/
theorem res236W_of (B : Wire60.BoxP)
    (hB : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F →
      0 < ⟪F.N 7, x 4 - x 0⟫ ∧ 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hK3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → ∀ Z : ℝ³,
      ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 → ⟪x 2 - x 1, Z⟫ = 1 →
      ⟪x 6 - x 1, Z⟫ = 1 → ⟪F.N 5, Z⟫ < 0 → False)
    (hRem : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → 0 ≤ ⟪F.N 3, V126 x⟫ → ∀ Z : ℝ³,
      ⟪x 0 - x 1, Z⟫ = max ((1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4)
        ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) → ⟪x 2 - x 1, Z⟫ = 1 → ⟪x 6 - x 1, Z⟫ = 1 →
      (⟪F.N 5, Z⟫ < 0 ∨ 0 ≤ ⟪F.N 3, Z⟫) → False) :
    Wire60.Res236W B := by
  intro x F s t hCR hb hq hr hR _ _
  obtain ⟨Z, hZ0, h2, h6⟩ := K3Common.exists_Z F
  by_cases h5 : ⟪F.N 5, Z⟫ < 0
  · exact hK3 x F s t hCR hb hq hr hR Z hZ0 h2 h6 h5
  push Not at h5
  by_cases hV : ⟪F.N 3, V126 x⟫ < 0
  · rcases A46.closer_neg_n3 F hCR hq hr hR Z hZ0 h2 h6 h5 hV with h | h
    · exact hCR.2.1.1.2.2.2.1 h
    · exact hCR.2.1.1.2.1 h
  push Not at hV
  obtain ⟨hB4, hB5⟩ := hB x F s t hCR hb hq hr hR
  obtain ⟨Zm, hZm0, hZm2, hZm6⟩ : ∃ Zm : ℝ³, ⟪x 0 - x 1, Zm⟫ = max ((1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4)
      ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) ∧ ⟪x 2 - x 1, Zm⟫ = 1 ∧ ⟪x 6 - x 1, Zm⟫ = 1 := by
    obtain ⟨Zm, a, b, c⟩ := Res236K.exists_view (det3_e026_ne F)
      (max ((1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4) ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)) 1 1
    exact ⟨Zm, a, b, c⟩
  by_cases hc : 0 ≤ ⟪F.N 5, Zm⟫ ∧ ⟪F.N 3, Zm⟫ < 0
  · exact hCR.2.1.1.2.2.2.1 (ordered_closer_gen F hCR hq hr hR hB4 hB5 Zm (hZm0 ▸ le_max_right _ _)
      hZm2 hZm6 hc.1 hc.2 hV (hZm0 ▸ le_max_left _ _))
  · refine hRem x F s t hCR hb hq hr hR hV Zm hZm0 hZm2 hZm6 ?_
    by_contra hh
    push Not at hh
    exact hc ⟨hh.1, hh.2⟩

end Minimality.A46b
