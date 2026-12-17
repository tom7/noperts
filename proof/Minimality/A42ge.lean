module

public import Minimality.A41f2
public import Minimality.A41j

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j

namespace Minimality.A42ge

variable {x : Fin 7 → ℝ³}

/-! ## linear algebra -/

open Matrix in
theorem perp_basis_zero {a b u W : ℝ³} (hdet : det3 a b u ≠ 0)
    (ha : ⟪W, a⟫ = 0) (hb : ⟪W, b⟫ = 0) (hu : ⟪W, u⟫ = 0) : W = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a.ofLp, b.ofLp, u.ofLp]
  have hMdet : M.det ≠ 0 := by
    have heq : M.det = det3 a b u := by
      simp only [M, det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq]; exact hdet
  have hmul : M *ᵥ W.ofLp = 0 := by
    ext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using ha
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hb
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hu
  have hW0 : W.ofLp = 0 := by
    have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
    calc W.ofLp = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ W.ofLp := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ W.ofLp := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ W.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  ext i; exact congrFun hW0 i

/-! ## the context of the generalized sweep -/

/-- facet-5 values: `n5 (x_v - x1) = Yf_v0 * f5(x0)`. -/
theorem n5_Y (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪F.N 5, x v - x 1⟫ = Yf x v 0 * F.f 5 (x 0) := by
  rw [hxY F v]
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

theorem n5_u (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_right, n5_Y F 3, n5_Y F 5]; ring

theorem n5_N (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 5 - x 0⟫ = (Yf x 5 0 - 1) * F.f 5 (x 0) := n5_F5_eq F

/-- The context of the generalized `p >= d` sweep (Astra A42 sec. 2): facts, `Open38`, `q = 1`,
`t >= 1`, `N.P = 0` (i.e. `b3 = b2`), `d >= 1` (`n5(N) <= 0`), `d <= p` (`n5(u) <= 0`), `(p,d) != (1,1)`. -/
structure PgCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hF : H38Facts x F s t
  hO : Open38 x
  hq1 : Yf x 3 1 = 1
  ht1 : 1 ≤ t
  hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0
  hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0
  hu5 : ⟪F.N 5, x 3 - x 5⟫ ≤ 0
  hstr : ⟪F.N 5, x 3 - x 5⟫ < 0 ∨ ⟪F.N 5, x 5 - x 0⟫ < 0

/-! ## the three hand items (Astra A42 sec. 2b, 2c) -/

/-- sec. 2c: `B* = y.N = 0` gives `Orth235`. -/
def PgOrth : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 → Orth235 x F

/-- sec. 2b: `B* > 0` gives `y.u < 0`. -/
def PgYu : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → ⟪x 2 - x 5, x 3 - x 5⟫ < 0

/-- sec. 2c, rim 043625: the facet-8 tie input `T.V >= 0` at `y.V = n8(V) = 0`. -/
def PgTie : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫

/-! ## sweep signs without `a > 1` -/

theorem sweepSigns_pge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {h : ℝ} (hh : 0 < h) :
    SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0)) := by
  have hCR := h38_dom C.hF
  have ht1 := C.ht1
  have h7 := h38_h7 C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have key : ∀ n : ℝ³, ⟪n, (x 3 - x 5) + h • (x 5 - x 0)⟫ =
      s * ⟪n, x 4 - x 0⟫ + (t - 1 + h) * ⟪n, x 5 - x 0⟫ := by
    intro n
    rw [hu]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have hc : 0 < t - 1 + h := by linarith
  have N0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have N1 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have e6 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e7 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (A38b.mN0 F), mul_neg_of_pos_of_neg hc N0]
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (A38b.mN1 F), mul_neg_of_pos_of_neg hc N1]
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (f4_n2 F), f5_n2 F]
  · rw [key, A38b.mN4 F]; nlinarith [mul_neg_of_pos_of_neg hc (f5_n4 F)]
  · rw [inner_aff]
    rcases C.hstr with h1 | h1
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le C.hN5]
    · nlinarith [mul_neg_of_pos_of_neg hh h1, C.hu5]
  · rw [key, f4_n3 F, f5_n3 F]; ring
  · rw [inner_add_right, e6, real_inner_smul_right]; nlinarith [mul_pos hh (f5_n6 F)]
  · rw [inner_add_right, real_inner_smul_right]; nlinarith [mul_pos hh h7]

/-! ## the sweep facts from the three items -/

theorem sweepFacts_pge (hY : PgYu) (hT : PgTie) (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) : SweepFacts x F := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := hpos.le
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hN : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  refine ⟨fun h hh => sweepSigns_pge F C hh, fun h hh => (sweep_depth F C.hNP hB hh).1,
    fun h hh => (sweep_depth F C.hNP hB hh).2, hpos, hY x F s t C hpos,
    by rw [inner_nu C.hNP]; exact hB, hN, hT x F s t C⟩

/-- the endpoint `Z* = u + h* N` with its witness `h*` (A41f `sweep_endpoint` retaining the formula). -/
theorem sweep_endpoint_h (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hS : SweepFacts x F) :
    ∃ h : ℝ, 0 < h ∧ 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      ⟪F.N 3, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ ≤ 0 ∧ 0 ≤ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      (⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∨ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0) := by
  obtain ⟨hsg, hd53, hd05, hB, hyu, hNu, hN, htie⟩ := hS
  set u := x 3 - x 5 with hu
  set N := x 5 - x 0 with hNdef
  set y := x 2 - x 5 with hy
  obtain ⟨h0, hn8, hD, hT, hor⟩ := endpoint_real ⟪y, u⟫ ⟪y, N⟫ ⟪F.N 8, u⟫ ⟪F.N 8, N⟫ ⟪x 4 - x 6, u⟫
    ⟪x 4 - x 6, N⟫ ⟪x 2 - x 6, u⟫ ⟪x 2 - x 6, N⟫ hB hyu
    (fun h hh hy' => by
      have hyV : ⟪y, u + h • N⟫ < 0 := by rw [inner_aff]; linarith
      have := rule8 F hL _ (hsg h hh) hyV (hd53 h hh)
      simp only [inner_aff] at this; exact this)
    (fun h hh hy' h8 => by
      have hyV : 0 < ⟪y, u + h • N⟫ := by rw [inner_aff]; linarith
      have h8' : 0 < ⟪F.N 8, u + h • N⟫ := by rw [inner_aff]; linarith
      have := rule9 F hL _ (hsg h hh) hyV h8' (hd05 h hh)
      simp only [inner_aff] at this; exact this)
    (fun he => by
      have := htie (-⟪y, u⟫ / ⟪y, N⟫) (div_pos (by linarith) hB) (by
        have : ⟪y, N⟫ * (-⟪y, u⟫ / ⟪y, N⟫) = -⟪y, u⟫ := by field_simp
        rw [inner_aff]; linarith) (by rw [inner_aff]; exact he)
      rw [inner_aff] at this; exact this)
  set hs := -⟪y, u⟫ / ⟪y, N⟫ with hhs
  refine ⟨hs, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_aff]
    have hNN := real_inner_self_pos.2 hN
    nlinarith [mul_pos hNN h0]
  · exact (hsg hs h0).2.2.2.2.2.1
  · have : ⟪y, N⟫ * hs = -⟪y, u⟫ := by rw [hhs]; field_simp
    rw [inner_aff]; linarith
  · rw [inner_aff]; exact hT
  · rw [inner_aff]; exact hD
  · rw [inner_aff]; exact hn8
  · simp only [inner_aff]; exact hor

/-! ## `Z* = rho Z(H)` and `F6(H) > 0` -/

theorem Hh_mul_d (F : S0xFac 9 s0x_S24 x) : Yf x 5 0 * Hh x = 1 - Yf x 5 1 - Yf x 5 2 := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  unfold Hh; field_simp

/-! ## `d >= 1` and `N.P = 0` at `q = 1` (A41f2 `d_ge_one` without the `Kc <= Lc` / `i <= k` hypotheses, which it never needed once `N.P = 0` is derived) -/

theorem d_ge_one_pge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 < 1) :
    ⟪F.N 5, x 5 - x 0⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hq : Yf x 3 1 ≤ 1 := hq1.le
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hwp := w_mul_p F
  have hr0 : 0 < Yf x 3 2 := by linarith
  have hx3 := hxY F 3
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR hr
  obtain ⟨hmr, hNP'⟩ := mirror_rows hCR hq
  obtain ⟨b3, b6⟩ := Minimality.A33Rows.rows hCR hr
  have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1
  have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    rw [e3, e4]; linarith
  have hl := hl_of_fac F hCR
  -- z6 <= 0
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  have hz6 : ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 := by
    by_contra hz6; push Not at hz6
    have hr1 : 1 < omega3 x * Yf x 3 0 := by rw [← hr_eq]; exact hr
    have hx3' : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
        (omega3 x * Yf x 3 0) • (x 6 - x 1) := by
      rw [hxY F 3, hq1, hr_eq]
    have hrd : Yf x 3 0 * Yf x 5 2 < omega3 x * Yf x 3 0 * Yf x 5 0 := by
      have := A38.rd_pf_yf' F
      rw [hr_eq] at this; nlinarith [this]
    have b3' : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := b3
    exact hnl (Minimality.A34.pview_q1 F hO hinj hw hp hr1 hx3' (hxY F 5) he1.le hrd hRH hcap hNP' b3' b6 hz6
      (n2P_neg' F hCR) hl)
  -- N.P = 0
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module
  have hle : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 := by
    have c := real_inner_comm (x 5 - x 0) (x 3 - x 2)
    have e : ⟪x 3 - x 2, x 5 - x 0⟫ = ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hge : 0 ≤ ⟪x 5 - x 0, x 3 - x 2⟫ := by
    rw [hRP, real_inner_smul_right]; exact mul_nonneg hp.le hNP'
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := le_antisymm hle hge
  have hNP0 : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
    rw [hRP, real_inner_smul_right] at hNP
    rcases mul_eq_zero.1 hNP with h | h
    · exact absurd h hp.ne'
    · exact h
  have hz0 : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hNP0
    have c1 := real_inner_comm (x 5 - x 0) (x 0 - x 1)
    have c2 := real_inner_comm (x 5 - x 0) (x 6 - x 1)
    nlinarith [mul_nonneg hw.le (neg_nonneg.2 hz6)]
  -- d >= 1
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide)))
  have hd1 : 1 ≤ Yf x 5 0 := by
    by_contra hlt; push Not at hlt
    have ex : ⟪x 0 - x 1, x 5 - x 0⟫ = (Yf x 5 0 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
        Yf x 5 1 * ⟪x 0 - x 1, x 2 - x 1⟫ + Yf x 5 2 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [hN_eq' F]; simp only [inner_add_right, real_inner_smul_right]
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hlt) hg, mul_nonneg he.le (neg_nonneg.2 hO.1),
      mul_nonneg hf.le (neg_nonneg.2 hO.2.1)]
  refine ⟨?_, hNP⟩
  rw [B17.n5_F5_eq F]
  nlinarith [F.neg 5 0 (by decide)]


/-- `N . Z(H) = 1 - H`. -/
theorem N_Zv_H (F : S0xFac 9 s0x_S24 x) : ⟪x 5 - x 0, Zv x (Hh x)⟫ = 1 - Hh x := by
  rw [zdiff (x := x) (Hh x) 5 0, zdepth F (Hh x) 5, zA F]
  linarith [Hh_mul_d F]

theorem Hh_mul_d' (F : S0xFac 9 s0x_S24 x) : Yf x 5 0 * Hh x = 1 - Yf x 5 1 - Yf x 5 2 := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  unfold Hh; field_simp

/-- a vector with `y.Z = T.Z = 0`, `N.Z > 0` is a positive multiple of `Z(H)`. -/
theorem zstar_pos (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (hy : ⟪x 2 - x 5, Z⟫ = 0) (hT : ⟪x 2 - x 6, Z⟫ = 0)
    (hN : 0 < ⟪x 5 - x 0, Z⟫) (hH : Hh x < 1) : ∃ ρ : ℝ, 0 < ρ ∧ Z = ρ • Zv x (Hh x) := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have sub : ∀ a b : Fin 7, ⟪x a - x b, Z⟫ = ⟪x a - x 1, Z⟫ - ⟪x b - x 1, Z⟫ := fun a b => by
    rw [← inner_sub_left]; congr 1; abel
  have s5 : ⟪x 5 - x 1, Z⟫ = ⟪x 2 - x 1, Z⟫ := by have := sub 2 5; linarith
  have s6 : ⟪x 6 - x 1, Z⟫ = ⟪x 2 - x 1, Z⟫ := by have := sub 2 6; linarith
  have e5 : ⟪x 5 - x 1, Z⟫ = Yf x 5 0 * ⟪x 0 - x 1, Z⟫ + Yf x 5 1 * ⟪x 2 - x 1, Z⟫ + Yf x 5 2 * ⟪x 6 - x 1, Z⟫ := by
    rw [hxY F 5, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  set ρ := ⟪x 2 - x 1, Z⟫ with hρ
  have z0 : ⟪x 0 - x 1, Z⟫ = ρ * Hh x := by
    have hm := Hh_mul_d' F
    have : Yf x 5 0 * (⟪x 0 - x 1, Z⟫ - ρ * Hh x) = 0 := by
      rw [s6, s5] at e5; linear_combination (-1 : ℝ) * e5 - ρ * hm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hd.ne'
    · linarith
  have hW : Z - ρ • Zv x (Hh x) = 0 := by
    refine perp_basis_zero (det3_e026_ne F) ?_ ?_ ?_
    · rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x 0 - x 1) Z, real_inner_comm (x 0 - x 1) (Zv x (Hh x)), zA F, z0]; ring
    · rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x 2 - x 1) Z, real_inner_comm (x 2 - x 1) (Zv x (Hh x)), zB F]; ring
    · rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x 6 - x 1) Z, real_inner_comm (x 6 - x 1) (Zv x (Hh x)), zC F, s6]; ring
  have hZ : Z = ρ • Zv x (Hh x) := sub_eq_zero.1 hW
  refine ⟨ρ, ?_, hZ⟩
  rw [hZ, real_inner_smul_right, N_Zv_H F] at hN
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (sub_pos.2 hH).le]

/-- `F6(H) > 0` from the sweep endpoint `Z = u + h N`, `h > 0`, `y.Z = T.Z = 0`, `N.Z > 0`. -/
theorem f6_pos_of_endpoint (F : S0xFac 9 s0x_S24 x) {h : ℝ} (hh : 0 < h) (hH : Hh x < 1)
    (hy : ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0) (hT : ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0)
    (hN : 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫) : 0 < Fv F 6 (Hh x) := by
  obtain ⟨ρ, hρ, hZ⟩ := zstar_pos F hy hT hN hH
  have e6 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have h6 : ⟪F.N 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = h * ⟪F.N 6, x 5 - x 0⟫ := by
    rw [inner_add_right, e6, real_inner_smul_right]; ring
  have hpos : 0 < ⟪F.N 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    rw [h6]; exact mul_pos hh (f5_n6 F)
  rw [hZ, real_inner_smul_right] at hpos
  have : Fv F 6 (Hh x) = ⟪F.N 6, Zv x (Hh x)⟫ := rfl
  rw [← this] at hpos
  exact pos_of_mul_pos_right hpos hρ.le

/-- `Orth235` gives `F6(H) > 0`. -/
theorem f6_pos_of_orth (F : S0xFac 9 s0x_S24 x) (hH : Hh x < 1) (hO : Orth235 x F) : 0 < Fv F 6 (Hh x) := by
  obtain ⟨-, -, -, ⟨c, hc, hN⟩, -⟩ := hO
  have h1 := N_Zv_H F
  rw [hN, real_inner_smul_left] at h1
  have : Fv F 6 (Hh x) = ⟪F.N 6, Zv x (Hh x)⟫ := rfl
  rw [← this] at h1
  have : 0 < c * Fv F 6 (Hh x) := by rw [h1]; linarith
  exact pos_of_mul_pos_right this hc.le


/-! ## (1) `RedC2` closes outright -/

theorem pgCtx_of_redC2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hC : RedC2 x F) : PgCtx x F s t := by
  have hCR := h38_dom hF
  have hr := h38_hr hF
  have hq1 : Yf x 3 1 = 1 := hC.1.1
  have he1 : Yf x 5 1 < 1 := hC.1.2.1
  have hpd : Yf x 5 0 < Yf x 3 0 := hC.2.2
  obtain ⟨hn5, hNP⟩ := d_ge_one_pge F hCR hr hq1 he1
  have hf5 := F.neg 5 0 (by decide)
  have hu : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    rw [n5_u F]; exact mul_neg_of_pos_of_neg (sub_pos.2 hpd) hf5
  have ht1 : 1 ≤ t := by
    have a3 := (yf_obl F 3).2.1
    have b3 := (yf_obl F 5).2.1
    have c3 := (yf_obl F 3).1
    have c5 := (yf_obl F 5).1
    rcases open38_a33_h F hF hO with h | h | h | h | h
    · exact h.le
    · exact h.1.ge
    · obtain ⟨-, -, -, h2⟩ := h; linarith
    · obtain ⟨-, -, h1, -⟩ := h; linarith
    · obtain ⟨-, -, h1, -⟩ := h; linarith
  exact ⟨hF, hO, hq1, ht1, hNP, hn5, hu.le, Or.inl hu⟩

/-- The sweep part of the `p >= d` reduction: on `PgCtx` the three hand items give
`Orth235 ∨ Copl2456 ∨ Perp34_256`. -/
theorem pge_sweep (hOr : PgOrth) (hY : PgYu) (hT : PgTie) (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (C : PgCtx x F s t) : Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := C.hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · right
    have hS := sweepFacts_pge hY hT F C hpos
    obtain ⟨Z, hZ, h3, hy, hT', -, -, hor⟩ := sweep_endpoint F (h38_hnl C.hF) hS
    exact strata_of_Z F hZ h3 hy hT' hor
  · exact Or.inl (hOr x F s t C h0.symm)

/-- **(1)** `RedC2` closes outright (Astra A42 sec. 2d), modulo the three hand items. -/
theorem redC2_false (hOr : PgOrth) (hY : PgYu) (hT : PgTie) (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hF : H38Facts x F s t) (hO : Open38 x) (hC : RedC2 x F) : False := by
  have C := pgCtx_of_redC2 F hF hO hC
  have hH := Hh_lt_one_h F hF
  have hF6 : Fv F 6 (Hh x) ≤ 0 := hC.1.2.2.2.2
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · have hS := sweepFacts_pge hY hT F C hpos
    obtain ⟨h, hh, hN, -, hy, hT', -, -, -⟩ := sweep_endpoint_h F (h38_hnl hF) hS
    have := f6_pos_of_endpoint F hh hH hy hT' hN
    linarith
  · have := f6_pos_of_orth F hH (hOr x F s t C h0.symm)
    linarith

/-! ## (2) the `p >= d` part of `H38Res4` -/

/-- Astra A42 sec. 1-2 context: `H38Res4` with `d <= p`, `(p,d) != (1,1)` gives `PgCtx`
(`q = 1`, `t >= 1`, `b3 = b2`, `d >= 1`; (1), (2) of the note).  Proved for `RedC2` above. -/
def PgCtxOf : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t →
  Yf x 5 0 ≤ Yf x 3 0 → ¬ (Yf x 3 0 = 1 ∧ Yf x 5 0 = 1) → PgCtx x F s t

/-- Astra A42 sec. 2a: the simultaneous coordinate tie `p = d = 1`. -/
def Pg2a : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t →
  Yf x 3 0 = 1 → Yf x 5 0 = 1 → Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x

/-- **(2)** the `p >= d` part of `H38Res4` gives `Orth235 ∨ Copl2456 ∨ Perp34_256`, modulo the named items
(`PgCtxOf`, `Pg2a`, `PgOrth`, `PgYu`, `PgTie`).  The strict refinements (`p > d`, `R5 < 1`, `F6(H) > 0` on the
last two) are not proved here. -/
theorem h38Res4_pge (hC : PgCtxOf) (h2a : Pg2a) (hOr : PgOrth) (hY : PgYu) (hT : PgTie)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t) (hpd : Yf x 5 0 ≤ Yf x 3 0) :
    Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x := by
  by_cases h11 : Yf x 3 0 = 1 ∧ Yf x 5 0 = 1
  · exact h2a x F s t h h11.1 h11.2
  · exact pge_sweep hOr hY hT F (hC x F s t h hpd h11)

end Minimality.A42ge
