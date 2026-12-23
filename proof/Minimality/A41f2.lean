module

public import MathlibSubset
public import Minimality.A38
public import Minimality.A41f

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.B17Bridge Minimality.O38Pencil Minimality.A33Rows

namespace Minimality.A41f2

variable {x : Fin 7 → ℝ³}

/-- the full antecedent of `FEndSweep`. -/
def FCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  C2Asm.C2Ctx x F s t ∧ 0 < ⟪F.N 3, C2E9.bE9 x⟫ ∧ C2CrownA.Cell2TieRes x ∧ A38.FEnd x F t

/-! ## the remaining hand-proved items, one small Prop each (Astra A41 sec. 2-3d) -/

/-- sec. 2a (4): Open38, `B* = y.N = b2 - b5 >= 0`. -/
def SwOpen38 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫

/-! ## proved here: the sweep signs (3a) from `d >= 1`, `n7(N) > 0`; the depth facts; the assembly -/

theorem inner_nu (hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0) :
    ⟪x 5 - x 0, x 3 - x 5⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ := by
  rw [show x 3 - x 5 = (x 3 - x 2) + (x 2 - x 5) by abel, inner_add_right, hNP, real_inner_comm]; ring

theorem sweep_depth (F : S0xFac 9 s0x_S24 x) (hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) {h : ℝ} (hh : 0 < h) :
    ⟪x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ < ⟪x 3, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
    ⟪x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ < ⟪x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hnu := inner_nu hNP
  have u0 : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have N0 := inner_F5_pos F
  have c := real_inner_comm (x 5 - x 0) (x 3 - x 5)
  constructor
  · have : 0 < ⟪x 3 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
      rw [inner_aff]; nlinarith only [mul_nonneg hh.le hB, u0, hh, hB, hnu, c]
    rw [inner_sub_left] at this; linarith
  · have : 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
      rw [inner_add_right, real_inner_smul_right]; nlinarith [mul_pos hh N0]
    rw [inner_sub_left] at this; linarith

/-! ## sec. 2: `d >= 1` (`SwD1`), via the A37 closers `ca_cut`, `pview_q1` on the `C2Ctx` data -/

theorem n2P_neg' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ⟪F.N 2, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ < 0 := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hw := w_pos hCR
  have e5 := f_expand F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e5
  have n1 := F.neg 2 1 (by decide)
  have h35 := Minimality.ChainTails3.omega35_gt_one
    (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  have hf' : 0 < oblX6 x 5 := by rw [← (yf_obl F 5).2.2]; exact hf
  have hobl : omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [(yf_obl F 5).1, (yf_obl F 5).2.1, (yf_obl F 5).2.2]; unfold omega5; field_simp
  have hfw : Yf x 5 2 < omega3 x * (Yf x 5 0 + Yf x 5 1 - 1) := by
    rw [← hobl]; nlinarith [mul_lt_mul_of_pos_right h35 hf]
  have hX : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) =
      (-F.f 2 (x 1)) * (Yf x 5 2 - omega3 x * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    rw [F.zero 2 0 (by decide)]; linear_combination (-omega3 x) * e5
  have hneg : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) < 0 := by
    rw [hX]; linarith only [mul_pos (neg_pos.2 n1) (sub_pos.2 hfw), n1, hfw]
  have := neg_of_mul_neg_right hneg hf.le
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  exact this

theorem hN_eq' (F : S0xFac 9 s0x_S24 x) : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
    Yf x 5 2 • (x 6 - x 1) := by
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module

/-- `d >= 1` in the form `n5(N) <= 0`: `i <= k` (`ca_cut`), `z6 <= 0` (`pview_q1`), `z0 = -w z6 >= 0`. -/
theorem d_ge_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 < 1) (hKL : Kc F ≤ Lc F) (hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0) :
    ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := by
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
  have hK : F.f 6 (x 6) ≤ F.f 6 (x 0) := by
    have h6 := c6_pos F
    unfold Kc Lc at hKL
    rw [div_le_div_iff_of_pos_right h6] at hKL
    linarith
  have hl := hl_of_fac F hCR
  have hik : gI x ≤ gK x := by
    by_contra hik; push Not at hik
    have hik' : 0 < ⟪x 2 - x 1, x 6 - x 0⟫ := by
      have := real_inner_comm (x 0 - x 1) (x 2 - x 1)
      rw [e2, inner_sub_right]
      simp only [gI, gK] at hik
      linarith
    exact hnl (Minimality.A34.ca_cut F hO hinj hw hp hr0 hq hwp hx3 hRH hcap hK hl hik')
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
      rw [hr_eq] at this; linarith only [this]
    have b3' : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := b3
    exact hnl (Minimality.A34.pview_q1 F hO hinj hw hp hr1 hx3' (hxY F 5) he1.le hrd hRH hcap hNP' b3' b6 hz6
      (n2P_neg' F hCR) hl)
  -- N.P = 0
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module
  have hNP0 : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
    rw [hRP, real_inner_smul_right] at hNP
    rcases mul_eq_zero.1 hNP with h | h
    · exact absurd h hp.ne'
    · exact h
  have hz0 : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hNP0
    have c1 := real_inner_comm (x 5 - x 0) (x 0 - x 1)
    have c2 := real_inner_comm (x 5 - x 0) (x 6 - x 1)
    nlinarith only [mul_nonneg hw.le (neg_nonneg.2 hz6), hNP0, c1, hw, hz6, c2]
  -- d >= 1
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide)))
  have hd1 : 1 ≤ Yf x 5 0 := by
    by_contra hlt; push Not at hlt
    have ex : ⟪x 0 - x 1, x 5 - x 0⟫ = (Yf x 5 0 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
        Yf x 5 1 * ⟪x 0 - x 1, x 2 - x 1⟫ + Yf x 5 2 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [hN_eq' F]; simp only [inner_add_right, real_inner_smul_right]
    linarith only [mul_neg_of_neg_of_pos (sub_neg.2 hlt) hg, mul_nonneg he.le (neg_nonneg.2 hO.1),
      mul_nonneg hf.le (neg_nonneg.2 hO.2.1), hz0, ex, hlt, hg, he, hf]
  rw [B17.n5_F5_eq F]
  nlinarith only [F.neg 5 0 (by decide), he1, he, hd1]

end Minimality.A41f2
