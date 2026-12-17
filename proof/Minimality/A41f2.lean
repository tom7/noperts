module

public import Minimality.A41f
public import Minimality.A37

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

/-- sec. 2: `d >= 1` in the form `n5(N) <= 0` (from `i <= k`, `z6 <= 0` via A34 `ca_cut`, `pview_q1`). -/
def SwD1 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  ⟪F.N 5, x 5 - x 0⟫ ≤ 0

/-- sec. 2a (3): `n7(N) = e + f - w(d-1) > 0`. -/
def SwN7 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  0 < ⟪F.N 7, x 5 - x 0⟫

/-- sec. 2a (4): Open38, `B* = y.N = b2 - b5 >= 0`. -/
def SwOpen38 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫

/-- sec. 3c: `B* = 0` gives `Orth235`. -/
def SwOrth : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 → A36b.Orth235 x F

/-- sec. 3b (11): `B* > 0` gives `y.u < 0`. -/
def SwYu : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → ⟪x 2 - x 5, x 3 - x 5⟫ < 0

/-- sec. 3d (13): the facet-8 tie input `T.V >= 0` at `y.V = n8(V) = 0`. -/
def SwTie : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), FCtx x F s t →
  ∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫

/-! ## proved here: the sweep signs (3a) from `d >= 1`, `n7(N) > 0`; the depth facts; the assembly -/

theorem sweepSigns_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (ht1 : 1 ≤ t)
    (ha : 1 < Yf x 4 0) (h5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) {h : ℝ} (hh : 0 < h) :
    SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0)) := by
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
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (A38b.mN5 F ha), mul_nonpos_of_nonneg_of_nonpos hc.le h5]
  · rw [key, f4_n3 F, f5_n3 F]; ring
  · rw [inner_add_right, e6, real_inner_smul_right]; nlinarith [mul_pos hh (f5_n6 F)]
  · rw [inner_add_right, real_inner_smul_right]; nlinarith [mul_pos hh h7]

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
      rw [inner_aff]; nlinarith [mul_nonneg hh.le hB]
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
    rw [hX]; nlinarith [mul_pos (neg_pos.2 n1) (sub_pos.2 hfw)]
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
      rw [hr_eq] at this; nlinarith [this]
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
  rw [B17.n5_F5_eq F]
  nlinarith [F.neg 5 0 (by decide)]

theorem swD1 : SwD1 := by
  intro x F s t hC
  obtain ⟨C, -, -, hE⟩ := hC
  obtain ⟨hq1, -, he1, hNP, hK, hL, -⟩ := hE
  exact d_ge_one F C.1 (C.2.2.2.2.2.2.2.1) hq1 he1 (by linarith) hNP

/-- **the reduction of `FEndSweep` to the six named items.** -/
theorem fEndSweep_of (hD : SwD1) (h7 : SwN7) (hO : SwOpen38) (hOr : SwOrth) (hY : SwYu) (hT : SwTie) :
    FEndSweep := by
  intro x F s t C hk hres hE
  have hC : FCtx x F s t := ⟨C, hk, hres, hE⟩
  have hCR := C.1
  have ha : 1 < Yf x 4 0 := C.2.2.2.2.2.2.2.2.1
  have hB := hO x F s t hC
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := hE.2.2.2.1
  rcases hB.lt_or_eq with hpos | h0
  · right
    have hx := Minimality.H24.SAT.inj_of_fac F
    have hN : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
    refine ⟨fun h hh => sweepSigns_of F hCR hE.2.1 ha (hD x F s t hC) (h7 x F s t hC) hh,
      fun h hh => (sweep_depth F hNP hB hh).1, fun h hh => (sweep_depth F hNP hB hh).2,
      hpos, hY x F s t hC hpos, by rw [inner_nu hNP]; exact hB, hN, hT x F s t hC⟩
  · left
    exact hOr x F s t hC h0.symm

/-- **`FEndSweep` modulo five named items** (`SwD1` is proved: `swD1`). -/
theorem fEndSweep_of' (h7 : SwN7) (hO : SwOpen38) (hOr : SwOrth) (hY : SwYu) (hT : SwTie) :
    FEndSweep :=
  fEndSweep_of swD1 h7 hO hOr hY hT

end Minimality.A41f2
