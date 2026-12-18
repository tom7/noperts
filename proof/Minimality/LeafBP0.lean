module

public import Minimality.LeafB

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close Minimality.T24.Corner

variable {x : Fin 7 → ℝ³}

/-- `<N, x v - x 1>` in the frame. -/
theorem inner_coord (F : S0xFac 9 s0x_S24 x) (n : ℝ³) (v : Fin 7) :
    ⟪n, x v - x 1⟫ = oblX0 x v * ⟪n, x 0 - x 1⟫ + oblX2 x v * ⟪n, x 2 - x 1⟫ +
      oblX6 x v * ⟪n, x 6 - x 1⟫ := by
  rw [A66.coord_eq F v]
  simp only [inner_add_right, real_inner_smul_right]

/-- pure algebra of Part 1. -/
theorem part1_alg {a b c d e f u0 uB uC : ℝ} (hu0 : 0 < u0)
    (h4 : (1 - a) * u0 = b * uB + c * uC) (h5 : (1 - d) * u0 = e * uB + f * uC)
    (hU : uB < u0)
    (h2 : f * (a + b - 1) + c * (1 - d - e) < 0) :
    0 < c * e - b * f ∧
      ((1 - a) * f - (1 - d) * c) * u0 = -(c * e - b * f) * uB ∧
      ((1 - d) * b - (1 - a) * e) * u0 = -(c * e - b * f) * uC := by
  have hW : ((1 - a) * f - (1 - d) * c) * u0 = -(c * e - b * f) * uB := by
    linear_combination f * h4 - c * h5
  have hW' : ((1 - d) * b - (1 - a) * e) * u0 = -(c * e - b * f) * uC := by
    linear_combination b * h5 - e * h4
  refine ⟨?_, hW, hW'⟩
  have hk : 0 < (c * e - b * f) * (u0 - uB) := by
    have : (c * e - b * f) * (u0 - uB) =
        (-(f * (a + b - 1) + c * (1 - d - e))) * u0 := by
      linear_combination (-1 : ℝ) * hW
    rw [this]; exact mul_pos (by linarith) hu0
  exact (pos_iff_pos_of_mul_pos hk).2 (by linarith)

theorem part1_facts (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 3, x 0 - x 1⟫ ∧ ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 0 - x 1⟫ ∧
    (1 - oblX0 x 4) * ⟪F.N 3, x 0 - x 1⟫ =
      oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ + oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ ∧
    (1 - oblX0 x 5) * ⟪F.N 3, x 0 - x 1⟫ =
      oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ + oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ ∧
    oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) + oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5) < 0 := by
  have f0 : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have k3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have k2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have i3 : ∀ v, ⟪F.N 3, x v - x 1⟫ = F.f 3 (x v) - F.f 3 (x 1) := fun v => F.inner_sub 3 v 1
  have i2 : ∀ v, ⟪F.N 2, x v - x 1⟫ = F.f 2 (x v) - F.f 2 (x 1) := fun v => F.inner_sub 2 v 1
  have e3 := inner_coord F (F.N 3)
  have e2 := inner_coord F (F.N 2)
  have u0 : ⟪F.N 3, x 0 - x 1⟫ = 0 - F.f 3 (x 1) := by rw [i3 0, F.zero 3 0 (by decide)]
  have uB : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [i3 2, i3 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have h4 := e3 4
  rw [i3 4, F.zero 3 4 (by decide)] at h4
  have h5 := e3 5
  rw [i3 5, F.zero 3 5 (by decide)] at h5
  -- facet 2
  have a0 : ⟪F.N 2, x 0 - x 1⟫ = 0 - F.f 2 (x 1) := by rw [i2 0, F.zero 2 0 (by decide)]
  have a2 : ⟪F.N 2, x 2 - x 1⟫ = 0 - F.f 2 (x 1) := by rw [i2 2, F.zero 2 2 (by decide)]
  have a5 := e2 5
  rw [i2 5, F.zero 2 5 (by decide), a0, a2] at a5
  have a4 := e2 4
  rw [i2 4, a0, a2] at a4
  have a4n := F.neg 2 4 (by decide)
  refine ⟨by linarith, uB, by linear_combination u0 + h4, by linear_combination u0 + h5, ?_⟩
  set nC := ⟪F.N 2, x 6 - x 1⟫
  set kk := F.f 2 (x 1)
  -- a5: -kk = d*(-kk) + e*(-kk) + f*nC ; a4 : f4 - kk = a*(-kk) + b*(-kk) + c*nC
  have key : (-kk) * (oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) + oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5)) =
      oblX6 x 5 * F.f 2 (x 4) := by
    linear_combination oblX6 x 4 * a5 - oblX6 x 5 * a4
  have hneg : oblX6 x 5 * F.f 2 (x 4) < 0 := mul_neg_of_pos_of_neg f0 a4n
  rw [← key] at hneg
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg k2.le hc]


theorem part1_one (F : S0xFac 9 s0x_S24 x) (hW : WW x ≤ 0) : 0 ≤ Uq F ∧ (WW (x ∘ Sym.pi24) ≤ 0 → 0 ≤ Vq F) := by
  obtain ⟨hu0, hU, h4, h5, h2⟩ := part1_facts F
  obtain ⟨hΔ, hWu, hWu'⟩ := part1_alg hu0 h4 h5 hU (by linarith)
  constructor
  · unfold Uq
    apply div_nonneg _ hu0.le
    by_contra hc; push Not at hc
    have : WW x * ⟪F.N 3, x 0 - x 1⟫ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hW hu0.le
    unfold WW at this
    nlinarith [mul_pos hΔ (neg_pos.2 hc)]
  · intro hW'
    unfold Vq
    apply div_nonneg _ hu0.le
    by_contra hc; push Not at hc
    have hW'e : WW (x ∘ Sym.pi24) = (1 - oblX0 x 5) * oblX2 x 4 - (1 - oblX0 x 4) * oblX2 x 5 := by
      simp only [WW, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_4, Sym.pi24_5]
    rw [hW'e] at hW'
    have : ((1 - oblX0 x 5) * oblX2 x 4 - (1 - oblX0 x 4) * oblX2 x 5) * ⟪F.N 3, x 0 - x 1⟫ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hW' hu0.le
    nlinarith [mul_pos hΔ (neg_pos.2 hc)]

theorem part1_proof : Part1_Division := by
  intro x F s t _ hW hW'
  exact ⟨(part1_one F hW).1, (part1_one F hW).2 hW'⟩


open A81 A86 in
/-- Part 0 with the one extra input `r < 1` when `J8 = 0` (A128 (9)); automatic when `J8 > 0`. -/
theorem part0_of_rlt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t)
    (hr1 : 0 < A59.J8 F ∨ oblX6 x 3 < 1) : 0 < A81.etaS x := by
  have hCR := h.cr
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have hpa : oblX0 x 4 < oblX0 x 3 := by
    have hK8' := A61.k8_nonpos F h.j8
    unfold A59.K8 at hK8'
    have hdf := A601.df_ge_one hCR h.q1
    have hpr := (A11.pq_pr_gt hCR h.q1 h.r1).2
    obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
    have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
      obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
    have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
    exact (A85.pureW hs ht h.s1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW h.p1).2
  have hZ := A61.zstar_ge F h.j8 hpa
  have hcross := A61.zstar_cross (x := x) hpa
  have zs0 : 0 < A61.zstar x := by
    rcases hr1 with hJ | hr1
    · have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr') p0.le
      exact lt_of_le_of_lt h0 (A86.zstar_gt_h F hJ hpa)
    · exact lt_of_lt_of_le (div_pos (sub_pos.2 hr1) p0) hZ
  have cr : 0 < oblX6 x 4 - oblX6 x 3 := by rw [← hcross]; exact mul_pos (sub_pos.2 hpa) zs0
  set xs := oblX6 x 5 / A61.zstar x with hxs
  have hxc : xs * (oblX6 x 4 - oblX6 x 3) = oblX6 x 5 * (oblX0 x 3 - oblX0 x 4) := by
    rw [← hcross, hxs]; field_simp
  have hηe := A81.pure_eta (t := t) hp hq3.symm.symm rfl hxc
  have : (etaS x) * (oblX6 x 4 - oblX6 x 3) = (1 - s) * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := hηe
  by_contra hle; push Not at hle
  nlinarith [mul_nonneg (neg_nonneg.2 hle) cr.le, mul_pos (sub_pos.2 h.s1) hW]

/-- Part 0 reduced to `r < 1` on `J8 = 0` (the only missing input). -/
theorem part0_of_rlt_all
    (H : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t →
      0 < A59.J8 F ∨ oblX6 x 3 < 1) : Part0_Eta :=
  fun x F s t h => part0_of_rlt h (H x F s t h)


/-! ### `r < 1` on `PW` (A128 (9)): `P4 = p (w D' - F') > 0` at `r = 1` -/

/-- pure algebra: `w D' - F' > 0` from the cap `F' (X+i) <= (g+i) D'`, the strict A20 comparison and `J > 0`. -/
theorem r1_scalar {g X i j k w p a b c lam : ℝ}
    (hp : 0 < p) (hg : 0 < g) (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hJ : j < X + i) (hl : lam < 1) (ha : a < 1) (hb : 0 < b) (hc : 0 < c)
    (e3 : p * ((g + i) - w * (X + i)) + (1 - lam) * (X + i - j + k) ≤ 0)
    (cap : c * ((X + i) * j + (g + i) * k) ≤ (a + b - 1) * (g * X - i ^ 2)) :
    0 < w * (b * X + (1 - a) * i - c * k) - ((1 - a) * g + b * i + c * j) := by
  have hα : 0 < 1 - a := by linarith
  have hF : 0 < (1 - a) * g + b * i + c * j := by positivity
  have key : 0 ≤ (g + i) * (b * X + (1 - a) * i - c * k) - (X + i) * ((1 - a) * g + b * i + c * j) := by
    have : (g + i) * (b * X + (1 - a) * i - c * k) - (X + i) * ((1 - a) * g + b * i + c * j) =
        (a + b - 1) * (g * X - i ^ 2) - c * ((X + i) * j + (g + i) * k) := by ring
    linarith
  have hXi : 0 < X + i := by linarith
  have hgi : 0 < g + i := by linarith
  have hD : 0 < b * X + (1 - a) * i - c * k := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hgi.le (neg_nonneg.2 h), mul_pos hXi hF]
  have hlt : g + i < w * (X + i) := by
    have h1 : 0 < (1 - lam) * (X + i - j + k) := mul_pos (by linarith) (by linarith)
    have h2 : p * ((g + i) - w * (X + i)) < 0 := by linarith
    have := (mul_neg_iff.1 h2)
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
  by_contra hle; push Not at hle
  nlinarith [mul_pos hD (sub_pos.2 hlt), mul_nonneg hXi.le (neg_nonneg.2 hle)]

open A81 A86 in
theorem pa_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : oblX0 x 4 < oblX0 x 3 := by
  have hCR := h.cr
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have hK8' := A61.k8_nonpos F h.j8
  unfold A59.K8 at hK8'
  have hdf := A601.df_ge_one hCR h.q1
  have hpr := (A11.pq_pr_gt hCR h.q1 h.r1).2
  obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
  have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
    obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
  have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
  exact (A85.pureW hs ht h.s1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW h.p1).2

open A88 Minimality.CoverOB1 Minimality.FootView012 Minimality.FootView012b in
theorem p4_pos_of_r1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hr1 : Yf x 3 2 = 1)
    (ha : oblX0 x 4 < 1) : 0 < Res236K.P4 x := by
  have hO := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hr1' : oblX6 x 3 = 1 := by rw [← Wire60.yr F]; exact hr1
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  have hlam : A20.a20Lam F < 1 := by have := A20.lam_lt_r F ho; linarith
  have e3' : ⟪x 0 - x 2, A20.a20View F⟫ ≤ 0 := by
    rw [inner_sub_left]; exact sub_nonpos.2 (not_lt.1 e3)
  have Tt := M4.type24OfFac F
  have y3 := TailK1aClose.yf_obl F 3
  have y4 := TailK1aClose.yf_obl F 4
  have hp : 0 < Yf x 3 0 := by rw [y3.1]; exact Tt.X0_pos (v := 3) (by decide)
  have hb : 0 < Yf x 4 1 := by rw [y4.2.1]; exact Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < Yf x 4 2 := by rw [y4.2.2]; exact Tt.X6_pos (v := 4) (by decide)
  have ha' : Yf x 4 0 < 1 := by rw [y4.1]; exact ha
  have e3w : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [y3.1, y3.2.1, y3.2.2]; linarith [Tt.eq3]
  have hq1 : Yf x 3 1 = Yf x 3 0 * omega3 x := by linarith
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  obtain ⟨b11, b00, b01, b02, b12⟩ := A46.a46_gram F hO
  have gs := A46b.gram_strict F hCR hq hr
  -- cap for vertex 4
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have P := (A8.pkg2 hCR hr).2.1
  rw [h012_eq F hM22] at P
  have hMp : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by nlinarith [hM, neg_sq (Gm x 0 1)]
  have cap : Yf x 4 2 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) ≤
      (Yf x 4 0 + Yf x 4 1 - 1) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
    have hμ : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
      rw [mu012_eq, div_mul_cancel₀ _ hMp.ne']
    have h1 : Yf x 4 2 * mu012 x ≤ Yf x 4 0 + Yf x 4 1 - 1 := by linarith
    rw [← hμ]; nlinarith [mul_le_mul_of_nonneg_right h1 hMp.le]
  -- vectors
  set A := x 0 - x 1 with hA
  set B := x 2 - x 1 with hB
  set C := x 6 - x 1 with hC
  have hu : x 3 - x 6 = Yf x 3 0 • A + Yf x 3 1 • B + (0 : ℝ) • C := by
    rw [u_eq F, hr1]; simp only [sub_self]; rw [hA, hB, hC]
  have hU : A20.a20View F = Yf x 3 0 • A + (Yf x 3 1 + (A20.a20Lam F - 1)) • B +
      (1 - A20.a20Lam F) • C := by
    have : A20.a20View F = (x 3 - x 6) + (A20.a20Lam F - 1) • (x 2 - x 6) := by
      unfold A20.a20View; module
    rw [this, hu, show x 2 - x 6 = B - C by rw [hB, hC]; abel]; module
  have hm : x 4 - x 0 = (Yf x 4 0 - 1) • A + Yf x 4 1 • B + Yf x 4 2 • C := m4_eq F
  have hAB : x 0 - x 2 = (1 : ℝ) • A + (-1 : ℝ) • B + (0 : ℝ) • C := by rw [hA, hB]; module
  have eE : ⟪x 0 - x 2, A20.a20View F⟫ = 0 +
      (Yf x 3 0 * (Gm x 0 0 + -Gm x 0 1 - omega3 x * (Gm x 1 1 + -Gm x 0 1)) +
        (1 - A20.a20Lam F) * (Gm x 1 1 + -Gm x 0 1 - (-Gm x 0 2) + (-Gm x 1 2))) := by
    rw [hAB, hU, a88_ip3, ← g00, ← g01, ← g02, ← g11, ← g12, ← g22, hq1]; ring
  have eP : Res236K.P4 x = Yf x 3 0 *
      (omega3 x * (Yf x 4 1 * Gm x 1 1 + (1 - Yf x 4 0) * (-Gm x 0 1) - Yf x 4 2 * (-Gm x 1 2)) -
        ((1 - Yf x 4 0) * Gm x 0 0 + Yf x 4 1 * (-Gm x 0 1) + Yf x 4 2 * (-Gm x 0 2))) := by
    unfold Res236K.P4
    rw [hm, hu, a88_ip3, ← g00, ← g01, ← g02, ← g11, ← g12, ← g22, hq1]; ring
  have key := r1_scalar (w := omega3 x) (p := Yf x 3 0) (g := Gm x 0 0) (X := Gm x 1 1)
    (i := -Gm x 0 1) (j := -Gm x 0 2) (k := -Gm x 1 2) (lam := A20.a20Lam F)
    (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) hp b00 b11 (by linarith) (by linarith) (by linarith) gs.1 hlam ha' hb hc
    (by linarith [e3', eE]) (by linarith [cap])
  rw [eP]; exact mul_pos hp key

theorem r_lt_one_PW {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : oblX6 x 3 < 1 := by
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  by_contra hn
  have hr1' : oblX6 x 3 = 1 := le_antisymm hr' (not_lt.1 hn)
  have hr1 : Yf x 3 2 = 1 := by rw [Wire60.yr F]; exact hr1'
  have ha : oblX0 x 4 < 1 := lt_trans (pa_lt h) h.p1
  have := p4_pos_of_r1 F h.cr h.q1 h.r1 h.res hr1 ha
  linarith [h.p4]

theorem part0_proof : Part0_Eta :=
  fun _ _ _ _ h => part0_of_rlt h (Or.inr (r_lt_one_PW h))

end Minimality.LeafB
