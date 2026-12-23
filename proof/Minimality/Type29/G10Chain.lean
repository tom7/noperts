module

public import Minimality.Type29.G10Defs

@[expose] public section

set_option autoImplicit false

namespace G10.P_S1
open G10 G10.Par

variable {P : Par}

section raw
private theorem rYQP (H : Hyp P) : (1 + P.f - P.J) * P.w ≤ (P.l + P.r) * P.M := by
  have := H.hYQP
  simp [Par.gram, Par.Yv, Par.Pv, Par.Qv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

private theorem rXQ (H : Hyp P) : P.r * (P.l + P.r) * P.N ≤
    (P.r * (1 + P.f - P.J) - (P.l + P.r) * P.J) * P.x + P.J * (1 + P.f - P.J) := by
  have := H.hXQ
  simp [Par.gram, Par.Yv, Par.Xv, Par.Qv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

private theorem rOYP (H : Hyp P) : P.h * P.M + P.δ * P.w ≤ P.h * P.L := by
  have := H.hOYP
  simp [Par.gram, Par.Ov, Par.Yv, Par.Pv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

private theorem rZV (H : Hyp P) : -P.l * P.N + (P.l - 1) * P.M + P.L + P.l * P.x * (P.x - P.w)
    + P.w * (P.x - P.w) ≤ 0 := by
  have := H.hZV
  simp [Par.gram, Par.Zv, Par.Vv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

private theorem rZY (H : Hyp P) : P.a * (P.l * P.x + P.w - P.f) ≤ P.b := by
  have := H.haZ
  simp [Par.gram, Par.Zv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

private theorem psd1 (H : Hyp P) (s u t : ℝ) : 0 ≤ P.N * s ^ 2 + 2 * s * u * P.M + u ^ 2 * P.L
    + 2 * s * t * P.x + 2 * u * t * P.w + t ^ 2 := by
  have := H.psd ![s, u, t]
  simp [Par.gram, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith
end raw

private theorem J_pos (H : Hyp P) : 0 < P.J := by
  have hq : 0 < P.q := by
    unfold Par.q Par.m; nlinarith only [H.hg1, H.hl0]
  have := H.hqJ
  have := mul_pos H.hr0 H.hf0
  by_contra hJ
  push Not at hJ
  nlinarith

private theorem x_pos (H : Hyp P) : 0 < P.x := by
  have := J_pos H
  have := H.hQZ; have := H.hwx; have := H.hr1; have := H.hr0
  by_contra hx; push Not at hx
  nlinarith

private theorem w_pos (H : Hyp P) : 0 < P.w := by
  have := J_pos H; have := x_pos H
  have := H.hQZ; have := H.hr0
  nlinarith

private theorem zeta_ge1 (H : Hyp P) : 1 ≤ P.zeta := by
  unfold Par.zeta
  rw [le_div_iff₀ (w_pos H)]; linarith [H.hwx]

private theorem B0_pos (H : Hyp P) : 0 < P.B0 := by
  have hb := H.hb0
  have h1 : 0 < P.h * P.f / P.l := by have := H.hh0; have := H.hf0; have := H.hl0; positivity
  unfold Par.b at hb
  unfold Par.B0
  linarith [H.hf0]

private theorem lm_k (H : Hyp P) : P.l < P.m ∧ P.m < P.k ∧ 0 < P.D ∧ P.D < P.k := by
  have hd := H.hd0
  have hg := H.hg1; have hl := H.hl0
  unfold Par.d at hd
  unfold Par.D Par.d Par.m at *
  refine ⟨by nlinarith only [hg, hl, hd], by linarith, ?_, ?_⟩ <;> nlinarith only [hg, hl, hd]

private theorem G_eq (H : Hyp P) : P.G = P.l * (P.c * (1 - P.h) - P.a * P.n) := by
  have hl := H.hl0
  unfold Par.G Par.c Par.a Par.n Par.m Par.S
  field_simp
  ring

private theorem G_pos (H : Hyp P) : 0 < P.G := by
  rw [G_eq H]; exact mul_pos H.hl0 H.hden

private theorem G_id (H : Hyp P) : (1 - P.d) * (P.k - P.h) = P.n * P.D + P.G := by
  unfold Par.G Par.D Par.n Par.d Par.m
  ring

private theorem J_lt (H : Hyp P) : P.J < 1 + P.f := by
  have h1 := H.ht1
  unfold Par.t at h1
  have : 0 < P.r * P.f / P.l := by have := H.hr0; have := H.hf0; have := H.hl0; positivity
  linarith [H.hf0]

private theorem M_lb (H : Hyp P) : (1 + P.f - P.J) * P.w ≤ (P.l + P.r) * P.M := rYQP H

private theorem M_pos (H : Hyp P) : 0 < P.M := by
  have h1 := rYQP H
  have h2 : 0 < (1 + P.f - P.J) * P.w := mul_pos (by linarith [J_lt H]) (w_pos H)
  have := H.hl0; have := H.hr0
  by_contra hM; push Not at hM
  nlinarith

private theorem N_ub (H : Hyp P) : (P.l + P.r) * P.r * P.N ≤ (1 + P.f - P.J) * P.w := by
  have h1 := rXQ H
  have := H.hQZ
  have hx := x_pos H; have hJ := J_pos H; have hl := H.hl0; have hr := H.hr0
  have hc : 0 < 1 + P.f - P.J := by linarith [J_lt H]
  nlinarith only [mul_pos hc hx, mul_pos hJ hx, mul_nonneg hc.le (sub_nonneg.2 H.hQZ), h1, hc, hl,
    hJ, hx, hr]

private theorem r_le_y (H : Hyp P) : P.r ≤ P.y := by
  unfold Par.y
  rw [le_div_iff₀ H.hN0]
  have h1 := N_ub H; have h2 := M_lb H
  have hl := H.hl0; have hr := H.hr0
  have : (P.l + P.r) * (P.r * P.N) ≤ (P.l + P.r) * P.M := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

private theorem transv_pos (H : Hyp P) : 0 < P.Np ∧ 0 < P.Mp ∧ P.p * P.zeta < 1 := by
  have hx := x_pos H; have hw := w_pos H; have hJ := J_pos H
  have hl := H.hl0; have hr := H.hr0
  have h1 := rXQ H; have h2 := rYQP H; have h3 := rZY H; have hQZ := H.hQZ
  have hc : 0 < 1 + P.f - P.J := by linarith [J_lt H]
  -- 1 - Q.Y > 0
  have ha : 0 < P.a := by
    unfold Par.a; have := H.hh0; unfold Par.S; positivity
  have hba := H.hba
  have hQY : 0 < 1 + P.f - P.J - (P.l + P.r) * P.x := by
    have : P.a * (P.l * P.x + P.w - P.f) < P.a * 1 := by linarith
    have h4 : P.l * P.x + P.w - P.f < 1 := lt_of_mul_lt_mul_left this ha.le
    linarith
  have hMp : 0 < P.Mp := by
    unfold Par.Mp
    have : 0 < P.w * (1 + P.f - P.J - (P.l + P.r) * P.x) := mul_pos hw hQY
    nlinarith only [h2, this, hl, hr]
  have hLp : 0 ≤ P.Lp := by
    have := psd1 H 0 1 (-P.w)
    unfold Par.Lp; linarith
  have hNp : 0 < P.Np := by
    have hc1 : 0 < P.Lp + 1 := by linarith
    have := psd1 H 1 (-(P.Mp / (P.Lp + 1))) (-P.x + P.w * (P.Mp / (P.Lp + 1)))
    set t := P.Mp / (P.Lp + 1) with ht
    have htc : t * (P.Lp + 1) = P.Mp := by rw [ht]; field_simp
    have ht0 : 0 < t := div_pos hMp hc1
    unfold Par.Np
    unfold Par.Mp Par.Lp at *
    nlinarith only [mul_pos ht0 ht0, mul_pos ht0 hMp, this, ht0, hMp, hLp, htc]
  refine ⟨hNp, hMp, ?_⟩
  unfold Par.p Par.zeta
  unfold Par.Mp at hMp
  have hM := M_pos H
  rw [show P.w ^ 2 / P.M * (P.x / P.w) = P.w * P.x / P.M by field_simp]
  rw [div_lt_one hM]; linarith

private theorem alpha_up (H : Hyp P) :
    P.alpha ≤ P.l * P.B1 - P.eta * P.p * (1 + P.l * P.zeta) := by
  have hM := M_pos H; have hw := w_pos H
  have h := rZV H
  unfold Par.alpha Par.B1 Par.j Par.eta Par.p Par.zeta
  have e : P.l * (P.N / P.M - 1) - (P.x / P.w - 1) * (P.w ^ 2 / P.M) * (1 + P.l * (P.x / P.w))
      - (P.L / P.M - 1) = (P.l * P.N - P.l * P.M - P.L + P.M - P.l * P.x * (P.x - P.w)
        - P.w * (P.x - P.w)) / P.M := by
    field_simp; ring
  rw [← sub_nonneg, e]
  apply div_nonneg _ hM.le
  linarith

theorem alpha_pos (H : Hyp P) : 0 < P.alpha := by
  have hM := M_pos H; have hw := w_pos H; have hh := H.hh0; have hd := H.hδ0
  have h := rOYP H
  unfold Par.alpha
  have : 0 < P.L - P.M := by nlinarith only [mul_pos hd hw, h, hd, hw, hh]
  have : 0 < (P.L - P.M) / P.M := div_pos this hM
  rw [show P.L / P.M - 1 = (P.L - P.M) / P.M by field_simp]
  exact this

private theorem alpha_DG (H : Hyp P) : P.S * P.tau / P.B0 ≤ P.alpha := by
  have hM := M_pos H; have hB := B0_pos H; have hh := H.hh0; have hd := H.hδ0
  have hα := alpha_pos H
  have hDG := H.hDG
  have hh1 : P.h < 1 := lt_trans H.hhk H.hk1
  have hτ0 : 0 < P.tau := by unfold Par.tau; positivity
  have hS : 0 < P.S := by unfold Par.S; linarith [H.hl0]
  have hτB : 1 + P.f - P.tau ≤ P.B0 := by
    unfold Par.tau Par.B0
    have : P.δ ≤ P.δ / P.h := by rw [le_div_iff₀ hh]; nlinarith only [hd, hh1]
    linarith
  have hLM : 0 < P.L - P.M := by
    unfold Par.alpha at hα
    have : P.L / P.M - 1 = (P.L - P.M) / P.M := by field_simp
    rw [this] at hα
    exact (div_pos_iff_of_pos_right hM).1 hα
  have h2 : P.S * P.tau * P.M ≤ (P.L - P.M) * P.B0 := by nlinarith
  unfold Par.alpha
  rw [div_le_iff₀ hB, show P.L / P.M - 1 = (P.L - P.M) / P.M by field_simp, div_mul_eq_mul_div,
    le_div_iff₀ hM]
  linarith

private theorem y_lt1 (H : Hyp P) : P.y < 1 := by
  have hα := alpha_pos H; have hu := alpha_up H
  have hM := M_pos H; have hw := w_pos H
  have hη : 0 ≤ P.eta := by unfold Par.eta; linarith [zeta_ge1 H]
  have hp : 0 < P.p := by unfold Par.p; positivity
  have hζ : 0 < P.zeta := by linarith [zeta_ge1 H]
  have h3 : 0 ≤ P.eta * P.p * (1 + P.l * P.zeta) := by
    have := H.hl0; positivity
  have hB : 0 < P.B1 := by
    have : 0 < P.l * P.B1 := by linarith
    exact pos_of_mul_pos_right this H.hl0.le |>.trans_le le_rfl
  unfold Par.B1 Par.j at hB
  unfold Par.y
  rw [div_lt_one H.hN0]
  have : 1 < P.N / P.M := by linarith
  rw [lt_div_iff₀ hM] at this
  linarith

end G10.P_S1

alias G10.Stub.J_pos := G10.P_S1.J_pos
alias G10.Stub.x_pos := G10.P_S1.x_pos
alias G10.Stub.w_pos := G10.P_S1.w_pos
alias G10.Stub.zeta_ge1 := G10.P_S1.zeta_ge1
alias G10.Stub.B0_pos := G10.P_S1.B0_pos
alias G10.Stub.lm_k := G10.P_S1.lm_k
alias G10.Stub.G_eq := G10.P_S1.G_eq
alias G10.Stub.G_pos := G10.P_S1.G_pos
alias G10.Stub.G_id := G10.P_S1.G_id
alias G10.Stub.M_pos := G10.P_S1.M_pos
alias G10.Stub.M_lb := G10.P_S1.M_lb
alias G10.Stub.r_le_y := G10.P_S1.r_le_y
alias G10.Stub.transv_pos := G10.P_S1.transv_pos
alias G10.Stub.alpha_up := G10.P_S1.alpha_up
alias G10.Stub.alpha_pos := G10.P_S1.alpha_pos
alias G10.Stub.alpha_DG := G10.P_S1.alpha_DG
alias G10.Stub.y_lt1 := G10.P_S1.y_lt1

namespace G10.P_S2
open G10 G10.Par
variable {P : Par}

private theorem eq2a (H : Hyp P) : P.D + (P.k - P.h) * P.alpha ≤ P.v := by
  have hM := Stub.M_pos H
  have h1 : 0 ≤ (P.q - P.h) * P.M + (P.h - P.k) * P.L + (1 - P.δ + P.f) * P.w := by
    have := H.hOAP
    simp [Par.gram, Par.Ov, Par.Av, Par.Pv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  have e : P.v - (P.D + (P.k - P.h) * P.alpha)
      = ((P.q - P.h) * P.M + (P.h - P.k) * P.L + (1 - P.δ + P.f) * P.w) / P.M := by
    simp only [Par.v, Par.B0, Par.D, Par.d, Par.alpha, Par.q]
    field_simp
    ring
  have := div_nonneg h1 hM.le
  linarith

private theorem eq2b (H : Hyp P) :
    P.v ≤ P.l + P.r + (1 - P.r * P.zeta) * P.p - P.δ * P.v / P.B0 := by
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  have hB := Stub.B0_pos H
  have hlb := Stub.M_lb H
  have hQZ := H.hQZ
  have e : P.l + P.r + (1 - P.r * P.zeta) * P.p - P.δ * P.v / P.B0 - P.v
      = ((P.l + P.r) * P.M + P.w ^ 2 - P.r * P.x * P.w - (1 + P.f) * P.w) / P.M := by
    simp only [Par.v, Par.zeta, Par.p, Par.B0] at hB ⊢
    field_simp
    ring
  have hn : 0 ≤ (P.l + P.r) * P.M + P.w ^ 2 - P.r * P.x * P.w - (1 + P.f) * P.w := by
    linarith [mul_le_mul_of_nonneg_left hQZ hw.le]
  have := div_nonneg hn hM.le
  linarith

private theorem eq3 (H : Hyp P) :
    P.T ≤ P.H * P.l / (P.h * P.S * (1 + P.l * P.zeta)) := by
  have hw := Stub.w_pos H
  have hx := Stub.x_pos H
  have hB := Stub.B0_pos H
  have hl := H.hl0
  have hh := H.hh0
  have hS : 0 < P.S := by simp only [Par.S]; linarith
  have hz : P.a * (P.l * P.x + P.w - P.f) ≤ P.b := by
    have := H.haZ
    simp [Par.gram, Par.Zv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  have e2 : P.l * (P.b - P.a * (P.l * P.x + P.w - P.f))
      = P.l * P.H0 - P.h * P.S * (P.w + P.l * P.x) := by
    simp only [Par.a, Par.b, Par.S, Par.H0]
    field_simp
    ring
  have hn : 0 ≤ P.l * P.H0 - P.h * P.S * (P.w + P.l * P.x) := by
    rw [← e2]; exact mul_nonneg hl.le (sub_nonneg.2 hz)
  have hwl : 0 < P.w + P.l * P.x := by positivity
  have e : P.H * P.l / (P.h * P.S * (1 + P.l * P.zeta)) - P.T
      = P.w * (P.l * P.H0 - P.h * P.S * (P.w + P.l * P.x))
        / (P.B0 * P.h * P.S * (P.w + P.l * P.x)) := by
    simp only [Par.H, Par.T, Par.zeta]
    field_simp
  have := div_nonneg (mul_nonneg hw.le hn) (by positivity : (0:ℝ) ≤ P.B0 * P.h * P.S * (P.w + P.l * P.x))
  linarith

private theorem eq4 (H : Hyp P) :
    P.k * P.R * P.v * (P.m * P.zeta + P.n) ≤ P.h * P.D * (P.m * P.j + P.n) := by
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  have hB := Stub.B0_pos H
  have hk : 0 < P.k := lt_trans H.hh0 H.hhk
  have h1 : P.K0 * (P.m * P.x + P.n * P.w) ≤ P.h * P.D * (P.m * P.N + P.n * P.M) := by
    have := H.hAZOA
    simp [Par.gram, Par.Zv, Par.Av, Par.Ov, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.q, Par.D, Par.d, Par.m, Par.n, Par.K0] at this ⊢
    linarith [this]
  have e1 : P.k * P.R * P.v * (P.m * P.zeta + P.n)
      = P.K0 * (P.m * P.x + P.n * P.w) / P.M := by
    simp only [Par.R, Par.v, Par.zeta]
    field_simp
  have e2 : P.h * P.D * (P.m * P.j + P.n) = P.h * P.D * (P.m * P.N + P.n * P.M) / P.M := by
    simp only [Par.j]
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h1 hM.le

private theorem eq5 (H : Hyp P) :
    P.m ^ 2 * P.B1 ≤ (1 - P.d) * P.d + P.k * P.n * P.alpha := by
  have hM := Stub.M_pos H
  have h1 : P.m ^ 2 * P.N + P.m * (P.n - P.k) * P.M ≤ P.k * P.n * P.L := by
    have := H.hAXAZ
    simp [Par.gram, Par.Zv, Par.Av, Par.Xv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.q, Par.m, Par.n] at this ⊢
    linarith [this]
  have e : (1 - P.d) * P.d + P.k * P.n * P.alpha - P.m ^ 2 * P.B1
      = (P.k * P.n * P.L - (P.m ^ 2 * P.N + P.m * (P.n - P.k) * P.M)) / P.M := by
    simp only [Par.B1, Par.j, Par.alpha, Par.d, Par.n, Par.m]
    field_simp
    ring
  have := div_nonneg (sub_nonneg.2 h1) hM.le
  linarith

private theorem kR_gt_h (H : Hyp P) : P.h < P.k * P.R := by
  have hB := Stub.B0_pos H
  have hk : 0 < P.k := lt_trans H.hh0 H.hhk
  have hd : 0 < 1 - P.δ := by
    have hb : 0 < 1 - P.δ - P.h * P.f / P.l := H.hb0
    have : 0 < P.h * P.f / P.l := by have := H.hh0; have := H.hf0; have := H.hl0; positivity
    linarith
  have e : P.k * P.R = P.K0 / P.B0 := by
    simp only [Par.R]; field_simp
  rw [e, lt_div_iff₀ hB]
  simp only [Par.K0, Par.B0]
  nlinarith [H.hhk, H.hf0, H.hh0]

private theorem H_le_R (H : Hyp P) : P.H ≤ P.R := by
  have hB := Stub.B0_pos H
  have hk : 0 < P.k := lt_trans H.hh0 H.hhk
  simp only [Par.H, Par.R]
  rw [div_le_div_iff₀ hB (by positivity)]
  simp only [Par.H0, Par.K0]
  have := mul_pos H.hh0 H.hf0
  nlinarith [H.hk1, mul_le_mul_of_nonneg_left H.hk1.le this.le]

private theorem zeta_lt_j (H : Hyp P) : P.zeta < P.j := by
  have h4 := eq4 H
  have h2 := eq2a H
  have hkR := kR_gt_h H
  have hα := Stub.alpha_pos H
  have hz := Stub.zeta_ge1 H
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hm : 0 < P.m := lt_trans H.hl0 hlm
  have hn : 0 < P.n := by simp only [Par.n]; linarith [H.hk1]
  have hv : P.D < P.v := by nlinarith only [H.hhk, h2, hα]
  have hp : 0 < P.m * P.zeta + P.n := by nlinarith only [hm, hn, hz]
  by_contra hc
  push Not at hc
  have h5 : P.m * P.j + P.n ≤ P.m * P.zeta + P.n := by nlinarith only [hm, hc]
  have h6 : P.h * P.D < P.k * P.R * P.v := by
    have := mul_lt_mul hkR hv.le hD (by linarith [H.hh0])
    linarith
  linarith [mul_lt_mul_of_pos_right h6 hp, mul_le_mul_of_nonneg_left h5 (mul_nonneg H.hh0.le hD.le)]

private theorem eq6 (H : Hyp P) :
    P.m * P.R * (P.m * P.zeta + P.n) ≤ P.h * (1 - P.d) := by
  have h4 := eq4 H
  have h5 := eq5 H
  have h2 := eq2a H
  have hα := Stub.alpha_pos H
  have hG := Stub.G_pos H
  have hGid := Stub.G_id H
  have hz := Stub.zeta_ge1 H
  have hv0 : 0 < P.v := by
    have hM := Stub.M_pos H; have hw := Stub.w_pos H; have hB := Stub.B0_pos H
    simp only [Par.v]; positivity
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hm : 0 < P.m := lt_trans H.hl0 hlm
  have hk : 0 < P.k := lt_trans H.hh0 H.hhk
  have hn : 0 < P.n := by simp only [Par.n]; linarith [H.hk1]
  have hmn : P.m + P.n = 1 - P.d := by simp only [Par.m, Par.n, Par.d]; ring
  have hd1 : 0 < 1 - P.d := by linarith [hm, hn]
  -- m(mj+n) ≤ k(1-d) + k n α
  have s1 : P.m * (P.m * P.j + P.n) ≤ P.k * (1 - P.d) + P.k * P.n * P.alpha := by
    have hB1 : P.m ^ 2 * P.B1 = P.m ^ 2 * P.j - P.m ^ 2 := by simp only [Par.B1]; ring
    have hdm : P.d + P.m = P.k := by simp only [Par.d]; ring
    nlinarith only [h5, hmn, hB1, hmk, hdm, hD, hDk, hn]
  -- k(1-d) + knα ≤ k(1-d) v / D
  have s2 : (1 - P.d) + P.n * P.alpha ≤ (1 - P.d) * P.v / P.D := by
    rw [le_div_iff₀ hD]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hd1.le, mul_pos hG hα, h2, hd1, hG, hα, hGid]
  have s3 : P.m * (P.m * P.j + P.n) ≤ P.k * (1 - P.d) * P.v / P.D := by
    have : P.k * (1 - P.d) * P.v / P.D = P.k * ((1 - P.d) * P.v / P.D) := by ring
    rw [this]; nlinarith only [s1, hD, s2, hDk]
  have s4 : P.m * (P.m * P.j + P.n) * P.D ≤ P.k * (1 - P.d) * P.v := by
    rwa [le_div_iff₀ hD] at s3
  have hp : 0 < P.m * P.zeta + P.n := by nlinarith only [hm, hn, hz]
  -- k v * [m R (mζ+n)] ≤ h D m(mj+n) ≤ h k (1-d) v
  have s5 : P.k * P.v * (P.m * P.R * (P.m * P.zeta + P.n)) ≤ P.k * P.v * (P.h * (1 - P.d)) := by
    linarith [mul_le_mul_of_nonneg_left h4 hm.le, mul_le_mul_of_nonneg_left s4 H.hh0.le]
  exact le_of_mul_le_mul_left s5 (by positivity)

private theorem eq7 (H : Hyp P) :
    P.m * P.zeta + P.n < P.k * P.S / (P.k + P.l) ∧ P.k * P.S / (P.k + P.l) < 1 ∧
      P.zeta < P.k / P.m := by
  have h6 := eq6 H
  have hG := Stub.G_pos H
  have hGe := Stub.G_eq H
  have hz := Stub.zeta_ge1 H
  have hB := Stub.B0_pos H
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hm : 0 < P.m := lt_trans H.hl0 hlm
  have hk : 0 < P.k := lt_trans H.hh0 H.hhk
  have hh := H.hh0
  have hl := H.hl0
  have hn : 0 < P.n := by simp only [Par.n]; linarith [H.hk1]
  have hS : P.S = 1 + P.l := rfl
  have hkl : 0 < P.k + P.l := by linarith
  have hb : 0 < 1 - P.δ - P.h * P.f / P.l := H.hb0
  have hGdef : P.G = P.m * (1 - P.h) - P.n * (P.h + P.l) := rfl
  have hmn : P.m + P.n = 1 - P.d := by simp only [Par.m, Par.n, Par.d]; ring
  have hmS : (1 - P.d) * (P.h + P.l) < P.m * P.S := by
    rw [← hmn, hS]; linarith
  -- R lower bound
  have hfB : P.f / P.B0 < P.l / (P.h + P.l) := by
    rw [div_lt_div_iff₀ hB (by positivity)]
    have : P.h * P.f < P.l * (1 - P.δ) := by
      have h2 : P.h * P.f / P.l < 1 - P.δ := by linarith
      rw [div_lt_iff₀ hl] at h2; linarith
    simp only [Par.B0]; linarith
  have hR : P.h * (P.k + P.l) / (P.k * (P.h + P.l)) < P.R := by
    have eR : P.R = 1 - (1 - P.h / P.k) * (P.f / P.B0) := by
      simp only [Par.R, Par.K0]
      have : P.B0 = 1 - P.δ + P.f := rfl
      field_simp
      simp only [Par.B0]; ring
    rw [eR]
    have hc : 0 < 1 - P.h / P.k := by
      have : P.h / P.k < 1 := (div_lt_one hk).2 H.hhk
      linarith
    have := mul_lt_mul_of_pos_left hfB hc
    have e : P.h * (P.k + P.l) / (P.k * (P.h + P.l))
        = 1 - (1 - P.h / P.k) * (P.l / (P.h + P.l)) := by
      field_simp; ring
    linarith
  have hp : 0 < P.m * P.zeta + P.n := by nlinarith only [hlm, hl, hn, hz, hm]
  have hR0 : 0 < P.R := lt_trans (by positivity) hR
  have first : P.m * P.zeta + P.n < P.k * P.S / (P.k + P.l) := by
    -- (mζ+n) * m R ≤ h (1-d)
    rw [lt_div_iff₀ hkl]
    have hR' : P.h * (P.k + P.l) < P.R * (P.k * (P.h + P.l)) := by
      rwa [div_lt_iff₀ (by positivity)] at hR
    -- m R (mζ+n) ≤ h(1-d); multiply by k(h+l)
    have a1 : P.m * (P.m * P.zeta + P.n) * (P.R * (P.k * (P.h + P.l)))
        ≤ P.h * (1 - P.d) * (P.k * (P.h + P.l)) := by linarith [mul_le_mul_of_nonneg_right h6 (by positivity : (0:ℝ) ≤ P.k * (P.h + P.l))]
    have a2 : P.m * (P.m * P.zeta + P.n) * (P.h * (P.k + P.l)) <
        P.m * (P.m * P.zeta + P.n) * (P.R * (P.k * (P.h + P.l))) :=
      mul_lt_mul_of_pos_left hR' (by positivity)
    have a3 : P.m * (P.m * P.zeta + P.n) * (P.h * (P.k + P.l)) <
        P.h * (1 - P.d) * (P.k * (P.h + P.l)) := lt_of_lt_of_le a2 a1
    have a4 : P.h * (P.m * (P.m * P.zeta + P.n) * (P.k + P.l)) <
        P.h * (P.k * ((1 - P.d) * (P.h + P.l))) := by linarith
    have a5 := lt_of_mul_lt_mul_left a4 hh.le
    have a6 : P.k * ((1 - P.d) * (P.h + P.l)) < P.k * (P.m * P.S) :=
      mul_lt_mul_of_pos_left hmS hk
    have a7 : P.m * ((P.m * P.zeta + P.n) * (P.k + P.l)) < P.m * (P.k * P.S) := by linarith
    exact lt_of_mul_lt_mul_left a7 hm.le
  have second : P.k * P.S / (P.k + P.l) < 1 := by
    rw [div_lt_one hkl, hS]; nlinarith only [H.hk1, hl]
  refine ⟨first, second, ?_⟩
  rw [lt_div_iff₀ hm]
  have hkn : P.k = 1 - P.n := by simp only [Par.n]; ring
  linarith

private theorem eq8 (H : Hyp P) :
    P.T ≤ P.z * (1 - P.d) / (P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n)) ∧
      P.z * (1 - P.d) / (P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n)) ≤ P.z / P.S ^ 2 := by
  have h3 := eq3 H
  have h6 := eq6 H
  have hHR := H_le_R H
  have hz := Stub.zeta_ge1 H
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hm : 0 < P.m := lt_trans H.hl0 hlm
  have hh := H.hh0
  have hl := H.hl0
  have hn : 0 < P.n := by simp only [Par.n]; linarith [H.hk1]
  have hS : P.S = 1 + P.l := rfl
  have hmn : P.m + P.n = 1 - P.d := by simp only [Par.m, Par.n, Par.d]; ring
  have hp : 0 < P.m * P.zeta + P.n := by nlinarith only [hlm, hl, hn, hz, hm]
  have hq : 0 < 1 + P.l * P.zeta := by nlinarith only [hl, hz]
  have hSp : 0 < P.S := by rw [hS]; linarith
  have hzl : P.z * P.m = P.l := by
    simp only [Par.z, Par.m]
    have : P.g ≠ 0 := by linarith [H.hg1]
    field_simp
  constructor
  · refine le_trans h3 ?_
    have step : P.H * P.l / (P.h * P.S * (1 + P.l * P.zeta))
        ≤ P.R * P.l / (P.h * P.S * (1 + P.l * P.zeta)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hHR hl.le) (by positivity)
    refine le_trans step ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- R l * (S(1+lζ)(mζ+n)) ≤ z(1-d) * (h S (1+lζ))
    have key : P.m * P.R * (P.m * P.zeta + P.n) * P.z ≤ P.h * (1 - P.d) * P.z :=
      mul_le_mul_of_nonneg_right h6 (by simp only [Par.z]; have := H.hg1; positivity)
    have : P.m * P.z = P.l := by linarith [hzl]
    have e : P.R * P.l * (P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n))
        = (P.m * P.R * (P.m * P.zeta + P.n) * P.z) * (P.S * (1 + P.l * P.zeta)) := by
      rw [← this]; ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ P.S * (1 + P.l * P.zeta))]
  · have hz0 : 0 < P.z := by simp only [Par.z]; have := H.hg1; positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 - P.d) * P.S ≤ (1 + P.l * P.zeta) * (P.m * P.zeta + P.n) := by
      rw [← hmn, hS]; nlinarith only [mul_nonneg hl.le (sub_nonneg.2 hz), mul_nonneg hm.le (sub_nonneg.2 hz), mul_nonneg (mul_nonneg hl.le hm.le) (mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hz)), hm, hz, hl, hn]
    have h' := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ P.z * P.S)
    linarith

private theorem v_le_S (H : Hyp P) : P.v ≤ P.S := by
  have h2 := eq2b H
  have hp0 : 0 < P.p := by
    have hM := Stub.M_pos H; have hw := Stub.w_pos H
    simp only [Par.p]; positivity
  obtain ⟨_, _, hpz⟩ := Stub.transv_pos H
  have hz := Stub.zeta_ge1 H
  have hB := Stub.B0_pos H
  have hv0 : 0 < P.v := by
    have hM := Stub.M_pos H; have hw := Stub.w_pos H
    simp only [Par.v]; positivity
  have hd : 0 ≤ P.δ * P.v / P.B0 := by have := H.hδ0; positivity
  have hS : P.S = 1 + P.l := rfl
  have hr1 := H.hr1
  have hr0 := H.hr0
  have h1 : P.r * (1 - P.p * P.zeta) ≤ 1 - P.p * P.zeta := by nlinarith only [hpz, hr1]
  nlinarith only [h2, hd, hS, h1, hp0, hz]

end G10.P_S2

alias G10.Stub.eq2a := G10.P_S2.eq2a
alias G10.Stub.eq2b := G10.P_S2.eq2b
alias G10.Stub.eq4 := G10.P_S2.eq4
alias G10.Stub.eq5 := G10.P_S2.eq5
alias G10.Stub.kR_gt_h := G10.P_S2.kR_gt_h
alias G10.Stub.H_le_R := G10.P_S2.H_le_R
alias G10.Stub.zeta_lt_j := G10.P_S2.zeta_lt_j
alias G10.Stub.eq6 := G10.P_S2.eq6
alias G10.Stub.eq7 := G10.P_S2.eq7
alias G10.Stub.eq8 := G10.P_S2.eq8
alias G10.Stub.v_le_S := G10.P_S2.v_le_S

namespace G10.P_S3
open G10 Par

section gramlemmas
variable (P : Par)

private lemma gXV : P.gram P.Xv P.Vv = -P.l*P.N + P.l*P.M + P.l*P.x*(P.x-P.w) := by
  simp [Par.gram, Par.Xv, Par.Vv] <;> ring

private lemma gOY : P.gram P.Ov P.Yv = -P.h*P.x + P.h*P.w + (1-P.δ) := by
  simp [Par.gram, Par.Ov, Par.Yv] <;> ring

private lemma gAX : P.gram P.Av P.Xv
    = -P.q*P.l*P.N + P.l*P.k*P.M + P.f*(P.q-P.l)*P.x - P.k*P.f*P.w + P.f^2 := by
  simp [Par.gram, Par.Av, Par.Xv] <;> ring

private lemma gAnu : P.gram P.Av (P.nu • P.Yv - P.Xv)
    = P.l*(P.q*P.N - P.k*P.M - P.q*P.x^2 + P.k*P.x*P.w) := by
  simp [Par.gram, Par.Av, Par.Xv, Par.Yv, Par.nu] <;> ring

end gramlemmas

section basic
variable {P : Par}

private lemma hk_pos (H : Hyp P) : 0 < P.k := lt_trans H.hh0 H.hhk
private lemma hn_pos (H : Hyp P) : 0 < P.n := by simp only [Par.n]; linarith [H.hk1]
private lemma hS_pos (H : Hyp P) : 0 < P.S := by simp only [Par.S]; linarith [H.hl0]
private lemma hm_pos (H : Hyp P) : 0 < P.m := lt_trans H.hl0 (Stub.lm_k H).1

private lemma y_pos' (H : Hyp P) : 0 < P.y := div_pos (Stub.M_pos H) H.hN0
private lemma yj (H : Hyp P) : P.y * P.j = 1 := by
  have := Stub.M_pos H; have := H.hN0
  simp only [Par.y, Par.j]; field_simp
private lemma B1_pos (H : Hyp P) : 0 < P.B1 := by
  have h1 : P.M < P.N := by
    have := Stub.y_lt1 H
    simp only [Par.y] at this
    exact (div_lt_one H.hN0).mp this
  have : 1 < P.j := by simp only [Par.j]; exact (one_lt_div (Stub.M_pos H)).mpr h1
  simp only [Par.B1]; linarith
private lemma eta_nonneg (H : Hyp P) : 0 ≤ P.eta := by
  have := Stub.zeta_ge1 H; simp only [Par.eta]; linarith
private lemma eta_lt_B1 (H : Hyp P) : P.eta < P.B1 := by
  have := Stub.zeta_lt_j H; simp only [Par.eta, Par.B1]; linarith
private lemma eta_eq (H : Hyp P) : P.eta = P.u_ * P.B1 := by
  have := (B1_pos H).ne'
  simp only [Par.u_]; field_simp
private lemma u_nonneg (H : Hyp P) : 0 ≤ P.u_ := div_nonneg (eta_nonneg H) (B1_pos H).le
private lemma u_lt1 (H : Hyp P) : P.u_ < 1 := (div_lt_one (B1_pos H)).mpr (eta_lt_B1 H)
lemma tau_pos (H : Hyp P) : 0 < P.tau := div_pos H.hδ0 H.hh0
private lemma H0_pos (H : Hyp P) : 0 < P.H0 := by
  have hb := H.hb0
  simp only [Par.b] at hb
  have h1 : 0 < P.h * P.f / P.l := div_pos (mul_pos H.hh0 H.hf0) H.hl0
  have h2 : 0 < P.h * P.f := mul_pos H.hh0 H.hf0
  simp only [Par.H0]; linarith
private lemma H_pos (H : Hyp P) : 0 < P.H := div_pos (H0_pos H) (Stub.B0_pos H)
private lemma H_le_one (H : Hyp P) : P.H ≤ 1 := by
  rw [Par.H, div_le_one (Stub.B0_pos H)]
  simp only [Par.H0, Par.B0]
  nlinarith only [H.hh0, H.hhk, H.hk1, H.hf0]
private lemma C_gt1 (H : Hyp P) : 1 < P.C_ := by
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hk := hk_pos H
  rw [Par.C_]
  rw [one_lt_div hD]
  simp only [Par.D, Par.d, Par.S] at hD ⊢
  linarith [mul_pos hk H.hl0]
private lemma CD (H : Hyp P) : P.C_ * P.D = P.k * P.S := by
  have := (Stub.lm_k H).2.2.1.ne'
  simp only [Par.C_]; field_simp
private lemma mjn_pos (H : Hyp P) : 0 < P.m * P.j + P.n := by
  have h1 := yj H
  have hy := y_pos' H
  have hj : 0 < P.j := by
    by_contra hc; push Not at hc; nlinarith
  exact add_pos (mul_pos (hm_pos H) hj) (hn_pos H)
private lemma A0_ge_y (H : Hyp P) : P.y ≤ P.A0_ := by
  have hm := mjn_pos H
  have h1 := yj H
  have hy1 := Stub.y_lt1 H
  have hn := hn_pos H
  rw [Par.A0_, le_div_iff₀ hm]
  have e : P.y * (P.m * P.j + P.n) = P.m + P.n * P.y := by linear_combination P.m * h1
  rw [e]; simp only [Par.d, Par.n] at *; nlinarith only [hy1, hn]
private lemma A0_ky (H : Hyp P) : P.y ≤ P.d → P.y ≤ P.k * P.A0_ := by
  intro hyd
  have hm := mjn_pos H
  have h1 := yj H
  have hn := hn_pos H
  rw [Par.A0_, ← mul_div_assoc, le_div_iff₀ hm]
  have e : P.y * (P.m * P.j + P.n) = P.m + P.n * P.y := by linear_combination P.m * h1
  rw [e]
  have hd : P.d = P.k - P.m := rfl
  have hn' : P.n = 1 - P.k := rfl
  have hmul := mul_le_mul_of_nonneg_left hyd hn.le
  rw [hd, hn'] at hmul ⊢
  linarith [hmul]
private lemma hp_eq (H : Hyp P) : P.p = P.T * P.v := by
  have := (Stub.M_pos H).ne'; have := (Stub.B0_pos H).ne'
  simp only [Par.p, Par.T, Par.v]; field_simp
private lemma T_pos (H : Hyp P) : 0 < P.T := div_pos (Stub.w_pos H) (Stub.B0_pos H)
private lemma v_pos (H : Hyp P) : 0 < P.v :=
  div_pos (mul_pos (Stub.B0_pos H) (Stub.w_pos H)) (Stub.M_pos H)
private lemma v_ge_D (H : Hyp P) : P.D ≤ P.v := by
  have h1 := Stub.eq2a H
  have h2 := Stub.alpha_pos H
  have h3 : 0 < P.k - P.h := sub_pos.2 H.hhk
  linarith [mul_pos h3 h2]
private lemma yB (H : Hyp P) : 1 - P.y = P.y * P.B1 := by
  simp only [Par.B1]; linear_combination (-1 : ℝ) * yj H

end basic

/-! ## abstract cores -/

private lemma core9a {h S N M x w tau H0 B0 A1 B1 eta T v H : ℝ} (hh : 0 < h) (hS : 0 < S) (hM : 0 < M)
    (hw : 0 < w) (hB0 : 0 < B0) (hH0 : 0 < H0)
    (hT : T = w / B0) (hv : v = B0 * w / M) (hHd : H = H0 / B0) (hA1 : A1 = h * S / (v * H))
    (hB1 : B1 = N / M - 1) (heta : eta = x / w - 1)
    (hin : h * S * (N - M) ≤ H0 * (x - w + tau)) :
    tau / B0 ≥ T * (A1 * B1 - eta) := by
  have key : T * (A1 * B1 - eta) = (h * S * (N - M) / H0 - (x - w)) / B0 := by
    subst hT hv hHd hA1 hB1 heta
    field_simp
  rw [ge_iff_le, key]
  apply div_le_div_of_nonneg_right _ hB0.le
  rw [sub_le_iff_le_add, div_le_iff₀ hH0]
  linarith

private lemma core9b {h S v H k D d m n j ζ η B1 R A0 C u A1 : ℝ} (hh : 0 < h) (hS : 0 < S) (hv : 0 < v)
    (hH : 0 < H) (hk : 0 < k) (hD : 0 < D) (hB1 : 0 < B1) (hη : 0 ≤ η) (hηB : η < B1)
    (hA1 : A1 = h * S / (v * H)) (hC : C = k * S / D) (hA0 : A0 = (1 - d) / (m * j + n))
    (hu : u = η / B1) (hj : j = B1 + 1) (hζ : ζ = η + 1) (hdn : 1 - d = m + n)
    (hmjn : 0 < m * j + n) (hmζn : 0 < m * ζ + n) (hHR : H ≤ R)
    (h4 : k * R * v * (m * ζ + n) ≤ h * D * (m * j + n)) :
    A1 ≥ C * (A0 + (1 - A0) * u) := by
  have key : A0 + (1 - A0) * u = (m * ζ + n) / (m * j + n) := by
    have hd' : d = 1 - (m + n) := by linarith
    have hm' := hmjn.ne'
    have hb := hB1.ne'
    rw [hA0, hu, hd']
    subst hj hζ
    field_simp
    ring
  rw [ge_iff_le, key, hC, hA1, div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hmjn) (mul_pos hv hH)]
  have h5 : k * H * v * (m * ζ + n) ≤ h * D * (m * j + n) := by
    linarith [mul_le_mul_of_nonneg_left hHR (le_of_lt (mul_pos (mul_pos hk hv) hmζn))]
  linarith [mul_le_mul_of_nonneg_left h5 hS.le]

private lemma core10 {d y r p ζ η u B1 A1 A0 C k h v S tb T : ℝ}
    (hd : d ≤ r + (1 - r * ζ) * p - ((k - h) * S + h * v) * tb)
    (hry : r ≤ y) (hpζ : p * ζ < 1) (hvS : v ≤ S) (htb0 : 0 ≤ tb) (hkh : h < k) (hv : 0 < v)
    (hk : 0 < k) (hp : p = T * v) (hT : 0 < T) (htb : tb ≥ T * (A1 * B1 - η))
    (hη : η = u * B1) (hζ : ζ = 1 + η) (hyB : 1 - y = y * B1) (hy0 : 0 < y) (hB1 : 0 < B1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hA1 : A1 ≥ C * (A0 + (1 - A0) * u)) (hC : 1 < C)
    (hA0 : y ≤ d → y ≤ k * A0) : d < y := by
  by_contra hcon
  push Not at hcon
  have hA := hA0 hcon
  have hp0 : 0 < p := by rw [hp]; exact mul_pos hT hv
  have s1 : r + (1 - r * ζ) * p ≤ y + (1 - y * ζ) * p := by
    linarith [mul_nonneg (sub_nonneg.2 hry) (sub_nonneg.2 hpζ.le)]
  have s2 : k * v * tb ≤ ((k - h) * S + h * v) * tb := by
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hkh.le) (sub_nonneg.2 hvS)) htb0]
  have s3 : k * p * (A1 * B1 - η) ≤ k * v * tb := by
    have := mul_le_mul_of_nonneg_left htb (le_of_lt (mul_pos hk hv))
    rw [hp]; linarith [this]
  have s4 : d ≤ y + (1 - y * ζ) * p - k * p * (A1 * B1 - η) := by linarith
  have hF : (1 - y * ζ) * p - k * p * (A1 * B1 - η)
      = p * B1 * (y * (1 - u) - k * (A1 - u)) := by
    subst hζ hη
    linear_combination p * hyB
  have hF0 : 0 ≤ y * (1 - u) - k * (A1 - u) := by
    by_contra hneg
    push Not at hneg
    have := mul_pos (mul_pos hp0 hB1) (neg_pos.2 hneg)
    linarith
  have hk1 := mul_le_mul_of_nonneg_left hA1 hk.le
  have h1 : y - k * C * A0 < 0 := by
    linarith [mul_le_mul_of_nonneg_left hA (by linarith : (0:ℝ) ≤ C), mul_pos hy0 (sub_pos.2 hC)]
  have h2 : 0 < k * (C - 1) := mul_pos hk (sub_pos.2 hC)
  have e : y * (1 - u) - k * (C * (A0 + (1 - A0) * u) - u)
      = (1 - u) * (y - k * C * A0) + u * (-(k * (C - 1))) := by ring
  linarith [mul_neg_of_pos_of_neg (sub_pos.2 hu1) h1, mul_nonneg hu0 h2.le]

private lemma core11pre {l S T A1 u v p α B1 η ζ tb : ℝ}
    (hα1 : α ≤ l * B1 - η * p * (1 + l * ζ)) (hα2 : S * tb ≤ α)
    (htb : tb ≥ T * (A1 * B1 - η)) (hη : η = u * B1) (hB1 : 0 < B1) (hu0 : 0 ≤ u)
    (hζ : 1 ≤ ζ) (hS : S = 1 + l) (hl : 0 < l) (hT : 0 < T) (hv : 0 < v) (hp : p = T * v) :
    S * T * (A1 - u * (1 - v)) ≤ l := by
  subst hp hη hS
  have h4 := mul_le_mul_of_nonneg_left htb (by linarith : (0:ℝ) ≤ 1 + l)
  have hkey : 0 ≤ (u * B1) * T * v * (l * ζ - l) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu0 hB1.le) hT.le) hv.le)
      (by nlinarith only [hζ, hl])
  have : (1 + l) * T * (A1 - u * (1 - v)) * B1 ≤ l * B1 := by
    linarith [hα1, hα2, h4, hkey]
  exact le_of_mul_le_mul_right this hB1

private lemma core12 {l S T C A0 u v y D k p : ℝ}
    (hl11 : l ≥ S * T * (C * (A0 + (1 - A0) * u) - u * (1 - v))) (hA0 : y ≤ A0) (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hC1 : 1 < C) (hCD : C * D = k * S) (hy0 : 0 < y) (hy1 : y < 1) (hv : 0 < v)
    (hT : 0 < T) (hS : 0 < S) (hD : 0 < D) (hk : 0 < k) (hp : p = T * v) :
    p * y ≤ l * D * max v y / (k * S ^ 2) := by
  have hC0 : 0 ≤ C := by linarith
  have key : ∀ c : ℝ, c ≤ y → c ≤ v → S * T * (C * c) ≤ l := by
    intro c hcy hcv
    have h1 : 0 ≤ (1 - u) * (C * (A0 - c)) :=
      mul_nonneg (sub_nonneg.2 hu1.le) (mul_nonneg hC0 (by linarith))
    have h3 : 0 ≤ (C - 1) * (1 - c) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ u * ((C - 1) * (1 - c) + (v - c)) :=
      mul_nonneg hu0 (by linarith)
    have : C * c ≤ C * (A0 + (1 - A0) * u) - u * (1 - v) := by linarith [h1, h2]
    exact le_trans (mul_le_mul_of_nonneg_left this (mul_pos hS hT).le) hl11
  rw [le_div_iff₀ (by positivity)]
  rcases le_total y v with h | h
  · rw [max_eq_left h]
    have := mul_le_mul_of_nonneg_right (key y le_rfl h) (mul_pos hD hv).le
    have e2 : S * T * (C * y) * (D * v) = p * y * (k * S ^ 2) := by
      rw [hp]; linear_combination (S * T * y * v) * hCD
    linarith [this, e2]
  · rw [max_eq_right h]
    have := mul_le_mul_of_nonneg_right (key v h le_rfl) (mul_pos hD hy0).le
    have e2 : S * T * (C * v) * (D * y) = p * y * (k * S ^ 2) := by
      rw [hp]; linear_combination (S * T * y * v) * hCD
    linarith [this, e2]

private lemma core14 {k l D S q y : ℝ} (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hS : S = 1 + l)
    (hq : q = k - D) (hD2 : D ^ 2 ≤ k * (l + D)) (hkey : (k * y - q) * (k * S) ≤ D ^ 3) :
    y ≤ 1 - D * (1 - D) / (k * S) := by
  subst hS hq
  have h1 : D * (1 - D) / (k * (1 + l)) ≤ 1 - y := by
    rw [div_le_iff₀ (mul_pos hk (by linarith))]
    by_contra hneg
    push Not at hneg
    linarith [mul_pos hk (sub_pos.2 hneg), mul_nonneg hD.le (sub_nonneg.2 hD2), hkey]
  linarith

private lemma core15 {l S T C A0 u v y D k : ℝ}
    (hl11 : l ≥ S * T * (C * (A0 + (1 - A0) * u) - u * (1 - v))) (hA0 : y ≤ A0) (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hCD : C * D = k * S) (hC1 : 1 < C) (hy0 : 0 < y) (hv : 0 < v) (hT : 0 < T)
    (hS : 0 < S) (hD : 0 < D) (hk : 0 < k) (hDv : D ≤ v)
    (h14 : y ≤ 1 - D * (1 - D) / (k * S)) :
    T ≤ l * D / (k * S ^ 2 * y) ∧ T / v ≤ l / (k * S ^ 2 * y) := by
  have hC0 : 0 ≤ C := by linarith
  have hCy : C * y ≤ C - 1 + D := by
    have h1 : D * (1 - D) / (k * S) ≤ 1 - y := by linarith
    rw [div_le_iff₀ (mul_pos hk hS), ← hCD] at h1
    have h2 : D * (1 - D) ≤ D * ((1 - y) * C) := by linarith [h1]
    have := le_of_mul_le_mul_left h2 hD
    linarith
  have hΦ : C * y ≤ C * (A0 + (1 - A0) * u) - u * (1 - v) := by
    linarith [mul_nonneg (sub_nonneg.2 hu1.le) (mul_nonneg hC0 (sub_nonneg.2 hA0)),
      mul_nonneg hu0 (by linarith : (0:ℝ) ≤ C - 1 + v - C * y)]
  have hl' : S * T * (C * y) ≤ l := le_trans (mul_le_mul_of_nonneg_left hΦ (mul_pos hS hT).le) hl11
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl'
  have hpos : 0 < k * S ^ 2 * y := by positivity
  have h1 : T * (k * S ^ 2 * y) ≤ l * D := by
    have := mul_le_mul_of_nonneg_right hl' hD.le
    have e : S * T * (C * y) * D = T * (k * S ^ 2 * y) := by linear_combination (S * T * y) * hCD
    linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]; exact h1
  · rw [div_le_div_iff₀ hv hpos]
    linarith [mul_le_mul_of_nonneg_left hDv hl0.le]

private lemma core18 {l S T A1 u v h : ℝ} (hpre : S * T * (A1 - u * (1 - v)) ≤ l) (hA1v : h * S ≤ A1 * v)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv : 0 < v) (hT : 0 < T) (hS1 : 1 ≤ S) (hh1 : 1 / 2 ≤ h)
    (hh2 : h < 1) : h ^ 2 * T / v ≤ 4 * l / (3 * S) := by
  have hS0 : 0 < S := by linarith
  have hST := (mul_pos hS0 hT).le
  have hu4 : u * (v * (1 - v)) ≤ 1 / 4 := by
    rcases le_total 0 (v * (1 - v)) with hx | hx
    · linarith [mul_nonneg (sub_nonneg.2 hu1.le) hx, sq_nonneg (v - 1 / 2)]
    · linarith [mul_nonneg hu0 (neg_nonneg.2 hx)]
  have h1 : S * T * (h * S - 1 / 4) ≤ l * v := by
    have := mul_le_mul_of_nonneg_right hpre hv.le
    linarith [mul_nonneg hST (sub_nonneg.2 hA1v), mul_nonneg hST (sub_nonneg.2 hu4)]
  rw [div_le_div_iff₀ hv (by positivity)]
  have h3 : 3 * h ^ 2 ≤ 4 * h * S - 1 := by
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3 * h - 1) (by linarith : (0:ℝ) ≤ 1 - h),
      mul_nonneg (sub_nonneg.2 hS1) (by linarith : (0:ℝ) ≤ h)]
  linarith [mul_le_mul_of_nonneg_left h3 hST, h1]

/-! ## Sigma facts -/

section sigma
variable {P : Par}

private lemma sig_cases (H : Hyp P) :
    (2 * P.l ≤ P.m ∧ 4 * P.k ^ 2 * P.Sig = (P.k - P.m + 2 * P.l) ^ 2) ∨
    (P.m ≤ 2 * P.l ∧ 4 * P.k ^ 2 * P.Sig = (2 * P.l * P.k / P.m) ^ 2) := by
  have hg := H.hg1
  have hl := H.hl0
  have hk := hk_pos H
  have hg0 : 0 < P.g := by linarith
  have hm : P.m = P.g * P.l := rfl
  unfold Par.Sig
  by_cases hz : P.z ≤ 1 / 2
  · left
    have hz' : 1 / P.g ≤ 1 / 2 := hz
    have h2g : 2 ≤ P.g := by
      rw [div_le_div_iff₀ hg0 (by norm_num)] at hz'; linarith
    refine ⟨by rw [hm]; nlinarith only [hl, h2g], ?_⟩
    rw [ite_eq_left hz]
    simp only [Par.th, Par.z, Par.m]
    field_simp
  · right
    have hz' : ¬ (1 / P.g ≤ 1 / 2) := hz
    push Not at hz'
    have h2g : P.g < 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hg0] at hz'; linarith
    refine ⟨by rw [hm]; nlinarith only [hl, h2g], ?_⟩
    rw [ite_eq_right hz]
    simp only [Par.z, Par.m]
    field_simp
    norm_num

private lemma sigD (H : Hyp P) : P.k ^ 2 * P.Sig ≤ P.D ^ 2 := by
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hD' : P.D = P.k - P.m + P.l := by simp only [Par.D, Par.d]
  have hm := hm_pos H
  have hl := H.hl0
  rcases sig_cases H with ⟨h2, e⟩ | ⟨h2, e⟩
  · have := sq_le_sq' (by linarith : -(2 * P.D) ≤ P.k - P.m + 2 * P.l)
      (by linarith : P.k - P.m + 2 * P.l ≤ 2 * P.D)
    linarith
  · have h3 : 2 * P.l * P.k / P.m ≤ 2 * P.D := by
      rw [div_le_iff₀ hm]
      nlinarith only [mul_pos (sub_pos.2 hmk) (sub_pos.2 hlm), hmk, hDk, hD, hD']
    have h4 : 0 ≤ 2 * P.l * P.k / P.m := by
      have := hk_pos H; positivity
    have := sq_le_sq' (by linarith : -(2 * P.D) ≤ 2 * P.l * P.k / P.m) h3
    linarith

private lemma sq_bound (H : Hyp P) :
    (P.k * P.w - (P.m - 2 * P.l) * P.x) ^ 2 ≤ P.w ^ 2 * (4 * P.k ^ 2 * P.Sig) := by
  have hw := Stub.w_pos H
  have hwx := H.hwx
  have hm := hm_pos H
  have hk := hk_pos H
  have hl := H.hl0
  have hmx : P.m * P.x ≤ P.k * P.w := by
    have := (Stub.eq7 H).2.2
    simp only [Par.zeta] at this
    rw [div_lt_div_iff₀ hw hm] at this; linarith
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  rcases sig_cases H with ⟨h2, e⟩ | ⟨h2, e⟩
  · rw [e]
    have hs1 : P.k * P.w - (P.m - 2 * P.l) * P.x ≤ P.w * (P.k - P.m + 2 * P.l) := by
      linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hwx)]
    have hs0 : 0 < P.m * (P.k * P.w - (P.m - 2 * P.l) * P.x) := by
      linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hmx), mul_pos hl (mul_pos hk hw)]
    have hs0' : 0 < P.k * P.w - (P.m - 2 * P.l) * P.x := (mul_pos_iff_of_pos_left hm).mp hs0
    have := sq_le_sq' (by linarith [mul_pos hw hs0'] : -(P.w * (P.k - P.m + 2 * P.l)) ≤ _) hs1
    linarith [this]
  · rw [e]
    have hs0 : 0 < P.k * P.w - (P.m - 2 * P.l) * P.x := by
      linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hwx),
        mul_pos hw (by linarith : 0 < P.k - P.m + 2 * P.l)]
    have hs1 : (P.k * P.w - (P.m - 2 * P.l) * P.x) ≤ 2 * P.l * P.k * P.w / P.m := by
      rw [le_div_iff₀ hm]
      linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hmx)]
    have := sq_le_sq' (by linarith : -(2 * P.l * P.k * P.w / P.m) ≤
      P.k * P.w - (P.m - 2 * P.l) * P.x) hs1
    have e2 : P.w ^ 2 * (2 * P.l * P.k / P.m) ^ 2 = (2 * P.l * P.k * P.w / P.m) ^ 2 := by
      field_simp
    rw [e2]; exact this

end sigma

/-! ## the claims -/

section claims
variable {P : Par}

private lemma perp (H : Hyp P) :
    P.h * P.S * (P.N - P.M) ≤ P.H0 * (P.x - P.w + P.tau) - P.h * P.S * P.x * P.tau := by
  have h := H.hXV
  have hl := H.hl0
  have hh := H.hh0
  have e1 : P.a * P.h * (-P.gram P.Xv P.Vv)
      = P.h ^ 2 * P.S * ((P.N - P.M) - P.x * (P.x - P.w)) := by
    rw [gXV]; simp only [Par.a]; field_simp; ring
  have e2 : P.b - P.a * P.nu = P.H0 - P.h * P.S * P.x := by
    simp only [Par.b, Par.a, Par.nu, Par.H0, Par.S]; field_simp; ring
  have e3 : 1 - P.gram P.Ov P.Yv = P.h * (P.tau + (P.x - P.w)) := by
    rw [gOY]; simp only [Par.tau]; field_simp; ring
  rw [e1, e2, e3] at h
  have h2 : P.h * (P.h * P.S * ((P.N - P.M) - P.x * (P.x - P.w)))
      ≤ P.h * ((P.tau + (P.x - P.w)) * (P.H0 - P.h * P.S * P.x)) := by linarith [h]
  have h3 := le_of_mul_le_mul_left h2 hh
  linarith [h3]

private theorem eq9 (H : Hyp P) :
    P.tau / P.B0 ≥ P.T * (P.A1_ * P.B1 - P.eta) ∧
      P.A1_ ≥ P.C_ * (P.A0_ + (1 - P.A0_) * P.u_) ∧ 0 ≤ P.u_ ∧ P.u_ < 1 := by
  have hh := H.hh0
  have hS := hS_pos H
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  have hx := Stub.x_pos H
  have hB0 := Stub.B0_pos H
  have hH0 := H0_pos H
  have hv := v_pos H
  have hHp := H_pos H
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hk := hk_pos H
  have hn := hn_pos H
  refine ⟨?_, ?_, u_nonneg H, u_lt1 H⟩
  · apply core9a (h := P.h) (S := P.S) (N := P.N) (M := P.M) (x := P.x) (w := P.w)
      (H0 := P.H0) hh hS hM hw hB0 hH0 rfl rfl rfl rfl rfl rfl
    have := perp H
    have : 0 ≤ P.h * P.S * P.x * P.tau := (mul_pos (mul_pos (mul_pos hh hS) hx) (tau_pos H)).le
    linarith
  · have hmjn := mjn_pos H
    have hζ : P.zeta = P.eta + 1 := by simp only [Par.eta]; ring
    have hζ1 := Stub.zeta_ge1 H
    exact core9b hh hS hv hHp hk hD (B1_pos H) (eta_nonneg H) (eta_lt_B1 H) rfl rfl rfl rfl
      (by simp only [Par.B1]; ring) hζ (by simp only [Par.d, Par.n]; ring) hmjn
      (add_pos (mul_pos (hm_pos H) (by linarith)) hn) (Stub.H_le_R H) (Stub.eq4 H)

private theorem eq10 (H : Hyp P) : P.d < P.y := by
  have hh := H.hh0
  have hB0 := Stub.B0_pos H
  have hv := v_pos H
  have hk := hk_pos H
  have e2a := Stub.eq2a H
  have e2b := Stub.eq2b H
  have aDG : P.S * (P.tau / P.B0) ≤ P.alpha := by
    rw [← mul_div_assoc]; exact Stub.alpha_DG H
  have hδ : P.δ * P.v / P.B0 = P.h * P.v * (P.tau / P.B0) := by
    have := hB0.ne'
    simp only [Par.tau]; field_simp
  have hDd : P.D = P.d + P.l := rfl
  have hd : P.d ≤ P.r + (1 - P.r * P.zeta) * P.p
      - ((P.k - P.h) * P.S + P.h * P.v) * (P.tau / P.B0) := by
    linarith [mul_nonneg (sub_pos.2 H.hhk).le (sub_nonneg.2 aDG)]
  have htb0 : 0 ≤ P.tau / P.B0 := (div_pos (tau_pos H) hB0).le
  exact core10 hd (Stub.r_le_y H) (Stub.transv_pos H).2.2 (Stub.v_le_S H) htb0 H.hhk hv hk
    (hp_eq H) (T_pos H) (eq9 H).1 (eta_eq H) (by simp only [Par.eta]; ring) (yB H) (y_pos' H)
    (B1_pos H) (u_nonneg H) (u_lt1 H) (eq9 H).2.1 (C_gt1 H) (A0_ky H)

private lemma eq11pre (H : Hyp P) : P.S * P.T * (P.A1_ - P.u_ * (1 - P.v)) ≤ P.l := by
  have aDG : P.S * (P.tau / P.B0) ≤ P.alpha := by
    rw [← mul_div_assoc]; exact Stub.alpha_DG H
  exact core11pre (Stub.alpha_up H) aDG (eq9 H).1 (eta_eq H) (B1_pos H) (u_nonneg H)
    (Stub.zeta_ge1 H) rfl H.hl0 (T_pos H) (v_pos H) (hp_eq H)

private theorem eq11 (H : Hyp P) :
    P.l ≥ P.S * P.T * (P.C_ * (P.A0_ + (1 - P.A0_) * P.u_) - P.u_ * (1 - P.v)) := by
  have h1 := eq11pre H
  have h2 := (eq9 H).2.1
  have h3 : 0 ≤ P.S * P.T := (mul_pos (hS_pos H) (T_pos H)).le
  linarith [mul_le_mul_of_nonneg_left h2 h3]

private theorem eq12 (H : Hyp P) :
    P.p * P.y ≤ P.l * P.D * max P.v P.y / (P.k * P.S ^ 2) :=
  core12 (eq11 H) (A0_ge_y H) (u_nonneg H) (u_lt1 H) (C_gt1 H) (CD H) (y_pos' H)
    (Stub.y_lt1 H) (v_pos H) (T_pos H) (hS_pos H) (Stub.lm_k H).2.2.1 (hk_pos H) (hp_eq H)

private theorem eq13 (H : Hyp P) :
    P.k * P.y - P.q ≤ P.p * P.y * P.k ^ 2 * P.Sig / P.l := by
  have hl := H.hl0
  have hN := H.hN0
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  have hmain : P.l * (P.k * P.M - P.q * P.N) ≤ (P.k * P.w - (P.m - 2 * P.l) * P.x) ^ 2 / 4 := by
    rcases le_total 0 P.nu with hnu | hnu
    · have h := H.hnupos hnu
      rw [gAnu] at h
      simp only [Par.q] at h ⊢
      linarith [sq_nonneg (P.k * P.w - P.m * P.x), h]
    · have h := H.hnuneg hnu
      rw [gAX] at h
      simp only [Par.q] at h ⊢
      linarith [sq_nonneg ((P.k * P.w - (P.m - 2 * P.l) * P.x) / 2 - P.f)]
  have hfin : P.l * (P.k * P.M - P.q * P.N) ≤ P.w ^ 2 * (P.k ^ 2 * P.Sig) := by
    linarith [hmain, sq_bound H]
  have e1 : P.k * P.y - P.q = (P.k * P.M - P.q * P.N) / P.N := by
    have := hN.ne'
    simp only [Par.y]; field_simp
  have e2 : P.p * P.y * P.k ^ 2 * P.Sig / P.l = P.w ^ 2 * (P.k ^ 2 * P.Sig) / (P.N * P.l) := by
    have := hN.ne'; have := hM.ne'; have := hl.ne'
    simp only [Par.p, Par.y]; field_simp
  rw [e1, e2, div_le_div_iff₀ hN (mul_pos hN hl)]
  linarith [mul_le_mul_of_nonneg_right hfin hN.le]

private theorem eq14 (H : Hyp P) : P.y ≤ 1 - P.D * (1 - P.D) / (P.k * P.S) := by
  obtain ⟨hlm, hmk, hD, hDk⟩ := Stub.lm_k H
  have hl := H.hl0
  have hk := hk_pos H
  have hS := hS_pos H
  have hy := y_pos' H
  have e13 := eq13 H
  have e12 := eq12 H
  have hsig := sigD H
  have hX : 0 ≤ P.p * P.y := by
    rw [hp_eq H]; exact mul_nonneg (mul_pos (T_pos H) (v_pos H)).le hy.le
  have hmax : max P.v P.y ≤ P.S := by
    refine max_le (Stub.v_le_S H) ?_
    have := Stub.y_lt1 H
    simp only [Par.S]; linarith
  have hX2 : P.p * P.y * (P.k * P.S) ≤ P.l * P.D := by
    have h0 : P.p * P.y ≤ P.l * P.D * P.S / (P.k * P.S ^ 2) :=
      le_trans e12 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax (mul_pos hl hD).le) (by positivity))
    rw [le_div_iff₀ (by positivity)] at h0
    have h3 : (P.p * P.y * (P.k * P.S)) * P.S ≤ (P.l * P.D) * P.S := by linarith [h0]
    exact le_of_mul_le_mul_right h3 hS
  rw [le_div_iff₀ hl] at e13
  have h4 : (P.k * P.y - P.q) * P.l ≤ P.p * P.y * P.D ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hsig hX]
  have h5 : P.l * ((P.k * P.y - P.q) * (P.k * P.S)) ≤ P.l * P.D ^ 3 := by
    have := mul_le_mul_of_nonneg_right h4 (mul_pos hk hS).le
    have h6 := mul_le_mul_of_nonneg_right hX2 (sq_nonneg P.D)
    linarith [this, h6]
  have hq : P.q = P.k - P.D := by simp only [Par.q, Par.D, Par.d]; ring
  have hD2 : P.D ^ 2 ≤ P.k * (P.l + P.D) := by
    have : P.D = P.k - P.m + P.l := by simp only [Par.D, Par.d]
    nlinarith only [mul_pos hk hl, mul_pos (sub_pos.2 hlm) hD, hk, hl, hD, hDk]
  exact core14 hk hl hD rfl hq hD2 (le_of_mul_le_mul_left h5 hl)

private theorem eq15 (H : Hyp P) :
    P.T ≤ P.l * P.D / (P.k * P.S ^ 2 * P.y) ∧ P.T / P.v ≤ P.l / (P.k * P.S ^ 2 * P.y) :=
  core15 (eq11 H) (A0_ge_y H) (u_nonneg H) (u_lt1 H) (CD H) (C_gt1 H) (y_pos' H) (v_pos H)
    (T_pos H) (hS_pos H) (Stub.lm_k H).2.2.1 (hk_pos H) (v_ge_D H) (eq14 H)

private theorem eq18 (H : Hyp P) : 1 / 2 ≤ P.h → P.h ^ 2 * P.T / P.v ≤ 4 * P.l / (3 * P.S) := by
  intro hh
  have hv := v_pos H
  have hA1v : P.h * P.S ≤ P.A1_ * P.v := by
    have e : P.A1_ * P.v = P.h * P.S / P.H := by
      have := hv.ne'; have := (H_pos H).ne'
      simp only [Par.A1_]; field_simp
    rw [e, le_div_iff₀ (H_pos H)]
    nlinarith only [mul_pos H.hh0 (hS_pos H), H_le_one H]
  exact core18 (eq11pre H) hA1v (u_nonneg H) (u_lt1 H) hv (T_pos H)
    (by simp only [Par.S]; linarith [H.hl0]) hh (lt_trans H.hhk H.hk1)

end claims

end G10.P_S3

alias G10.Stub.eq10 := G10.P_S3.eq10
alias G10.Stub.eq12 := G10.P_S3.eq12
alias G10.Stub.eq13 := G10.P_S3.eq13
alias G10.Stub.eq15 := G10.P_S3.eq15
alias G10.Stub.eq18 := G10.P_S3.eq18

namespace G10.P_S4
open G10 G10.Par
noncomputable section
variable {P : Par}

private theorem lam_eq (H : Hyp P) : P.lam18 = P.f + P.l * P.n * P.B0 / P.G := by
  have hG := Stub.G_eq H
  have hden := H.hden
  have hl := H.hl0
  have hG' := Stub.G_pos H
  have h1 : P.lam18 = (P.b * P.n + P.e * (1 - P.h)) / (P.c * (1 - P.h) - P.a * P.n) := rfl
  have key : P.b * P.n + P.e * (1 - P.h) = P.f * (P.c * (1 - P.h) - P.a * P.n) + P.n * P.B0 := by
    simp only [Par.b, Par.e, Par.B0, Par.a, Par.c, Par.n, Par.S]
    field_simp
    ring
  rw [h1, hG, key]
  generalize P.c * (1 - P.h) - P.a * P.n = den at *
  field_simp

private theorem eq16 (H : Hyp P) :
    P.n / P.T ≤ P.G * (P.K_ / P.v - P.zeta) + P.n * (P.S + (P.h + P.l) * P.eta) := by
  have hw := Stub.w_pos H
  have hM := Stub.M_pos H
  have hB := Stub.B0_pos H
  have hG := Stub.G_pos H
  have hl := H.hl0
  have hN := H.hN0
  have hv : 0 < P.v := by unfold Par.v; positivity
  have hT : 0 < P.T := by unfold Par.T; positivity
  have hW := H.hW18
  rw [lam_eq H] at hW
  simp [Par.gram, Par.Ov, Par.Zv, Par.Xv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at hW
  have hwT : P.w = P.T * P.B0 := by unfold Par.T; field_simp
  have hMv : P.M = P.T * P.B0 ^ 2 / P.v := by
    unfold Par.v; rw [hwT]; unfold Par.T; field_simp
  have hxz : P.x = P.zeta * (P.T * P.B0) := by
    rw [← hwT]; unfold Par.zeta; field_simp
  have hNj : P.N = P.j * (P.T * P.B0 ^ 2 / P.v) := by
    rw [← hMv]; unfold Par.j; field_simp
  have hK : P.K_ = P.S + (P.h + P.l) * (P.j - 1) := rfl
  have hη : P.eta = P.zeta - 1 := rfl
  rw [hK, hη]
  have hD : P.G * ((P.S + (P.h + P.l) * (P.j - 1)) / P.v - P.zeta) + P.n * (P.S + (P.h + P.l) * (P.zeta - 1)) - P.n / P.T
      = - (P.G / (P.l * P.B0 ^ 2 * P.T)) * 
        (P.l * (-(P.h + P.l) * P.N - (1 - P.h) * P.M + P.B0 * P.x) + (P.l * P.n * P.B0 / P.G) * (-(P.h + P.l) * P.x - (1 - P.h) * P.w + P.B0)) := by
    rw [hNj, hMv, hxz, hwT]
    have : P.S = 1 + P.l := rfl
    rw [this]
    field_simp
    ring
  have hE : 0 ≤ - (P.G / (P.l * P.B0 ^ 2 * P.T)) *
        (P.l * (-(P.h + P.l) * P.N - (1 - P.h) * P.M + P.B0 * P.x) + (P.l * P.n * P.B0 / P.G) * (-(P.h + P.l) * P.x - (1 - P.h) * P.w + P.B0)) := by
    have hpos : 0 < P.G / (P.l * P.B0 ^ 2 * P.T) := by positivity
    have hneg : (P.l * (-(P.h + P.l) * P.N - (1 - P.h) * P.M + P.B0 * P.x) + (P.l * P.n * P.B0 / P.G) * (-(P.h + P.l) * P.x - (1 - P.h) * P.w + P.B0)) ≤ 0 := by
      unfold Par.B0 at *
      linarith [hW]
    nlinarith only [hpos, hneg]
  linarith

private theorem hj1 (H : Hyp P) : 1 < P.j := by
  have hy := Stub.y_lt1 H
  have hM := Stub.M_pos H
  have hN := H.hN0
  unfold Par.y at hy
  rw [div_lt_one hN] at hy
  unfold Par.j
  rw [lt_div_iff₀ hM]; linarith

private theorem hyj (H : Hyp P) : P.y * P.j = 1 := by
  have hM := Stub.M_pos H
  have hN := H.hN0
  unfold Par.y Par.j; field_simp

private theorem gtmd (H : Hyp P) : P.G < P.m * P.D := by
  have hh := H.hh0
  have hhk := H.hhk
  have hl := H.hl0
  have hB := Stub.B0_pos H
  have hk : 0 < P.k := lt_trans hh hhk
  have hz1 := Stub.zeta_ge1 H
  have hlm := Stub.lm_k H
  have hm : 0 < P.m := lt_trans hl hlm.1
  have hn : 0 < P.n := by unfold Par.n; linarith [H.hk1]
  have hkR : P.k * P.R = P.K0 / P.B0 := by unfold Par.R; field_simp
  have hlb : 0 < P.l * (1 - P.δ) - P.h * P.f := by
    have := mul_pos hl H.hb0
    have e : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by unfold Par.b; field_simp
    linarith
  have hRlow : P.h * (P.k + P.l) < P.k * P.R * (P.h + P.l) := by
    rw [hkR, div_mul_eq_mul_div, lt_div_iff₀ hB]
    unfold Par.K0 Par.B0
    linarith [mul_pos (sub_pos.2 hhk) hlb]
  have hRpos : 0 < P.R := by
    have := Stub.kR_gt_h H
    by_contra hc
    have : P.k * P.R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 hc)
    linarith
  have e6 := Stub.eq6 H
  have hd1 : 1 - P.d = P.m + P.n := by unfold Par.d Par.n; ring
  rw [hd1] at e6
  have hmn : 0 < P.m + P.n := by linarith
  have hmR : P.m * P.R ≤ P.h := by
    have h1 : P.m * P.R * (P.m + P.n) ≤ P.m * P.R * (P.m * P.zeta + P.n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    have h2 : P.m * P.R * (P.m + P.n) ≤ P.h * (P.m + P.n) := le_trans h1 e6
    exact le_of_mul_le_mul_right h2 hmn
  have h3 : P.m * (P.k + P.l) < P.k * (P.h + P.l) := by
    have : P.m * (P.h * (P.k + P.l)) < P.m * (P.k * P.R * (P.h + P.l)) := mul_lt_mul_of_pos_left hRlow hm
    have h4 : P.k * (P.h + P.l) * (P.m * P.R) ≤ P.k * (P.h + P.l) * P.h := mul_le_mul_of_nonneg_left hmR (by positivity)
    have : P.h * (P.m * (P.k + P.l)) < P.h * (P.k * (P.h + P.l)) := by linarith
    exact lt_of_mul_lt_mul_left this hh.le
  have h5 : P.m < P.h + P.l := by
    by_contra hc
    push Not at hc
    nlinarith only [mul_pos hl hk, mul_pos hh hl, h3, hh, hc, hhk, hl]
  have : P.G - P.m * P.D = (P.m + P.n) * (P.m - P.h - P.l) := by
    unfold Par.G Par.D Par.d Par.n; ring
  linarith [mul_pos hmn (sub_pos.2 h5)]

private theorem Kv_le (H : Hyp P) : P.K_ / P.v ≤ P.k * P.S / (P.m * P.D) := by
  have hh := H.hh0
  have hhk := H.hhk
  have hl := H.hl0
  have hk : 0 < P.k := lt_trans hh hhk
  have hlm := Stub.lm_k H
  have hm : 0 < P.m := lt_trans hl hlm.1
  have hn : 0 < P.n := by unfold Par.n; linarith [H.hk1]
  have hG := Stub.G_pos H
  have hw := Stub.w_pos H
  have hM := Stub.M_pos H
  have hB := Stub.B0_pos H
  have hv : 0 < P.v := by unfold Par.v; positivity
  have hα := Stub.alpha_pos H
  have hj := hj1 H
  have hS : 0 < P.S := by unfold Par.S; linarith
  have e5 := Stub.eq5 H
  have e2 := Stub.eq2a H
  have hmD : 0 < P.m * P.D := mul_pos hm hlm.2.2.1
  have hd1 : 1 - P.d = P.m + P.n := by unfold Par.d Par.n; ring
  have hmn : 0 < P.m + P.n := by linarith
  rw [div_le_div_iff₀ hv hmD]
  -- (m+n) K <= S (m j + n)
  have hK : (P.m + P.n) * P.K_ ≤ P.S * (P.m * P.j + P.n) := by
    have : P.S * (P.m * P.j + P.n) - (P.m + P.n) * P.K_ = P.G * (P.j - 1) := by
      unfold Par.K_ Par.B1 Par.G Par.S Par.n; ring
    linarith [mul_pos hG (sub_pos.2 hj)]
  -- m D (m j + n) <= k (m+n) v
  have hX : P.m * P.D * (P.m * P.j + P.n) ≤ P.k * (P.m + P.n) * P.v := by
    have e1 : P.m * (P.m * P.j + P.n) ≤ P.k * (P.m + P.n) + P.k * P.n * P.alpha := by
      rw [hd1] at e5
      unfold Par.B1 Par.d Par.n at *
      linarith [e5]
    have hD0 := hlm.2.2.1
    have e3 : P.D * (P.k * P.n * P.alpha) ≤ P.k * (P.m + P.n) * (P.k - P.h) * P.alpha := by
      have : P.k * (P.m + P.n) * (P.k - P.h) * P.alpha - P.D * (P.k * P.n * P.alpha) = P.k * P.G * P.alpha := by
        unfold Par.G Par.D Par.d Par.n; ring
      linarith [mul_pos (mul_pos hk hG) hα]
    have e4 : P.k * (P.m + P.n) * (P.D + (P.k - P.h) * P.alpha) ≤ P.k * (P.m + P.n) * P.v :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith [mul_le_mul_of_nonneg_left e1 hD0.le]
  have : P.K_ * (P.m * P.D) * (P.m + P.n) ≤ P.k * P.S * P.v * (P.m + P.n) := by
    linarith [mul_le_mul_of_nonneg_left hK hmD.le, mul_le_mul_of_nonneg_left hX hS.le]
  exact le_of_mul_le_mul_right this hmn

private theorem GQ_le (H : Hyp P) : P.G * (P.K_ / P.v - P.zeta) ≤ P.k * P.S - P.m * P.D := by
  have hl := H.hl0
  have hlm := Stub.lm_k H
  have hm : 0 < P.m := lt_trans hl hlm.1
  have hG := Stub.G_pos H
  have hz1 := Stub.zeta_ge1 H
  have hGm := gtmd H
  have hmD : 0 < P.m * P.D := mul_pos hm hlm.2.2.1
  have hQ := Kv_le H
  have hQ' : P.K_ / P.v * (P.m * P.D) ≤ P.k * P.S := by
    rwa [le_div_iff₀ hmD] at hQ
  have hS : 1 < P.S := by unfold Par.S; linarith
  have hk1 := H.hk1
  have hkS : P.m * P.D ≤ P.k * P.S := by nlinarith [mul_pos hm hlm.2.2.1, hlm.2.1, hlm.2.2.2]
  rcases le_or_gt 1 (P.K_ / P.v) with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hGm.le), hQ', h, hGm, hG, hz1]
  · nlinarith [mul_pos hG (sub_pos.2 h)]

private theorem eq17 (H : Hyp P) :
    P.n * (1 - P.T * P.S / P.y) ≤ P.T * (P.k * P.S - P.m * P.D) := by
  have hw := Stub.w_pos H
  have hB := Stub.B0_pos H
  have hT : 0 < P.T := by unfold Par.T; positivity
  have hn : 0 < P.n := by unfold Par.n; linarith [H.hk1]
  have e16 := eq16 H
  have hj := hj1 H
  have hη := Stub.zeta_lt_j H
  have hh1 : P.h < 1 := lt_trans H.hhk H.hk1
  have hl := H.hl0
  have hSy : P.S / P.y = P.S * P.j := by
    have := hyj H
    have hy : P.y ≠ 0 := by intro h; rw [h] at this; simp at this
    rw [div_eq_iff hy]; linear_combination (-P.S) * this
  have hK : P.S + (P.h + P.l) * P.eta ≤ P.S * P.j := by
    unfold Par.eta; unfold Par.S at *
    linarith [mul_nonneg (add_pos H.hh0 hl).le (sub_nonneg.2 hη.le), mul_nonneg (sub_nonneg.2 hh1.le) (sub_nonneg.2 hj.le)]
  have h1 := GQ_le H
  have h2 : P.n / P.T ≤ P.k * P.S - P.m * P.D + P.n * (P.S * P.j) := by
    have := mul_le_mul_of_nonneg_left hK hn.le
    linarith
  rw [div_le_iff₀ hT] at h2
  rw [mul_div_assoc, hSy]
  linarith [h2]

set_option maxHeartbeats 1600000 in
private theorem n_lt_z (H : Hyp P) : P.n < P.z ∧ P.n * P.S < P.z := by
  have hh := H.hh0
  have hhk := H.hhk
  have hl := H.hl0
  have hk : 0 < P.k := lt_trans hh hhk
  have hlm := Stub.lm_k H
  have hm : 0 < P.m := lt_trans hl hlm.1
  have hn : 0 < P.n := by unfold Par.n; linarith [H.hk1]
  have hG := Stub.G_pos H
  have hw := Stub.w_pos H
  have hM := Stub.M_pos H
  have hB := Stub.B0_pos H
  have hv : 0 < P.v := by unfold Par.v; positivity
  have hT : 0 < P.T := by unfold Par.T; positivity
  have hz1 := Stub.zeta_ge1 H
  have hGm := gtmd H
  have hmD : 0 < P.m * P.D := mul_pos hm hlm.2.2.1
  have hz0 : 0 < P.z := by unfold Par.z; have := H.hg1; positivity
  have hzl : P.z < 1 := by unfold Par.z; have := H.hg1; rw [div_lt_one (by linarith)]; exact H.hg1
  have hS : P.S = 1 + P.l := rfl
  have hd1 : 1 - P.d = P.m + P.n := by unfold Par.d Par.n; ring
  have e8 := (Stub.eq8 H).1
  rw [hd1] at e8
  have hmn : 0 < P.m + P.n := by linarith
  have hS0 : 1 < P.S := by rw [hS]; linarith
  have hA0 : 0 < P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n) := by
    have : 0 < P.zeta := by linarith
    positivity
  have hTA : P.T * (P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n)) ≤ P.z * (P.m + P.n) := by
    rwa [le_div_iff₀ hA0] at e8
  have hj := hj1 H
  have hK0 : 0 < P.K_ := by
    unfold Par.K_ Par.B1; unfold Par.S; linarith [mul_pos (add_pos hh hl) (sub_pos.2 hj)]
  have hQ0 : 0 < P.K_ / P.v := by positivity
  have hη0 : 0 ≤ P.zeta - 1 := by linarith
  have e16 := eq16 H
  rw [div_le_iff₀ hT] at e16
  have hKv := Kv_le H
  have hQ' : P.K_ / P.v * (P.m * P.D) ≤ P.k * P.S := by rwa [le_div_iff₀ hmD] at hKv
  have hGQ : P.G * (P.K_ / P.v) < P.k * P.S := by
    linarith [mul_lt_mul_of_pos_right hGm hQ0]
  have hη : P.eta = P.zeta - 1 := rfl
  rw [hη] at e16
  have hmS : P.m * P.S - (P.m + P.n) * (P.h + P.l) = P.G := by unfold Par.G Par.S Par.n; ring
  have hGζ : 0 < P.G * P.zeta := mul_pos hG (by linarith)
  have hXlt : P.G * (P.K_ / P.v - P.zeta) + P.n * (P.S + (P.h + P.l) * (P.zeta - 1))
      < P.k * P.S + P.n * P.S + P.n * ((P.h + P.l) * (P.zeta - 1)) := by
    linarith
  have hX0 : 0 < P.G * (P.K_ / P.v - P.zeta) + P.n * (P.S + (P.h + P.l) * (P.zeta - 1)) := by
    by_contra hc
    push Not at hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hc hT.le]
  set X := P.G * (P.K_ / P.v - P.zeta) + P.n * (P.S + (P.h + P.l) * (P.zeta - 1)) with hXdef
  set A := P.S * (1 + P.l * P.zeta) * (P.m * P.zeta + P.n) with hAdef
  have hA1 : P.n * A ≤ P.z * (P.m + P.n) * X := by
    calc P.n * A ≤ (X * P.T) * A := mul_le_mul_of_nonneg_right e16 hA0.le
      _ = (P.T * A) * X := by ring
      _ ≤ (P.z * (P.m + P.n)) * X := mul_le_mul_of_nonneg_right hTA hX0.le
  have hA2 : P.z * (P.m + P.n) * X < P.z * (P.m + P.n) * (P.k * P.S + P.n * P.S + P.n * ((P.h + P.l) * (P.zeta - 1))) :=
    mul_lt_mul_of_pos_left hXlt (by positivity)
  have hAlow : (P.m + P.n) * P.S ^ 2 + P.z * (P.m + P.n) * (P.h + P.l) * (P.zeta - 1) ≤ A := by
    have e1 : 1 + P.l * P.zeta = P.S + P.l * (P.zeta - 1) := by rw [hS]; ring
    have e2 : P.m * P.zeta + P.n = (P.m + P.n) + P.m * (P.zeta - 1) := by ring
    have hA : A = P.S * (P.S + P.l * (P.zeta - 1)) * ((P.m + P.n) + P.m * (P.zeta - 1)) := by
      rw [hAdef, e1, e2]
    have h1 : (P.m + P.n) * (P.h + P.l) ≤ P.m * P.S := by linarith
    have h2 : P.z * ((P.m + P.n) * (P.h + P.l)) ≤ P.m * P.S := by
      have : P.z * ((P.m + P.n) * (P.h + P.l)) ≤ (P.m + P.n) * (P.h + P.l) :=
        mul_le_of_le_one_left (by positivity) hzl.le
      linarith
    have h3 : P.m * P.S ≤ P.m * P.S ^ 2 := by
      have : P.S ≤ P.S ^ 2 := by nlinarith only [hS0]
      exact mul_le_mul_of_nonneg_left this hm.le
    have h4 : P.z * (P.m + P.n) * (P.h + P.l) * (P.zeta - 1) ≤ P.m * P.S ^ 2 * (P.zeta - 1) := by
      have := mul_le_mul_of_nonneg_right (le_trans h2 h3) hη0
      calc P.z * (P.m + P.n) * (P.h + P.l) * (P.zeta - 1)
          = (P.z * ((P.m + P.n) * (P.h + P.l))) * (P.zeta - 1) := by ring
        _ ≤ (P.m * P.S) * (P.zeta - 1) := mul_le_mul_of_nonneg_right h2 hη0
        _ ≤ P.m * P.S ^ 2 * (P.zeta - 1) := by
          exact mul_le_mul_of_nonneg_right h3 hη0
    have key : A = (P.m + P.n) * P.S ^ 2 + P.m * P.S ^ 2 * (P.zeta - 1)
        + P.S * P.l * (P.zeta - 1) * ((P.m + P.n) + P.m * (P.zeta - 1)) := by
      rw [hA]; ring
    have hpos : 0 ≤ P.S * P.l * (P.zeta - 1) * ((P.m + P.n) + P.m * (P.zeta - 1)) := by
      have : 0 ≤ P.S := by linarith
      positivity
    linarith
  have hfin : P.n * ((P.m + P.n) * P.S ^ 2 + P.z * (P.m + P.n) * (P.h + P.l) * (P.zeta - 1)) <
      P.z * (P.m + P.n) * (P.k * P.S + P.n * P.S + P.n * ((P.h + P.l) * (P.zeta - 1))) := by
    linarith [mul_le_mul_of_nonneg_left hAlow hn.le]
  have hkn : P.k + P.n = 1 := by unfold Par.n; ring
  have hmain : P.n * P.S < P.z := by
    have : (P.m + P.n) * (P.n * P.S * P.S) < (P.m + P.n) * (P.z * P.S) := by
      have e : P.z * (P.m + P.n) * (P.k * P.S + P.n * P.S) = (P.m + P.n) * (P.z * P.S) := by
        rw [show P.k * P.S + P.n * P.S = P.S * (P.k + P.n) by ring, hkn]; ring
      linarith [hfin, e]
    have h5 := lt_of_mul_lt_mul_left this hmn.le
    have := lt_of_mul_lt_mul_right h5 (by linarith : (0:ℝ) ≤ P.S)
    exact this
  refine ⟨?_, hmain⟩
  linarith [mul_pos hn (sub_pos.2 hS0)]

end
end G10.P_S4

alias G10.Stub.eq17 := G10.P_S4.eq17
alias G10.Stub.n_lt_z := G10.P_S4.n_lt_z

namespace G10
namespace P_S5
open Par

/-! ### pure real cores -/

private theorem pr20 (k m l y n : ℝ) (hn : n = 1 - k) (hy0 : 0 < y)
    (h : m ^ 2 * ((1 - y) / y) ≤ (1 - (k - m)) * (k - m) + k * n * (l * ((1 - y) / y))) :
    m * (m - k * y) ≤ n * ((k - m) * y + k * l * (1 - y)) := by
  have h2 : m ^ 2 * (1 - y) ≤ ((1 - (k - m)) * (k - m)) * y + k * n * l * (1 - y) := by
    have h1 := mul_le_mul_of_nonneg_left h hy0.le
    have e1 : y * (m ^ 2 * ((1 - y) / y)) = m ^ 2 * (1 - y) := by field_simp
    have e2 : y * (k * n * (l * ((1 - y) / y))) = k * n * l * (1 - y) := by field_simp
    rw [mul_add, e1, e2] at h1
    linarith
  subst hn
  linarith [h2]

private theorem pr21 (k m l y n z : ℝ) (hn : n = 1 - k) (hz0 : 0 < z) (hnz : n < z) (hm0 : 0 < m)
    (hmk : m < k) (hk1 : k < 1) (hl : l = m * z) (hyd : k - m < y) (hy0 : 0 < y) (hy1 : y < 1)
    (h20 : m * (m - k * y) ≤ n * ((k - m) * y + k * l * (1 - y))) :
    k * (1 / 2 - n * z) ≤ y := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := by rw [hn]; linarith
  have hnz0 : 0 ≤ k * n * z := by positivity
  by_cases hc : 2 * m ≤ k
  · linarith
  · push Not at hc
    have hd : k - m < m := by linarith
    have h1 : m * (m - k * y - n * y - n * k * z * (1 - y)) ≤ 0 := by
      subst hl
      linarith [mul_nonneg hn0.le (mul_nonneg hy0.le (sub_nonneg.2 hd.le))]
    have h2 : m - k * y - n * y - n * k * z * (1 - y) ≤ 0 := by
      by_contra hc2
      push Not at hc2
      linarith [mul_pos hm0 hc2]
    have h3 : n * k * z * (1 - y) ≤ n * k * z := by
      have : 0 ≤ n * k * z * y := by positivity
      linarith
    subst hn
    linarith

private theorem mD_le (k m z : ℝ) (hz : z ≤ 1 / 10) :
    m * (k - m + m * z) ≤ 278 / 1000 * k ^ 2 := by
  linarith [sq_nonneg (m - 5 / 9 * k), mul_nonneg (sq_nonneg m) (sub_nonneg.2 hz), sq_nonneg k]

private theorem mono_aux (a x0 x : ℝ) (hx : x ≤ x0) (h : x + x0 ≤ a) : (a - x) * x ≤ x0 * (a - x0) := by
  linarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 h)]

set_option maxHeartbeats 2000000 in
private theorem pr22 (k m z y n T l D S : ℝ) (hz0 : 0 < z) (hz : z ≤ 1 / 10) (hn : n = 1 - k)
    (hnz : n < z) (hk1 : k < 1) (hm0 : 0 < m) (hmk : m < k) (hl : l = m * z)
    (hD : D = k - m + l) (hS : S = 1 + l) (hy : 49 / 100 * k < y)
    (h15 : T * (k * S ^ 2 * y) ≤ l * D) (h17 : n * (y - T * S) ≤ T * (k * S - m * D) * y) :
    n < 51 / 100 * z := by
  have hk9 : 9 / 10 < k := by linarith
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := by rw [hn]; linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hy0 : 0 < y := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hmD : m * D ≤ 278 / 1000 * k ^ 2 := by rw [hD, hl]; exact mD_le k m z hz
  have hmD0 : 0 ≤ m * D := by positivity
  have hlD : l * D ≤ z * (278 / 1000 * k ^ 2) := by
    have : l * D = z * (m * D) := by rw [hl]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hmD hz0.le
  have hy2 : 2401 / 10000 * k ^ 2 ≤ y ^ 2 := by nlinarith only [hn, hz0, hy, hz, hnz, hk1]
  have e1 : k * y ^ 2 ≤ k * S * y * y := by
    have := mul_nonneg (mul_nonneg hk0.le (sq_nonneg y)) (sub_nonneg.2 hS1)
    linarith
  have e2 : 2401 / 10000 * k ^ 3 ≤ k * y ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hy2 hk0.le]
  have e3 : z * (278 / 1000 * k ^ 2) ≤ 278 / 10000 * k ^ 2 := by nlinarith only [sq_nonneg k, hz]
  have e4 : 278 / 10000 * k ^ 2 ≤ 129 / 1000 * (2401 / 10000) * k ^ 3 := by
    linarith [mul_nonneg (sq_nonneg k) (sub_nonneg.2 hk9.le)]
  have hB : l * D ≤ 129 / 1000 * (k * S * y * y) := by linarith
  have hTS : T * S ≤ 129 / 1000 * y := by
    by_contra hc
    push Not at hc
    have hp : 0 < k * S * y := by positivity
    linarith [mul_pos hp (sub_pos.2 hc)]
  have hc1 : 0 ≤ k * S - m * D := by nlinarith only [hz, hn, hS, hmD, hz0, hk1, hl0, hnz]
  have hA : n * (871 / 1000 * y) ≤ n * (y - T * S) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0.le
  have hC : n * (y - T * S) * (k * S ^ 2) ≤ (k * S - m * D) * (l * D) := by
    calc n * (y - T * S) * (k * S ^ 2) ≤ T * (k * S - m * D) * y * (k * S ^ 2) :=
          mul_le_mul_of_nonneg_right h17 (by positivity)
      _ = (k * S - m * D) * (T * (k * S ^ 2 * y)) := by ring
      _ ≤ (k * S - m * D) * (l * D) := mul_le_mul_of_nonneg_left h15 hc1
  have q1 : 278 / 1000 * k * S - 77284 / 1000000 * k ^ 2 ≤ 2058 / 10000 * S ^ 2 := by
    have hSk : 0 ≤ S - k := by linarith
    linarith [mul_nonneg hk0.le hSk, sq_nonneg (S - k), sq_nonneg k]
  have q2 := mul_le_mul_of_nonneg_left q1 (sq_nonneg k)
  have hmono : (k * S - m * D) * (m * D) ≤ 278 / 1000 * k ^ 2 * (k * S - 278 / 1000 * k ^ 2) := by
    apply mono_aux _ _ _ hmD
    have h1 : k ≤ k * S := by
      have := mul_le_mul_of_nonneg_left hS1 hk0.le
      linarith
    have h2 := mul_nonneg hk0.le (sub_nonneg.2 hk1.le)
    linarith [h1, h2, hmD]
  have hE : (k * S - m * D) * (m * D) ≤ 42 / 100 * (k * S ^ 2 * y) := by
    have h3 : 2058 / 10000 * (k ^ 2 * S ^ 2) ≤ 42 / 100 * (k * S ^ 2 * y) := by
      have : 0 ≤ k * S ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hy.le this]
    have eq : 278 / 1000 * k ^ 2 * (k * S - 278 / 1000 * k ^ 2)
        = k ^ 2 * (278 / 1000 * k * S - 77284 / 1000000 * k ^ 2) := by ring
    linarith [hmono, q2, h3, eq]
  have hlast : (k * S - m * D) * (l * D) = z * ((k * S - m * D) * (m * D)) := by rw [hl]; ring
  have hkS : 0 ≤ k * S ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right hA hkS
  have h5 := mul_le_mul_of_nonneg_left hE hz0.le
  have h6 : (n * (871 / 1000) - 42 / 100 * z) * (k * S ^ 2 * y) ≤ 0 := by linarith
  have h7 : n * (871 / 1000) - 42 / 100 * z ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hc (show 0 < k * S ^ 2 * y by positivity)]
  linarith

private theorem pr_T (k m z y T l D S : ℝ) (hz0 : 0 < z) (hz : z ≤ 1 / 10) (hk1 : k < 1) (hk0 : 9 / 10 < k)
    (hm0 : 0 < m) (hl : l = m * z) (hD : D = k - m + l) (hS : S = 1 + l)
    (hy : 4949 / 10000 * k < y) (h15 : T * (k * S ^ 2 * y) ≤ l * D) :
    T ≤ 564 / 1000 * z := by
  have hmD : m * D ≤ 278 / 1000 * k ^ 2 := by rw [hD, hl]; exact mD_le k m z hz
  have hlD : l * D ≤ z * (278 / 1000 * k ^ 2) := by
    have : l * D = z * (m * D) := by rw [hl]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hmD hz0.le
  have hl0 : 0 < l := by rw [hl]; positivity
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hk0' : 0 < k := by linarith
  by_contra hc
  push Not at hc
  have hT0 : 0 < T := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 4949 / 10000 * k ^ 2 ≤ k * S ^ 2 * y := by
    have h2 : 1 ≤ S ^ 2 := by nlinarith only [hS, hk1, hl0, hk0]
    have h3 : 0 ≤ k * y * (S ^ 2 - 1) := mul_nonneg (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hy.le hk0'.le]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hT0.le, mul_pos hz0 (sq_pos_of_pos hk0'), h15, hlD,
    h1, hT0, hz0, hk0', hc]

private theorem pr_th (k θ z y D Sg : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 < z) (hz : z ≤ 1 / 10) (hD : D = k * (1 - θ * (1 - z)))
    (hS : Sg = (1 - θ + 2 * θ * z) ^ 2 / 4) (h : k * y - k * θ * (1 - z) ≤ k * D * Sg)
    (hy : 469 / 1000 < y) : 38 / 100 < θ := by
  by_contra hc
  push Not at hc
  have hq : 0 ≤ 1 - θ * (1 - z) := by nlinarith only [hθ1, hk0, hk1, hθ0, hz0]
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD1 : D ≤ 1 - 9 / 10 * θ := by
    rw [hD]
    linarith [mul_nonneg hθ0 (sub_nonneg.2 hz), mul_nonneg hq (sub_nonneg.2 hk1.le)]
  have hS0 : 0 ≤ Sg := by rw [hS]; positivity
  have hS1 : Sg ≤ (1 - 8 / 10 * θ) ^ 2 / 4 := by
    rw [hS]
    have h1 : 0 ≤ 1 - θ + 2 * θ * z := by nlinarith only [hc, hθ0, hz0]
    have h2 : 1 - θ + 2 * θ * z ≤ 1 - 8 / 10 * θ := by nlinarith only [hk0, hk1, hθ0, hz]
    have := pow_le_pow_left₀ h1 h2 2
    linarith
  have hy1 : y ≤ θ * (1 - z) + D * Sg := by
    have : k * (y - θ * (1 - z) - D * Sg) ≤ 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hk0 (sub_pos.2 hcon)]
  have h3 : D * Sg ≤ (1 - 9 / 10 * θ) * ((1 - 8 / 10 * θ) ^ 2 / 4) :=
    mul_le_mul hD1 hS1 hS0 (by linarith)
  nlinarith only [mul_nonneg hθ0 (sub_nonneg.2 hc), mul_nonneg hθ0 hθ0,
    mul_nonneg (mul_nonneg hθ0 hθ0) (sub_nonneg.2 hc), hc, hy1, h3, hθ0, hz0, hz, hk0, hy, hk1]

set_option maxHeartbeats 2000000 in
private theorem pr_ratio (k m l y n z : ℝ) (hn : n = 1 - k) (hz0 : 0 < z) (hz : z ≤ 1 / 10)
    (hnz : n < 51 / 100 * z) (hk : 949 / 1000 < k) (hk1 : k < 1) (hm0 : 0 < m) (hmk : m < k)
    (hl : l = m * z) (hy : 469 / 1000 < y) (hy1 : y < 1) (hyd : k - m < y)
    (h20 : m * (m - k * y) ≤ n * ((k - m) * y + k * l * (1 - y))) :
    m / k / y < 10625 / 10000 ∧ l / y < 101 / 1000 := by
  have hk0 : 0 < k := by linarith
  have hy0 : 0 < y := by linarith
  have hn0 : 0 < n := by rw [hn]; linarith
  have hn51 : n < 51 / 1000 := by linarith
  have hnz2 : n * z < 51 / 10000 := by nlinarith only [hz, hz0, hnz]
  rcases le_or_gt m (k * y) with hc | hc
  · constructor
    · rw [div_div, div_lt_iff₀ (by positivity)]
      linarith
    · rw [div_lt_iff₀ hy0, hl]
      nlinarith only [mul_le_mul_of_nonneg_right hc hz0.le, mul_pos hk0 hy0, hn, hc, hz0, hnz, hy,
        hyd, hz, hk1, hm0, hy1]
  · have hkd : k * (k - m) < m := by nlinarith only [hn, hz0, hnz, hm0, hy, hyd, hc, hz]
    have h1 : m * (k * (m - k * y) - n * y - n * k ^ 2 * z * (1 - y)) ≤ 0 := by
      subst hl
      linarith [mul_nonneg hn0.le (mul_nonneg hy0.le (sub_nonneg.2 hkd.le)),
        mul_le_mul_of_nonneg_left h20 hk0.le]
    have h2 : k * (m - k * y) - n * y - n * k ^ 2 * z * (1 - y) ≤ 0 := by
      by_contra hc2
      push Not at hc2
      linarith [mul_pos hm0 hc2]
    -- t1 : n z (1-y) small
    have t1 : n * z * (1 - y) ≤ 51 / 10000 * (531 / 1000) := by
      have : 0 ≤ n * z := by positivity
      linarith [mul_le_mul hnz2.le (show 1 - y ≤ 531 / 1000 by linarith) (by linarith) (by norm_num)]
    have t2 : n * k ^ 2 * z * (1 - y) ≤ 51 / 10000 * (531 / 1000) * k ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right t1 (sq_nonneg k)]
    have hk2 : 900601 / 1000000 < k ^ 2 := by nlinarith only [hn, hz, hnz, hz0]
    constructor
    · rw [div_div, div_lt_iff₀ (by positivity)]
      -- n y + n k^2 z (1-y) < .0625 k^2 y
      have key : n * y + n * k ^ 2 * z * (1 - y) < 625 / 10000 * k ^ 2 * y := by
        have hn' : n ≤ 51 / 1000 := hn51.le
        have g : 0 < (625 / 10000 * k ^ 2 - n) := by linarith
        have := mul_pos g (sub_pos.2 hy)
        have hk' : k = 1 - n := by linarith
        subst hk'
        linarith [mul_nonneg (sub_nonneg.2 hn') hn0.le, mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')]
      have h3 : k * m < 10625 / 10000 * (k * (k * y)) := by linarith
      nlinarith only [hn, hz0, hz, hnz, h2, t2, hy, hc, hyd, hk2, hmk, hk1]
    · rw [div_lt_iff₀ hy0]
      have h3 : k * m ≤ k * (k * y) + n * y + n * k ^ 2 * z * (1 - y) := by linarith
      have hnn : n * n ≤ 2601 / 1000000 := by nlinarith only [hz, hn, hnz, hz0, hk1]
      have hk2' : k ^ 2 ≤ 1 := by nlinarith only [hn, hz0, hnz, hk1, hz]
      have key : n * y * n + n * k ^ 2 * z * (1 - y) ≤ 95 / 10000 * (k * y) := by
        have a1 : n * y * n ≤ 2601 / 1000000 * y := by linarith [mul_le_mul_of_nonneg_right hnn hy0.le]
        have a2 : n * k ^ 2 * z * (1 - y) ≤ 51 / 10000 * (531 / 1000) := by linarith
        linarith [mul_le_mul_of_nonneg_right hk.le hy0.le]
      have hQ : k * m ≤ 10095 / 10000 * (k * y) := by
        have : k * (k * y) + n * y = k * y + n * y * n := by subst hn; ring
        linarith
      have h4 : k * l ≤ 10095 / 10000 * 1 / 10 * (k * y) := by
        rw [hl]
        have := mul_le_mul_of_nonneg_left hQ hz0.le
        nlinarith only [mul_pos hk0 hy0, this, hz0, hz, hk0, hy0]
      nlinarith only [mul_pos hk0 hy0, hn, hl, h2, t2, hQ, hy, hm0, hc, hz0, hz, hnz]

private theorem pr_v (v r l y T p ζ δ B0 : ℝ) (hp : p = T * v) (hv0 : 0 ≤ v) (hp0 : 0 ≤ p) (hζ : 0 ≤ ζ)
    (hr0 : 0 < r) (hδ : 0 < δ) (hB0 : 0 < B0) (hry : r ≤ y) (hT1 : T < 1)
    (h : v ≤ l + r + (1 - r * ζ) * p - δ * v / B0) : v ≤ (l + y) / (1 - T) := by
  have h1 : 0 ≤ δ * v / B0 := by positivity
  have h2 : 0 ≤ r * ζ * p := by positivity
  rw [le_div_iff₀ (sub_pos.2 hT1)]
  linarith

private theorem pr_p (p y z k m l D S T E : ℝ) (hy0 : 0 < y) (hz0 : 0 < z) (hz : z ≤ 1 / 10)
    (hk0 : 0 < k) (hk1 : k < 1) (hmD : m * D ≤ 278 / 1000 * k ^ 2) (hl : l = m * z)
    (hS : 1 ≤ S) (hp0 : 0 ≤ p) (hT0 : 0 ≤ T) (hT : T ≤ 564 / 10000) (hE0 : 0 ≤ E)
    (hE : E * (1 - T) ≤ l + y) (hly : l < 101 / 1000 * y) (h12 : p * y * (k * S ^ 2) ≤ l * D * E) :
    p < 325 / 1000 * z := by
  have hE1 : E ≤ 11669 / 10000 * y := by
    have := mul_le_mul_of_nonneg_left (show 9436 / 10000 ≤ 1 - T by linarith) hE0
    linarith
  have h1 : l * D * E = z * (m * D) * E := by rw [hl]; ring
  have h2 : z * (m * D) * E ≤ z * (278 / 1000 * k ^ 2) * (11669 / 10000 * y) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hmD hz0.le) hE1 hE0 (by positivity)
  have h3 : p * y * k ≤ p * y * (k * S ^ 2) := by
    have : 1 ≤ S ^ 2 := by nlinarith only [hS]
    have h4 : 0 ≤ p * y * k := by positivity
    nlinarith only [hz0, hz, this, h4]
  have h5 : p * (y * k) ≤ (3245 / 10000 * z * k) * (y * k) := by
    have h7 : p * y * k ≤ z * (278 / 1000 * k ^ 2) * (11669 / 10000 * y) := by linarith
    have h8 : 0 ≤ z * k ^ 2 * y := by positivity
    linarith
  have h6 : p ≤ 3245 / 10000 * z * k := le_of_mul_le_mul_right h5 (by positivity)
  nlinarith only [mul_pos hz0 hk0, h6, hz0, hz, hk1]

/-! ### glue -/
section glue
variable {P : Par}

private theorem k_pos (H : Hyp P) : 0 < P.k := lt_trans H.hh0 H.hhk

private theorem z_pos (H : Hyp P) : 0 < P.z := by
  unfold Par.z
  have := H.hg1
  exact one_div_pos.2 (by linarith)

private theorem l_eq (H : Hyp P) : P.l = P.m * P.z := by
  have : P.g ≠ 0 := ne_of_gt (by linarith [H.hg1])
  unfold Par.m Par.z
  field_simp

private theorem y_pos (H : Hyp P) : 0 < P.y := by
  unfold Par.y
  exact div_pos (Stub.M_pos H) H.hN0

private theorem B1_eq (H : Hyp P) : P.B1 = (1 - P.y) / P.y := by
  have hM := (Stub.M_pos H).ne'
  have hN := H.hN0.ne'
  unfold Par.B1 Par.j Par.y
  field_simp

private theorem key20 (H : Hyp P) :
    P.m * (P.m - P.k * P.y) ≤ P.n * ((P.k - P.m) * P.y + P.k * P.l * (1 - P.y)) := by
  have hy0 := y_pos H
  have hB1 := B1_eq H
  have h5 := Stub.eq5 H
  have hα := Stub.alpha_up H
  have hη : 0 ≤ P.eta := by have := Stub.zeta_ge1 H; unfold Par.eta; linarith
  have hp : 0 ≤ P.p := by unfold Par.p; exact div_nonneg (sq_nonneg _) (Stub.M_pos H).le
  have hζ : 0 ≤ P.zeta := by linarith [Stub.zeta_ge1 H]
  have hα' : P.alpha ≤ P.l * P.B1 := by
    have : 0 ≤ P.eta * P.p * (1 + P.l * P.zeta) := by have := H.hl0; positivity
    linarith
  have hn0 : 0 ≤ P.n := by unfold Par.n; linarith [H.hk1]
  have hkn : 0 ≤ P.k * P.n := mul_nonneg (k_pos H).le hn0
  have hd : P.d = P.k - P.m := rfl
  have : P.m ^ 2 * ((1 - P.y) / P.y) ≤ (1 - (P.k - P.m)) * (P.k - P.m)
      + P.k * P.n * (P.l * ((1 - P.y) / P.y)) := by
    rw [← hB1, ← hd]
    linarith [mul_le_mul_of_nonneg_left hα' hkn]
  exact pr20 P.k P.m P.l P.y P.n rfl hy0 this

private theorem lem21 (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.k * (1 / 2 - P.n * P.z) ≤ P.y := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  exact pr21 P.k P.m P.l P.y P.n P.z rfl (z_pos H) (Stub.n_lt_z H).1 (lt_trans H.hl0 hlm) hmk
    H.hk1 (l_eq H) (Stub.eq10 H) (y_pos H) (Stub.y_lt1 H) (key20 H)

private theorem lem15 (H : Hyp P) : P.T * (P.k * P.S ^ 2 * P.y) ≤ P.l * P.D := by
  have hy0 := y_pos H
  have hk0 := k_pos H
  have hl0 := H.hl0
  have hS : 0 < P.S := by unfold Par.S; linarith
  exact (le_div_iff₀ (by positivity)).1 (Stub.eq15 H).1

private theorem lem17 (H : Hyp P) : P.n * (P.y - P.T * P.S) ≤ P.T * (P.k * P.S - P.m * P.D) * P.y := by
  have hy0 := y_pos H
  calc P.n * (P.y - P.T * P.S) = P.y * (P.n * (1 - P.T * P.S / P.y)) := by field_simp
    _ ≤ P.y * (P.T * (P.k * P.S - P.m * P.D)) := mul_le_mul_of_nonneg_left (Stub.eq17 H) hy0.le
    _ = _ := by ring

private theorem a_n (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    P.n < 51 / 100 * P.z ∧ 949 / 1000 < P.k ∧ 469 / 1000 < P.y := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  have hz0 := z_pos H
  have hnz : P.n < P.z := (Stub.n_lt_z H).1
  have hn1 : P.n < 1 / 10 := by linarith
  have hk9 : 9 / 10 < P.k := by unfold Par.n at hn1; linarith
  have h21 := lem21 H hz
  have hnz2 : P.n * P.z < 1 / 100 := by nlinarith only [hz, hz0, hnz]
  have hy49 : 49 / 100 * P.k < P.y := by nlinarith only [k_pos H, h21, hD0, hnz2, hDk]
  have hn : P.n < 51 / 100 * P.z :=
    pr22 P.k P.m P.z P.y P.n P.T P.l P.D P.S hz0 hz rfl hnz H.hk1 (lt_trans H.hl0 hlm) hmk
      (l_eq H) rfl rfl hy49 (lem15 H) (lem17 H)
  have hn2 : P.n < 51 / 1000 := by linarith
  have hk : 949 / 1000 < P.k := by unfold Par.n at hn2; linarith
  have hnz3 : P.n * P.z < 51 / 10000 := by nlinarith only [hz, hz0, hn]
  refine ⟨hn, hk, ?_⟩
  nlinarith only [k_pos H, h21, hk, hz, hD0, hDk, hz0, hnz3]

private theorem a_th (H : Hyp P) (hz : P.z ≤ 1 / 10) : 38 / 100 < P.th := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  have hz0 := z_pos H
  have hk0 := k_pos H
  have hl0 := H.hl0
  have hl := l_eq H
  have hy0 := y_pos H
  have hy1 := Stub.y_lt1 H
  have hy := (a_n H hz).2.2
  have hkθ : P.k * P.th = P.m := by unfold Par.th; field_simp
  have hq : P.q = P.k * P.th * (1 - P.z) := by
    rw [hkθ]; unfold Par.q; rw [hl]; ring
  have hD : P.D = P.k * (1 - P.th * (1 - P.z)) := by
    have : P.k * (1 - P.th * (1 - P.z)) = P.k - (P.k * P.th) * (1 - P.z) := by ring
    rw [this, hkθ]; unfold Par.D Par.d; rw [hl]; ring
  have hSig : P.Sig = (1 - P.th + 2 * P.th * P.z) ^ 2 / 4 := by
    unfold Par.Sig; rw [ite_eq_left (by linarith)]
  have hSg0 : 0 ≤ P.Sig := by rw [hSig]; positivity
  have hS1 : 1 ≤ P.S := by unfold Par.S; linarith
  have hE : max P.v P.y ≤ P.S := max_le (Stub.v_le_S H) (by linarith)
  have hD0' : 0 ≤ P.D := hD0.le
  have hp0 : 0 ≤ P.p := by unfold Par.p; exact div_nonneg (sq_nonneg _) (Stub.M_pos H).le
  have h12 : P.p * P.y * (P.k * P.S ^ 2) ≤ P.l * P.D * max P.v P.y :=
    (le_div_iff₀ (by positivity)).1 (Stub.eq12 H)
  have hpk : P.p * P.y * P.k ≤ P.l * P.D := by
    have hE0 : 0 ≤ max P.v P.y := le_trans hy0.le (le_max_right _ _)
    have h1 : P.l * P.D * max P.v P.y ≤ P.l * P.D * P.S :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h2 : (P.p * P.y * P.k * P.S) * P.S ≤ (P.l * P.D) * P.S := by linarith
    have h3 : 0 ≤ P.p * P.y * P.k := by positivity
    have h4 : P.p * P.y * P.k * P.S ≤ P.l * P.D :=
      le_of_mul_le_mul_right h2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left hS1 h3]
  have h13 := Stub.eq13 H
  have hmain : P.k * P.y - P.k * P.th * (1 - P.z) ≤ P.k * P.D * P.Sig := by
    rw [← hq]
    refine h13.trans ?_
    rw [div_le_iff₀ hl0]
    have := mul_le_mul_of_nonneg_right hpk (mul_nonneg hk0.le hSg0)
    linarith
  have hθ0 : 0 ≤ P.th := by unfold Par.th; exact div_nonneg (by linarith) hk0.le
  have hθ1 : P.th ≤ 1 := by unfold Par.th; rw [div_le_one hk0]; exact hmk.le
  exact pr_th P.k P.th P.z P.y P.D P.Sig hk0 H.hk1 hθ0 hθ1 hz0 hz hD hSig hmain hy

private theorem a_ratio (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    P.l / P.y < 101 / 1000 ∧ P.th / P.y < 10625 / 10000 := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  obtain ⟨hn, hk, hy⟩ := a_n H hz
  have := pr_ratio P.k P.m P.l P.y P.n P.z rfl (z_pos H) hz hn hk H.hk1 (lt_trans H.hl0 hlm) hmk
    (l_eq H) hy (Stub.y_lt1 H) (Stub.eq10 H) (key20 H)
  exact ⟨this.2, this.1⟩

private theorem a_T (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.T ≤ 564 / 1000 * P.z := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  obtain ⟨hn, hk, hy⟩ := a_n H hz
  have hz0 := z_pos H
  have h21 := lem21 H hz
  have hnz : P.n * P.z < 51 / 10000 := by nlinarith only [hz, hz0, hn]
  have hy' : 4949 / 10000 * P.k < P.y := by nlinarith only [k_pos H, h21, hD0, hnz, hDk]
  exact pr_T P.k P.m P.z P.y P.T P.l P.D P.S hz0 hz H.hk1 (by linarith) (lt_trans H.hl0 hlm)
    (l_eq H) rfl rfl hy' (lem15 H)

theorem a_v (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.v ≤ (P.l + P.y) / (1 - P.T) := by
  have hT := a_T H hz
  have hz0 := z_pos H
  have hT1 : P.T < 1 := by linarith
  have hM := Stub.M_pos H
  have hB0 := Stub.B0_pos H
  have hw := Stub.w_pos H
  have hv0 : 0 ≤ P.v := by unfold Par.v; positivity
  have hp : P.p = P.T * P.v := by
    unfold Par.p Par.T Par.v; field_simp
  have hp0 : 0 ≤ P.p := by unfold Par.p; exact div_nonneg (sq_nonneg _) hM.le
  have hζ : 0 ≤ P.zeta := by linarith [Stub.zeta_ge1 H]
  exact pr_v P.v P.r P.l P.y P.T P.p P.zeta P.δ P.B0 hp hv0 hp0 hζ H.hr0 H.hδ0 hB0
    (Stub.r_le_y H) hT1 (Stub.eq2b H)

private theorem a_p (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.p < 325 / 1000 * P.z := by
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  have hz0 := z_pos H
  have hT := a_T H hz
  have hv := a_v H hz
  have hy0 := y_pos H
  have hy1 := Stub.y_lt1 H
  have hk0 := k_pos H
  have hM := Stub.M_pos H
  have hB0 := Stub.B0_pos H
  have hw := Stub.w_pos H
  have hT0 : 0 ≤ P.T := by unfold Par.T; positivity
  have hT1 : 0 < 1 - P.T := by linarith
  have hly := (a_ratio H hz).1
  have hly' : P.l < 101 / 1000 * P.y := by
    rw [div_lt_iff₀ hy0] at hly; linarith
  have hS1 : 1 ≤ P.S := by unfold Par.S; linarith [H.hl0]
  have hp0 : 0 ≤ P.p := by unfold Par.p; exact div_nonneg (sq_nonneg _) hM.le
  have hE0 : 0 ≤ max P.v P.y := le_trans hy0.le (le_max_right _ _)
  have hv' : P.v * (1 - P.T) ≤ P.l + P.y := by
    rwa [le_div_iff₀ hT1] at hv
  have hE : max P.v P.y * (1 - P.T) ≤ P.l + P.y := by
    rcases le_total P.v P.y with h | h
    · rw [max_eq_right h]; nlinarith only [H.hl0, hz, hz0, hy0, hT0]
    · rw [max_eq_left h]; exact hv'
  have hmD : P.m * P.D ≤ 278 / 1000 * P.k ^ 2 := by
    have := mD_le P.k P.m P.z hz
    have e : P.D = P.k - P.m + P.m * P.z := by
      unfold Par.D Par.d; rw [l_eq H]
    rw [e]; exact this
  have h12 : P.p * P.y * (P.k * P.S ^ 2) ≤ P.l * P.D * max P.v P.y :=
    (le_div_iff₀ (by positivity)).1 (Stub.eq12 H)
  exact pr_p P.p P.y P.z P.k P.m P.l P.D P.S P.T (max P.v P.y) hy0 hz0 hz hk0 H.hk1 hmD (l_eq H)
    hS1 hp0 hT0 (by linarith) hE0 hE hly' h12

end glue

end P_S5
end G10

alias G10.Stub3.a_n := G10.P_S5.a_n
alias G10.Stub3.a_th := G10.P_S5.a_th
alias G10.Stub3.a_ratio := G10.P_S5.a_ratio
alias G10.Stub3.a_T := G10.P_S5.a_T
alias G10.Stub3.a_p := G10.P_S5.a_p

namespace G10.P_S6
open G10 G10.Par

/-- pure-real core of (25). -/
private theorem yp_core (y ζ p z : ℝ) (hy : 469/1000 < y) (hy1 : y < 1) (hζ1 : 1 ≤ ζ) (hζy : y * ζ < 1)
    (hp0 : 0 < p) (hp : p < 325/1000 * z) (hz : z ≤ 1/10) :
    0 ≤ p * (y * ζ) * (1 - y * ζ) / (1 - y * ζ ^ 2 * p) ∧
    p * (y * ζ) * (1 - y * ζ) / (1 - y * ζ ^ 2 * p) < 88/1000 * z := by
  have hz0 : 0 < z := by linarith
  have hp1 : p < 13/400 := by linarith
  have hyζ : 0 < y * ζ := by nlinarith only [hy, hζ1, hp0, hp, hz]
  have hsq : (y * ζ) ^ 2 < 1 := by nlinarith only [hζy, hp0, hp, hz, hyζ]
  have hA : y * ζ ^ 2 * p * y ≤ p := by nlinarith only [mul_pos hp0 (mul_pos hyζ hyζ), hy, hy1, hp0, hsq]
  have hB : y * ζ ^ 2 * p ≤ 7/100 := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon (by linarith : (0:ℝ) < y)
    linarith
  have hD : 93/100 ≤ 1 - y * ζ ^ 2 * p := by linarith
  have hD0 : 0 < 1 - y * ζ ^ 2 * p := by linarith
  constructor
  · apply div_nonneg _ hD0.le
    have : 0 ≤ 1 - y * ζ := by linarith
    positivity
  · rw [div_lt_iff₀ hD0]
    have h1 : (y * ζ) * (1 - y * ζ) ≤ 1/4 := by linarith [sq_nonneg (y * ζ - 1/2)]
    have h2 : p * (y * ζ) * (1 - y * ζ) ≤ p * (1/4) := by
      have := mul_le_mul_of_nonneg_left h1 hp0.le
      linarith
    nlinarith only [h2, hy, hp0, hp, hz, hA]

private theorem a_Yp {P : Par} (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    0 ≤ P.y - P.Yp ∧ P.y - P.Yp < 88 / 1000 * P.z := by
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  obtain ⟨hNp, hMp, hpz⟩ := Stub.transv_pos H
  have hζ1 := Stub.zeta_ge1 H
  have hζj := Stub.zeta_lt_j H
  have hp := Stub3.a_p H hz
  obtain ⟨_, _, hy⟩ := Stub3.a_n H hz
  have hy1 := Stub.y_lt1 H
  have hN := H.hN0
  have hp0 : 0 < P.p := by unfold Par.p; positivity
  have hyj : P.y * P.j = 1 := by
    unfold Par.y Par.j; field_simp
  have hyζ : P.y * P.zeta < 1 := by
    have : P.y * P.zeta < P.y * P.j := mul_lt_mul_of_pos_left hζj (by linarith)
    linarith
  have hwne : P.w ≠ 0 := hw.ne'
  have hx : P.x = P.zeta * P.w := by unfold Par.zeta; field_simp
  have hN' : P.N = P.M / P.y := by
    unfold Par.y; field_simp
  have hw2 : P.w ^ 2 = P.p * P.M := by unfold Par.p; field_simp
  have hyne : P.y ≠ 0 := by linarith
  have hNp' : P.Np = P.M / P.y * (1 - P.y * P.zeta ^ 2 * P.p) := by
    unfold Par.Np
    rw [hN', hx]
    have : (P.zeta * P.w) ^ 2 = P.zeta ^ 2 * (P.p * P.M) := by rw [← hw2]; ring
    rw [this]; field_simp
  have hMp' : P.Mp = P.M * (1 - P.zeta * P.p) := by
    unfold Par.Mp
    rw [hx]
    have : P.zeta * P.w * P.w = P.zeta * P.w ^ 2 := by ring
    rw [this, hw2]; ring
  have hD0 : 0 < 1 - P.y * P.zeta ^ 2 * P.p := by
    rw [hNp'] at hNp
    have : 0 < P.M / P.y := by positivity
    exact (pos_iff_pos_of_mul_pos hNp).mp this
  have key : P.y - P.Yp = P.p * (P.y * P.zeta) * (1 - P.y * P.zeta) / (1 - P.y * P.zeta ^ 2 * P.p) := by
    unfold Par.Yp
    rw [hNp', hMp']
    have hMne : P.M ≠ 0 := hM.ne'
    have hDne : (1 - P.y * P.zeta ^ 2 * P.p) ≠ 0 := hD0.ne'
    field_simp
    ring
  rw [key]
  exact yp_core P.y P.zeta P.p P.z hy hy1 hζ1 hyζ hp0 hp hz

/-- pure-real core of (26). -/
private theorem core26 (k m l y Yp z n d : ℝ) (hk : 949/1000 < k) (hk1 : k < 1) (hn : n = 1 - k)
    (hd : d = k - m) (hl : l = m * z) (hm : 0 < m) (hmk : m < k) (hz0 : 0 < z) (hz : z ≤ 1/10)
    (hy : 469/1000 < y) (hy1 : y < 1) (hth : 38/100 * k < m)
    (hYp : y - 88/1000 * z < Yp) (hnz : n < 51/100 * z)
    (h20 : k * y < m → m * (m - k * y) ≤ n * (d * y + k * l * (1 - y))) :
    m - l < k * Yp := by
  rcases le_or_gt m (k * y) with h | h
  · have hk0 : 0 < k := by linarith
    have hkY := mul_lt_mul_of_pos_left hYp hk0
    have h1 : 38/100 * k * z < m * z := mul_lt_mul_of_pos_right hth hz0
    have h2 : k * z * (88/1000) < k * z * (38/100) := by
      have : 0 < k * z := by positivity
      linarith
    rw [hl]; linarith
  · have hk0 : 0 < k := by linarith
    have h20 := h20 h
    have hn0 : 0 < n := by linarith
    have hd0 : 0 < d := by rw [hd]; linarith
    have hdy : d * y * k ≤ d * m := by nlinarith only [hk, hk1, hd, h, hmk]
    have hm469 : 469/1000 * k < m := by nlinarith only [hy, h, hk]
    have hdm : d * m ≤ 531/1000 * k * m := by nlinarith only [hk, hk1, hd, hm, hm469]
    have hdy2 : d * y ≤ 531/1000 * m := by
      have : d * y * k ≤ 531/1000 * m * k := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hkz : k * z * (1 - y) ≤ 531/10000 := by
      have h1 : z * (1 - y) ≤ 1/10 * (531/1000) :=
        mul_le_mul hz (by linarith) (by linarith) (by norm_num)
      have h2 : 0 ≤ z * (1 - y) := mul_nonneg hz0.le (by linarith)
      have h3 : k * (z * (1 - y)) ≤ 1 * (z * (1 - y)) :=
        mul_le_mul_of_nonneg_right hk1.le h2
      calc k * z * (1 - y) = k * (z * (1 - y)) := by ring
        _ ≤ _ := by linarith
    have hkl : k * l * (1 - y) ≤ 531/10000 * m := by
      rw [hl]
      have := mul_le_mul_of_nonneg_left hkz hm.le
      calc k * (m * z) * (1 - y) = m * (k * z * (1 - y)) := by ring
        _ ≤ _ := by linarith
    have hE : d * y + k * l * (1 - y) ≤ 5841/10000 * m := by linarith
    have h3 : m * (m - k * y) ≤ n * (5841/10000 * m) := by
      have := mul_le_mul_of_nonneg_left hE hn0.le
      linarith
    have h4 : m - k * y ≤ 5841/10000 * n := by
      have : m * (m - k * y) ≤ m * (5841/10000 * n) := by linarith
      exact le_of_mul_le_mul_left this hm
    have h5 : m - k * y < 5841/10000 * (51/100 * z) := by linarith
    have hm2 : 445/1000 < m := by
      have := mul_lt_mul'' hk hy (by norm_num) (by norm_num)
      linarith
    have hlz : 445/1000 * z < l := by
      rw [hl]; exact mul_lt_mul_of_pos_right hm2 hz0
    have hkY := mul_lt_mul_of_pos_left hYp hk0
    have h6 : k * (88/1000 * z) ≤ 88/1000 * z := by nlinarith only [hk1, hz0]
    linarith

private theorem a_26 {P : Par} (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.q < P.k * P.Yp := by
  obtain ⟨hn1, hk, hy⟩ := Stub3.a_n H hz
  have hth := Stub3.a_th H hz
  have hy1 := Stub.y_lt1 H
  obtain ⟨hY0, hY1⟩ := a_Yp H hz
  have hg := H.hg1
  have hl0 := H.hl0
  have hk1 := H.hk1
  have hz0 : 0 < P.z := by unfold Par.z; positivity
  have hm : 0 < P.m := by unfold Par.m; positivity
  have hk0 : 0 < P.k := by linarith
  have hlm : P.l = P.m * P.z := by unfold Par.m Par.z; field_simp
  have hth' : 38/100 * P.k < P.m := by
    have : 38/100 < P.m / P.k := hth
    rw [lt_div_iff₀ hk0] at this; linarith
  have hnz := hn1
  have hyp : 0 < P.y := by linarith
  have hB1 : P.B1 * P.y = 1 - P.y := by
    unfold Par.B1 Par.j Par.y
    have := H.hN0
    have := Stub.M_pos H
    field_simp
  apply core26 P.k P.m P.l P.y P.Yp P.z P.n P.d hk hk1 rfl rfl hlm hm (Stub.lm_k H).2.1 hz0 hz hy hy1 hth'
    (by linarith) hnz
  intro hky
  have h5 := Stub.eq5 H
  have hα := Stub.alpha_up H
  have hζ := Stub.zeta_ge1 H
  have hp0 : 0 < P.p := by
    have := H.hN0; have := Stub.w_pos H; have := Stub.M_pos H
    unfold Par.p; positivity
  have hη : 0 ≤ P.eta := by unfold Par.eta; linarith
  have hα2 : P.alpha ≤ P.l * P.B1 := by
    have : 0 ≤ P.eta * P.p * (1 + P.l * P.zeta) := by
      have : 0 < P.l * P.zeta := by positivity
      positivity
    linarith
  have hn0 : 0 < P.n := by unfold Par.n; linarith
  have h6 : P.m ^ 2 * P.B1 ≤ (1 - P.d) * P.d + P.k * P.n * (P.l * P.B1) := by
    have := mul_le_mul_of_nonneg_left hα2 (mul_pos hk0 hn0).le
    linarith
  have h1d : 1 - P.d = P.n + P.m := by unfold Par.d Par.n; ring
  rw [h1d] at h6
  have h7 := mul_le_mul_of_nonneg_right h6 hyp.le
  have e1 : P.m ^ 2 * P.B1 * P.y = P.m ^ 2 * (1 - P.y) := by rw [mul_assoc, hB1]
  have e2 : P.k * P.n * (P.l * P.B1) * P.y = P.k * P.n * P.l * (1 - P.y) := by
    rw [← hB1]; ring
  have e3 : (P.n + P.m) * P.d * P.y + P.k * P.n * (P.l * P.B1) * P.y
      = (P.n + P.m) * P.d * P.y + P.k * P.n * P.l * (1 - P.y) := by rw [e2]
  have hdk : P.d = P.k - P.m := rfl
  have : P.m * (P.m - P.k * P.y) = P.m ^ 2 * (1 - P.y) - P.m * P.d * P.y := by
    rw [hdk]; ring
  linarith

private theorem nu_neg {P : Par} (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.nu < 0 := by
  have h26 := a_26 H hz
  obtain ⟨hNp, hMp, _⟩ := Stub.transv_pos H
  by_contra hcon
  push Not at hcon
  have h := H.hnupos hcon
  have hq : P.q * P.Np < P.k * P.Mp := by
    have : P.Yp * P.Np = P.Mp := by unfold Par.Yp; field_simp
    have h := mul_lt_mul_of_pos_right h26 hNp
    calc P.q * P.Np < P.k * P.Yp * P.Np := h
      _ = P.k * P.Mp := by rw [mul_assoc, this]
  have hl0 := H.hl0
  simp [Par.gram, Par.Av, Par.Xv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  unfold Par.Np Par.Mp at hq
  unfold Par.nu at h hcon
  linarith [mul_pos hl0 (sub_pos.mpr hq)]

private theorem p_lt1 {P : Par} (H : Hyp P) (hz : P.z ≤ 1 / 10) : 0 < P.p ∧ P.p < 1 := by
  have hp := Stub3.a_p H hz
  have hp0 : 0 < P.p := by
    have := H.hN0; have := Stub.w_pos H; have := Stub.M_pos H
    unfold Par.p; positivity
  exact ⟨hp0, by linarith⟩

end G10.P_S6

alias G10.Stub3.a_Yp := G10.P_S6.a_Yp
alias G10.Stub3.a_26 := G10.P_S6.a_26

alias G10.Stub2.nu_neg := G10.P_S6.nu_neg
alias G10.Stub2.p_lt1 := G10.P_S6.p_lt1

namespace G10.P_S6b
open G10 G10.Par

private theorem a_27 {P : Par} (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    P.nu < 0 ∧ 0 < P.k * P.w - P.q * P.x - P.f ∧ P.k * P.w - P.q * P.x - P.f < P.w + P.nu ∧
      P.w + P.nu < P.w := by
  have hnu := G10.Stub2.nu_neg H hz
  have hx := G10.Stub.x_pos H
  have hw := G10.Stub.w_pos H
  obtain ⟨hlm, hmk, -, -⟩ := G10.Stub.lm_k H
  obtain ⟨hNp, hMp, -⟩ := G10.Stub.transv_pos H
  have hq := G10.Stub3.a_26 H hz
  have hl := H.hl0
  have hk1 := H.hk1
  have hn : 0 < P.n := by unfold Par.n; linarith
  have hqpos : 0 < P.q := by unfold Par.q; linarith
  have hm : 0 < P.m := by linarith
  have hYp : P.Mp = P.Yp * P.Np := by unfold Par.Yp; field_simp
  have hpos : 0 < P.k * P.Mp - P.q * P.Np := by
    rw [hYp]; nlinarith only [hNp, hq]
  have h2 := H.hnuneg hnu.le
  simp [Par.gram, Par.Av, Par.Xv, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hMp' : P.Mp = P.M - P.x * P.w := rfl
  have hNp' : P.Np = P.N - P.x ^ 2 := rfl
  have hnu' : P.nu = P.l * P.x - P.f := rfl
  have key : P.l * (P.k * P.Mp - P.q * P.Np) + P.nu * (P.k * P.w - P.q * P.x - P.f) ≤ 0 := by
    rw [hMp', hNp', hnu']; linarith [h2]
  refine ⟨hnu, ?_, ?_, by linarith⟩
  · by_contra hc
    push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos hnu.le hc
    linarith [mul_pos hl hpos]
  · have : (P.w + P.nu) - (P.k * P.w - P.q * P.x - P.f) = P.n * P.w + P.m * P.x := by
      have e1 : P.nu = P.l * P.x - P.f := rfl
      have e2 : P.n = 1 - P.k := rfl
      have e3 : P.q = P.m - P.l := rfl
      rw [e1, e2, e3]; ring
    linarith [mul_pos hn hw, mul_pos hm hx]
end G10.P_S6b

alias G10.Stub3.a_27 := G10.P_S6b.a_27

namespace G10.P_S7a
open G10 G10.Par
variable {P : Par}

private theorem t0_pos (H : Hyp P) (hz : P.z ≤ 1 / 10) : 0 < 1 - 49 / 100 * P.x := by
  have hw := G10.Stub.w_pos H
  have hx := G10.Stub.x_pos H
  have hB0 := G10.Stub.B0_pos H
  have hM := G10.Stub.M_pos H
  have hN := H.hN0
  have hT := (G10.Stub3.a_T H hz)
  have ha27 := (G10.Stub3.a_27 H hz).2.1
  have hy := (G10.Stub3.a_n H hz).2.2
  have hlm := G10.Stub.lm_k H
  have hq : 0 < P.q := by unfold Par.q; linarith [hlm.1]
  have hk1 := H.hk1
  have hδ := H.hδ0
  have hzj := G10.Stub.zeta_lt_j H
  have hTw : P.w ≤ 564 / 10000 * P.B0 := by
    have : P.T ≤ 564 / 10000 := by linarith
    unfold Par.T at this
    rw [div_le_iff₀ hB0] at this
    linarith
  have hfw : P.f < P.w := by nlinarith only [mul_pos hq hx, ha27, hq, hx, hw, hk1]
  have hB0' : P.B0 < 1 + P.f := by unfold Par.B0; linarith
  have hw2 : P.w < 598 / 10000 := by linarith
  have hj : P.j < 1000 / 469 := by
    unfold Par.j; rw [div_lt_iff₀ hM]
    unfold Par.y at hy; rw [lt_div_iff₀ hN] at hy; linarith
  have hxw : P.x < P.j * P.w := by
    unfold Par.zeta at hzj; rw [div_lt_iff₀ hw] at hzj; linarith
  nlinarith only [hTw, hfw, hB0', hxw, hw, hj]

private theorem needle_second (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    0 < P.Np ∧ 0 < P.L ∧ 0 ≤ 1 - (5435 / 10000) * P.y ∧
    P.Lp - P.Mp ^ 2 / P.Np ≤ (1 - (5435 / 10000) * P.y) ^ 2 * P.L := by
  have hw := G10.Stub.w_pos H
  have hM := G10.Stub.M_pos H
  have hN := H.hN0
  have hNp := (G10.Stub.transv_pos H).1
  have hα := G10.Stub.alpha_pos H
  have hy1 := G10.Stub.y_lt1 H
  have hy := (G10.Stub3.a_n H hz).2.2
  have hr := G10.Stub3.a_ratio H hz
  have hup := G10.Stub.alpha_up H
  have hζ := G10.Stub.zeta_ge1 H
  have hp := G10.Stub2.p_lt1 H hz
  have hyp : 0 < P.y := by linarith
  have hLM : P.L = P.M * (1 + P.alpha) := by unfold Par.alpha; field_simp; ring
  have hL : 0 < P.L := by rw [hLM]; positivity
  have hlB : P.l * P.B1 < 101 / 1000 * (1 - P.y) := by
    have : P.l * P.B1 = (P.l / P.y) * (1 - P.y) := by
      unfold Par.B1 Par.j Par.y
      field_simp
    rw [this]
    nlinarith only [hr.1, hy1]
  have hpe : 0 ≤ P.eta * P.p * (1 + P.l * P.zeta) := by
    have : 0 ≤ P.eta := by unfold Par.eta; linarith
    have := H.hl0
    have : 0 ≤ 1 + P.l * P.zeta := by positivity
    have := hp.1
    positivity
  have hα54 : P.alpha < 54 / 1000 := by linarith
  refine ⟨hNp, hL, by linarith, ?_⟩
  have hyM : P.y * P.N = P.M := by unfold Par.y; field_simp
  -- key: w^2 + Mp^2/Np ≥ y M
  have hkey : P.y * P.M ≤ P.w ^ 2 + P.Mp ^ 2 / P.Np := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hNp]
    unfold Par.Mp Par.Np
    have : P.y * P.N = P.M := hyM
    have h2 : (P.y * P.M - P.w ^ 2) * (P.N - P.x ^ 2) * P.N = (P.M * P.x - P.N * P.w)^2 * 0 + (P.M ^ 2 - P.w^2*P.N) * (P.N - P.x^2) := by
      rw [← this]; ring
    nlinarith only [sq_nonneg (P.M * P.x - P.N * P.w), hN, hM, hNp, h2]
  have hLp : P.Lp = P.L - P.w ^ 2 := rfl
  have h1 : P.Lp - P.Mp ^ 2 / P.Np ≤ P.L - P.y * P.M := by rw [hLp]; linarith
  have h2 : P.y * P.L ≤ 1054 / 1000 * (P.y * P.M) := by
    rw [hLM]; nlinarith only [mul_pos hyp hM, hα, hyp, hM, hy, hup, hlB, hpe]
  have h3 : 0 ≤ P.L * (P.y * (29539 / 100000 * P.y - 13824 / 100000)) := by
    apply mul_nonneg hL.le
    apply mul_nonneg hyp.le; linarith
  linarith [mul_pos hL hyp, mul_pos (mul_pos hL hyp) hyp]

private theorem det_psd (H : Hyp P) (hL : 0 < P.L) (hA : 0 < 1 - P.w ^ 2 / P.L) :
    (P.x - P.M * P.w / P.L) ^ 2 ≤ (P.N - P.M ^ 2 / P.L) * (1 - P.w ^ 2 / P.L) := by
  obtain ⟨A, hAd⟩ : ∃ A, A = 1 - P.w ^ 2 / P.L := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = P.x - P.M * P.w / P.L := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = P.N - P.M ^ 2 / P.L := ⟨_, rfl⟩
  rw [← hAd] at hA ⊢
  rw [← hBd, ← hCd]
  have hA' := hA
  obtain ⟨t, htd⟩ : ∃ t, t = B / A := ⟨_, rfl⟩
  have h := H.psd ![1, (t * P.w - P.M) / P.L, -t]
  have e : P.gram ![1, (t * P.w - P.M) / P.L, -t] ![1, (t * P.w - P.M) / P.L, -t]
      = C - 2 * t * B + t ^ 2 * A := by
    simp only [Par.gram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hAd, hBd, hCd]
    field_simp
    ring
  rw [e] at h
  have e2 : (C - 2 * t * B + t ^ 2 * A) * A = C * A - B ^ 2 := by
    rw [htd]; field_simp; ring
  linarith [mul_nonneg h hA.le]

private theorem needle_outer (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    0 < P.L ∧ 0 ≤ (1 + P.f) * P.w - P.l * P.M ∧ (1 + P.f) * P.w - P.l * P.M ≤ P.L ∧
    P.rhoLo ^ 2 ≤ P.gram (P.Yv - P.Xv) (P.Yv - P.Xv) - ((1 + P.f) * P.w - P.l * P.M) ^ 2 / P.L := by
  have hw := G10.Stub.w_pos H
  have hx := G10.Stub.x_pos H
  have hM := G10.Stub.M_pos H
  have hN := H.hN0
  have hB0 := G10.Stub.B0_pos H
  have hα := G10.Stub.alpha_pos H
  have hζ := G10.Stub.zeta_ge1 H
  have hp := G10.Stub2.p_lt1 H hz
  have hnu := G10.Stub2.nu_neg H hz
  have hlm := G10.Stub.lm_k H
  have hMp := (G10.Stub.transv_pos H).2.1
  have hl := H.hl0
  have hδ := H.hδ0
  have hr0 := H.hr0
  have hr1 := H.hr1
  have e2a := G10.Stub.eq2a H
  have e2b := G10.Stub.eq2b H
  have hLM : P.L = P.M * (1 + P.alpha) := by unfold Par.alpha; field_simp; ring
  have hL : 0 < P.L := by rw [hLM]; positivity
  have hLM' : P.M < P.L := by rw [hLM]; nlinarith only [hM, hα]
  have hvM : P.v * P.M = P.B0 * P.w := by unfold Par.v; field_simp
  have hDl : P.l < P.D := by unfold Par.D; have := H.hd0; linarith
  have hkh := H.hhk
  have hv : P.l < P.v := by linarith [mul_pos (sub_pos.2 hkh) hα]
  have hB0a : P.B0 < 1 + P.f := by unfold Par.B0; linarith
  have h0 : 0 < (1 + P.f) * P.w - P.l * P.M := by nlinarith only [hvM, hw, hB0a, hM, hv]
  -- upper
  have hpM : P.p * P.M = P.w ^ 2 := by unfold Par.p; field_simp
  have hup : (1 + P.f) * P.w ≤ (1 + P.l) * P.M := by
    have h1 : P.v * (1 + P.δ / P.B0) * P.M = (1 + P.f) * P.w := by
      have : P.v * (1 + P.δ / P.B0) * P.M = (P.v * P.M) * (1 + P.δ / P.B0) := by ring
      rw [this, hvM]
      have hBδ : P.B0 + P.δ = 1 + P.f := by unfold Par.B0; ring
      have : P.B0 * P.w * (1 + P.δ / P.B0) = (P.B0 + P.δ) * P.w := by field_simp
      rw [this, hBδ]
    have h2 : P.v * (1 + P.δ / P.B0) ≤ P.l + P.r + (1 - P.r * P.zeta) * P.p := by
      have : P.v * (1 + P.δ / P.B0) = P.v + P.δ * P.v / P.B0 := by ring
      linarith
    have h3 : P.l + P.r + (1 - P.r * P.zeta) * P.p ≤ 1 + P.l := by
      linarith [mul_nonneg (sub_nonneg.2 hζ) (mul_nonneg hr0.le hp.1.le), mul_pos (sub_pos.2 hr1) (sub_pos.2 hp.2), mul_pos hr0 hp.1]
    rw [← h1]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) hM.le
  have h1 : (1 + P.f) * P.w - P.l * P.M ≤ P.L := by linarith
  refine ⟨hL, h0.le, h1, ?_⟩
  -- main
  have hw2 : P.w ^ 2 < P.M := by
    have := hp.2; unfold Par.p at this; rwa [div_lt_one hM] at this
  have hAp : 0 < 1 - P.w ^ 2 / P.L := by
    have : P.w ^ 2 / P.L < 1 := by rw [div_lt_one hL]; linarith
    linarith
  have hdet := det_psd H hL hAp
  have hAle : 1 - P.p ≤ 1 - P.w ^ 2 / P.L := by
    have : P.w ^ 2 / P.L ≤ P.p := by
      unfold Par.p; apply div_le_div_of_nonneg_left (sq_nonneg _) hM hLM'.le
    linarith
  have hu : 0 < 1 - P.nu := by linarith
  have hu' : 1 - P.nu = (1 + P.f) - P.l * P.x := by unfold Par.nu; ring
  have hrho : P.rhoLo ^ 2 = (1 - P.nu) ^ 2 * (1 - P.p) := by
    unfold Par.rhoLo
    rw [mul_pow, Real.sq_sqrt (by linarith [hp.2])]
  have hG : P.gram (P.Yv - P.Xv) (P.Yv - P.Xv)
      = P.l ^ 2 * P.N - 2 * P.l * (1 + P.f) * P.x + (1 + P.f) ^ 2 := by
    simp [Par.gram, Par.Yv, Par.Xv]; ring
  rw [hrho, hG]
  obtain ⟨A, hAd⟩ : ∃ A, A = 1 - P.w ^ 2 / P.L := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = P.x - P.M * P.w / P.L := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = P.N - P.M ^ 2 / P.L := ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hCd] at hdet
  rw [← hAd] at hAp hAle
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = P.l ^ 2 * P.N - 2 * P.l * (1 + P.f) * P.x + (1 + P.f) ^ 2
      - ((1 + P.f) * P.w - P.l * P.M) ^ 2 / P.L := ⟨_, rfl⟩
  rw [← hρd]
  obtain ⟨s, hsd⟩ : ∃ s, s = - P.l * B + (1 + P.f) * A := ⟨_, rfl⟩
  have hid : ρ * A - s ^ 2 = P.l ^ 2 * (C * A - B ^ 2) := by
    rw [hρd, hsd, hAd, hBd, hCd]; field_simp; ring
  have hs : s = (1 - P.nu) * A + P.l * P.w * (P.M - P.x * P.w) / P.L := by
    rw [hsd, hu', hAd, hBd]; field_simp; ring
  have hs0 : (1 - P.nu) * A ≤ s := by
    rw [hs]
    have : 0 ≤ P.l * P.w * (P.M - P.x * P.w) / P.L := by
      have : 0 < P.M - P.x * P.w := hMp
      positivity
    linarith
  have hsq : ((1 - P.nu) * A) ^ 2 ≤ s ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hs0
  have hCA : 0 ≤ C * A - B ^ 2 := by linarith
  have hρA : ((1 - P.nu) ^ 2 * A) * A ≤ ρ * A := by
    have h5 := mul_nonneg (sq_nonneg P.l) hCA
    have e : ((1 - P.nu) ^ 2 * A) * A = ((1 - P.nu) * A) ^ 2 := by ring
    rw [e]; linarith
  have hρ : (1 - P.nu) ^ 2 * A ≤ ρ := le_of_mul_le_mul_right hρA hAp
  have : (1 - P.nu) ^ 2 * (1 - P.p) ≤ (1 - P.nu) ^ 2 * A :=
    mul_le_mul_of_nonneg_left hAle (sq_nonneg _)
  linarith

end G10.P_S7a

alias G10.Stub2.t0_pos := G10.P_S7a.t0_pos
alias G10.Stub2.needle_second := G10.P_S7a.needle_second
alias G10.Stub2.needle_outer := G10.P_S7a.needle_outer

