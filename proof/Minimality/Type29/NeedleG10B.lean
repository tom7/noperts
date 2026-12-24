module

public import Minimality.Type29.NeedleBounds
public import Minimality.Type29.NeedleG10

@[expose] public section

set_option autoImplicit false

/-! # The region `k < 1`, `10 ≤ g` of type 29 satisfies the bounds of a needle -/

namespace G10.Motion
open G10.Par
variable {P : Par}

/-- `r` is bounded below, by the row `(1 - t) a ≤ s (b + h)`. -/
theorem r_ge (H : Hyp P) (hz : P.z ≤ 1 / 10) (hw : P.w ≤ 587 / 10000)
    (hE : (1 - P.t) * P.a ≤ (1 + P.r / P.l) * (P.b + P.h)) : 1 / 4 ≤ P.r := by
  have hl := H.hl0
  have hr := H.hr0
  have hh := H.hh0
  have hφ : 0 < P.f / P.l := div_pos H.hf0 hl
  have hJw : P.J ≤ 587 / 10000 := by
    have := mul_pos hr (Stub.x_pos H); linarith [H.hQZ]
  have e1 : (1 - P.J - P.r * (P.f / P.l)) * (P.h * (1 + P.l)) ≤
      (P.l + P.r) * (1 - P.δ - P.h * (P.f / P.l) + P.h) := by
    have h1 := mul_le_mul_of_nonneg_left hE hl.le
    have h2 : P.l * ((1 - P.t) * P.a) = (1 - P.J - P.r * (P.f / P.l)) * (P.h * (1 + P.l)) := by
      simp only [Par.t, Par.a, Par.S]; field_simp; ring
    have h3 : P.l * ((1 + P.r / P.l) * (P.b + P.h)) =
        (P.l + P.r) * (1 - P.δ - P.h * (P.f / P.l) + P.h) := by
      simp only [Par.b]; field_simp
    linarith
  have e2 : (1 - P.J) * (P.h * (1 + P.l)) ≤ (P.l + P.r) * (1 + P.h) := by
    have h1 := mul_nonneg (mul_pos (mul_pos hφ hh) hl).le (sub_nonneg.2 H.hr1.le)
    have h2 := mul_pos (add_pos hl hr) H.hδ0
    linarith
  have hhS : 0 < P.h * (1 + P.l) := mul_pos hh (by linarith)
  have e3 : 9413 / 10000 * (P.h * (1 + P.l)) ≤ (P.l + P.r) * (1 + P.h) := by
    have := mul_le_mul_of_nonneg_right hJw hhS.le; linarith
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  obtain ⟨-, hk, hy⟩ := Stub3.a_n H hz
  have hYp := (Stub3.a_Yp H hz).2
  have hly := (Stub3.a_ratio H hz).1
  rw [div_lt_iff₀ (by linarith)] at hly
  have hkY : P.k * P.Yp ≤ P.h := by
    unfold Par.Yp
    rw [← mul_div_assoc]; exact (div_le_iff₀ hNp).2 (kMp_le_hNp H hz)
  have hYp2 : P.y - 88 / 10000 ≤ P.Yp := by linarith
  have hhY : 949 / 1000 * (P.y - 88 / 10000) ≤ P.h := by nlinarith
  have hlh : P.l ≤ 1065 / 10000 * P.h + 1 / 1000 := by linarith
  have hh4 : 4367 / 10000 ≤ P.h := by linarith
  have hh1 : P.h < 1 := H.hhk.trans H.hk1
  by_contra hcon
  push Not at hcon
  have e4 : (P.l + P.r) * (1 + P.h) ≤ (P.l + 1 / 4) * (1 + P.h) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e5 : P.l * (1 + 587 / 10000 * P.h) ≤ (1065 / 10000 * P.h + 1 / 1000) * (1 + 587 / 10000 * P.h) :=
    mul_le_mul_of_nonneg_right hlh (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hh4) (sub_nonneg.2 hh1.le)]

/-- **The bounds of a needle in the region `k < 1`, `10 ≤ g`.** -/
theorem needleBounds (H : Hyp P) (hz : P.z ≤ 1 / 10)
    (hE : (1 - P.t) * P.a ≤ (1 + P.r / P.l) * (P.b + P.h)) :
    Minimality.H29.NeedleMotion.NeedleBounds P.Np P.Mp P.Lp P.l P.r P.q P.h P.k P.w P.x P.nu
      (P.k * P.w - P.q * P.x - P.f) (1 - P.δ - P.h * P.x + P.h * P.w) (P.nu + P.r * P.x + P.J) := by
  obtain ⟨hNp, hMp, -⟩ := Stub.transv_pos H
  obtain ⟨hlm, hmk, -, -⟩ := Stub.lm_k H
  obtain ⟨-, hk, hy⟩ := Stub3.a_n H hz
  obtain ⟨hν, hη, -, -⟩ := Stub3.a_27 H hz
  have hl := H.hl0
  have hh := H.hh0
  have hr := H.hr0
  have hw0 := Stub.w_pos H
  have hx0 := Stub.x_pos H
  have hJ0 := Stub.J_pos H
  have hwx := H.hwx
  have hB0 := Stub.B0_pos H
  have hy1 := Stub.y_lt1 H
  have hh1 : P.h < 1 := H.hhk.trans H.hk1
  have hYp := Stub3.a_Yp H hz
  have hYp1 : P.Yp ≤ 1 := by linarith
  have hMN : P.Mp ≤ P.Np := by
    unfold Par.Yp at hYp1; exact (div_le_one hNp).1 hYp1
  have hML : P.Mp ≤ P.Lp := by
    have h1 := Stub.alpha_pos H
    have hM := Stub.M_pos H
    have h2 : P.M < P.L := by
      unfold Par.alpha at h1
      exact (one_lt_div hM).1 (by linarith)
    have := mul_nonneg hw0.le (sub_nonneg.2 hwx)
    simp only [Par.Mp, Par.Lp]; linarith
  have hq : 324 / 1000 < P.q := by
    have hth := Stub3.a_th H hz
    have hkpos : 0 < P.k := by linarith
    have h1 : 38 / 100 * P.k < P.m := by unfold Par.th at hth; exact (lt_div_iff₀ hkpos).1 hth
    have h2 : P.l = P.m * P.z := by
      have : P.g ≠ 0 := by linarith [H.hg1]
      simp only [Par.m, Par.z]; field_simp
    have h3 : P.l ≤ P.m * (1 / 10) := by
      rw [h2]; exact mul_le_mul_of_nonneg_left hz (hl.trans hlm).le
    simp only [Par.q]; linarith
  have hf : P.f ≤ 676 / 1000 * P.w := by
    have h1 := mul_lt_mul_of_pos_right hq hx0
    have h2 := mul_lt_mul_of_pos_right H.hk1 hw0
    linarith
  have hw : P.w ≤ 587 / 10000 := by
    have hT := Stub3.a_T H hz
    have h1 : P.T ≤ 564 / 10000 := by linarith
    unfold Par.T at h1
    rw [div_le_iff₀ hB0] at h1
    simp only [Par.B0] at h1
    linarith [H.hδ0]
  have hly := (Stub3.a_ratio H hz).1
  rw [div_lt_iff₀ (by linarith)] at hly
  have hyQ : 0 < 1 - (P.nu + P.r * P.x + P.J) := by linarith [H.hQZ]
  have hAX : P.l * (P.k * P.Mp - P.q * P.Np) ≤ -P.nu * (P.k * P.w - P.q * P.x - P.f) := by
    have := H.hnuneg hν.le
    simp [Par.gram, Par.Av, Par.Xv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.Mp, Par.Np, Par.nu]
    linarith
  have h26 : P.q * P.Np ≤ P.k * P.Mp := by
    have := (Stub3.a_26 H hz).le
    unfold Par.Yp at this
    rwa [← mul_div_assoc, le_div_iff₀ hNp] at this
  refine
    { l_pos := hl, l_le := by linarith, r_ge := r_ge H hz hw hE, r_le := H.hr1.le
      h_ge := (h_gt H hz).le, h_le := H.hhk.le, h_le_one := hh1.le, k_ge := by linarith, k_le := by linarith [H.hk1]
      q_nonneg := by linarith, lq_le := by simp only [Par.q]; linarith, w_pos := hw0, w_le := hw
      w_le_k := by linarith, w_le_l := ?_, w_le_x := hwx, M_pos := hMp, M_le := hMN, M_le_L := hML, L_le := ?_
      ν_nonpos := hν.le, η_eq := by simp only [Par.nu]; ring, ν_lt_y := by linarith, y_le := by linarith [H.hQZ]
      z_le := ?_, z_ge := ?_, N_le := ?_, M_ge := ?_, AX := hAX, AQ := ?_
      q_le := by linarith [mul_pos (mul_pos (show (0 : ℝ) < 79 / 1000 by norm_num) hr) hNp]
      OA := row_OA H, range := Or.inr ⟨h26, kMp_le_hNp H hz⟩ }
  · -- `a Z·Y ≤ b`
    have h1 := H.haZ
    simp [Par.gram, Par.Zv, Par.Yv, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    have h3 : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by
      simp only [Par.b]; field_simp
    have h4 : ∀ t : ℝ, P.l * (P.a * t) = P.h * (1 + P.l) * t := by
      intro t; simp only [Par.a, Par.S]; field_simp
    rw [h3, h4] at h2
    have h5 : P.h * (1 + P.l) * P.w ≤ P.l * (1 - P.δ) - P.h * P.f + P.h * (1 + P.l) * P.f := by
      have : 0 ≤ P.h * (1 + P.l) * (P.l * P.x) := by positivity
      linarith
    have h6 : P.l * (P.h * P.f) ≤ P.l * (4 / 100) := by
      refine mul_le_mul_of_nonneg_left ?_ hl.le
      have := mul_le_mul_of_nonneg_right hh1.le H.hf0.le
      linarith
    have h7 := mul_pos hl H.hδ0
    linarith
  · have := H.hZV
    simp [Par.gram, Par.Zv, Par.Vv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.Mp, Par.Lp, Par.Np]
    linarith
  · have := mul_nonneg hh.le (sub_nonneg.2 hwx); linarith [H.hδ0]
  · have := H.hOYP
    simp [Par.gram, Par.Ov, Par.Yv, Par.Pv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.Mp, Par.Lp]
    linarith
  · have := H.hXQ
    simp [Par.gram, Par.Yv, Par.Xv, Par.Qv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.Np, Par.nu]
    linarith
  · have := H.hYQP
    simp [Par.gram, Par.Yv, Par.Pv, Par.Qv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Par.Mp, Par.nu]
    linarith
  · -- from `A·X ≤ 0` and `t < 1`
    have h1 : (P.l + P.r) * -P.nu ≤ P.l * (1 - (P.nu + P.r * P.x + P.J)) := by
      have h2 := mul_lt_mul_of_pos_left H.ht1 hl
      have h3 : P.l * P.t = P.l * P.J + P.r * P.f := by simp only [Par.t]; field_simp
      simp only [Par.nu]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hAX (add_pos hl hr).le
    have h3 := mul_le_mul_of_nonneg_right h1 hη.le
    have h4 : P.l * ((P.l + P.r) * (P.k * P.Mp - P.q * P.Np)) ≤
        P.l * ((1 - (P.nu + P.r * P.x + P.J)) * (P.k * P.w - P.q * P.x - P.f)) := by linarith
    exact le_of_mul_le_mul_left h4 hl

end G10.Motion
