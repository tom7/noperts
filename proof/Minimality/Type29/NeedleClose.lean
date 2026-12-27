module

public import Minimality.Type29.NeedleRows
public import Minimality.Type29.NeedleLetters
public import Minimality.Type29.NeedleRanges
public import Minimality.Type29.NeedleRangesLow

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: on the main side the solid is a needle

The cases are `1 ≤ k` (`needle_of_one_le`), by the ranges of `NeedleRanges`, and `k < 1` (`needle_of_lt_one`), by those of `NeedleRangesLow`.
-/

namespace Minimality.H29.NeedleMotion
open G10 G10.Par

/-! ### Scalar lemmas -/

/-- For `1 ≤ k` the row `F·F ≤ k F·P` shows that `q` is at most a little more than `k M / N`. -/
theorem q_le_of_row {N M l r q k w x y : ℝ} (hN : 0 < N) (hMN : M ≤ N) (hl : 0 < l) (hl1 : l ≤ 45 / 1000 * r)
    (hr1 : r ≤ 1) (hk1 : 1 ≤ k) (hk : k ≤ 10255 / 10000) (hq : 0 ≤ q) (hd : k - l - q < r) (hw : 0 < w) (hw1 : w ≤ 1 / 28)
    (hx : 0 < x) (hrx : r * x ≤ w) (hy : y ≤ w) (hMg : (1 - y) * w ≤ (l + r) * M)
    (hF : (l + q) * (N + x ^ 2) ≤ k * (M + x * w)) : q * N ≤ k * M + 79 / 1000 * r * N := by
  have hm0 : 0 < l + q := by linarith only [hl, hq]
  -- `0.0728 w ≤ 0.079 r N`
  have h1 : 728 / 10000 * w ≤ 79 / 1000 * r * N := by
    linarith [mul_le_mul_of_nonneg_right (show 27 / 28 ≤ 1 - y by linarith only [hw1, hy]) hw.le,
      mul_le_mul_of_nonneg_left hMN (show 0 ≤ l + r by linarith only [hl, hl1]),
      mul_le_mul_of_nonneg_right hl1 hN.le]
  have h2 : x * (k * w - (l + q) * x) ≤ 728 / 10000 * w := by
    rcases le_total (13 / 100) (l + q) with hm | hm
    · refine le_of_mul_le_mul_left ?_ hm0
      have g1 : k ^ 2 * w ^ 2 ≤ 1052 / 1000 * (w / 28) :=
        mul_le_mul (by nlinarith only [hl, hl1, hr1, hk1, hk, hw, hw1]) (by linarith [mul_le_mul_of_nonneg_right hw1 hw.le]) (sq_nonneg w)
          (by norm_num)
      linarith only [hw, g1, mul_le_mul_of_nonneg_right hm hw.le, sq_nonneg (k * w - 2 * ((l + q) * x))]
    · have g1 : x ≤ 115 / 100 * w := by linarith [mul_le_mul_of_nonneg_right (show 87 / 100 ≤ r by linarith only [hk1, hd, hm]) hx.le]
      have g2 := mul_le_mul g1 (mul_le_mul_of_nonneg_right hk hw.le)
        (by linarith [mul_pos (show 0 < k by linarith only [hk1, hw, hw1]) hw]) (by linarith only [hw])
      linarith only [hw, g2, mul_le_mul_of_nonneg_right hw1 hw.le, mul_nonneg hm0.le (sq_nonneg x)]
  linarith [mul_pos hl hN]

variable {P : Par}

/-- On the main side `r` isn't small: the row `(1 - t) a ≤ s (b + h)`. -/
theorem E01_le (R : Rows P) (hν : P.nu ≤ 0) (hw : P.w ≤ 1 / 28) : P.h * (1 - P.r) * (27 / 28) ≤ P.l + P.r := by
  have hl0 := R.hl0
  have hm : 0 < P.l + P.r := by linarith [R.hr0]
  have g1 := R.row_E01
  have g4 := mul_lt_mul_of_pos_left R.z_lt hm
  have g5 := mul_le_mul_of_nonneg_right R.row_UY (mul_pos R.hh0 (show 0 < 1 + P.l by linarith)).le
  have g6 : P.h * (1 - P.r) * (27 / 28) ≤ P.h * (1 - P.r) * (1 - (P.nu + P.w)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg R.hh0.le (by linarith [R.hr1]))
  linarith

/-- For `1 ≤ k` the far row gives `1 - r ≤ h (1 + l)`. -/
theorem far_of_one_le (H : Hyp1 P) : 1 - P.r ≤ P.h * (1 + P.l) := by
  have R := H.toRows
  have hr := R.hr0
  have hp0 : 0 < 1 - P.δ := by linarith [R.pδ_lt]
  have g1 : P.d * (1 - P.δ) ≤ P.r := (mul_le_mul_of_nonneg_right H.hSZ.le hp0.le).trans (mul_le_of_le_one_right hr.le (by linarith [R.hδ0]))
  have g2 : P.d * P.f ≤ P.l := (mul_le_mul_of_nonneg_right H.hSZ.le R.hf0.le).trans R.rf_lt.le
  calc 1 - P.r ≤ P.k * (1 - P.r) := le_mul_of_one_le_left (by linarith [R.hr1]) H.hk1
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith [H.hk1])
    _ ≤ _ := H.hFar
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) R.hh0.le

/-- For `1 ≤ k` the number `r` isn't small. -/
theorem r_ge_of_one_le (H : Hyp1 P) (hl : P.l ≤ 45 / 1000 * P.r) (hw : P.w ≤ 1 / 28) : 3067 / 10000 ≤ P.r := by
  by_contra! hr'
  have hl0 := H.hl0
  have h3 := mul_le_mul_of_nonneg_right (far_of_one_le H) (show 0 ≤ 1 - P.r by linarith)
  have h4 := mul_le_mul_of_nonneg_right (E01_le H.toRows H.hν.le hw) (show 0 ≤ 1 + P.l by linarith)
  nlinarith only [hl, hr', hl0, h3, h4]

/-! ### The systems of `NeedleRanges` for the parameters `P` -/

theorem lb_eq (R : Rows P) : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by have := R.hl0.ne'; simp only [Par.b]; field_simp

theorem sys (R : Rows P) : Ranges.Sys P.h P.k P.l P.m P.r P.f P.δ P.N P.M P.L P.x P.w := by
  have hl := R.hl0
  have hr := R.hr0
  have hh := R.hh0
  have hw := R.w_pos
  have hx := R.x_pos
  have hm : P.l < P.m := by have := R.q_pos; par_simp at *; linarith
  have hJ : P.J < 1 := by have := R.ht1; have : 0 < P.r * P.f / P.l := div_pos (mul_pos hr R.hf0) hl; simp only [Par.t] at *; linarith
  have hB : 0 < 1 + P.f - P.J := by linarith [R.hf0]
  have hla := R.la_eq
  have hlb := lb_eq R
  have CP : (1 + P.f - P.J) * P.w ≤ (P.l + P.r) * P.M := by have := R.hYQP; par_simp at this; linarith
  have hM : 0 < P.M := pos_of_mul_pos_right ((mul_pos hB hw).trans_le CP) (add_pos hl hr).le
  have OY : P.δ * P.w ≤ P.h * (P.L - P.M) := by have := R.hOYP; par_simp at this; linarith
  have ML : P.M ≤ P.L := sub_nonneg.1 (nonneg_of_mul_nonneg_right ((mul_pos R.hδ0 hw).le.trans OY) hh)
  have ZV : P.L - P.M ≤ P.l * (P.N - P.M) - (P.x - P.w) * (P.w + P.l * P.x) := by have := R.hZV; par_simp at this; linarith
  have MN : P.M ≤ P.N := by
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := P.l) ?_ hl)
    linarith [mul_nonneg (sub_nonneg.2 R.hwx) (add_pos hw (mul_pos hl hx)).le]
  have rN : P.r * P.N ≤ P.M := by
    refine le_of_mul_le_mul_left ?_ (add_pos hl hr)
    have := R.hXQ
    par_simp at this
    linarith [mul_le_mul_of_nonneg_left R.hQZ hB.le, mul_pos (mul_pos (add_pos hl hr) R.J_pos) hx]
  refine ⟨hh, R.hh1, R.hhk, hl, hm, sub_pos.1 R.hd0, hr, R.hr1, R.hf0, R.hδ0, hw, R.hwx, hM, ML, MN, rN, ?_, ?_, ?_, ?_, OY, ZV, ?_, ?_, fun h => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left R.haZ hl.le
    par_simp at h1
    rw [hlb] at h1
    linarith [congrArg (· * (P.l * P.x - P.f + P.w)) hla]
  · linarith [mul_pos hl R.hb0]
  · linarith [CP, mul_le_mul_of_nonneg_right (show P.J ≤ P.w - P.r * P.x by linarith [R.hQZ]) hw.le]
  · have := R.hOAP; par_simp at this; simp only [Par.m]; linarith
  · have := R.hAZOA; par_simp at this; simp only [Par.m]; linarith
  · have h1 := mul_le_mul_of_nonneg_left R.hXV hl.le
    par_simp at h1
    refine le_of_mul_le_mul_left ?_ hl
    linarith [congrArg (· * (P.h * P.l * (P.N - P.M - P.x * (P.x - P.w)))) hla, congrArg (· * (P.δ + P.h * (P.x - P.w))) hlb,
      congrArg (· * ((P.δ + P.h * (P.x - P.w)) * (P.l * P.x - P.f))) hla, mul_pos (mul_pos (mul_pos hh hl) (mul_pos (show 0 < 1 + P.l by linarith) hx)) R.hδ0]
  · have h1 := mul_le_mul_of_nonneg_left (R.hDG' ((div_lt_iff₀ hh).2 (by linarith))) hh.le
    have h2 : P.h * P.tau = P.δ := by simp only [Par.tau]; field_simp
    simp only [Par.S] at h1
    linarith [congrArg (· * ((1 + P.l) * P.M)) h2, congrArg (· * (P.L - P.M)) h2]

theorem sys_of_one_le (H : Hyp1 P) : Ranges.SysGe P.h P.k P.l P.m P.r P.f P.J P.δ P.N P.M P.L P.x P.w := by
  have R := H.toRows
  refine ⟨sys R, H.hk1, H.hSZ, R.hxN, H.hF, sub_neg.1 H.hν, R.hqJ, R.hQZ, R.rf_lt, H.hFar, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left H.hAK R.hl0; rw [← R.la_eq]; linarith
  · have := R.hnuneg H.hν.le; par_simp at this; simp only [Par.m]; linarith

theorem sys_of_lt_one (H : Hyp P) : Ranges.SysLt P.h P.k P.l P.m P.r P.f P.δ P.N P.M P.L P.x P.w := by
  have R := H.toRows
  have S := sys R
  have hl := R.hl0
  have hw := R.w_pos
  have hla := R.la_eq
  have hlb := lb_eq R
  have hG : P.l * (P.c * (1 - P.h) - P.a * P.n) = P.m * (1 - P.h) - (1 - P.k) * (P.h + P.l) := by
    simp only [Par.c, Par.n, Par.m]; linear_combination (-(1 - P.k)) * hla
  refine ⟨S, H.hk1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Y·Z < Y·Y` and `Q·P ≥ Y·P`
    have h1 : P.l * P.x + P.w - P.f < 1 := by
      have h2 := mul_lt_mul_of_pos_left H.hba hl
      refine lt_of_mul_lt_mul_left ?_ (mul_pos R.hh0 (show 0 < 1 + P.l by linarith)).le
      linarith [S.H0]
    refine lt_of_mul_lt_mul_left ?_ (add_pos hl R.hr0).le
    have := R.hYQP
    par_simp at this
    linarith [mul_lt_mul_of_pos_right (show (P.l + P.r) * P.x < 1 + P.f - P.J by linarith [R.hQZ]) hw]
  · have := (div_lt_iff₀ R.hh0).1 H.hτ; linarith
  · rw [← hG]; exact mul_nonneg hl.le H.hden
  · have := H.hAXAZ; par_simp at this; simp only [Par.m]; linarith
  · rcases le_total 0 P.nu with h | h
    · have := H.hnupos h; par_simp at this; simp only [Par.m]; linarith [sq_nonneg (P.k * P.w - P.g * P.l * P.x)]
    · have := R.hnuneg h; par_simp at this; simp only [Par.m]
      linarith [sq_nonneg ((P.k * P.w - (P.g * P.l - P.l - P.l) * P.x) - 2 * P.f)]
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hl.le H.hW18
    have h2 : P.l * (P.b * P.n + P.e * (1 - P.h)) =
        P.f * (P.m * (1 - P.h) - (1 - P.k) * (P.h + P.l)) + P.l * (1 - P.k) * (1 - P.δ + P.f) := by
      simp only [Par.n, Par.e, Par.m]; linear_combination (1 - P.k) * hlb
    refine le_of_mul_le_mul_left ?_ hl
    simp only [gram, Ov, Zv, Xv, Yv, Matrix.cons_val, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith [congrArg (· * (P.l * (-(P.h + P.l) * P.N - (1 - P.h) * P.M + (1 - P.δ + P.f) * P.x) - P.f * (-(P.h + P.l) * P.x - (1 - P.h) * P.w + (1 - P.δ + P.f)))) hG,
      congrArg (· * (-(P.h + P.l) * P.x - (1 - P.h) * P.w + (1 - P.δ + P.f))) h2]

/-- **The case `1 ≤ k`.** -/
theorem needle_of_one_le (H : Hyp1 P) : Needle P := by
  obtain ⟨hl2, hl, hk, hw1⟩ := (sys_of_one_le H).ranges
  have R := H.toRows
  have hν := H.hν.le
  have hk1 := H.hk1
  have hr0 : 3067 / 10000 ≤ P.r := r_ge_of_one_le H hl.le hw1.le
  have hd : P.k - P.l - P.q < P.r := by have := H.hSZ; par_simp at *; linarith only [this]
  have hNN := (R.M_pos (by linarith) hν).trans_le R.M_le_N
  have hrx : P.r * P.x ≤ P.w := by linarith [R.y_gt, R.row_UY]
  have hF : (P.l + P.q) * (P.Np + P.x ^ 2) ≤ P.k * (P.Mp + P.x * P.w) := by have := H.hF; par_simp at *; linarith
  have hq : P.q * P.Np ≤ P.k * P.Mp + 79 / 1000 * P.r * P.Np :=
    q_le_of_row hNN R.M_le_N R.hl0 hl.le R.hr1.le hk1 hk.le R.q_pos.le hd R.w_pos hw1.le R.x_pos hrx (by linarith [R.row_UY]) R.row_CP hF
  exact R.needleBounds hν (by linarith only [hk1]) hk.le (Or.inr ⟨hk1, hd, far_of_one_le H⟩) hr0 (by linarith) (by linarith) hw1.le hq

/-- **The case `k < 1`.** -/
theorem needle_of_lt_one (H : Hyp P) : Needle P := by
  have S := sys_of_lt_one H
  obtain ⟨hl1, hlr, hk, hm, hw, hA⟩ := S.ranges
  have R := H.toRows
  have hk1 := H.hk1
  have hl0 := R.hl0
  have hr := R.hr0
  have hw0 := R.w_pos
  have hmq : P.q = P.m - P.l := rfl
  have hν : P.nu ≤ 0 := by
    by_contra! h
    have := H.hnupos h.le
    par_simp at this
    simp only [Par.m] at hA
    linarith only [this, mul_lt_mul_of_pos_left hA hl0]
  have hq : P.q * P.Np ≤ P.k * P.Mp := by rw [hmq]; simp only [Np, Mp]; linarith only [hA]
  -- `f ≤ D w`
  have hf1 : P.f ≤ 79 / 1000 := le_of_mul_le_mul_left (by linarith [R.rf_lt]) hr
  have hw1 : P.w < 1 := by linarith [R.hδ0]
  have hzA : 0 ≤ P.zA :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (add_pos hl0 hr).le (sub_nonneg.2 hq)).trans R.row_AC) (by linarith only [hν, hw1, R.row_UY])
  have hw28 : P.w ≤ 1 / 28 := by
    have h1 : P.f ≤ 56 / 100 * P.w := by
      have h2 := mul_le_mul_of_nonneg_left R.hwx R.q_pos.le
      have h3 := mul_le_mul_of_nonneg_right (show P.k - P.q ≤ 56 / 100 by linarith) hw0.le
      simp only [zA] at hzA; linarith only [hzA, h2, h3]
    linarith [R.hδ0]
  have hh : P.m - P.l * (52 / 100) ≤ P.h := by
    refine le_of_mul_le_mul_left ?_ S.k_pos
    linarith [S.h_ge, mul_le_mul_of_nonneg_left hm.le hl0.le]
  have hr0 : 3067 / 10000 ≤ P.r := by
    by_contra! hc
    have h1 : (P.k - P.m + P.l) * (94 / 100) ≤ P.l + P.r := by
      refine le_of_mul_le_mul_right ?_ (mul_pos S.m_pos S.hM)
      have h2 := mul_le_mul_of_nonneg_right S.OA' (sub_pos.2 S.lm).le
      have h3 := mul_le_mul_of_nonneg_left (show 94 / 100 * P.m ≤ P.m - P.l by linarith) (mul_pos S.D_pos S.hM).le
      linarith only [h2, h3, S.w_sq_le]
    have h2 := E01_le R hν hw28
    have h3 : 6 / 10 * (6933 / 10000) ≤ P.h * (1 - P.r) := mul_le_mul (by linarith) (by linarith only [hc]) (by norm_num) R.hh0.le
    linarith only [hlr, hl0, hc, h2, h3]
  exact R.needleBounds hν (by linarith only [hk]) (by linarith only [hk1, hw0, hw28]) (Or.inl (by linarith)) hr0
    (by linarith only [hl1]) hlr.le hw28
    (by linarith only [hq, mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 79 / 1000 by norm_num) hr.le) (R.M_pos hw1 hν |>.le.trans R.M_le_N)])

end Minimality.H29.NeedleMotion
