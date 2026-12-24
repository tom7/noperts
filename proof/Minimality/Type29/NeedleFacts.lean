module

public import Minimality.Type29.NeedleBounds

@[expose] public section

set_option autoImplicit false

/-! # Consequences of the bounds of a needle

First estimates for the corner at `A`: the depth of `A`, the size of `η` and `z`, and that the corner is convex. -/

namespace Minimality.H29.NeedleMotion.NeedleBounds
open Minimality.H29.NeedleMotion

variable {N M L l r q h k w x ν η z y : ℝ}

theorem w_le_mul_l (B : NeedleBounds N M L l r q h k w x ν η z y) : w ≤ 244 / 100 * l := by
  have h1 : 436 / 1000 * w ≤ w * (h * (1 + l)) := by
    have h2 : 436 / 1000 ≤ h * (1 + l) := by nlinarith [B.h_ge, B.l_pos]
    nlinarith [mul_le_mul_of_nonneg_left h2 B.w_pos.le]
  linarith [B.w_le_l, B.l_pos]

/-- `η - ν = k w - (l + q) x` is at most `(k - l - q) w`. -/
theorem η_sub_ν_le (B : NeedleBounds N M L l r q h k w x ν η z y) : η - ν ≤ (k - l - q) * w := by
  have := mul_le_mul_of_nonneg_left B.w_le_x (add_nonneg B.l_pos.le B.q_nonneg)
  linarith [B.η_eq]

theorem η_le (B : NeedleBounds N M L l r q h k w x ν η z y) : η ≤ (k - l - q) * w := by
  linarith [B.η_sub_ν_le, B.ν_nonpos]

theorem y_le_w (B : NeedleBounds N M L l r q h k w x ν η z y) : y ≤ w := by linarith [B.y_le, B.ν_nonpos]

theorem M_lb (B : NeedleBounds N M L l r q h k w x ν η z y) : 9413 / 10000 * w ≤ (l + r) * M := by
  have := mul_le_mul_of_nonneg_right (B.y_le_w.trans B.w_le) B.w_pos.le
  linarith [B.M_ge]

theorem rN_le (B : NeedleBounds N M L l r q h k w x ν η z y) : r * (l + r) * N ≤ (1 - y) * w := by
  have h1 : 0 ≤ 1 - y := by linarith [B.y_le_w, B.w_le]
  have := mul_le_mul_of_nonneg_right (show y - ν ≤ w by linarith [B.y_le]) h1
  linarith [B.N_le]

theorem η_ge (B : NeedleBounds N M L l r q h k w x ν η z y) : -(79 / 1000 * w) ≤ η := by
  have h1 : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]
  have h2 : 0 < l + r := by linarith [B.l_pos, B.r_ge]
  have h3 := mul_le_mul_of_nonneg_left B.q_le h2.le
  have h4 : (1 - y) * -(79 / 1000 * w) ≤ (1 - y) * η := by linarith [B.rN_le, B.AQ]
  exact le_of_mul_le_mul_left h4 h1

/-- `k M - q N` is of second order. -/
theorem kM_sub_le (B : NeedleBounds N M L l r q h k w x ν η z y) :
    k * M - q * N ≤ 61 / 100 * (k - l - q) ^ 2 * w := by
  have hw := B.w_pos
  have hl := B.l_pos
  rcases le_or_gt (k * M - q * N) 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h1 : 0 < -ν * η := lt_of_lt_of_le (mul_pos hl h0) B.AX
    have h2 : 0 < η := pos_of_mul_pos_right h1 (by linarith [B.ν_nonpos])
    have h3 : -ν * η ≤ ((k - l - q) * w) ^ 2 / 4 := by
      have h4 := pow_le_pow_left₀ (show 0 ≤ η - ν by linarith [B.ν_nonpos]) B.η_sub_ν_le 2
      nlinarith [sq_nonneg (η + ν)]
    have h5 : (k - l - q) ^ 2 * w * w ≤ (k - l - q) ^ 2 * w * (244 / 100 * l) :=
      mul_le_mul_of_nonneg_left B.w_le_mul_l (by positivity)
    have h6 : l * (k * M - q * N) ≤ l * (61 / 100 * (k - l - q) ^ 2 * w) := by linarith [B.AX]
    exact le_of_mul_le_mul_left h6 hl

/-- The depth of `A` along the view. -/
theorem depth_A_le (B : NeedleBounds N M L l r q h k w x ν η z y) :
    k * (L + 2 * M) - q * (M + 2 * N) ≤ (z - η) * w + h * (L - M) + 122 / 100 * (k - l - q) ^ 2 * w := by
  linarith [B.OA, B.kM_sub_le]

theorem one_sub_y_le (B : NeedleBounds N M L l r q h k w x ν η z y) : 1 - y ≤ 107 / 100 := by
  have h1 := mul_le_mul_of_nonneg_right (show k - l - q ≤ 1038 / 1000 by linarith [B.k_le, B.l_pos, B.q_nonneg])
    B.w_pos.le
  have h2 : 0 ≤ r * x := mul_nonneg (by linarith [B.r_ge]) (B.w_pos.le.trans B.w_le_x)
  linarith [B.η_sub_ν_le, B.η_ge, B.ν_lt_y, B.w_le]

theorem l_mul_sub_le (B : NeedleBounds N M L l r q h k w x ν η z y) : l * (N - M) ≤ 32 / 100 * w := by
  have hw := B.w_pos
  have hl := B.l_pos
  have hr := B.r_ge
  have hM := B.M_pos
  have hR : 0 ≤ N - M := sub_nonneg.2 B.M_le
  have hρ : 0 < l + r := by linarith
  have hk := B.k_ge
  have hy := B.one_sub_y_le
  rcases le_or_gt (42 / 100) r with hc | hc
  · have h1 : r * (l + r) * (N - M) ≤ (1 - r) * (107 / 100 * w) := by
      have h2 := mul_le_mul_of_nonneg_left B.M_ge (show 0 ≤ r by linarith)
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hw.le) (sub_nonneg.2 B.r_le)
      linarith [B.rN_le]
    have h4 : l * (1 - r) * (107 / 100) ≤ r * (l + r) * (32 / 100) := by nlinarith [B.l_le]
    have h5 := mul_le_mul_of_nonneg_left h1 hl.le
    have h6 := mul_le_mul_of_nonneg_right h4 hw.le
    have h7 : r * (l + r) * (l * (N - M)) ≤ r * (l + r) * (32 / 100 * w) := by linarith
    exact le_of_mul_le_mul_left h7 (mul_pos (by linarith) hρ)
  · have hLM : 0 ≤ (k - h) * (L - M) := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
    have hz := mul_le_mul_of_nonneg_right B.z_le hw.le
    have hkR : 884 / 1000 * ((N - M) * M) ≤ k * ((N - M) * M) :=
      mul_le_mul_of_nonneg_right hk (mul_nonneg hR hM.le)
    have hN : 0 < N := hM.trans_le B.M_le
    have hRM : 0 ≤ (N - M) * M := mul_nonneg hR hM.le
    rcases B.range with ⟨-, hl2, hr2⟩ | ⟨he, -⟩
    · have m1 : 9413 / 10000 * w ≤ 467 / 1000 * M :=
        B.M_lb.trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)
      have hOA : (k - q) * M ≤ 1079 / 1000 * w := by
        have := mul_le_mul_of_nonneg_right B.η_ge hw.le
        have := mul_le_mul_of_nonneg_right B.w_le hw.le
        linarith [B.OA]
      have rN : 3 / 10 * (r * N) ≤ 107 / 100 * w := by
        have h1 := mul_le_mul_of_nonneg_right hy hw.le
        have h2 : 3 / 10 * (r * N) ≤ (l + r) * (r * N) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hN.le)
        linarith [B.rN_le]
      have a1 : k * ((N - M) * M) ≤ 1079 / 1000 * w * N + 79 / 1000 * (r * N) * M := by
        have h1 := mul_le_mul_of_nonneg_right hOA hN.le
        have h2 := mul_le_mul_of_nonneg_right B.q_le hM.le
        linarith
      have a2 := mul_le_mul_of_nonneg_right rN hM.le
      have a3 := mul_le_mul_of_nonneg_right m1 hR
      have a4 : M * (344 / 1000 * (N - M)) ≤ M * (1362 / 1000 * w) := by linarith
      have a5 := le_of_mul_le_mul_left a4 hM
      have a6 := mul_le_mul_of_nonneg_right hl2 hR
      linarith
    · have m1 : 9413 / 10000 * w ≤ 521 / 1000 * M :=
        B.M_lb.trans (mul_le_mul_of_nonneg_right (by linarith [B.l_le]) hM.le)
      have hη : 0 ≤ η := by
        have h1 : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]
        have h2 : 0 ≤ (1 - y) * η := (mul_nonneg hρ.le (sub_nonneg.2 he)).trans B.AQ
        exact nonneg_of_mul_nonneg_right h2 h1
      have hOA : (k - q) * M ≤ w := by
        have := mul_nonneg hη hw.le
        linarith [B.OA]
      have a1 : k * ((N - M) * M) ≤ w * N := by
        have h1 := mul_le_mul_of_nonneg_right hOA hN.le
        have h2 := mul_le_mul_of_nonneg_right he hM.le
        linarith
      have a3 := mul_le_mul_of_nonneg_right m1 hR
      have a4 : M * (330 / 1000 * (N - M)) ≤ M * (1 * w) := by linarith
      have a5 := le_of_mul_le_mul_left a4 hM
      have a6 := mul_le_mul_of_nonneg_right B.l_le hR
      linarith

/-- `O` is close to the height of `Y`. -/
theorem z_lb (B : NeedleBounds N M L l r q h k w x ν η z y) : 1 - 32 / 100 * h ≤ z := by
  have h0 : 0 ≤ h := by linarith [B.h_ge]
  have h1 := mul_le_mul_of_nonneg_left (show L - M ≤ 32 / 100 * w by linarith [B.L_le, B.l_mul_sub_le]) h0
  have h2 : w * (1 - z) ≤ w * (32 / 100 * h) := by linarith [B.z_ge]
  linarith [le_of_mul_le_mul_left h2 B.w_pos]

/-- The shadow of the corner `X A O` is convex at `A` (the first condition of `Cone` at `A`). -/
theorem corner_A (B : NeedleBounds N M L l r q h k w x ν η z y) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 15 / 100) :
    0 < sdet lam (l - -q) (0 - k) (ν - η) (-h - -q) (h - k) (z - η) := by
  have hz := B.z_lb
  have hw := B.w_pos
  have hd := mul_le_mul_of_nonneg_right (show k - l - q ≤ 1038 / 1000 by linarith [B.k_le, B.l_pos, B.q_nonneg]) hw.le
  have hη := B.η_le
  have hην := B.η_sub_ν_le
  have hη' := B.η_ge
  have hk : 0 ≤ k := by linarith [B.k_ge]
  have a1 : lam * (k - h) ≤ 15 / 100 * (k - h) := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 B.h_le)
  have a2 : 1 / 2 ≤ z - η + lam * (h - k) := by
    linarith [B.h_le_one, B.h_ge, B.k_le, B.w_le]
  have a3 : 0 ≤ lam * k := mul_nonneg h0 hk
  have a4 : lam * k ≤ 156 / 1000 := by nlinarith [B.k_le]
  have a5 : (17 / 10 : ℝ) * (1 / 2) ≤ (l + q + 2 * k) * (z - η + lam * (h - k)) :=
    mul_le_mul (by linarith [B.l_pos, B.q_nonneg, B.k_ge]) a2 (by norm_num) (by linarith [B.l_pos, B.q_nonneg])
  have a6 : -(1038 / 1000) ≤ q + 2 * k - 3 * h := by linarith [B.q_nonneg, B.h_le, B.k_le]
  have a7 : q + 2 * k - 3 * h ≤ 2 := by linarith [B.l_pos, B.lq_le, B.h_ge, B.k_le]
  have a8 : η - ν + lam * k ≤ 22 / 100 := by linarith [B.w_le]
  have a9 : -(5 / 1000) ≤ η - ν + lam * k := by linarith [B.w_le, B.ν_nonpos]
  have a10 : -(3 / 10) ≤ (η - ν + lam * k) * (q + 2 * k - 3 * h) := by
    rcases le_total 0 (q + 2 * k - 3 * h) with hs | hs
    · nlinarith
    · nlinarith
  simp only [sdet]
  linarith

end Minimality.H29.NeedleMotion.NeedleBounds
