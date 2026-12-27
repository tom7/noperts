module

public import Minimality.Type29.NeedleBounds
public import Minimality.Type29.NeedleMotion

@[expose] public section

set_option autoImplicit false

/-!
# Consequences of the bounds of a needle

`NeedleBounds` collects rows of the convexity and obtuseness conditions. This file derives from them the estimates that the
corners of the shadow need. In the proofs `p = M / N`, `D = k - q`, and three facts carry all estimates: `r ≤ p`; `D` is at
most a little more than `l + r`; and `k p - q` is of second order, at most a constant times `(l + r) (D - l) ^ 2`.
-/

namespace Minimality.H29.NeedleMotion

/-! ### The estimates in the letters `k, r, l, p, D` -/

section letters
variable {k r l p D : ℝ}

private theorem D_le_aux (hk : k ≤ 10255 / 10000) (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ≤ p) (hp : p ≤ 1)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r) (hDk : D ≤ k) (hD : D ≤ 104 / 100 * (l + r))
    (hG : D - k * (1 - p) ≤ 296 / 1000 * ((l + r) * (D - l) ^ 2)) : D ≤ 3 / 5 := by
  by_contra! hc
  have h1 : (l + r) * (D - l) ^ 2 ≤ 1079 / 1000 * r * D ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith only [hr1, hl0, hl, hc]) (by linarith only [hl0]) 2) (sq_nonneg _)
      (by linarith only [hl0, hl])
  have h2 : k * (1 - p) ≤ 10255 / 10000 * (1 - r) := mul_le_mul hk (by linarith only [hrp]) (by linarith only [hp]) (by norm_num)
  have h3 := mul_nonneg (mul_nonneg hr.le (show 0 ≤ D - 3 / 5 by linarith only [hc]))
    (show 0 ≤ 10255 / 10000 - D by linarith only [hk, hDk])
  have h4 := mul_nonneg (show 0 ≤ 1 - r by linarith only [hr1]) (show 0 ≤ D - 3 / 5 by linarith only [hc])
  linarith

private theorem AC_aux (hk : k ≤ 10255 / 10000) (hr1 : r ≤ 1) (hp : p ≤ 1) (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r)
    (hDl : l ≤ D) (hD : D ≤ 3 / 5) (hG : D - k * (1 - p) ≤ 296 / 1000 * ((l + r) * (D - l) ^ 2)) :
    D ≤ 2 * (1 - p) := by
  have h1 : (l + r) * (D - l) ^ 2 ≤ 1079 / 1000 * (3 / 5 * D) := by
    refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (by norm_num)
    have := pow_le_pow_left₀ (show 0 ≤ D - l by linarith only [hDl]) (show D - l ≤ D by linarith only [hl0]) 2
    have := mul_le_mul_of_nonneg_right hD (hl0.le.trans hDl)
    linarith
  linarith only [hl0, hDl, hG, h1, mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hp)]

private theorem mr_aux (hk : 96 / 100 ≤ k) (hr1 : r ≤ 1) (hrp : r ≤ p) (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r)
    (hDl : l ≤ D) (hD6 : D ≤ 3 / 5) (hD : D ≤ 104 / 100 * (l + r))
    (hG : D - k * (1 - p) ≤ 296 / 1000 * ((l + r) * (D - l) ^ 2)) : 11 / 25 ≤ l + r - D + k * (1 - r) := by
  rcases le_total r (1 / 2) with hc | hc
  · linarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hr1)]
  · have h1 : (D - l) ^ 2 ≤ 3 / 5 * (1044 / 1000 * r) := by
      rw [sq]; exact mul_le_mul (by linarith only [hl0, hD6]) (by linarith only [hl0, hl, hD]) (by linarith only [hDl]) (by norm_num)
    have h2 := mul_le_mul (show l + r ≤ 1079 / 1000 * r by linarith only [hl]) h1 (sq_nonneg _) (by linarith only [hl0, hl])
    linarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hr1),
      mul_le_mul_of_nonneg_left hrp (show 0 ≤ k by linarith only [hk, hr1, hl0, hl])]

/-- The gap between the depths of `A` and `Q`, divided by `N`; here `a = l + r`. -/
private theorem gap_aux {a : ℝ} (hk0 : 0 < k) (hk : k ≤ 10255 / 10000) (ha : 3067 / 10000 ≤ a) (ha1 : a ≤ 104 / 100)
    (hl0 : 0 < l) (hl : l ≤ 1 / 25) (hp0 : 0 ≤ p) (hp : p ≤ 1) (hDl : l ≤ D) (hD6 : D ≤ 3 / 5) (hD : D ≤ 104 / 100 * a)
    (hG : D - k * (1 - p) ≤ 296 / 1000 * (a * (D - l) ^ 2)) :
    0 ≤ (36 / 100 * a - D) * (2 + p) + (2 - l) * (k * (1 - p)) := by
  have hD0 : 0 < D := by linarith only [hl0, hDl]
  rcases le_total D (36 / 100 * a) with h | hDa
  · have := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 + p by linarith only [hl0, hl, hp0])
    have := mul_nonneg (show 0 ≤ 2 - l by linarith only [hl0, hl]) (mul_nonneg hk0.le (sub_nonneg.2 hp))
    linarith
  -- `m ≤ k (1 - p)`
  obtain ⟨m, hm⟩ : ∃ m, m = D * (1 - 296 / 1000 * (a * D)) := ⟨_, rfl⟩
  have haD : a * D ≤ 104 / 100 * (3 / 5) := mul_le_mul ha1 hD6 hD0.le (by norm_num)
  have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg hD0.le (by linarith only [hl0, hl, haD])
  have hu : m ≤ k * (1 - p) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 hDl) (show D - l ≤ D by linarith only [hl0]) 2)
      (show 0 ≤ a by linarith only [ha, hl0, hl])
    rw [hm]; linarith only [hG, this]
  have h1 : 975 / 1000 * m ≤ 1 - p := by
    refine le_of_mul_le_mul_left ?_ hk0
    linarith only [hm0, hu, mul_le_mul_of_nonneg_right hk hm0]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hDa)
  have h3 := mul_le_mul (show 196 / 100 ≤ 2 - l by linarith only [hl]) hu hm0 (by linarith only [hl0, hl])
  suffices 0 ≤ 3 * (36 / 100 * a - D) + m * (196 / 100 + 975 / 1000 * (D - 36 / 100 * a)) by linarith only [h2, h3, this]
  obtain ⟨t, ht⟩ : ∃ t, a = 25 / 26 * D + t := ⟨a - 25 / 26 * D, by ring⟩
  have ht0 : 0 ≤ t := by linarith only [hD, ht]
  have hD1 : 11 / 100 ≤ D := by linarith only [ha, hl0, hl, hDa]
  subst ht hm
  nlinarith only [hl0, hl, hD6, hD0, ht0, ha, mul_nonneg ht0 hD0.le, mul_nonneg (sub_nonneg.2 hD1) (sub_nonneg.2 hD6),
    mul_nonneg ht0 (sub_nonneg.2 hD6), mul_nonneg (mul_nonneg ht0 ht0) (mul_nonneg hD0.le hD0.le)]

end letters

/-! ### The estimates in the letters of `NeedleBounds` -/

variable {N M L l r q h k w x ν η z y : ℝ}

namespace NeedleBounds

theorem N_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < N := B.M_pos.trans_le B.M_le

theorem r_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < r := by linarith [B.r_ge]

theorem k_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < k := by linarith [B.k_ge]

theorem lr_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < l + r := add_pos B.l_pos B.r_pos

/-- `η - ν = k w - (l + q) x` is at most `(k - l - q) w`. -/
theorem η_sub_ν_le (B : NeedleBounds N M L l r q h k w x ν η z y) : η - ν ≤ (k - l - q) * w := by
  linarith [B.η_eq, mul_le_mul_of_nonneg_left B.w_le_x (add_nonneg B.l_pos.le B.q_nonneg)]

theorem y_le_w (B : NeedleBounds N M L l r q h k w x ν η z y) : y ≤ w := by linarith [B.y_le, B.ν_nonpos]

theorem one_sub_y_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]

theorem M_lb (B : NeedleBounds N M L l r q h k w x ν η z y) : 27 / 28 * w ≤ (l + r) * M := by
  linarith [B.M_ge, mul_le_mul_of_nonneg_right (B.y_le_w.trans B.w_le) B.w_pos.le]

theorem rN_le (B : NeedleBounds N M L l r q h k w x ν η z y) : r * (l + r) * N ≤ (1 - y) * w := by
  linarith [B.N_le, mul_le_mul_of_nonneg_right (show y - ν ≤ w by linarith [B.y_le]) B.one_sub_y_pos.le]

theorem η_ge (B : NeedleBounds N M L l r q h k w x ν η z y) : -(79 / 1000 * w) ≤ η := by
  refine le_of_mul_le_mul_left ?_ B.one_sub_y_pos
  linarith [B.rN_le, B.AQ, mul_le_mul_of_nonneg_left B.q_le B.lr_pos.le]

theorem η_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) (hg : q * N ≤ k * M) : 0 ≤ η :=
  nonneg_of_mul_nonneg_right ((mul_nonneg B.lr_pos.le (sub_nonneg.2 hg)).trans B.AQ) B.one_sub_y_pos

theorem η_sq (B : NeedleBounds N M L l r q h k w x ν η z y) : 4 * (l * (k * M - q * N)) ≤ (k - l - q) ^ 2 * w * w := by
  rcases le_total (k * M) (q * N) with h | h
  · have := mul_nonneg B.l_pos.le (sub_nonneg.2 h)
    linarith [mul_nonneg (mul_nonneg (sq_nonneg (k - l - q)) B.w_pos.le) B.w_pos.le]
  · have := pow_le_pow_left₀ (show 0 ≤ η - ν by linarith [B.ν_nonpos, B.η_nonneg h]) B.η_sub_ν_le 2
    linarith [B.AX, sq_nonneg (η + ν)]

theorem one_sub_y_le (B : NeedleBounds N M L l r q h k w x ν η z y) : 1 - y ≤ 104 / 100 := by
  have h1 := mul_le_mul_of_nonneg_right (show k - l - q ≤ 10255 / 10000 by linarith [B.k_le, B.l_pos, B.q_nonneg]) B.w_pos.le
  linarith [B.η_sub_ν_le, B.η_ge, B.ν_lt_y, B.w_le, mul_pos B.r_pos (B.w_pos.trans_le B.w_le_x)]

theorem rN_le_M (B : NeedleBounds N M L l r q h k w x ν η z y) : r * N ≤ M :=
  le_of_mul_le_mul_left (by linarith [B.rN_le, B.M_ge]) B.lr_pos

/-- `M = p N` with `r ≤ p ≤ 1`. -/
theorem exists_p (B : NeedleBounds N M L l r q h k w x ν η z y) : ∃ p, M = p * N ∧ r ≤ p ∧ p ≤ 1 := by
  have hp : M = M / N * N := (div_mul_cancel₀ _ B.N_pos.ne').symm
  refine ⟨M / N, hp, le_of_mul_le_mul_right (hp ▸ B.rN_le_M) B.N_pos, (div_le_one B.N_pos).2 B.M_le⟩

theorem OA_M (B : NeedleBounds N M L l r q h k w x ν η z y) : (k - q) * M ≤ (z - η) * w := by
  linarith [B.OA, mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)]

theorem D_mul_le (B : NeedleBounds N M L l r q h k w x ν η z y) : (k - q) * (1 - y) ≤ (l + r) * (z - η) := by
  have hD : 0 ≤ k - q := by linarith [B.l_pos, B.lq_le]
  refine le_of_mul_le_mul_right ?_ B.w_pos
  linarith [mul_le_mul_of_nonneg_left B.M_ge hD, mul_le_mul_of_nonneg_left B.OA_M B.lr_pos.le]

theorem D_le_lr (B : NeedleBounds N M L l r q h k w x ν η z y) : k - q ≤ 104 / 100 * (l + r) := by
  have hD : 0 ≤ k - q := by linarith [B.l_pos, B.lq_le]
  have h1 := B.D_mul_le
  have h2 := mul_le_mul_of_nonneg_left (show 27 / 28 ≤ 1 - y by linarith [B.y_le_w, B.w_le]) hD
  have h3 := mul_le_mul_of_nonneg_left (show z - η ≤ 1 + 79 / 28000 by linarith only [B.z_lt, B.η_ge, B.w_le]) B.lr_pos.le
  linarith [B.lr_pos]

theorem l_mul_sub_le (B : NeedleBounds N M L l r q h k w x ν η z y) : l * (N - M) ≤ w / 10 := by
  have hNM := sub_nonneg.2 B.M_le
  -- `k (N - M) ≤ (D + 0.079 r) N`
  have h1 : 96 / 100 * (N - M) ≤ 112 / 100 * ((l + r) * N) := by
    linarith [mul_le_mul_of_nonneg_right B.k_ge hNM, B.q_le, mul_le_mul_of_nonneg_right B.D_le_lr B.N_pos.le,
      mul_pos B.l_pos B.N_pos]
  have h2 := mul_le_mul_of_nonneg_right B.l_le_r hNM
  have h3 := mul_le_mul_of_nonneg_left h1 B.r_pos.le
  linarith only [h2, h3, B.rN_le, mul_le_mul_of_nonneg_right B.one_sub_y_le B.w_pos.le, B.w_pos]

theorem z_lb (B : NeedleBounds N M L l r q h k w x ν η z y) : 1 - h / 10 ≤ z := by
  have h1 := mul_le_mul_of_nonneg_left (show L - M ≤ w / 10 by linarith [B.L_le, B.l_mul_sub_le]) B.h_pos.le
  linarith [le_of_mul_le_mul_left (show w * (1 - z) ≤ w * (h / 10) by linarith [B.z_ge]) B.w_pos]

theorem h_ge (B : NeedleBounds N M L l r q h k w x ν η z y) : 436 / 1000 ≤ h := by
  rcases B.h_or with h0 | ⟨hk1, hs, hF⟩
  · exact h0
  by_contra! hc
  have hw := B.w_pos
  have hh := B.h_pos
  have hm : 0 ≤ l + q := add_nonneg B.l_pos.le B.q_nonneg
  have hD : 0 ≤ k - q := by linarith [B.l_pos, B.lq_le]
  have hr : 546 / 1000 ≤ r := by linarith [mul_le_mul_of_nonneg_right hc.le B.l_pos.le, B.l_le]
  have ht : 0 < l + q - (k - 1) := by linarith only [hs, B.r_le]
  have a1 : (l + q - (k - 1)) * w ≤ (l + q) * x + (1 - k) * w := by linarith only [mul_le_mul_of_nonneg_left B.w_le_x hm]
  have a2 : 94 / 100 * k ≤ k * z - h * η := by
    have g1 := mul_le_mul_of_nonneg_left (show 956 / 1000 ≤ z by linarith [B.z_lb]) B.k_pos.le
    have g2 : η ≤ 1 / 28 := by linarith only [B.η_sub_ν_le, B.ν_nonpos, B.w_le, mul_le_mul_of_nonneg_right (hs.le.trans B.r_le) hw.le]
    linarith [mul_le_mul_of_nonneg_left g2 hh.le]
  have a3 : (l + q) * N + (1 - k) * M ≤ (l + q - (k - 1)) * (k * N) := by
    linarith only [mul_le_mul_of_nonneg_left B.rN_le_M (sub_nonneg.2 hk1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hk1) (show 0 ≤ r - (k - l - q) by linarith only [hs])) B.N_pos.le]
  have a4 := (mul_le_mul a1 a2 (mul_pos (by norm_num) B.k_pos).le ((mul_pos ht hw).le.trans a1)).trans
    (B.AZ.trans (mul_le_mul_of_nonneg_left a3 (mul_nonneg hh.le hD)))
  have a5 : 94 / 100 * w ≤ h * ((k - q) * N) := le_of_mul_le_mul_left (by linarith) (mul_pos ht B.k_pos)
  have a6 : r * ((k - q) * N) ≤ 1082 / 1000 * w := by
    linarith only [hw, mul_le_mul_of_nonneg_right B.D_le_lr (mul_pos B.r_pos B.N_pos).le, B.rN_le,
      mul_le_mul_of_nonneg_right B.one_sub_y_le hw.le]
  have a7 := mul_le_mul_of_nonneg_left a5 B.r_pos.le
  linarith only [hw, a7, mul_le_mul_of_nonneg_left a6 hh.le, mul_le_mul_of_nonneg_right hr hw.le, mul_le_mul_of_nonneg_right hc.le hw.le]

theorem w_le_mul_l (B : NeedleBounds N M L l r q h k w x ν η z y) : w ≤ 244 / 100 * l := by
  have h1 := mul_le_mul_of_nonneg_left B.h_ge B.w_pos.le
  linarith [B.w_le_l, B.l_pos, mul_pos (mul_pos B.w_pos B.h_pos) B.l_pos]

/-- `k M - q N` is of second order. -/
theorem kM_sub_le (B : NeedleBounds N M L l r q h k w x ν η z y) :
    k * M - q * N ≤ 61 / 100 * (k - l - q) ^ 2 * w := by
  refine le_of_mul_le_mul_left ?_ B.l_pos
  have := mul_le_mul_of_nonneg_left B.w_le_mul_l (mul_nonneg (sq_nonneg (k - l - q)) B.w_pos.le)
  linarith [B.η_sq]

/-- The row `0 ≤ (A - Z)·(k O - h A)` gives a lower bound for `h`, also for `k` a little more than `1`. -/
theorem h_lb (B : NeedleBounds N M L l r q h k w x ν η z y) (hqN : q * N ≤ k * M) : 97 / 100 * (k * M) ≤ h * N := by
  have hN := B.N_pos
  have hh := B.h_pos
  have hη := B.η_nonneg hqN
  have hD : 0 < k - q := by linarith [B.lq_le, B.l_pos]
  have hDa := B.D_le_lr
  have hlr := B.l_le_r
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  obtain ⟨s, hs⟩ : ∃ s, s = k - l - q := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith only [hs, B.lq_le]
  -- `s ≤ 1 - 0.8246 (1 - p)`
  have key : s ≤ 1753 / 10000 + 8246 / 10000 * p := by
    rcases le_total p (76 / 100) with hc | hc
    · linarith
    · by_contra! hcon
      have h1 := B.kM_sub_le
      have h2 := mul_le_mul_of_nonneg_left B.M_lb (sq_nonneg s)
      have h3 : (l + r) * M ≤ 1079 / 1000 * N := mul_le_mul (by linarith only [hlr, hrp, hp1]) B.M_le B.M_pos.le (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
      have h5 : k * p - q ≤ 7 / 10 * s ^ 2 := by
        refine le_of_mul_le_mul_right ?_ hN
        rw [← hs, hp] at h1
        rw [hp] at h2 h4
        linarith only [h1, h2, h4, mul_nonneg (sq_nonneg s) hN.le]
      have h6 := mul_le_mul_of_nonneg_right B.k_le (sub_nonneg.2 hp1)
      have h7 : s ≤ 10255 / 10000 := by linarith only [hs, B.q_nonneg, B.k_le, B.l_pos]
      linarith [mul_nonneg (show 0 ≤ s - 802 / 1000 by linarith only [hD, hDa, hlr, hrp, hs, hcon]) (sub_nonneg.2 h7), B.l_pos]
  have ht : 0 < l + q + (1 - k) := by linarith
  have hz : 0 ≤ z - η := nonneg_of_mul_nonneg_left ((mul_pos hD B.M_pos).le.trans B.OA_M) B.w_pos
  have a1 : (l + q + (1 - k)) * w ≤ (l + q) * x + (1 - k) * w := by
    linarith [mul_le_mul_of_nonneg_left B.w_le_x (add_nonneg B.l_pos.le B.q_nonneg)]
  have a2 : k * (z - η) ≤ k * z - h * η := by linarith only [mul_nonneg (sub_nonneg.2 B.h_le) hη]
  have a3 := (mul_le_mul a1 a2 (mul_nonneg B.k_pos.le hz) ((mul_pos ht B.w_pos).le.trans a1)).trans B.AZ
  have a5 := mul_le_mul_of_nonneg_left B.OA_M (mul_pos ht B.k_pos).le
  have a6 : (l + q + (1 - k)) * (k * M) ≤ h * ((l + q) * N + (1 - k) * M) := by
    refine le_of_mul_le_mul_left ?_ hD; linarith
  refine le_of_mul_le_mul_left ?_ ht
  have a7 : 97 / 100 * (h * ((l + q) * N + (1 - k) * M)) ≤ (l + q + (1 - k)) * (h * N) := by
    rcases le_total k 1 with hc | hc
    · linarith [mul_nonneg (sub_nonneg.2 hc) (mul_nonneg hh.le (sub_nonneg.2 B.M_le)), mul_pos ht (mul_pos hh hN)]
    · have b1 : 97 / 100 * ((k - 1) * (1 - p)) ≤ 3 / 100 * (l + q + (1 - k)) := by
        linarith [mul_le_mul_of_nonneg_right (show k - 1 ≤ 255 / 10000 by linarith only [B.k_le]) (sub_nonneg.2 hp1)]
      rw [hp]
      linarith only [mul_le_mul_of_nonneg_right b1 (mul_pos hh hN).le]
  linarith

/-- `k p - q` is of second order. -/
private theorem G_le (B : NeedleBounds N M L l r q h k w x ν η z y) {p : ℝ} (hp : M = p * N) :
    k - q - k * (1 - p) ≤ 296 / 1000 * ((l + r) * (k - q - l) ^ 2) := by
  have hN := B.N_pos
  have hX : 0 ≤ (l + r) * (k - q - l) ^ 2 := mul_nonneg B.lr_pos.le (sq_nonneg _)
  rcases le_total (k * p) q with h0 | h0
  · linarith
  have hqN : q * N ≤ k * M := by rw [hp]; linarith [mul_le_mul_of_nonneg_right h0 hN.le]
  have hg0 : 0 ≤ k * M - q * N := by linarith
  -- `4 h (k M - q N) ≤ 1.06 D² w`
  have h3 : 4 * (h * (k * M - q * N)) ≤ 106 / 100 * ((k - q - l) ^ 2 * w) := by
    refine le_of_mul_le_mul_left ?_ B.l_pos
    have h2 : w * h ≤ 106 / 100 * l := by linarith [B.w_le_l, B.l_pos, mul_pos (mul_pos B.w_pos B.h_pos) B.l_pos]
    linarith only [mul_le_mul_of_nonneg_right B.η_sq B.h_pos.le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (k - q - l)) B.w_pos.le)]
  have h4 : 97 / 100 * (k * p) ≤ h := by
    refine le_of_mul_le_mul_right ?_ hN
    have := B.h_lb hqN; rw [hp] at this; linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hg0
  have h6 := mul_le_mul_of_nonneg_left B.M_lb (sq_nonneg (k - q - l))
  have h7 : k * (k * p - q) ≤ 2834 / 10000 * ((l + r) * (k - q - l) ^ 2) := by
    refine le_of_mul_le_mul_right ?_ B.M_pos
    rw [hp] at h3 h5 h6 ⊢
    linarith [mul_nonneg hX (hp ▸ B.M_pos.le)]
  linarith only [hX, h7, mul_le_mul_of_nonneg_right B.k_ge (sub_nonneg.2 h0)]

theorem D_le (B : NeedleBounds N M L l r q h k w x ν η z y) : k - q ≤ 3 / 5 := by
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  exact D_le_aux B.k_le B.r_pos B.r_le hrp hp1 B.l_pos B.l_le_r (by linarith [B.q_nonneg]) B.D_le_lr (B.G_le hp)

/-- `N - M` is at least half of `(k - q) N`. -/
theorem AC_le (B : NeedleBounds N M L l r q h k w x ν η z y) : (k - q) * N ≤ 2 * (N - M) := by
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  have := AC_aux B.k_le B.r_le hp1 B.l_pos B.l_le_r (by linarith [B.lq_le]) B.D_le (B.G_le hp)
  rw [hp]; linarith [mul_le_mul_of_nonneg_right this B.N_pos.le]

theorem mr_ge (B : NeedleBounds N M L l r q h k w x ν η z y) : 11 / 25 ≤ l + r + q - k * r := by
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  linarith [mr_aux B.k_ge B.r_le hrp B.l_pos B.l_le_r (by linarith [B.lq_le]) B.D_le B.D_le_lr (B.G_le hp)]

theorem M_ge_N (B : NeedleBounds N M L l r q h k w x ν η z y) : 2 / 5 * N ≤ M := by
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  have hq : q ≤ k * p + 79 / 1000 * r := by
    refine le_of_mul_le_mul_right ?_ B.N_pos
    have := B.q_le; rw [hp] at this; linarith only [this]
  rw [hp]
  refine mul_le_mul_of_nonneg_right ?_ B.N_pos.le
  linarith only [hrp, hq, mul_le_mul_of_nonneg_right B.k_ge (sub_nonneg.2 hp1), B.D_le_lr, B.l_le_r]

/-- The depth of `A` is at most `0.36` of the depth of `Q`. -/
theorem depth_A_le_depth_Q (B : NeedleBounds N M L l r q h k w x ν η z y) :
    k * (L + 2 * M) - q * (M + 2 * N) ≤ 36 / 100 * ((l + r) * (M + 2 * N)) := by
  obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
  have h1 := gap_aux B.k_pos B.k_le (show 3067 / 10000 ≤ l + r by linarith [B.r_ge, B.l_pos]) (by linarith [B.r_le, B.l_le])
    B.l_pos B.l_le (B.r_pos.le.trans hrp) hp1 (by linarith [B.lq_le]) B.D_le B.D_le_lr (B.G_le hp)
  have h2 := depth_gap (r := r) (q := q) B.k_pos.le B.L_le
  have h3 := mul_nonneg h1 B.N_pos.le
  rw [hp] at h2 ⊢
  linarith only [h2, h3]

theorem η_le (B : NeedleBounds N M L l r q h k w x ν η z y) : η - ν ≤ 3 / 5 * w := by
  linarith only [B.η_sub_ν_le, mul_le_mul_of_nonneg_right (show k - l - q ≤ 3 / 5 by linarith [B.D_le, B.l_pos]) B.w_pos.le]

/-- The point `Q` is on the side of `Y`. -/
theorem y_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 ≤ y := by
  by_contra! hy
  have hN := B.N_pos
  have hw := B.w_pos
  have hr := B.r_pos
  have h0 : r * w < y - ν := by linarith [B.ν_lt_y, mul_le_mul_of_nonneg_left B.w_le_x hr.le]
  rcases le_total (q * N) (k * M) with h | h
  · -- `k - q ≤ l + r`, so `-ν ≤ η - ν ≤ r w`
    have h1 := B.D_mul_le
    have h2 := mul_le_mul_of_nonneg_left (show z - η ≤ 1 by linarith [B.z_lt, B.η_nonneg h]) B.lr_pos.le
    have h3 := mul_nonneg (show 0 ≤ k - q by linarith [B.l_pos, B.lq_le]) (neg_nonneg.2 hy.le)
    have h4 := mul_le_mul_of_nonneg_right (show k - l - q ≤ r by linarith) hw.le
    linarith [B.η_sub_ν_le, B.η_nonneg h]
  · obtain ⟨p, hp, hrp, hp1⟩ := B.exists_p
    obtain ⟨g, hg⟩ : ∃ g, g = q - k * p := ⟨_, rfl⟩
    have hp0 : 0 < p := hr.trans_le hrp
    have hg0 : 0 ≤ g := nonneg_of_mul_nonneg_left (by rw [hg]; rw [hp] at h; linarith) hN
    have hg1 : g ≤ 79 / 1000 * r := by
      refine le_of_mul_le_mul_right ?_ hN
      have := B.q_le; rw [hp] at this; rw [hg]; linarith
    -- `r w ≤ p (y - ν)`
    have h1 : r * w ≤ p * (y - ν) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos B.lr_pos hN)
      have g1 := mul_le_mul_of_nonneg_left B.M_ge (show 0 ≤ y - ν by linarith [mul_pos hr hw])
      rw [hp] at g1
      linarith [mul_le_mul_of_nonneg_right B.N_le hw.le]
    have h3 : -(g * (y - ν)) ≤ r * η := by
      refine le_of_mul_le_mul_left ?_ B.one_sub_y_pos
      have g1 := mul_le_mul_of_nonneg_left B.AQ hr.le
      rw [hp] at g1
      rw [hg] at hg0 ⊢
      linarith [mul_le_mul_of_nonneg_left B.N_le hg0]
    have h5 : -(79 / 1000 * -ν) ≤ η := by
      refine le_of_mul_le_mul_left ?_ hr
      linarith [mul_le_mul hg1 (show y - ν ≤ -ν by linarith only [hy]) (by linarith only [h0, mul_pos hr hw]) (by linarith only [hr])]
    have h6 : 921 / 1000 * -ν ≤ k * (1 - p) * w := by
      linarith [B.η_sub_ν_le, mul_le_mul_of_nonneg_right (show k - l - q ≤ k * (1 - p) by linarith only [hg, hg0, B.l_pos]) hw.le]
    have h8 : p * (k * (1 - p)) ≤ 10255 / 10000 * (1 / 4) := by
      linarith only [mul_le_mul_of_nonneg_right B.k_le (mul_nonneg hp0.le (sub_nonneg.2 hp1)), sq_nonneg (p - 1 / 2)]
    linarith only [hw, h1, mul_le_mul_of_nonneg_left h6 hp0.le, mul_le_mul_of_nonneg_right h8 hw.le,
      mul_le_mul_of_nonneg_right B.r_ge hw.le, mul_lt_mul_of_pos_left hy hp0]

end NeedleBounds

end Minimality.H29.NeedleMotion
