module

public import MinimalityExtra.RightAngledTip.Numbers

/-!
# The second product of the view from `x k` to `x (3 + j)`, with the first bound for the heights

The view close to the direction from `x j` to `x k` gives one of two bounds for the heights `U₁`, `U₂` of `x j` and `x k` over the plane of the three lower vertices: `x U₂ ≤ t y U₁` or `s U₂ ≤ t h U₁`. Here the first one holds.

Letters: `a = 1 - x`, `b = 1 - y`, `L = 1 - z`, `v = 1 - s`, `c = x - s`, `X = x + y - 1`, `J = s + h - 1`, `Y = p - L`, `Z = r - v`. The numbers of `Ratios` are `f = e / Y`, `φ = e / p`, `g = L / p` and `H = h / (h + Z)`.

- `TySide`: the first bound.
- `second_of_le`: the second product is positive if `1 - y ≤ 1 - z`.
- `second_of_half`: the second product is positive if `1 - z < 1 - y`, `1 / 2 ≤ d`, `t ≤ 1` and `t y ≤ 1 / 2`.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-- The first alternative in `Facts.close`: `x U₂ ≤ t y U₁`, times `r - d`. -/
def TySide (d x y p e z r s h t : ℝ) : Prop :=
  x * ((p - d) * (s - x) + (r - d) * (x - e)) ≤ t * y * ((p - d) * (y - h) + (r - d) * (z - y))

/-- The four quotients, and the bounds from the two views `P12` and `P21`. -/
structure Ratios (d x y p e z r s h t f φ g H : ℝ) : Prop where
  φ0 : 0 < φ
  φf : φ < f
  g0 : 0 < g
  H0 : 0 < H
  ef : e = f * (p - (1 - z))
  eφ : e = φ * p
  Lg : 1 - z = g * p
  hH : h = H * (h + (r - (1 - s)))
  two : f * (d + (x + y - 1)) ≤ t * ((x + y - 1) - d * f)
  one : H * (d + (x + y - 1)) * (1 + t) ≤ x + y - 1
  both : H * (d + (x + y - 1)) * (1 + f) ≤ (x + y - 1) - d * f
  vH : 1 - s ≤ H

variable {d x y p e z r s h w t α F f φ g H : ℝ}

/-! ## Common lemmas -/

/-- The premise of `Facts.close` is always true. -/
theorem Hyp.close_pos (N : Hyp d x y p e z r s h w t) : 0 < (p - d) * (y - h) + (r - d) * (z - y) := by
  obtain ⟨α, F, M⟩ := N.mid
  have i1 := mul_lt_mul_of_pos_left (by linarith [M.Fy] : F - h < y - h) M.α0
  have i2 : 0 < α * (y - h) + (z - y) := by linarith [M.n2, N.y_lt]
  have i3 := mul_pos (sub_pos.2 (N.dp.trans N.pr)) i2
  have e1 : p - d = α * (r - d) := by linarith [M.hp]
  rw [e1]; linarith

theorem Hyp.ratios (N : Hyp d x y p e z r s h w t) : ∃ f φ g H, Ratios d x y p e z r s h t f φ g H := by
  have d0 := N.d_pos
  have h0 := N.h_pos
  have t0 := N.t_pos
  have p0 := d0.trans N.dp
  have L0 := sub_pos.2 N.z_lt
  have v0 := sub_pos.2 N.s_lt
  have e0 : 0 < e := L0.trans_le N.eL
  have Y0 := N.Y_pos
  have Z0 := N.Z_pos
  have J0 : 0 ≤ h - (1 - s) := by linarith [N.hv]
  have D0 : 0 < d + (x + y - 1) := by linarith [N.J_lt]
  have hZ := add_pos h0 Z0
  obtain ⟨f, ef⟩ : ∃ f, e = f * (p - (1 - z)) := ⟨e / (p - (1 - z)), by field_simp⟩
  obtain ⟨φ, eφ⟩ : ∃ φ, e = φ * p := ⟨e / p, by field_simp⟩
  obtain ⟨g, Lg⟩ : ∃ g, 1 - z = g * p := ⟨(1 - z) / p, by field_simp⟩
  obtain ⟨H, hH⟩ : ∃ H, h = H * (h + (r - (1 - s))) := ⟨h / (h + (r - (1 - s))), by field_simp⟩
  have f0 : 0 < f := pos_of_mul_pos_left (ef ▸ e0) Y0.le
  have H0 : 0 < H := pos_of_mul_pos_left (hH ▸ h0) hZ.le
  have two : f * (d + (x + y - 1)) ≤ t * ((x + y - 1) - d * f) := by
    refine le_of_mul_le_mul_right (a := p - (1 - z)) ?_ Y0
    have e1 : f * (d + (x + y - 1)) * (p - (1 - z)) = e * (d + (x + y - 1)) := by rw [mul_right_comm, ← ef]
    have e2 : t * ((x + y - 1) - d * f) * (p - (1 - z)) = t * ((x + y - 1) * (p - (1 - z)) - d * (f * (p - (1 - z)))) := by ring
    rw [e1, e2, ← ef]; linarith [N.P12]
  have one : H * (d + (x + y - 1)) * (1 + t) ≤ x + y - 1 := by
    refine le_of_mul_le_mul_right (a := h + (r - (1 - s))) ?_ hZ
    have e1 : H * (d + (x + y - 1)) * (1 + t) * (h + (r - (1 - s))) = H * (h + (r - (1 - s))) * ((d + (x + y - 1)) * (1 + t)) := by ring
    rw [e1, ← hH]; linarith [N.P21]
  refine ⟨f, φ, g, H, pos_of_mul_pos_left (eφ ▸ e0) p0.le, ?_, pos_of_mul_pos_left (Lg ▸ L0) p0.le, H0, ef, eφ, Lg, hH, two, one, ?_, ?_⟩
  · refine lt_of_mul_lt_mul_right (a := p) ?_ p0.le
    linarith [mul_pos f0 L0]
  · refine le_of_mul_le_mul_right (a := 1 + t) ?_ (by linarith)
    linarith [mul_le_mul_of_nonneg_right one (by linarith : 0 ≤ 1 + f)]
  · have i1 : 1 - s ≤ r * H := by
      refine le_of_mul_le_mul_right (a := h + (r - (1 - s))) ?_ hZ
      have e1 : r * H * (h + (r - (1 - s))) = r * h := by rw [mul_assoc, ← hH]
      rw [e1]; linarith [mul_nonneg Z0.le J0]
    linarith [mul_le_mul_of_nonneg_right N.r_lt H0.le]

/-- If the second product is not positive, then the sum with `S2`. -/
private theorem second_six (N : Hyp d x y p e z r s h w t) (hp : p = d + α * (r - d)) (α0 : 0 < α) (Q : Ratios d x y p e z r s h t f φ g H)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    α * (t * y * (y - h) - (1 - x) * (x - s)) ≤ d * φ * (x - e) + d * (t * g * ((1 - y) - (1 - z))) := by
  have p0 := N.d_pos.trans N.dp
  have i1 : w * (p - d) ≤ φ * (x - e) + t * g * ((1 - y) - (1 - z)) := by
    refine le_of_mul_le_mul_left (a := p) ?_ p0
    have e1 : p * (φ * (x - e) + t * g * ((1 - y) - (1 - z))) = φ * p * (x - e) + t * (g * p) * ((1 - y) - (1 - z)) := by ring
    rw [e1, ← Q.eφ, ← Q.Lg]; linarith
  have i2 := mul_le_mul_of_nonneg_left N.S2 α0.le
  have i3 := mul_le_mul_of_nonneg_left i1 N.d_pos.le
  have e1 : α * (w * d * (r - d)) = d * (w * (p - d)) := by rw [hp]; ring
  linarith

/-- `TySide`, divided by `r - d`. -/
theorem TySide.div (Y : TySide d x y p e z r s h t) (dr : d < r) (hp : p = d + α * (r - d)) :
    x * ((x - e) - α * (x - s)) ≤ t * y * ((1 - y) - (1 - z) + α * (y - h)) := by
  refine le_of_mul_le_mul_left (a := r - d) ?_ (sub_pos.2 dr)
  unfold TySide at Y
  have e1 : p - d = α * (r - d) := by linarith
  rw [e1] at Y
  linarith

/-- The main inequality for a failure. -/
private theorem second_seven (N : Hyp d x y p e z r s h w t) (hp : p = d + α * (r - d)) (α0 : 0 < α) (Q : Ratios d x y p e z r s h t f φ g H) (Y : TySide d x y p e z r s h t)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    (x - d * φ) * (x - e) ≤ α * (x - s) + t * ((1 - y) - (1 - z)) * (y + d * g) := by
  linarith [second_six N hp α0 Q E, Y.div (N.dp.trans N.pr) hp]

/-! ## The region `1 - y ≤ 1 - z` -/

/-- `1 < φ (x + d)`. -/
private theorem le_step_seven {T a : ℝ} (hT : T = d + x) (ha : a = 1 - x) (T0 : 0 < T) (a0 : 0 < a) (da : a ≤ d) (φ0 : 0 < φ) (m0 : 0 < x - d * φ) (m1 : x - d * φ < 1)
    (h5 : (x - d * φ) ^ 2 < (H - a) * (1 + φ)) (h6 : H * T * (1 + φ) ≤ x - d * φ) : 1 < φ * T := by
  by_contra! c
  obtain ⟨m, hm⟩ : ∃ m, m = x - d * φ := ⟨_, rfl⟩
  rw [← hm] at m0 m1 h5 h6
  have i1 := mul_lt_mul_of_pos_right h5 T0
  have i2 := mul_lt_mul_of_pos_right m1 (mul_pos (mul_pos a0 (by linarith : 0 < 1 + φ)) T0)
  have i3 : m * T < 1 - a * (1 + φ) * T := by
    refine lt_of_mul_lt_mul_left (a := m) ?_ m0.le
    linarith
  have i4 := mul_le_mul_of_nonneg_left c (sub_nonneg.2 da)
  rw [hm] at i3
  have e1 : x = 1 - a := by linarith
  have e2 : T = d + 1 - a := by linarith
  have e3 : (x - d * φ) * T = T - a * T - d * φ * T := by rw [e1]; ring
  linarith

/-- `H (d + x) (1 + φ) ≤ x - d φ`. -/
private theorem le_step_six {X : ℝ} (d0 : 0 < d) (X0 : 0 < X) (Xx : X ≤ x) (φ0 : 0 < φ) (φf : φ ≤ f) (H0 : 0 < H) (h4 : H * (d + X) * (1 + f) ≤ X - d * f) :
    H * (d + x) * (1 + φ) ≤ x - d * φ := by
  have D0 : 0 < d + X := by linarith
  have i1 : (H * (d + X) + d) * (1 + φ) ≤ d + X := by
    linarith [mul_le_mul_of_nonneg_left φf (add_pos (mul_pos H0 D0) d0).le]
  refine le_of_mul_le_mul_right (a := d + X) ?_ D0
  have i2 := mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ d + x)
  have i3 := mul_nonneg (mul_nonneg d0.le (by linarith : 0 ≤ 1 + φ)) (sub_nonneg.2 Xx)
  linarith

/-- `c < y² f` for `f ≤ 1`. -/
private theorem le_step_nine_low {X c a T : ℝ} (d0 : 0 < d) (X0 : 0 < X) (a0 : 0 < a) (hT : T = d + 1 - a) (XT : d + X ≤ T) (f0 : 0 < f) (f1 : f ≤ 1) (cH : c ≤ H - a)
    (h4 : H * (d + X) * (1 + f) ≤ X - d * f) (h7 : 1 < φ * T) (h8 : φ ≤ y * f) : c < y ^ 2 * f := by
  have D0 : 0 < d + X := by linarith
  have T0 : 0 < T := by linarith
  have i1 : (1 - y * f) * (d + X) < d := by
    rcases le_or_gt (1 - y * f) 0 with q | q
    · linarith [mul_nonpos_of_nonpos_of_nonneg q D0.le]
    · linarith [mul_le_mul_of_nonneg_left XT q.le, mul_le_mul_of_nonneg_right h8 T0.le]
  have i2 : H * (1 + f) < 1 - (1 - y * f) * (1 + f) := by
    refine lt_of_mul_lt_mul_right (a := d + X) ?_ D0.le
    linarith [mul_lt_mul_of_pos_right i1 (by linarith : 0 < 1 + f)]
  refine lt_of_mul_lt_mul_right (a := 1 + f) ?_ (by linarith)
  have i3 := mul_lt_mul_of_pos_right (by linarith : c < H) (by linarith : 0 < 1 + f)
  have i4 : y * (1 - y) * (1 + f) ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg (2 * y - 1)) (by linarith : 0 ≤ 1 + f)]
  linarith [mul_le_mul_of_nonneg_left i4 f0.le]

/-- `c < y² f` for `1 ≤ f`. -/
private theorem le_step_nine_high {X c a : ℝ} (d0 : 0 < d) (X0 : 0 < X) (y0 : 0 < y) (a0 : 0 < a) (yb : 1 - y ≤ d) (y1 : y < 1) (Xy : X ≤ y) (f1 : 1 ≤ f) (cH : c ≤ H - a)
    (h4 : H * (d + X) * (1 + f) ≤ X - d * f) (hb : 1 - y ≤ y * f) : c < y ^ 2 * f := by
  have D0 : 0 < d + X := by linarith
  have i1 : X ≤ y * (d + X) := by
    linarith [mul_le_mul_of_nonneg_left Xy (sub_pos.2 y1).le, mul_le_mul_of_nonneg_right yb y0.le]
  have i2 : H * (1 + f) < y := by
    refine lt_of_mul_lt_mul_right (a := d + X) ?_ D0.le
    linarith [mul_pos d0 (by linarith : 0 < f)]
  refine lt_of_mul_lt_mul_right (a := 1 + f) ?_ (by linarith)
  have i3 := mul_lt_mul_of_pos_right (by linarith : c < H) (by linarith : 0 < 1 + f)
  have yf := mul_le_mul_of_nonneg_left f1 y0.le
  have i4 := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ y * (1 + f)) (by linarith : 0 ≤ y * f)
  linarith

/-- `y d (1 + f) < (y - h) (d + X)`. -/
private theorem le_step_ten {X L J Z : ℝ} (y0 : 0 < y) (HD : 0 < H * (d + X)) (h1 : h = H * (h + Z)) (hZ : h + Z < 1 + e - L) (eL : 1 + e - L ≤ y * (1 + f)) (hJ : J = X - d * f)
    (h4 : H * (d + X) * (1 + f) ≤ J) : y * d * (1 + f) < (y - h) * (d + X) := by
  have i1 := mul_lt_mul_of_pos_left (hZ.trans_le eL) HD
  have e1 : H * (d + X) * (h + Z) = h * (d + X) := by rw [mul_right_comm, ← h1]
  rw [e1] at i1
  have i2 := mul_le_mul_of_nonneg_left h4 y0.le
  rw [hJ] at i2
  linarith

/-- `(y - h) y f (d + X) ≤ c d (1 + f)`. -/
private theorem le_step_eleven {X R a c A m m₀ : ℝ} (y0 : 0 < y) (R0 : 0 < R) (c0 : 0 < c) (α0 : 0 < α) (d0 : 0 < d) (φ0 : 0 < φ) (a0 : 0 < a) (ad : a ≤ d)
    (m0 : 0 < m) (m1 : m ≤ 1) (mm : m ≤ m₀) (φf : φ ≤ f) (h2 : f * (d + X) ≤ t * m) (h3 : m₀ * A ≤ α * c) (h6 : α * (t * y * R - a * c) ≤ d * φ * A) :
    R * (y * f * (d + X)) ≤ c * d * (1 + f) := by
  have M0 := m0.trans_le mm
  have i1 : t * y * R * m₀ ≤ c * (a * m₀ + d * φ) := by
    refine le_of_mul_le_mul_left (a := α) ?_ α0
    linarith [mul_le_mul_of_nonneg_right h6 M0.le, mul_le_mul_of_nonneg_left h3 (mul_pos d0 φ0).le]
  refine le_of_mul_le_mul_right (a := m₀) ?_ M0
  have i2 := mul_le_mul_of_nonneg_left h2 (mul_pos (mul_pos R0 y0) M0).le
  have i3 := mul_le_mul_of_nonneg_left i1 m0.le
  have i4 : a * m ≤ d := by linarith [mul_le_mul_of_nonneg_left m1 a0.le]
  have i5 := mul_le_mul_of_nonneg_left i4 (mul_pos c0 M0).le
  have i6 : φ * m ≤ f * m₀ := mul_le_mul φf mm m0.le (φ0.le.trans φf)
  have i7 := mul_le_mul_of_nonneg_left i6 (mul_pos c0 d0).le
  linarith

/-- **The second product for `1 - y ≤ 1 - z`**, with `TySide`. Why: a failure bounds `x - s` from both sides by `y² f`. -/
theorem second_of_le (N : Hyp d x y p e z r s h w t) (Y : TySide d x y p e z r s h t) (bL : 1 - y ≤ 1 - z) :
    0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  by_contra! E
  obtain ⟨α, F, M⟩ := N.mid
  obtain ⟨f, φ, g, H, Q⟩ := N.ratios
  have d0 := N.d_pos
  have h0 := N.h_pos
  have t0 := N.t_pos
  have w0 := N.w_pos
  have y0 := h0.trans N.hy
  have p0 := d0.trans N.dp
  have p1 := N.pr.trans_le N.r_lt
  have a0 := sub_pos.2 N.x_lt
  have b0 := sub_pos.2 N.y_lt
  have L0 := sub_pos.2 N.z_lt
  have v0 := sub_pos.2 N.s_lt
  have c0 := sub_pos.2 N.sx
  have e0 : 0 < e := L0.trans_le N.eL
  have Y0 := N.Y_pos
  have Z0 := N.Z_pos
  have J0 : 0 ≤ s + h - 1 := by linarith [N.hv]
  have JX : s + h - 1 < x + y - 1 := by linarith [N.J_lt]
  have X0 : 0 < x + y - 1 := by linarith
  have φ0 := Q.φ0
  have f0 := φ0.trans Q.φf
  have H0 := Q.H0
  have D0 : 0 < d + (x + y - 1) := by linarith
  have tL : t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos t0 L0).le (by linarith)
  have E' : w * p * (p - d) ≤ e * (x - e) := by linarith
  have A0 : 0 < x - e := pos_of_mul_pos_right ((mul_pos (mul_pos w0 p0) (sub_pos.2 N.dp)).trans_le E') e0.le
  have m0 : 0 < (x + y - 1) - d * f := pos_of_mul_pos_right ((mul_pos f0 D0).trans_le Q.two) t0.le
  have df := mul_lt_mul_of_pos_left Q.φf d0
  have mm : (x + y - 1) - d * f ≤ x - d * φ := by linarith
  have M0 := m0.trans_le mm
  have M1 : x - d * φ < 1 := by linarith [mul_pos d0 φ0, N.x_lt]
  have h3 : (x - d * φ) * (x - e) ≤ α * (x - s) := by
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos t0.le (by linarith : (1 - y) - (1 - z) ≤ 0)) (add_pos y0 (mul_pos d0 Q.g0)).le
    linarith [second_seven N M.hp M.α0 Q Y E]
  have h4 : p - d ≤ x - e := by
    have k1 : e ≤ w * p := by
      refine le_of_mul_le_mul_right (a := h + (r - (1 - s))) ?_ (add_pos h0 Z0)
      linarith [N.P10, mul_pos (mul_pos w0 e0) h0, mul_pos (mul_pos w0 L0) Z0, mul_pos (mul_pos w0 p0) h0]
    refine le_of_mul_le_mul_left (a := w * p) ?_ (mul_pos w0 p0)
    linarith [mul_le_mul_of_nonneg_right k1 A0.le]
  have cH : x - s ≤ H - (1 - x) := by linarith [Q.vH]
  have h5 : (x - d * φ) ^ 2 < (H - (1 - x)) * (1 + φ) := by
    have e1 : x - d * φ = (x - e) + (p - d) * φ := by linarith [Q.eφ]
    have k1 := mul_le_mul_of_nonneg_left h4 (mul_pos M0 φ0).le
    have k2 : (x - d * φ) ^ 2 = (x - d * φ) * (x - e) + (x - d * φ) * φ * (p - d) := by
      rw [pow_two]; nth_rewrite 2 [e1]; ring
    have k3 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 + φ)
    have k4 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right M.α1 c0) (by linarith : 0 < 1 + φ)
    have k5 := mul_le_mul_of_nonneg_right cH (by linarith : 0 ≤ 1 + φ)
    linarith
  have h6 := le_step_six (x := x) d0 X0 (by linarith) φ0 Q.φf.le H0 Q.both
  have h7 := le_step_seven rfl rfl (by linarith [N.x_pos]) a0 N.da φ0 M0 M1 h5 h6
  have pb : p - (1 - z) ≤ y * p := by linarith [mul_lt_mul_of_pos_right p1 b0]
  have h8 : φ ≤ y * f := by
    refine le_of_mul_le_mul_right (a := p) ?_ p0
    have := mul_le_mul_of_nonneg_left pb f0.le
    rw [← Q.eφ]; linarith [Q.ef]
  have Yy : e ≤ y * f := by
    have := mul_le_mul_of_nonneg_left (by linarith : p - (1 - z) ≤ y) f0.le
    linarith [Q.ef]
  have h9 : x - s < y ^ 2 * f := by
    rcases le_or_gt f 1 with q | q
    · exact le_step_nine_low d0 X0 a0 (T := d + x) (by ring) (by linarith) f0 q cH Q.both h7 h8
    · exact le_step_nine_high d0 X0 y0 a0 N.db N.y_lt (by linarith) q.le cH Q.both (by linarith [N.eL])
  have h10 : y * d * (1 + f) < (y - h) * (d + (x + y - 1)) := by
    refine le_step_ten (e := e) (L := 1 - z) y0 (mul_pos H0 D0) Q.hH ?_ (by linarith) rfl Q.both
    linarith [M.seven, mul_pos (sub_pos.2 M.α1) (sub_pos.2 JX), N.r_lt]
  have h11 : (y - h) * (y * f * (d + (x + y - 1))) ≤ (x - s) * d * (1 + f) := by
    refine le_step_eleven y0 (sub_pos.2 N.hy) c0 M.α0 d0 φ0 a0 N.da m0 (by linarith [mul_pos d0 f0, N.x_lt, N.y_lt]) mm Q.φf.le Q.two h3 ?_
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos d0 (mul_pos t0 Q.g0)).le (by linarith : (1 - y) - (1 - z) ≤ 0)
    linarith [second_six N M.hp M.α0 Q E]
  have h12 := mul_lt_mul_of_pos_left h10 (mul_pos y0 f0)
  have h13 := mul_lt_mul_of_pos_right h9 (mul_pos d0 (by linarith : 0 < 1 + f))
  linarith

/-! ## The region `1 - z < 1 - y`, `1 / 2 ≤ d`, `t ≤ 1`, `t y ≤ 1 / 2` -/

/-- The bound for `17 n / 14 + 1 / (1 + t)² + t / 4`, with `n = t / (1 + t + t²)`. -/
private theorem scalar_quintic {n U : ℝ} (t0 : 1 / 2 ≤ t) (t1 : t ≤ 1) (hn : n * (1 + t + t ^ 2) = t) (hU : U * (1 + t) ^ 2 = 1) : 17 / 14 * n + U + t / 4 ≤ 11 / 12 := by
  have j0 : 0 < 1 + t + t ^ 2 := by positivity
  refine le_of_mul_le_mul_right (a := (1 + t + t ^ 2) * (1 + t) ^ 2) ?_ (by positivity)
  have e1 : (17 / 14 * n + U + t / 4) * ((1 + t + t ^ 2) * (1 + t) ^ 2) = 17 / 14 * (n * (1 + t + t ^ 2)) * (1 + t) ^ 2 + (U * (1 + t) ^ 2) * (1 + t + t ^ 2) + t / 4 * ((1 + t + t ^ 2) * (1 + t) ^ 2) := by ring
  rw [e1, hn, hU]
  obtain ⟨l, hl⟩ : ∃ l, t = l + 1 / 2 := ⟨t - 1 / 2, by ring⟩
  have l0 : 0 ≤ l := by linarith
  have l1 : l ≤ 1 / 2 := by linarith
  subst hl
  have i1 := mul_nonneg (pow_nonneg l0 2) (sub_nonneg.2 l1)
  have i2 := mul_nonneg (pow_nonneg l0 3) (sub_nonneg.2 l1)
  have i3 := mul_nonneg (pow_nonneg l0 4) (sub_nonneg.2 l1)
  linarith [pow_nonneg l0 2, pow_nonneg l0 3]

/-- Bounds for `n = t / (1 + t + t²)`. -/
private theorem scalar_n {n : ℝ} (t0 : 1 / 2 ≤ t) (t1 : t ≤ 1) (hn : n * (1 + t + t ^ 2) = t) : 2 / 7 ≤ n ∧ n ≤ 1 / 3 := by
  have j0 : 0 < 1 + t + t ^ 2 := by positivity
  constructor
  · refine le_of_mul_le_mul_right (a := 1 + t + t ^ 2) ?_ j0
    rw [hn]; linarith [mul_nonneg (by linarith : 0 ≤ 2 * t - 1) (by linarith : 0 ≤ 2 - t)]
  · refine le_of_mul_le_mul_right (a := 1 + t + t ^ 2) ?_ j0
    rw [hn]; linarith [sq_nonneg (1 - t)]

/-- Bounds for `M = t x / (x + t + t²)`. -/
private theorem scalar_M {n M : ℝ} (t0 : 1 / 2 ≤ t) (x0 : 0 < x) (x1 : x ≤ 1) (n0 : 2 / 7 ≤ n) (hn : n * (1 + t + t ^ 2) = t) (hM : M * (x + t + t ^ 2) = t * x) :
    n * x ≤ M ∧ M ≤ n - 6 / 49 * (1 - x) := by
  have D0 : 0 < x + t + t ^ 2 := by positivity
  have q0 := sub_nonneg.2 x1
  constructor
  · refine le_of_mul_le_mul_right (a := x + t + t ^ 2) ?_ D0
    rw [hM]
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ n) x0.le) q0
    have e1 : t * x = n * (1 + t + t ^ 2) * x := by rw [hn]
    rw [e1]; linarith
  · have k : 6 / 49 ≤ n ^ 2 * (1 + t) := by
      have : (2 / 7) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) n0 2
      linarith [mul_le_mul this (by linarith : 3 / 2 ≤ 1 + t) (by norm_num) (sq_nonneg n)]
    have i1 : M ≤ n - n ^ 2 * (1 + t) * (1 - x) := by
      refine le_of_mul_le_mul_right (a := x + t + t ^ 2) ?_ D0
      rw [hM]
      have e1 : (n - n ^ 2 * (1 + t) * (1 - x)) * (x + t + t ^ 2) = n * (1 + t + t ^ 2) - n * (1 - x) - n * (1 + t) * (1 - x) * (n * (1 + t + t ^ 2)) + n ^ 2 * (1 + t) * (1 - x) ^ 2 := by ring
      have e2 : t * (1 - x) = n * (1 + t + t ^ 2) * (1 - x) := by rw [hn]
      rw [e1, hn]
      linarith [mul_nonneg (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ 1 + t)) (sq_nonneg (1 - x))]
    linarith [mul_le_mul_of_nonneg_right k q0]

/-- The bound for `V = x / ((x + t) (1 + t))`. -/
private theorem scalar_V {U V : ℝ} (t0 : 1 / 2 ≤ t) (t1 : t ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) (hU : U * (1 + t) ^ 2 = 1) (hV : V * ((x + t) * (1 + t)) = x) : V ≤ U - (1 - x) / 8 := by
  have T0 : 0 < 1 + t := by linarith
  have q0 := sub_nonneg.2 x1
  refine le_of_mul_le_mul_right (a := (x + t) * (1 + t)) ?_ (by positivity)
  rw [hV]
  obtain ⟨i, hi⟩ : ∃ i, i = U * (1 + t) := ⟨_, rfl⟩
  have i1 : i * (1 + t) = 1 := by rw [hi]; linarith
  have e1 : (U - (1 - x) / 8) * ((x + t) * (1 + t)) = i * (1 + t) - (1 - x) * i - (1 - x) * ((x + t) * (1 + t) / 8) := by rw [hi]; ring
  rw [e1, i1]
  have i2 : 0 ≤ 1 - i - (1 + t) ^ 2 / 8 := by
    refine le_of_mul_le_mul_right (a := 1 + t) ?_ T0
    have := mul_nonneg (sub_nonneg.2 t1) (by nlinarith : 0 ≤ t ^ 2 + 4 * t - 1)
    linarith
  linarith [mul_nonneg q0 i2, mul_nonneg (mul_nonneg q0 T0.le) q0]

/-- The scalar inequality for `1 / 2 ≤ t`. -/
private theorem scalar_high_t {M V : ℝ} (t0 : 1 / 2 ≤ t) (t1 : t ≤ 1) (x0 : 1 / 2 ≤ x) (x1 : x ≤ 1) (hM : M * (x + t + t ^ 2) = t * x) (hV : V * ((x + t) * (1 + t)) = x) :
    0 < (x - M / 2) * (x - M) + (1 - x) - V - t / 4 := by
  have j0 : 0 < 1 + t + t ^ 2 := by positivity
  have x0' : 0 < x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n * (1 + t + t ^ 2) = t := ⟨t / (1 + t + t ^ 2), by field_simp⟩
  obtain ⟨U, hU⟩ : ∃ U, U * (1 + t) ^ 2 = 1 := ⟨1 / (1 + t) ^ 2, by field_simp⟩
  obtain ⟨n0, n1⟩ := scalar_n t0 t1 hn
  obtain ⟨M0, M1⟩ := scalar_M t0 x0' x1 n0 hn hM
  have V1 := scalar_V t0 t1 x0' x1 hU hV
  have B := scalar_quintic t0 t1 hn hU
  have nx : 0 ≤ n * x := by positivity
  have i1 := mul_le_mul_of_nonneg_left M1 x0'.le
  have i2 := mul_le_mul M0 M0 nx (nx.trans M0)
  obtain ⟨q, hq⟩ : ∃ q, x = 1 - q := ⟨1 - x, by ring⟩
  subst hq
  have q0 : 0 ≤ q := by linarith
  have c1 := mul_nonneg q0 (mul_nonneg (sub_nonneg.2 n0) (by linarith : 0 ≤ 3 / 2 - n - 2 / 7))
  have c2 := mul_nonneg (sq_nonneg n) (sq_nonneg q)
  linarith [sq_nonneg (n - 2 / 7), sq_nonneg (q - 7 / 32), sq_nonneg q]

/-- The scalar inequality for `t ≤ 1 / 2`: the least value is at `t = 1 / 2`. -/
private theorem scalar_low_t {M V : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 2) (x0 : 1 / 2 ≤ x) (x1 : x ≤ 1) (hM : M * (2 * x + 1 + t) = 2 * t * x) (hV : V * ((2 * x + 1) * (1 + t)) = 2 * x) :
    0 < (x - M / 2) * (x - M) + (1 - x) - V - t / 4 := by
  have x0' : 0 < x := by linarith
  obtain ⟨M', hM'⟩ : ∃ M', M' * (2 * x + 3 / 2) = x := ⟨x / (2 * x + 3 / 2), by field_simp⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' * ((2 * x + 1) * (3 / 2)) = 2 * x := ⟨2 * x / ((2 * x + 1) * (3 / 2)), by field_simp⟩
  have P := scalar_high_t (t := 1 / 2) (M := M') (V := V') le_rfl (by norm_num) x0 x1 (by linarith) (by linarith)
  have V0 : 0 < V := pos_of_mul_pos_left (hV ▸ (by linarith : 0 < 2 * x)) (by positivity)
  have eV : V - V' = 2 / 3 * (1 / 2 - t) * V := by
    refine mul_right_cancel₀ (b := (2 * x + 1) * (3 / 2)) (by positivity) ?_
    linear_combination hV - hV'
  have k0 : 0 ≤ 1 / 2 - t := by linarith
  have h1 : 2 / 3 * (1 / 2 - t) * V ≤ M' - M := by
    refine le_of_mul_le_mul_right (a := (2 * x + 1 + t) * (2 * x + 3 / 2)) ?_ (by positivity)
    have e1 : (M' - M) * ((2 * x + 1 + t) * (2 * x + 3 / 2)) = 2 * (1 / 2 - t) * x * (2 * x + 1) := by
      linear_combination (2 * x + 1 + t) * hM' - (2 * x + 3 / 2) * hM
    have e2 : 2 / 3 * (1 / 2 - t) * V * (((2 * x + 1) * (1 + t)) * (3 / 2 * (2 * x + 1))) = 2 * (1 / 2 - t) * x * (2 * x + 1) := by
      linear_combination ((1 / 2 - t) * (2 * x + 1)) * hV
    rw [e1, ← e2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (by linarith) (by positivity) (by positivity)) (mul_nonneg (mul_nonneg (by norm_num) k0) V0.le)
    linarith [mul_pos x0' t0]
  have h2 : M ≤ x / 2 := by
    refine le_of_mul_le_mul_right (a := 2 * x + 1 + t) ?_ (by positivity)
    rw [hM]; linarith [mul_nonneg x0'.le (by linarith : 0 ≤ 2 * x + 1 - 3 * t)]
  have h2' : M' ≤ x / 2 := by
    refine le_of_mul_le_mul_right (a := 2 * x + 3 / 2) ?_ (by positivity)
    rw [hM']; linarith [mul_nonneg x0'.le (by linarith : 0 ≤ 2 * x - 1 / 2)]
  have h3 : V * (1 - x) ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right (a := (2 * x + 1) * (1 + t)) ?_ (by positivity)
    have e1 : V * (1 - x) * ((2 * x + 1) * (1 + t)) = 2 * x * (1 - x) := by rw [mul_right_comm, hV]
    rw [e1]
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * x - 1) (by linarith : 0 ≤ 4 * x - 1), mul_pos t0 x0']
  have W0 : 0 ≤ 2 / 3 * (1 / 2 - t) * V := mul_nonneg (mul_nonneg (by norm_num) k0) V0.le
  have i1 := mul_le_mul h1 (by linarith : x ≤ 3 * x / 2 - (M + M') / 2) x0'.le (W0.trans h1)
  have i2 := mul_le_mul_of_nonneg_left h3 k0
  linarith

/-- `(x - G / 2) (x - G) ≤ (x - d F) (x - F)`. Here `F` and `G` are the largest values for `d` and for `1 / 2`. -/
private theorem half_mono {X F G : ℝ} (d0 : 1 / 2 ≤ d) (t0 : 0 < t) (X0 : 0 < X) (X1 : X ≤ 1) (Xx : X ≤ x) (hF : F * (X + d * (1 + t)) = t * X) (hG : G * (X + 1 / 2 * (1 + t)) = t * X) (GX : G ≤ X) (dF : d * F ≤ F) :
    F ≤ G ∧ (x - G / 2) * (x - G) ≤ (x - d * F) * (x - F) := by
  have T0 : 0 < 1 + t := by linarith
  have F0 : 0 < F := pos_of_mul_pos_left (hF ▸ mul_pos t0 X0) (by positivity)
  have FG : F ≤ G := by
    refine le_of_mul_le_mul_right (a := X + 1 / 2 * (1 + t)) ?_ (by positivity)
    rw [hG, ← hF]
    linarith [mul_nonneg (mul_nonneg F0.le (by linarith : 0 ≤ d - 1 / 2)) T0.le]
  refine ⟨FG, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k * (1 + t) = X := ⟨X / (1 + t), by field_simp⟩
  have k1 : k ≤ 1 := by
    refine le_of_mul_le_mul_right (a := 1 + t) ?_ T0
    rw [hk]; linarith
  have e1 : d * F - G / 2 = (G - F) * k := by
    refine mul_right_cancel₀ (b := 1 + t) T0.ne' ?_
    linear_combination hF - hG - (G - F) * hk
  have i1 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ x - G)
  have i2 := mul_nonneg (sub_nonneg.2 FG) (by linarith : 0 ≤ (x - d * F) - k * (x - G))
  have e2 : G / 2 = d * F - (G - F) * k := by linarith
  rw [e2]
  linarith

/-- `x > 1 / 2`. -/
private theorem half_x {X η : ℝ} (X0 : 0 < X) (Xx : X < x) (hη : η * (2 * X + 1) ≤ 2 * X) (ha : 1 - x < η) : 1 / 2 < x := by
  have η1 : η < 1 := by
    refine lt_of_mul_lt_mul_right (a := 2 * X + 1) ?_ (by linarith)
    linarith
  have i1 := mul_lt_mul_of_pos_left Xx (sub_pos.2 η1)
  have i2 := mul_lt_mul_of_pos_right ha (by linarith : 0 < 2 * x + 1)
  by_contra! c
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ x + 1)]

/-- The contradiction from the bounds in the letters `X`, `T`. -/
private theorem half_scalar {X T G : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (x0 : 1 / 2 ≤ x) (x1 : x ≤ 1) (X0 : 0 < X) (XT : X ≤ T) (hT : t ≤ 1 / 2 ∧ T = x ∨ 1 / 2 ≤ t ∧ T * (2 * t) = x)
    (hG : G * (X + 1 / 2 * (1 + t)) = t * X) (hH : H * (1 + t) * (2 * X + 1) ≤ 2 * X) (P : (x - G / 2) * (x - G) + (1 - x) - H - t / 4 ≤ 0) : False := by
  have T0 := X0.trans_le XT
  have t2 : 0 < 1 + t := by linarith
  have Tx : T ≤ x := by
    rcases hT with ⟨-, q⟩ | ⟨q, q'⟩
    · exact q.le
    · linarith [mul_nonneg T0.le (by linarith : 0 ≤ 2 * t - 1)]
  obtain ⟨M, hM⟩ : ∃ M, M * (2 * T + 1 + t) = 2 * t * T := ⟨2 * t * T / (2 * T + 1 + t), by field_simp⟩
  obtain ⟨V, hV⟩ : ∃ V, V * ((2 * T + 1) * (1 + t)) = 2 * T := ⟨2 * T / ((2 * T + 1) * (1 + t)), by field_simp⟩
  have GM : G ≤ M := by
    have Gt : G ≤ t := by
      refine le_of_mul_le_mul_right (a := X + 1 / 2 * (1 + t)) ?_ (by positivity)
      rw [hG]; linarith [mul_pos t0 t2]
    refine le_of_mul_le_mul_right (a := 2 * T + 1 + t) ?_ (by positivity)
    rw [hM]; linarith [mul_nonneg (sub_nonneg.2 Gt) (sub_nonneg.2 XT)]
  have Mx : M ≤ x := by
    refine le_trans ?_ Tx
    refine le_of_mul_le_mul_right (a := 2 * T + 1 + t) ?_ (by positivity)
    rw [hM]; linarith [mul_nonneg T0.le (by linarith : 0 ≤ 2 * T + 1 - t)]
  have HV : H ≤ V := by
    have η1 : H * (1 + t) ≤ 1 := by
      refine le_of_mul_le_mul_right (a := 2 * X + 1) ?_ (by positivity)
      linarith
    refine le_of_mul_le_mul_right (a := (2 * T + 1) * (1 + t)) ?_ (by positivity)
    rw [hV]; linarith [mul_nonneg (sub_nonneg.2 η1) (sub_nonneg.2 XT)]
  have i1 : (x - M / 2) * (x - M) ≤ (x - G / 2) * (x - G) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have Q : 0 < (x - M / 2) * (x - M) + (1 - x) - V - t / 4 := by
    rcases hT with ⟨q, q'⟩ | ⟨q, q'⟩
    · subst q'
      exact scalar_low_t t0 q x0 x1 hM hV
    · refine scalar_high_t q t1 x0 x1 ?_ ?_
      · rw [← q']; linear_combination t * hM
      · refine mul_left_cancel₀ T0.ne' ?_
        rw [← q']; linear_combination (t * T) * hV
  linarith

/-- **The second product for `1 - z < 1 - y`, `1 / 2 ≤ d`, `t ≤ 1`, `t y ≤ 1 / 2`**, with `TySide`. -/
theorem second_of_half (N : Hyp d x y p e z r s h w t) (Y : TySide d x y p e z r s h t) (Lb : 1 - z < 1 - y) (hd : 1 / 2 ≤ d) (t1 : t ≤ 1) (ty : t * y ≤ 1 / 2) :
    0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  by_contra! E
  obtain ⟨α, F₀, M⟩ := N.mid
  obtain ⟨f, φ, g, H, Q⟩ := N.ratios
  have d0 := N.d_pos
  have t0 := N.t_pos
  have x0 := N.x_pos
  have y0 := N.h_pos.trans N.hy
  have p0 := d0.trans N.dp
  have p1 := N.pr.trans_le N.r_lt
  have a0 := sub_pos.2 N.x_lt
  have b0 := sub_pos.2 N.y_lt
  have L0 := sub_pos.2 N.z_lt
  have c0 := sub_pos.2 N.sx
  have φ0 := Q.φ0
  have H0 := Q.H0
  obtain ⟨X, hX⟩ : ∃ X, X = x + y - 1 := ⟨_, rfl⟩
  have X0 : 0 < X := by linarith [N.J_lt, N.hv]
  have two := Q.two
  have one := Q.one
  rw [← hX] at two one
  have T0 : 0 < 1 + t := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F * (X + d * (1 + t)) = t * X := ⟨t * X / (X + d * (1 + t)), by field_simp⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (X + 1 / 2 * (1 + t)) = t * X := ⟨t * X / (X + 1 / 2 * (1 + t)), by field_simp⟩
  have F0 : 0 < F := pos_of_mul_pos_left (hF ▸ mul_pos t0 X0) (by positivity)
  have φF : φ ≤ F := by
    refine Q.φf.le.trans (le_of_mul_le_mul_right (a := X + d * (1 + t)) ?_ (by positivity))
    rw [hF]; linarith
  have GX : G ≤ X := by
    refine le_of_mul_le_mul_right (a := X + 1 / 2 * (1 + t)) ?_ (by positivity)
    rw [hG]; linarith [mul_nonneg X0.le (by linarith : 0 ≤ X + 1 / 2 * (1 + t) - t)]
  have dF : d * F ≤ F := by linarith [mul_lt_mul_of_pos_right (N.dp.trans p1) F0]
  obtain ⟨FG, i1⟩ := half_mono (x := x) hd t0 X0 (by linarith) (by linarith) hF hG GX dF
  have i2 : (x - d * F) * (x - F) ≤ (x - d * φ) * (x - e) := by
    refine mul_le_mul (by linarith [mul_le_mul_of_nonneg_left φF d0.le]) ?_ (by linarith) (by linarith [mul_le_mul_of_nonneg_left φF d0.le])
    linarith [Q.eφ, mul_lt_mul_of_pos_left p1 φ0]
  have i3 := second_seven N M.hp M.α0 Q Y E
  have i4 : t * ((1 - y) - (1 - z)) * (y + d * g) ≤ t / 4 := by
    have k1 : d * g ≤ 1 - z := by rw [Q.Lg]; linarith [mul_lt_mul_of_pos_left N.dp Q.g0]
    have k2 := mul_le_mul_of_nonneg_left (by linarith : y + d * g ≤ y + (1 - z)) (mul_pos t0 (sub_pos.2 Lb)).le
    linarith [mul_nonneg t0.le (sq_nonneg (2 * (y + (1 - z)) - 1))]
  have i5 := mul_lt_mul_of_pos_right M.α1 c0
  have hη : H * (1 + t) * (2 * X + 1) ≤ 2 * X := by
    linarith [mul_nonneg (mul_nonneg H0.le T0.le) (by linarith : 0 ≤ d - 1 / 2)]
  have x2 : 1 / 2 < x := half_x X0 (by linarith) hη (by linarith [Q.vH, mul_pos H0 t0])
  have XT : X ≤ x * y := by linarith [mul_pos a0 b0]
  refine half_scalar (T := if t ≤ 1 / 2 then x else x / (2 * t)) (X := X) (G := G) (H := H) t0 t1 x2.le N.x_lt.le X0 ?_ ?_ hG hη (by linarith [Q.vH])
  · split_ifs with q
    · linarith
    · rw [le_div_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right XT t0.le, mul_le_mul_of_nonneg_left ty x0.le]
  · split_ifs with q
    · exact .inl ⟨q, rfl⟩
    · exact .inr ⟨by linarith, by field_simp⟩

/-- An instance of the hypotheses of `second_of_le`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧ TySide d x y p e z r s h t ∧ 1 - y ≤ 1 - z := by
  refine ⟨3 / 25, 24 / 25, 97 / 100, 87 / 100, 9 / 20, 47 / 50, 97 / 100, 63 / 100, 14 / 25, 69 / 20, 19 / 25, by constructor <;> norm_num, by norm_num [TySide], by norm_num⟩

/-- An instance of the hypotheses of `second_of_half`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧ TySide d x y p e z r s h t ∧ 1 - z < 1 - y ∧ 1 / 2 ≤ d ∧ t ≤ 1 ∧ t * y ≤ 1 / 2 := by
  refine ⟨511 / 1000, 719 / 1000, 979 / 1000, 987 / 1000, 231 / 1000, 993 / 1000, 497 / 500, 627 / 1000, 19 / 50, 57 / 40, 63 / 125, by constructor <;> norm_num, by norm_num [TySide], by norm_num, by norm_num, by norm_num, by norm_num⟩

end MinimalityExtra.NonpositiveProduct.Numbers
