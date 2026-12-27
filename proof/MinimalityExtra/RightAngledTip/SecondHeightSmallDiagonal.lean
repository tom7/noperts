module

public import MinimalityExtra.RightAngledTip.Numbers

/-!
# The second product of the view from `x k` to `x (3 + j)`, for `5 d ≤ r`

`second_step`: `0 < w p (p - d) - e (x - e) - t (1 - z) ((1 - y) - (1 - z))`. The coordinate `d = q i i` is on the diagonal.

Letters: `a = 1 - x`, `b = 1 - y`, `L = 1 - z`, `u = 1 - r`, `v = 1 - s`, `c = x - s`, `R = y - h`.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

variable {d x y p e z r s h w t α F : ℝ}

/-- A failure bounds `t y R - a c` from above, times `p`. -/
private theorem second_one (H : Hyp d x y p e z r s h w t) (M : Mid d x y p e z r s h t α F)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    p * (t * y * (y - h) - (1 - x) * (x - s)) < d * t * F * ((1 - y) + α * ((x + y - 1) - (s + h - 1))) := by
  have α0 := M.α0
  have d0 := H.d_pos
  have p0 := d0.trans H.dp
  have L0 := sub_pos.2 H.z_lt
  have e0 : 0 < e := L0.trans_le H.eL
  have n1 := M.n1
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - y) + α * ((x + y - 1) - (s + h - 1)) := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; linarith [mul_pos α0 (by linarith [H.J_lt] : 0 < (x + y - 1) - (s + h - 1)), H.y_lt]
  rw [← hG]
  have i1 : e * (x - e) ≤ e * (G - (1 - z)) := mul_le_mul_of_nonneg_left (by rw [hG]; linarith [M.seven]) e0.le
  have i2 : t * (1 - z) * ((1 - y) - (1 - z)) ≤ t * (1 - z) * (G - (1 - z)) :=
    mul_le_mul_of_nonneg_left (by rw [hG]; linarith [mul_pos α0 (by linarith [H.J_lt] : 0 < (x + y - 1) - (s + h - 1))]) (mul_pos H.t_pos L0).le
  have i3 := mul_lt_mul_of_pos_right n1 G0
  have i4 := mul_pos (add_pos e0 (mul_pos H.t_pos L0)) L0
  have i5 : w * p * (p - d) < t * (α * F) * G := by linarith
  have i6 := mul_le_mul_of_nonneg_left H.S2 (mul_pos p0 α0).le
  have i7 := mul_lt_mul_of_pos_left i5 d0
  have e1 : d * (w * p * (p - d)) = p * α * (w * d * (r - d)) := by
    have : p - d = α * (r - d) := by linarith [M.hp]
    rw [this]; ring
  refine lt_of_mul_lt_mul_left (a := α) ?_ α0.le
  linarith

/-- The same without `α`. -/
private theorem second_two (H : Hyp d x y p e z r s h w t) (M : Mid d x y p e z r s h t α F)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    r * (t * y * (y - h) - (1 - x) * (x - s)) < d * (t * y) := by
  have d0 := H.d_pos
  have p0 := d0.trans H.dp
  have r0 := p0.trans H.pr
  have F0 := H.h_pos.trans M.hF
  have g : r * ((1 - y) + α * ((x + y - 1) - (s + h - 1))) ≤ p := by
    have i1 : r * (1 - y) ≤ d := by linarith [mul_le_mul_of_nonneg_right H.r_lt (sub_pos.2 H.y_lt).le, H.db]
    have i2 : r * (x - (s + h - 1)) ≤ r := by linarith [mul_nonneg r0.le (by linarith [H.x_lt, H.hv] : 0 ≤ 1 - (x - (s + h - 1)))]
    linarith [mul_nonneg M.α0.le (sub_nonneg.2 i2), mul_nonneg (sub_pos.2 M.α1).le (sub_nonneg.2 i1), M.hp]
  have i1 := mul_lt_mul_of_pos_left (second_one H M E) r0
  have i2 := mul_le_mul_of_nonneg_left g (mul_pos (mul_pos d0 H.t_pos) F0).le
  have i3 := mul_lt_mul_of_pos_left M.Fy (mul_pos (mul_pos d0 H.t_pos) p0)
  refine lt_of_mul_lt_mul_left (a := p) ?_ p0.le
  linarith

/-- The bound for small `d`. -/
private theorem second_three (H : Hyp d x y p e z r s h w t) (ep : 1 - p ≤ e) (hd : d * (1 + h) ≤ h)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    h - d * (1 + h) + (1 - x) < t * (1 - y) := by
  have d0 := H.d_pos
  have h0 := H.h_pos
  have w0 := H.w_pos
  have p0 := d0.trans H.dp
  have L0 := sub_pos.2 H.z_lt
  have Z0 := H.Z_pos
  have e0 : 0 < e := L0.trans_le H.eL
  have p1 := H.pr.trans_le H.r_lt
  -- (P10) for the largest `Y` and `Z`
  have j1 : e * (1 + h) ≤ w * (p - e * h) := by
    have k1 := mul_pos (mul_pos w0 L0) Z0
    have k2 := mul_pos (mul_pos e0 h0) (by linarith : 0 < 1 + w)
    have k3 : e * h * (1 + w) ≤ (w * p - e) * (r - (1 - s)) := by linarith [H.P10]
    have k4 : 0 < w * p - e := pos_of_mul_pos_left (k2.trans_le k3) Z0.le
    linarith [mul_nonneg k4.le (by linarith [H.r_lt, H.s_lt] : 0 ≤ 1 - (r - (1 - s)))]
  have q0 : 0 < p - e * h := pos_of_mul_pos_right ((mul_pos e0 (by linarith : 0 < 1 + h)).trans_le j1) w0.le
  have j2 : (p - e * h) * (p + h - d * (1 + h)) ≤ p * (p - d) * (1 + h) := by
    have k1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ e - (1 - p)) h0.le) (by linarith : 0 ≤ p + h - d * (1 + h))
    have k2 := mul_nonneg (mul_nonneg h0.le (sub_pos.2 p1).le) (sub_nonneg.2 hd)
    linarith
  have j3 : e * (p + h - d * (1 + h)) ≤ w * p * (p - d) := by
    refine le_of_mul_le_mul_left (a := p - e * h) ?_ q0
    have k1 := mul_le_mul_of_nonneg_right j1 (mul_pos p0 (sub_pos.2 H.dp)).le
    have k2 := mul_le_mul_of_nonneg_left j2 e0.le
    linarith
  have j4 : e * (x - e) ≤ e * (p - (1 - x)) := mul_le_mul_of_nonneg_left (by linarith) e0.le
  have j5 : t * (1 - z) * ((1 - y) - (1 - z)) < t * (e * (1 - y)) := by
    have k1 := mul_le_mul_of_nonneg_right H.eL (sub_pos.2 H.y_lt).le
    have k2 := mul_pos L0 L0
    have := mul_lt_mul_of_pos_left (by linarith : (1 - z) * ((1 - y) - (1 - z)) < e * (1 - y)) H.t_pos
    linarith
  refine lt_of_mul_lt_mul_left (a := e) ?_ e0.le
  linarith

/-- The case `h ≤ 3 / 8`. -/
private theorem second_low {a s h c T : ℝ} (a0 : 0 < a) (h0 : 0 < h) (h1 : h ≤ 3 / 8) (hv : 1 - s ≤ h) (c1 : c < h) (S1 : a * s < T * h) (k : (3 / 5 - h) * T < a * c) : False := by
  have g : 0 < 3 / 5 - h := by linarith
  have i1 := mul_lt_mul_of_pos_left S1 g
  have i2 := mul_lt_mul_of_pos_right k h0
  have i3 : (3 / 5 - h) * s < c * h := by
    refine lt_of_mul_lt_mul_left (a := a) ?_ a0.le
    linarith
  linarith [mul_lt_mul_of_pos_right c1 h0, mul_le_mul_of_nonneg_left hv g.le]

/-- The case `3 / 8 < h ≤ 1 / 2`. Here `κ = (4 h - 1) / 5`. -/
private theorem second_middle {a b y h c t : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 5) (b0 : 0 < b) (b1 : b ≤ 1 / 5) (y0 : 4 / 5 ≤ y) (h0 : 3 / 8 < h) (h1 : h ≤ 1 / 2) (c1 : c < h)
    (m : (4 * h - 1) / 5 + a < t * b) (k : (3 / 5 - h) * (t * y) < a * c) : False := by
  have i1 := mul_lt_mul_of_pos_right k b0
  have g : 0 < 3 / 5 - h := by linarith
  have i2 := mul_lt_mul_of_pos_left m (mul_pos g (by linarith : 0 < y))
  have n0 : 0 < 1 / 10 + a := by linarith
  have i3 : 1 / 10 * (4 / 5) * (1 / 10 + a) ≤ (3 / 5 - h) * y * ((4 * h - 1) / 5 + a) :=
    mul_le_mul (mul_le_mul (by linarith) y0 (by norm_num) g.le) (by linarith) n0.le (mul_pos g (by linarith)).le
  have i4 := mul_lt_mul_of_pos_left c1 (mul_pos a0 b0)
  have i5 : a * b * h ≤ a * (1 / 5) * (1 / 2) := mul_le_mul (mul_le_mul_of_nonneg_left b1 a0.le) h1 (by linarith) (by positivity)
  linarith

/-- The case `1 / 2 ≤ h`. Here `v = 1 - s`. -/
private theorem second_high {a b y h c t v F : ℝ} (a0 : 0 < a) (b0 : 0 < b) (b1 : b ≤ 1 / 5) (hy : y = 1 - b) (h0 : 1 / 2 ≤ h) (v0 : 0 < v) (c1 : c < v)
    (two : t * h ≤ F - v) (Fy : F < y) (m : (4 * h - 1) / 5 + a < t * b) (k : (3 / 5 - h) * (t * y) < a * c) : False := by
  have hh : 0 < h := by linarith
  have v1 : v < 4 / 5 - h * (4 * h - 1) := by
    refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
    have i1 := mul_lt_mul_of_pos_left m hh
    have i2 := mul_lt_mul_of_pos_left (by linarith : v < 1 - b - t * h) b0
    have i3 : 0 ≤ (1 / 5 - b) * (h * (4 * h - 1) - b) := by
      refine mul_nonneg (by linarith) ?_
      linarith [mul_le_mul h0 (by linarith : (1 : ℝ) ≤ 4 * h - 1) zero_le_one hh.le]
    linarith [mul_pos hh a0]
  have v2 : v < 3 * (3 / 5 - h) := by linarith [sq_nonneg (2 * h - 1)]
  have g : 0 < 3 / 5 - h := by linarith
  have y0 : 4 / 5 ≤ y := by linarith
  have i1 := mul_lt_mul_of_pos_right k b0
  have i2 := mul_lt_mul_of_pos_left m (mul_pos g (by linarith : 0 < y))
  have i3 : v / 3 * (4 / 5) * (1 / 5 + a) ≤ (3 / 5 - h) * y * ((4 * h - 1) / 5 + a) :=
    mul_le_mul (mul_le_mul (by linarith) y0 (by norm_num) g.le) (by linarith) (by linarith) (mul_pos g (by linarith)).le
  have i4 := mul_lt_mul_of_pos_left c1 (mul_pos a0 b0)
  have i5 := mul_le_mul_of_nonneg_left b1 (mul_pos a0 v0).le
  linarith [mul_pos a0 v0]

/-- **The second product for `5 d ≤ r`.** Why: a failure implies that `y - h` is at most a little larger than `d / r`, so `h` is not small. Then `t (1 - y)` is large, and the second length bound is false. -/
theorem second_step (H : Hyp d x y p e z r s h w t) (ep : 1 - p ≤ e) (hd : 5 * d ≤ r) :
    0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  by_contra! E
  obtain ⟨α, F, M⟩ := H.mid
  have d0 := H.d_pos
  have h0 := H.h_pos
  have r0 : 0 < r := by linarith
  have y0 := h0.trans H.hy
  have a0 := sub_pos.2 H.x_lt
  have b0 := sub_pos.2 H.y_lt
  have v0 := sub_pos.2 H.s_lt
  have ty := mul_pos H.t_pos y0
  have d1 : d ≤ 1 / 5 := by linarith [H.r_lt]
  have k0 := second_two H M E
  have k1 : t * y * (y - h) - (1 - x) * (x - s) < 1 / 5 * (t * y) := by
    refine lt_of_mul_lt_mul_left (a := r) ?_ r0.le
    linarith [mul_le_mul_of_nonneg_right hd ty.le]
  have k : (3 / 5 - h) * (t * y) < (1 - x) * (x - s) := by
    linarith [mul_nonneg ty.le (by linarith [H.db] : 0 ≤ y - 4 / 5)]
  have c1 : x - s < 1 - s := by linarith [H.x_lt]
  rcases le_or_gt h (3 / 8) with q | q
  · exact second_low a0 h0 q H.hv (by linarith [H.hv]) (by linarith [H.S1, mul_nonneg (mul_pos H.w_pos d0).le (sub_nonneg.2 H.r_lt)]) k
  have i := mul_le_mul_of_nonneg_right d1 (by linarith : 0 ≤ 1 + h)
  have m := second_three H ep (by linarith) E
  rcases le_or_gt h (1 / 2) with q' | q'
  · exact second_middle a0 (by linarith [H.da]) b0 (by linarith [H.db]) (by linarith [H.db]) q q' (by linarith [H.hv]) (by linarith) k
  · exact second_high a0 b0 (by linarith [H.db]) (by ring) q'.le v0 c1 M.two M.Fy (by linarith) k

/-- An instance of the hypotheses of `second_step`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧ 1 - p ≤ e ∧ 5 * d ≤ r := by
  refine ⟨13 / 100, 89 / 100, 89 / 100, 47 / 50, 23 / 50, 49 / 50, 49 / 50, 4 / 5, 1 / 5, 1393 / 100, 243 / 100, by constructor <;> norm_num, by norm_num, by norm_num⟩

end MinimalityExtra.NonpositiveProduct.Numbers
