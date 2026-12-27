module

public import MinimalityExtra.RightAngledTip.Heights
public import MinimalityExtra.RightAngledTip.SecondHeightHighNumbers

/-!
# The second product of the view from `x k` to `x (3 + j)`, with the first bound for the heights, in all cases

- `Hyp.second_sum`: what follows if this product is not positive, with `x - s` and for every `y`.
- `Hyp.second_high`: it is positive if `1 - z < 1 - y`, and `1 - d ≤ t y` for `d ≤ 1 / 2`. Of the other facts only the view `P01` is used.
- `leftIsPositive`: so nothing is left.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

variable {d x y p e z r s h w t α f φ g H M b : ℝ}

/-- What a failure of the second product on the side `t y` gives. The number `b` is a bound for `1 - y`. -/
theorem Hyp.second_sum (N : Hyp d x y p e z r s h w t) (Q : Ratios d x y p e z r s h t f φ g H) (hp : p - d = α * (r - d)) (α0 : 0 ≤ α)
    (Y : TySide d x y p e z r s h t) (hb : ((1 - y) - (1 - z)) * (y + (1 - z)) ≤ y * b) (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    (1 - (1 - x) - e) ^ 2 + 3 / 4 * (p - d) ^ 2 * f + 9 / 4 * (p - d) ^ 2 * f * (1 + f) * H ≤ α * ((1 - s) - (1 - x)) + t * y * b := by
  have i1 := mul_le_mul_of_nonneg_left N.S2 α0
  have i2 := Y.div (N.dp.trans N.pr) (by linarith : p = d + α * (r - d))
  have e1 : α * (w * d * (r - d)) = w * d * (p - d) := by rw [hp]; ring
  have i3 := mul_le_mul_of_nonneg_left (N.w_bound Q) (sq_nonneg (p - d))
  have i4 := mul_le_mul_of_nonneg_left hb N.t_pos.le
  linarith

/-- The numbers of `HighNum`, from a failure of the second product. -/
theorem Hyp.high_num (N : Hyp d x y p e z r s h w t) (P01 : w * d * (h + (r - (1 - s))) ≤ (y - (1 - x)) * (r - (1 - s)) - d * h) (Q : Ratios d x y p e z r s h t f φ g H)
    (Y : TySide d x y p e z r s h t) (hb : ((1 - y) - (1 - z)) * (y + (1 - z)) ≤ y * b) (M0 : 0 < M) (MK : M ≤ t * y)
    (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    HighNum d y (1 - x) (x + y - 1) p e f h (1 - s) H r ((p - d) / (r - d)) (t * y) b M (w * d) := by
  have dr := sub_pos.2 (N.dp.trans N.pr)
  have hp : p - d = (p - d) / (r - d) * (r - d) := by field_simp
  have y0 : 0 < y := N.h_pos.trans N.hy
  exact {
    d0 := N.d_pos
    dp := N.dp
    p1 := N.pr.trans_le N.r_lt
    dr := N.dp.trans N.pr
    r1 := N.r_lt
    dy := by linarith [N.db]
    y1 := N.y_lt.le
    a0 := (sub_pos.2 N.x_lt).le
    ad := N.da
    hX := by ring
    X0 := by linarith [N.J_lt, N.hv]
    H0 := Q.H0
    hh := by linarith [Q.hH]
    vh := N.hv
    av := by linarith [N.sx]
    f0 := Q.φ0.trans Q.φf
    ef := by rw [Q.ef]; linarith [mul_pos (Q.φ0.trans Q.φf) (sub_pos.2 N.z_lt)]
    hα := hp
    α1 := by rw [div_le_one dr]; linarith [N.pr]
    M0 := M0
    MK := MK
    two := by linarith [mul_le_mul_of_nonneg_right Q.two y0.le]
    one := by linarith [mul_le_mul_of_nonneg_right Q.one y0.le]
    S2 := by linarith [N.S2]
    P01 := by
      refine le_of_mul_le_mul_right (a := h + (r - (1 - s))) ?_ (add_pos N.h_pos N.Z_pos)
      have e1 : (x + y - 1 - H * (x + y - 1 + d)) * (h + (r - (1 - s))) = (x + y - 1) * (h + (r - (1 - s))) - H * (h + (r - (1 - s))) * (x + y - 1 + d) := by ring
      rw [e1, ← Q.hH]; linarith
    main := N.second_sum Q hp (div_nonneg (sub_pos.2 N.dp).le dr.le) Y hb E }

/-- **The second product is positive** on the side `t y`, for `1 / 2 < d` and for `1 - d ≤ t y`. -/
theorem Hyp.second_high (N : Hyp d x y p e z r s h w t) (P01 : w * d * (h + (r - (1 - s))) ≤ (y - (1 - x)) * (r - (1 - s)) - d * h) (Y : TySide d x y p e z r s h t)
    (Lb : 1 - z < 1 - y) (high : d ≤ 1 / 2 → 1 - d ≤ t * y) : 0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  by_contra! E
  obtain ⟨f, φ, g, H, Q⟩ := N.ratios
  have y0 : 0 < y := N.h_pos.trans N.hy
  have hb : 1 / 2 ≤ y → ((1 - y) - (1 - z)) * (y + (1 - z)) ≤ y * (1 - y) := fun c => by
    linarith [mul_nonneg (sub_pos.2 N.z_lt).le (by linarith [N.z_lt] : 0 ≤ 1 - 2 * (1 - y) + (1 - z))]
  rcases le_or_gt d (1 / 2) with c | c
  · exact high_numbers_low (N.high_num P01 Q Y (hb (by linarith [N.db])) (by linarith) (high c) E) c
  have half : ∀ M ≤ y, M ≤ 1 / 2 → M ≤ t * y := fun M My M2 => by
    by_contra! q
    exact (second_of_half N Y Lb c.le (le_of_mul_le_mul_right (by linarith : t * y ≤ 1 * y) y0) (by linarith)).not_ge E
  rcases le_total y (1 / 2) with c' | c'
  · refine high_numbers_half (N.high_num P01 Q Y ?_ y0 (half y le_rfl c') E) c.le c'
    have : y * (1 / (4 * y)) = 1 / 4 := by field_simp
    rw [this]; linarith [sq_nonneg ((1 - y) - (1 - z) - 1 / 2)]
  · exact high_numbers_one (N.high_num P01 Q Y (hb c') (by norm_num) (half _ c' le_rfl) E) c.le c'

/-- An instance of the hypotheses of `Hyp.second_high`. With `Hyp.high_num`, it also has all properties of `HighNum` but `main`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧ w * d * (h + (r - (1 - s))) ≤ (y - (1 - x)) * (r - (1 - s)) - d * h ∧ TySide d x y p e z r s h t ∧ 1 - z < 1 - y ∧ 1 - d ≤ t * y := by
  refine ⟨140 / 1000, 953 / 1000, 907 / 1000, 907 / 1000, 619 / 1000, 953 / 1000, 953 / 1000, 894 / 1000, 586 / 1000, 2990 / 1000, 1020 / 1000, by constructor <;> norm_num, by norm_num, by norm_num [TySide], by norm_num, by norm_num⟩

/-- **The statement that was left** is true. -/
theorem leftIsPositive : LeftIsPositive := fun _ _ _ _ _ _ _ _ _ _ _ L => L.toHyp.second_high L.P01 L.ty L.side.1 fun _ => L.high.le

end MinimalityExtra.NonpositiveProduct.Numbers
