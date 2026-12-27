module

public import MinimalityExtra.RightAngledTip.FirstHeightSmallProduct
public import MinimalityExtra.RightAngledTip.FirstHeightTwoProducts
public import MinimalityExtra.RightAngledTip.SecondHeightSmallDiagonal
public import MinimalityExtra.RightAngledTip.SecondHeightFirstBound
public import MinimalityExtra.RightAngledTip.SecondHeightSecondBound
public import MinimalityExtra.RightAngledTip.SecondHeightTables

/-!
# The two products of the view from `x k` to `x (3 + j)`

If both products are positive, then the solid is locally Rupert. This file is about numbers only. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of the edges, for the case `s < x`.

- `Facts`: all facts about these numbers, for a solid that is not locally Rupert. `Facts.first`: the first product is positive.
- `Hyp.second_near`: the second product is positive if `s U₂ ≤ t h U₁`. The proof is in `SecondHeightSecondBound`.
- `Hyp.second_low`: the second product is positive if `x U₂ ≤ t y U₁`, `d ≤ 1 / 2` and `t y ≤ 1 - d`. The proof is in `SecondHeightTables`.
- `Left`: the cases that are left for the second product. `LeftIsPositive`: the statement for them, proved in `SecondHeightHigh`. `Facts.second`: the second product is positive.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

variable {d x y p e z r s h w t α f φ g H : ℝ}

/-- What we know about the numbers of a solid that is not locally Rupert. -/
structure Facts (d x y p e z r s h w t : ℝ) : Prop extends Hyp d x y p e z r s h w t where
  /-- The altitude. -/
  alt : 1 - p ≤ e
  /-- The view from `x j` to `x (3 + i)` is possible, because `x j` is below the plane of the three lower vertices. This is the distance, times `(r - d) (r y - d h)`. -/
  g1 : 0 < gap d x y p e z r s h
  /-- The view close to the direction from `x i` to `x j`: a bound for `b j i`, or a bound for `b k i` by `b k j`. -/
  q4 : x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (r * y - d * h) ∨ x * (x * (1 - z) - (1 - y) * e) ≤ w * d * (p * (1 - y) - d * (1 - z))
  /-- The views from `x j` to a point between `x k` and `x (3 + i)`. -/
  cc : CC d x y p e z r s h w t
  /-- The view close to the direction from `x j` to `x k`. -/
  close : 0 < (p - d) * (y - h) + (r - d) * (z - y) → x * ((p - d) * (s - x) + (r - d) * (x - e)) ≤ t * y * ((p - d) * (y - h) + (r - d) * (z - y)) ∨
    s * ((p - d) * (s - x) + (r - d) * (x - e)) ≤ t * h * ((p - d) * (y - h) + (r - d) * (z - y))
  /-- The other three views through two piercing points. -/
  P01 : w * d * (h + (r - (1 - s))) ≤ (y - (1 - x)) * (r - (1 - s)) - d * h
  P02 : w * d * (e + (p - (1 - z))) ≤ t * ((y - (1 - x)) * (p - (1 - z)) - d * e)
  P20 : t * h * (e + (p - (1 - z))) ≤ w * ((p - (1 - z)) * (r - (1 - s)) - e * h)

/-- **The first product is positive.** -/
theorem Facts.first (H : Facts d x y p e z r s h w t) : 0 < w * p * d - e * (1 - x) - t * (1 - z) * y := by
  rcases H.q4 with i | ii
  · linarith [branch_one H.toHyp i H.g1 H.cc]
  · exact branch_two H.toHyp ii

/-- **The second product is positive** if the second alternative of `Facts.close` holds. -/
private theorem Hyp.second_near (H : Hyp d x y p e z r s h w t)
    (near : s * ((p - d) * (s - x) + (r - d) * (x - e)) ≤ t * h * ((p - d) * (y - h) + (r - d) * (z - y))) :
    0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  have L0 := sub_pos.2 H.z_lt
  have k := near_lengths (X := y - (1 - x)) (d := d) (a := 1 - x) (b := 1 - y) (p := p) (r := r) (e := e) (L := 1 - z) (h := h) (v := 1 - s) (t := t) (W := w)
    (by linarith [H.J_lt, H.hv]) H.d_pos (sub_pos.2 H.x_lt) (sub_pos.2 H.y_lt).le H.da H.db H.dp H.pr.le (by linarith [H.r_lt]) (by linarith [H.sx])
    (by linarith [H.Z_pos]) H.hv (by linarith [H.hy]) L0.le (L0.trans_le H.eL) H.eL H.t_pos H.w_pos H.P12 H.P21 H.P10
    (by linarith [H.S2]) (by linarith)
  linarith

/-- The view `P10` gives a lower bound for `w`, linear in `H`. -/
theorem Hyp.w_bound (N : Hyp d x y p e z r s h w t) (Q : Ratios d x y p e z r s h t f φ g H) : f * (3 / 4 + 9 / 4 * H * (1 + f)) ≤ w := by
  have f0 : 0 < f := Q.φ0.trans Q.φf
  have hZ : 0 < h + (r - (1 - s)) := add_pos N.h_pos N.Z_pos
  have i1 : f ≤ w * (1 - H * (1 + f)) := by
    refine le_of_mul_le_mul_right (a := (p - (1 - z)) * (h + (r - (1 - s)))) ?_ (mul_pos N.Y_pos hZ)
    have e1 : f * ((p - (1 - z)) * (h + (r - (1 - s)))) = e * (h + (r - (1 - s))) := by rw [← mul_assoc, ← Q.ef]
    have e2 : w * (1 - H * (1 + f)) * ((p - (1 - z)) * (h + (r - (1 - s)))) = w * ((p - (1 - z)) * (h + (r - (1 - s)) - H * (h + (r - (1 - s)))) - f * (p - (1 - z)) * (H * (h + (r - (1 - s))))) := by ring
    rw [e1, e2, ← Q.hH, ← Q.ef]
    linarith [N.P10]
  have T0 : 0 < 1 - H * (1 + f) := pos_of_mul_pos_right (f0.trans_le i1) N.w_pos.le
  refine le_of_mul_le_mul_right (a := 1 - H * (1 + f)) (le_trans ?_ i1) T0
  linarith [mul_nonneg f0.le (sq_nonneg (1 - H * (1 + f) - 2 / 3))]

/-- What follows from `TySide`, if the second product is not positive. -/
private theorem Hyp.second_bound (N : Hyp d x y p e z r s h w t) (Q : Ratios d x y p e z r s h t f φ g H) (hp : p - d = α * (r - d)) (α0 : 0 ≤ α)
    (Y : TySide d x y p e z r s h t) (b1 : 1 - y ≤ 1 / 2) (E : w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) ≤ 0) :
    (x - e) ^ 2 + 3 / 4 * (p - d) ^ 2 * f + 9 / 4 * (p - d) ^ 2 * f * (1 + f) * H ≤ α * (r * H - (1 - x)) + t * (y * (1 - y)) := by
  have i1 := mul_le_mul_of_nonneg_left N.S2 α0
  have i2 := Y.div (N.dp.trans N.pr) (by linarith : p = d + α * (r - d))
  have e1 : α * (w * d * (r - d)) = w * d * (p - d) := by rw [hp]; ring
  have i3 := mul_le_mul_of_nonneg_left (N.w_bound Q) (sq_nonneg (p - d))
  have i4 : 1 - s ≤ r * H := by
    refine le_of_mul_le_mul_right (a := h + (r - (1 - s))) ?_ (add_pos N.h_pos N.Z_pos)
    have e2 : r * H * (h + (r - (1 - s))) = r * h := by rw [mul_assoc, ← Q.hH]
    rw [e2]; linarith [mul_nonneg N.Z_pos.le (sub_nonneg.2 N.hv)]
  have i5 := mul_le_mul_of_nonneg_left i4 α0
  have i6 : ((1 - y) - (1 - z)) * (y + (1 - z)) ≤ y * (1 - y) := by linarith [mul_nonneg (sub_pos.2 N.z_lt).le (by linarith [N.z_lt] : 0 ≤ 1 - 2 * (1 - y) + (1 - z))]
  have i7 := mul_le_mul_of_nonneg_left i6 N.t_pos.le
  linarith

/-- **The second product is positive** for `TySide`, `d ≤ 1 / 2` and `t y ≤ 1 - d`. -/
private theorem Hyp.second_low (N : Hyp d x y p e z r s h w t) (alt : 1 - p ≤ e) (Y : TySide d x y p e z r s h t) (hd : d ≤ 1 / 2) (ty : t * y ≤ 1 - d) :
    0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  by_contra! E
  obtain ⟨f, φ, g, H, Q⟩ := N.ratios
  have dr := sub_pos.2 (N.dp.trans N.pr)
  have hp : p - d = (p - d) / (r - d) * (r - d) := by field_simp
  have α0 : 0 ≤ (p - d) / (r - d) := div_nonneg (sub_pos.2 N.dp).le dr.le
  have α1 : (p - d) / (r - d) ≤ 1 := by rw [div_le_one dr]; linarith [N.pr]
  have f0 : 0 < f := Q.φ0.trans Q.φf
  have k := N.second_bound Q hp α0 Y (by linarith [N.db]) E
  refine low_numbers (a := 1 - x) (X := x + y - 1) (e := e) (R := r) N.d_pos hd N.dp (N.pr.trans N.r_lt).le (sub_pos.2 N.x_lt).le N.da (by linarith [N.db]) N.y_lt.le (by ring) (by linarith [N.J_lt, N.hv])
    f0 N.t_pos Q.H0 ?_ alt hp (N.dp.trans N.pr) N.r_lt.le α1 Q.two Q.one ty ?_
  · rw [Q.ef]; linarith [mul_pos f0 (sub_pos.2 N.z_lt)]
  · rw [show 1 - (1 - x) - e = x - e by ring]; exact k

/-- **What is left for the second product.** These are all facts and five more conditions. No numbers with these properties are known. -/
structure Left (d x y p e z r s h w t : ℝ) : Prop extends Facts d x y p e z r s h w t where
  lt_five : r < 5 * d
  /-- The first of the two bounds in `Facts.close` is true. -/
  ty : TySide d x y p e z r s h t
  /-- The second one is false. -/
  far : t * h * ((p - d) * (y - h) + (r - d) * (z - y)) < s * ((p - d) * (s - x) + (r - d) * (x - e))
  side : 1 - z < 1 - y ∧ (d < 1 / 2 ∨ 1 < t ∨ 1 / 2 < t * y)
  high : 1 - d < t * y

/-- **The statement that is left**: The second product is positive for all numbers with `Left`. -/
def LeftIsPositive : Prop :=
  ∀ d x y p e z r s h w t : ℝ, Left d x y p e z r s h w t → 0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z))

/-- **The second product is positive**, from the cases that are left. -/
theorem Facts.second (H : Facts d x y p e z r s h w t) (left : LeftIsPositive) : 0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * ((1 - y) - (1 - z)) := by
  rcases le_or_gt (5 * d) r with five | five
  · exact second_step H.toHyp H.alt five
  rcases le_or_gt (s * ((p - d) * (s - x) + (r - d) * (x - e))) (t * h * ((p - d) * (y - h) + (r - d) * (z - y))) with far | far
  · exact H.toHyp.second_near far
  have ty : TySide d x y p e z r s h t := (H.close H.toHyp.close_pos).resolve_right far.not_ge
  rcases le_or_gt (1 - y) (1 - z) with b | b
  · exact second_of_le H.toHyp ty b
  by_cases c : 1 / 2 ≤ d ∧ t ≤ 1 ∧ t * y ≤ 1 / 2
  · exact second_of_half H.toHyp ty b c.1 c.2.1 c.2.2
  have side : d < 1 / 2 ∨ 1 < t ∨ 1 / 2 < t * y := by
    by_contra! c'
    exact c c'
  rcases le_or_gt (t * y) (1 - d) with high | high
  · refine H.toHyp.second_low H.alt ty ?_ high
    by_contra! d2
    rcases side with c | c | c
    · linarith
    · linarith [mul_pos (sub_pos.2 c) (H.h_pos.trans H.hy), H.db]
    · linarith
  · exact left _ _ _ _ _ _ _ _ _ _ _ ⟨H, five, ty, far, ⟨b, side⟩, high⟩

/-- An instance of `Facts` with all conditions of `Left` except `high`. It is also an instance of the hypotheses of `Hyp.second_low`. -/
example : ∃ d x y p e z r s h w t : ℝ, Facts d x y p e z r s h w t ∧ r < 5 * d ∧ TySide d x y p e z r s h t ∧ t * h * ((p - d) * (y - h) + (r - d) * (z - y)) < s * ((p - d) * (s - x) + (r - d) * (x - e)) ∧
    1 - z < 1 - y ∧ d < 1 / 2 ∧ t * y ≤ 1 - d := by
  refine ⟨101 / 500, 193 / 200, 83 / 100, 453 / 500, 419 / 1000, 121 / 125, 469 / 500, 167 / 250, 19 / 40, 203 / 125, 373 / 500, ⟨by constructor <;> norm_num, by norm_num, by norm_num [gap, DB, U1R, epsR, DD], by norm_num, fun l hl l1 h => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num [TySide], by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := h
  norm_num [gap, DB, U1R, epsR, DD, PP, QQ, SS] at hl h1 h2
  linarith

end MinimalityExtra.NonpositiveProduct.Numbers
