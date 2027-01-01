module

public import MinimalityExtra.AltitudeOrder
public import MinimalityExtra.OppositeEdges
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# All altitudes

Proof of `AltitudesForCoordinatesBelowOne`: For right angles at the tip and coordinates below one, the exceptional altitude of `OneExceptionalAltitude` is not possible.

In the lemmas about numbers, the coordinates of the three vertices are `(d, x, y)`, `(p, e, z)`, `(r, s, h)`, in the order `i`, `j`, `k` of the edges. The altitude with `d + x < 1` is the exception. The face at `x j` has the normal `(-a, 1, B)`.

- `slope`, `apart`, `margin`: the third coordinates `y` and `h` are far from each other.
- `not_both`, `not_both_lengths`: the two tests cannot both fail.
- `short`: a bound for one length, and `first_products`: the order of two products with the normal at `x i`.
- `acute_test`: the test with two opposite edges.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

/-! ## Numbers -/

/-- Two vertices are in the planes with the normals `(-a, 1, B)` and `(K, I, J)`. The slope of the line through them is bounded, because `I` is the largest height. -/
theorem slope {d x y r s h a B I J K : ℝ} (g1 : x + y * B - d * a = 1) (g2 : s + h * B - r * a = 1) (k1 : d * K + x * I + y * J = 1) (k2 : r * K + s * I + h * J = 1) (yh : h < y) (ab : 0 < a + B)
    (p : 0 < K + a * I) (o : J ≤ K) (o' : K < I) (a1 : 0 < 1 + a) : (1 + a) * (r - d) < (1 - B) * (y - h) := by
  have e : (K + a * I) * ((1 - B) * (y - h) - (1 + a) * (r - d)) = (y - h) * ((a + B) * (I - K) + (1 + a) * (K - J)) := by
    linear_combination (1 + a) * (k1 - k2 - I * (g1 - g2))
  have q : 0 < (K + a * I) * ((1 - B) * (y - h) - (1 + a) * (r - d)) := by
    rw [e]
    exact mul_pos (sub_pos.2 yh) (add_pos_of_pos_of_nonneg (mul_pos ab (sub_pos.2 o')) (mul_nonneg a1.le (sub_nonneg.2 o)))
  exact sub_pos.1 (pos_of_mul_pos_right q p.le)

/-- An instance of the hypotheses of `slope`. -/
example : (1 + 1 / 10 : ℝ) * (1 / 2 - 1 / 5) < (1 - 1 / 4) * (99 / 100 - 1 / 2) := by
  refine slope (x := 309 / 400) (s := 37 / 40) (I := 11 / 20) (J := 3029 / 6320) (K := 7951 / 15800) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- The lines from the tip to two of the vertices pierce the plane of the triangle in points that are not too far from the edges (`c`). Together with `slope` this separates `h` from `y`. -/
theorem apart {d x y r s h a B : ℝ} (g1 : x + y * B - d * a = 1) (g2 : s + h * B - r * a = 1) (sl : (1 + a) * (r - d) < (1 - B) * (y - h)) (h0 : 0 < h) (S : 0 < r + s - 1) (c : d * h < (x + y - 1) * (r + s - 1))
    (alt : 1 ≤ h + r) (fail : d + x < 1) : h < x + y - 1 ∧ 1 - y < r - d := by
  have k : h < x + y - 1 := by
    by_contra! k
    have u : r + s - 1 < d := by linarith
    linarith [mul_le_mul_of_nonneg_right k S.le, mul_lt_mul_of_pos_left u h0]
  exact ⟨k, by linarith⟩

/-- An instance of the hypotheses of `apart`. -/
example : (1 / 2 : ℝ) < 309 / 400 + 99 / 100 - 1 ∧ (1 : ℝ) - 99 / 100 < 1 / 2 - 1 / 5 := by
  refine apart (s := 37 / 40) (a := 1 / 10) (B := 1 / 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- **The margin.** This inequality contradicts the failure of both tests. The number `v` is the quotient of two squared lengths. -/
theorem margin {d y r h a B v : ℝ} (sl : (1 + a) * (r - d) < (1 - B) * (y - h)) (l : 1 - y < r - d) (y1 : y < 1) (a1 : 0 < 1 + a) (v1 : v ≤ 1) : (1 - y) * (1 + a - B * h + v) < (1 - h) * (1 - B * y) := by
  linarith [mul_lt_mul_of_pos_left l a1, mul_nonneg (sub_nonneg.2 v1) (sub_pos.2 y1).le]

/-- An instance of the hypotheses of `margin`. -/
example : (1 - 99 / 100 : ℝ) * (1 + 1 / 10 - 1 / 4 * (1 / 2) + 1 / 25) < (1 - 1 / 2) * (1 - 1 / 4 * (99 / 100)) := by
  refine margin (d := 1 / 5) (r := 1 / 2) ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- **Both tests cannot fail.** The hypotheses `first` and `second` are the failures of the two tests. The numbers `w` and `v` are quotients of squared lengths, and `t * e = 1 - p`. -/
theorem not_both {d x y p e z r s h a B w v t : ℝ} (g1 : x + y * B - d * a = 1) (g2 : s + h * B - r * a = 1) (d0 : 0 < d) (y0 : 0 < y) (y1 : y < 1) (e0 : 0 < e) (z1 : z < 1) (r1 : r < 1) (s0 : 0 < s) (h1 : h < 1) (B1 : B < 1)
    (w0 : 0 < w) (wa : w < a) (v0 : 0 < v) (t0 : 0 < t) (t1 : t ≤ 1) (te : t * e = 1 - p) (alt : 1 ≤ e + z) (m : (1 - y) * (1 + a - B * h + v) < (1 - h) * (1 - B * y))
    (first : x * e ≤ v * (1 - y) * z + w * d * (1 - p)) (second : v * z * (z - h) ≤ e * (s - e) + w * (1 - p) * (p - r)) : False := by
  obtain ⟨D, hD⟩ : ∃ D, D = x - w * d * t := ⟨_, rfl⟩
  have L0 := sub_pos.2 y1
  have a0 := w0.trans wa
  have h1' := sub_pos.2 h1
  have D1 : 1 - B * y < D := by
    have a1 := mul_lt_mul_of_pos_right wa d0
    have a2 := mul_nonneg (mul_pos w0 d0).le (sub_nonneg.2 t1)
    linarith
  have By : 0 < 1 - B * y := by linarith [mul_pos y0 (sub_pos.2 B1)]
  have D0 := By.trans D1
  have f1 : e * D ≤ v * (1 - y) * z := by
    have : e * D = x * e - w * d * (1 - p) := by rw [hD, ← te]; ring
    linarith only [first, this]
  have m' : (1 - y) * (1 + a - B * h + v) < (1 - h) * D := m.trans (mul_lt_mul_of_pos_left D1 h1')
  have vL := mul_pos v0 L0
  have f2 : v * (1 - y) * z ≤ v * (1 - y) := by linarith [mul_pos vL (sub_pos.2 z1)]
  have c : 0 < s + a * (1 - r) := add_pos s0 (mul_pos a0 (sub_pos.2 r1))
  have eh : e < 1 - h := by
    refine lt_of_mul_lt_mul_right (a := D) ?_ D0.le
    linarith [mul_pos L0 c, congrArg ((1 - y) * ·) g2]
  have zh : 0 < z - h := by linarith
  have f3 : D * (z - h) ≤ (1 - y) * (s - e + w * t * (p - r)) := by
    refine le_of_mul_le_mul_left (a := e) ?_ e0
    have b1 := mul_le_mul_of_nonneg_right f1 zh.le
    have b2 := mul_le_mul_of_nonneg_left second L0.le
    rw [← te] at b2
    linarith only [b1, b2]
  have f4 : D * (1 - h) ≤ D * (z - h) + e * D := by linarith [mul_nonneg D0.le (sub_nonneg.2 alt)]
  have f5 : w * t * (p - r) < a * (1 - r) := by
    have wt := mul_pos w0 t0
    have p1 : 0 < 1 - p := te ▸ mul_pos t0 e0
    have b1 : w * t ≤ a := by linarith [mul_nonneg w0.le (sub_nonneg.2 t1)]
    linarith [mul_pos wt p1, mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 r1).le]
  linarith [mul_lt_mul_of_pos_left f5 L0, mul_pos L0 e0, congrArg ((1 - y) * ·) g2]

/-- `not_both` for the squared lengths `W₀`, `W₁`, `W₂` of the edges. -/
theorem not_both_lengths {d x y p e z r s h a B W₀ W₁ W₂ : ℝ} (g1 : x + y * B - d * a = 1) (g2 : s + h * B - r * a = 1) (d0 : 0 < d) (y0 : 0 < y) (y1 : y < 1) (e0 : 0 < e) (p1 : p < 1) (z1 : z < 1) (r1 : r < 1) (s0 : 0 < s) (h1 : h < 1)
    (B1 : B < 1) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂) (wa : W₀ < a * W₁) (alt : 1 ≤ e + z) (alt' : 1 ≤ e + p) (m : (1 - y) * (1 + a - B * h + W₂ / W₁) < (1 - h) * (1 - B * y))
    (first : W₁ * x * e ≤ W₂ * (1 - y) * z + W₀ * d * (1 - p)) (second : W₂ * z * (z - h) ≤ W₁ * e * (s - e) + W₀ * (1 - p) * (p - r)) : False := by
  have c0 : W₀ / W₁ * W₁ = W₀ := div_mul_cancel₀ _ w1.ne'
  have c2 : W₂ / W₁ * W₁ = W₂ := div_mul_cancel₀ _ w1.ne'
  refine not_both (w := W₀ / W₁) (v := W₂ / W₁) (t := (1 - p) / e) g1 g2 d0 y0 y1 e0 z1 r1 s0 h1 B1 (div_pos w0 w1) ((div_lt_iff₀ w1).2 wa)
    (div_pos w2 w1) (div_pos (sub_pos.2 p1) e0) ((div_le_one e0).2 (by linarith only [alt'])) (div_mul_cancel₀ _ e0.ne') alt m ?_ ?_
  · refine le_of_mul_le_mul_right (a := W₁) ?_ w1
    generalize W₀ / W₁ = w at *
    generalize W₂ / W₁ = v at *
    subst c0 c2
    linarith
  · refine le_of_mul_le_mul_right (a := W₁) ?_ w1
    generalize W₀ / W₁ = w at *
    generalize W₂ / W₁ = v at *
    subst c0 c2
    linarith only [second]

/-- The edge `k` is short. Here `b` is the bound for the lengths of the edges `k` and `i`. -/
theorem short {r s h a B W₀ W₁ W₂ : ℝ} (g2 : s + h * B - r * a = 1) (r1 : r < 1) (s1 : s < 1) (h0 : 0 < h) (h1 : h < 1) (a0 : 0 < a) (B0 : 0 < B) (s0 : 0 < s) (S : 0 < r + s - 1) (w1 : 0 < W₁) (wa : W₀ < a * W₁) (b : h * W₂ < (r + s - 1) * W₀) :
    W₂ < B * W₁ ∧ W₂ * h < B * (W₁ * s) := by
  have k : h * W₂ < a * (r + s - 1) * W₁ := by linarith [mul_lt_mul_of_pos_left wa S]
  constructor
  · refine lt_of_mul_lt_mul_left (a := h) ?_ h0.le
    have : 0 < (1 - s) * (1 + a) * W₁ := mul_pos (mul_pos (sub_pos.2 s1) (by linarith)) w1
    linarith [congrArg (W₁ * ·) g2]
  · have c1 : 0 < a * ((1 - r) * (1 - s)) * W₁ := mul_pos (mul_pos a0 (mul_pos (sub_pos.2 r1) (sub_pos.2 s1))) w1
    have c2 : 0 < (1 - s) * (s * W₁) := mul_pos (sub_pos.2 s1) (mul_pos s0 w1)
    have c3 : 0 < (1 - h) * (B * (s * W₁)) := mul_pos (sub_pos.2 h1) (mul_pos B0 (mul_pos s0 w1))
    linarith [congrArg (s * W₁ * ·) g2]

/-- An instance of the hypotheses of `short`. -/
example : (1 / 25 : ℝ) < 1 / 4 * 1 ∧ (1 / 25 : ℝ) * (1 / 2) < 1 / 4 * (1 * (37 / 40)) := by
  refine short (r := 1 / 2) (a := 1 / 10) (W₀ := 1 / 20) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The two tests -/

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- The order of the two products with the normal at `x i`, from a view between `x k` and the direction of the edge from `x j` to `x k`. -/
theorem first_products (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (V : W k * q k k < prod x g j k * (W j * q k j)) : prod x g i k ≤ prod x g i j := by
  by_contra! c
  have N := H.nums
  have c0 := mul_pos (length_pos H hW j) (N.pos k j)
  have b1 := N.below j k hjk
  obtain ⟨s, l1, l2⟩ := _root_.exists_between ((div_lt_iff₀ c0).2 V)
  have s0 : 0 < s := (div_pos (mul_pos (length_pos H hW k) (N.pos k k)) c0).trans l1
  rw [div_lt_iff₀ c0] at l1
  have pk : 0 < prod x g i k := (N.not_both hij hjk hik (B j i hij.symm)).elim (fun h => h.trans c) id
  refine close_right hik hjk.symm hij H hh hN B hperp hW s0 (by linarith) ?_ (by linarith) (.inl ?_)
  · rcases le_or_gt (prod x g i j) 0 with u | u
    · linarith [mul_nonneg s0.le (neg_nonneg.2 u)]
    · linarith only [c, mul_pos u (sub_pos.2 (l2.trans b1))]
  · rw [N.diag j]; linarith

/-- **The test with two opposite edges**, for right angles at the tip. One of the two products is not positive. -/
theorem acute_test (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (alt : 1 ≤ q j j + q j i) (b : 0 ≤ prod x g j k) :
    W i * (q j i - q k i) * (q j i - 1) + W j * (q j j - q k j) * q j j + W k * (q j k - q k k) * q j k ≤ 0 ∨ W i * q k i * (q j i - 1) + W j * (q k j - 1) * q j j + W k * q k k * q j k ≤ 0 := by
  have P := H.perm hij hjk hik
  have a1 := P.a1
  have a2 := P.a2
  change ![x 3, x 4, x 5] j - x 6 = q j i • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6) at a1
  change ![x 3, x 4, x 5] k - x 6 = q k i • (![x 0, x 1, x 2] i - x 6) + q k j • (![x 0, x 1, x 2] j - x 6) + q k k • (![x 0, x 1, x 2] k - x 6) at a2
  have e0 := (real_inner_self_eq_norm_sq _).trans (hW i).symm
  have e1 := (real_inner_self_eq_norm_sq _).trans (hW j).symm
  have e2 := (real_inner_self_eq_norm_sq _).trans (hW k).symm
  have o1 := hperp i j hij
  have o2 := hperp i k hik
  have o3 := hperp j k hjk
  have o1' := hperp j i hij.symm
  have o2' := hperp k i hik.symm
  have o3' := hperp k j hjk.symm
  have w := length_pos H hW k
  have key : 0 < ⟪perm x i j k 2 - perm x i j k 6, perm x i j k 4 - perm x i j k 0⟫ := by
    change 0 < ⟪![x 0, x 1, x 2] k - x 6, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] i) (x 6), a1]
    generalize ![x 0, x 1, x 2] i - x 6 = u₀ at *
    generalize ![x 0, x 1, x 2] j - x 6 = u₁ at *
    generalize ![x 0, x 1, x 2] k - x 6 = u₂ at *
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, e2, o2', o3']
    linarith [mul_pos (H.nums.pos j k) w]
  have R := OppositeEdges.row_of P (top_perm hh i j k hij hjk hik) (B j i hij.symm).le alt b key (by rwa [image_perm hij hjk hik])
  change ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0 ∨ ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0 at R
  rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] i) (x 6), ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 3, x 4, x 5] k) (x 6), ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] k) (![x 0, x 1, x 2] j) (x 6), a1, a2] at R
  generalize ![x 0, x 1, x 2] i - x 6 = u₀ at *
  generalize ![x 0, x 1, x 2] j - x 6 = u₁ at *
  generalize ![x 0, x 1, x 2] k - x 6 = u₂ at *
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e0, e1, e2, o1, o2, o3, o1', o2', o3'] at R
  exact R.imp (fun h => by linarith) (fun h => by linarith)

/-- **No exception.** -/
theorem no_exception (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (alt1 : 1 ≤ q j j + q j i) (alt2 : 1 ≤ q j j + q j k) (alt3 : 1 ≤ q k k + q k i) : 1 ≤ q i i + q i j := by
  by_contra! a
  have N := H.nums
  have hN' := not_opens hN
  have hs := sum_le H.toCap hN'
  have wi := length_pos H hW i
  have wj := length_pos H hW j
  have wk := length_pos H hW k
  have hg : W i + W j * prod x g j i < 0 := by
    by_contra! c
    exact a.not_ge (altitude H hh hN' B hperp hW hij hjk hik c)
  have b0 : prod x g j i < 0 := by
    by_contra! c
    linarith [mul_nonneg wj.le c]
  have b1 := (N.not_both hij.symm hik hjk (B i j hij)).resolve_left b0.not_gt
  have b2 := N.below j k hjk
  obtain ⟨o0, o1, o2⟩ := order_of_exception hij hjk hik H hh n hN B hperp hW a
  have g1 : q i j + q i k * prod x g j k - q i i * -prod x g j i = 1 := by linarith [N.row hij.symm hik hjk]
  have g2 : q k j + q k k * prod x g j k - q k i * -prod x g j i = 1 := by linarith [N.row' hij.symm hik hjk]
  obtain ⟨k1, l1⟩ := top_values hij hjk hik H hh n
  obtain ⟨-, l3⟩ := top_values hij.symm hik hjk H hh n
  obtain ⟨k2, l2⟩ := top_values hik.symm hij hjk.symm H hh n
  have yh := (second_vertex (r := q k i) (s := q k j) (h := q k k) (β := prod x g j i) (B := prod x g j k) (N.pos i i) (N.pos i j)
    (N.pos i k) (B i k hik) (by linarith only [g1]) (by linarith only [g2]) k1 (by linarith)
    (by linarith [minor hik hjk.symm hij H]) b0 b2 l3 l2 l1 o1.le a).2
  have S : 0 < q k i + q k j - 1 := by linarith [N.one hik.symm hij hjk.symm hs]
  have two := N.two hik hjk.symm hij hs
  have h1 := N.diag_lt_one hik.symm hij hjk.symm hs (B i k hik) (B j k hjk)
  have len := (length_lt hik.symm hij hjk.symm H hN B hperp hW).1
  have wa : W i < -prod x g j i * W j := by linarith
  have a0 := neg_pos.2 b0
  obtain ⟨V1, V2⟩ := short (W₂ := W k) g2 (B k i hik.symm) (B k j hjk.symm) (N.pos k k) h1 a0 b1 (N.pos k j) S wj wa (by linarith)
  have sl := slope g1 g2 k1 (by linarith only [k2]) yh (add_pos a0 b1) (add_pos (o0.trans o1)
    (mul_pos a0 (o0.trans (o1.trans o2)))) o1.le o2 (by linarith only [b0, o0, o1, o2, l3])
  have ap := (apart g1 g2 sl (N.pos k k) S (by linarith) alt3 a).2
  have m := margin (v := W k / W j) sl ap (B i k hik) (by linarith) ((div_le_one wj).2 (by linarith only [V1, mul_pos (sub_pos.2 b2) wj]))
  -- the first test
  have T1 : W j * q i j * q j j ≤ W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) := by
    by_contra! C
    exact two_signs H hN B hperp hW hh n hij hjk hik (first_products hij hjk hik H hh hN B hperp hW V2) (o1.trans o2).le (.inr C)
  refine not_both_lengths g1 g2 (N.pos i i) (N.pos i k) (B i k hik) (N.pos j j) (B j i hij.symm) (B j k hjk) (B k i hik.symm) (N.pos k j) h1 b2 wi wj wk wa alt2 alt1 m T1 ?_
  -- the second test
  rcases acute_test hij hjk hik H hh hN B hperp hW alt1 b1.le with T | T
  · linarith
  · exfalso
    have c1 : W j * q j j < W k * q j k := by
      have := (length_lt hjk hik.symm hij.symm H hN B hperp hW).2
      linarith only [this]
    have c2 := mul_lt_mul_of_pos_left c1 (N.pos k k)
    have c3 := mul_le_mul_of_nonneg_left (by linarith only [alt1] : 1 - q j i ≤ q j j) (mul_pos wi (N.pos k i)).le
    have c4 := mul_lt_mul_of_pos_right wa (mul_pos (N.pos k i) (N.pos j j))
    have c5 := mul_pos (mul_pos wj (N.pos j j)) (mul_pos (N.pos k k) (sub_pos.2 b2))
    linarith only [T, c2, c3, c4, c5, congrArg (W j * q j j * ·) g2]

end Order

/-! ## The statement -/

theorem _root_.MinimalityExtra.altitudesForCoordinatesBelowOne : AltitudesForCoordinatesBelowOne := by
  intro x q hF hq B hperp hN i j hij
  by_contra! a
  obtain ⟨k, hjk, hik⟩ : ∃ k, j ≠ k ∧ i ≠ k := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k) i j hij
  obtain ⟨o, -⟩ := oneExceptionalAltitude x q _ _ _ hF hq (fun _ => rfl) (fun _ => rfl) B hperp (fun _ => rfl) hN i j k hij hjk hik a
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨_, -, hh, e⟩ := scale_top hn
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  exact a.not_ge (no_exception hij hjk hik H hh e hN B hperp (fun _ => rfl) (o j i hij.symm (.inl hij.symm)) (o j k hjk (.inl hij.symm)) (o k i hik.symm (.inl hik.symm)))

end MinimalityExtra.Below
