module

public import MinimalityExtra.RightAngledTip.Numbers

/-!
# The first product of the view from `x k` to `x (3 + j)`, if `b k i` is small in comparison to `b k j`

`branch_two`: `0 < w p d - e (1 - x) - t (1 - z) y`. The hypotheses are `Hyp` and `x (x (1 - z) - (1 - y) e) ≤ w d (p (1 - y) - d (1 - z))`. This is a bound for the product `b k i` by `b k j`.

Letters: `a = 1 - x`, `b = 1 - y`, `L = 1 - z`, `u = 1 - r`, `v = 1 - s`, `X = x + y - 1`, `J = s + h - 1`, `c = x - s`.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-! ## Three numbers `A`, `B`, `q` -/

/-- The inequality between `A` and `B` for `A ≤ B`, times `(1 - B + B ^ 2) (1 - B) ^ 2`. Why: it is concave in `A`, and not negative for `A = 0` and `A = B`. -/
private theorem scalar_low {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 < B) (AB : A ≤ B) (B1 : 2 * B ≤ 1) :
    (1 - B + B ^ 2) * (1 - B) ^ 2 ≤ (1 + B) * (1 - B) * (1 + A - B) * ((1 - B + B ^ 2) - B * (1 + A)) + (1 - B + B ^ 2) * (B * (1 + A) - A) := by
  have p0 : 0 ≤ B * ((1 - B + B ^ 2) - B * (2 - B) * (1 - B) ^ 2) := by
    refine mul_nonneg B0.le ?_
    linarith [sq_nonneg (2 * B - 1), sq_nonneg ((1 - B) ^ 2 - 1 / 2)]
  have p1 : 0 ≤ B * (1 - 2 * B) ^ 2 := mul_nonneg B0.le (sq_nonneg _)
  have p2 : 0 ≤ (1 - B ^ 2) * B ^ 2 * (A * (B - A)) :=
    mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (mul_nonneg A0 (sub_nonneg.2 AB))
  refine le_of_mul_le_mul_left (a := B) ?_ B0
  linarith [mul_nonneg (sub_nonneg.2 AB) p0, mul_nonneg A0 p1]

/-- The same for `B ≤ A`. -/
private theorem scalar_high {A B : ℝ} (B0 : 0 < B) (AB : B ≤ A) (B1 : 2 * B ≤ 1) :
    (1 - B + B ^ 2) * (1 - B) ^ 2 ≤ (1 + B) * (1 - B) * ((1 - B + B ^ 2) - B * (1 + A)) + (1 - B + B ^ 2) * A ^ 2 := by
  have p1 : 0 ≤ B * (1 - 2 * B) ^ 2 := mul_nonneg B0.le (sq_nonneg _)
  have n : 3 / 4 ≤ 1 - B + B ^ 2 := by linarith [sq_nonneg (2 * B - 1)]
  have p2 : 0 ≤ (1 - B + B ^ 2) * (A + B) - B * (1 - B ^ 2) := by
    have := mul_le_mul n (by linarith : 2 * B ≤ A + B) (by linarith) (by linarith)
    linarith [mul_pos B0 (sq_pos_of_pos B0)]
  linarith [mul_nonneg (sub_nonneg.2 AB) p2]

/-- The bound for `q ^ 2`. -/
private theorem scalar_one {A B q g C k : ℝ} (A0 : 0 ≤ A) (B0 : 0 < B) (B1 : 2 * B ≤ 1) (q0 : 0 < q) (q1 : q ≤ 1 - B) (g0 : 0 < g) (g1 : g ≤ 1)
    (hg : g * (1 - B * q) = 1 - B * q - B * (1 + A)) (hC : C * (1 - B) = g * (1 + A - B)) (hk : A ≤ B ∧ k = B * (1 + A) - A ∨ B ≤ A ∧ k = A ^ 2) (k0 : 0 ≤ k) :
    q ^ 2 ≤ C * (1 + B) * q ^ 2 + k := by
  have n : 0 < 1 - B + B ^ 2 := by linarith [sq_nonneg (2 * B - 1)]
  have i0 : (1 - B + B ^ 2) - B * (1 + A) ≤ (1 - B + B ^ 2) * g := by
    linarith [mul_nonneg (sub_nonneg.2 g1) (mul_nonneg B0.le (sub_nonneg.2 q1))]
  have b0 : 0 < (1 + B) * (1 - B) := mul_pos (by linarith) (by linarith)
  have main : (1 - B) ^ 2 ≤ C * (1 + B) * (1 - B) ^ 2 + k := by
    have e1 : C * (1 + B) * (1 - B) ^ 2 = (1 + B) * (1 - B) * (g * (1 + A - B)) := by rw [← hC]; ring
    rw [e1]
    refine le_of_mul_le_mul_left (a := 1 - B + B ^ 2) ?_ n
    rcases hk with ⟨c, e⟩ | ⟨c, e⟩
    · rw [e]
      linarith [scalar_low A0 B0 c B1, mul_le_mul_of_nonneg_left i0 (mul_pos b0 (by linarith : 0 < 1 + A - B)).le]
    · rw [e]
      linarith [scalar_high B0 c B1, mul_le_mul_of_nonneg_left i0 b0.le, mul_nonneg (mul_pos (mul_pos n b0) g0).le (sub_nonneg.2 c)]
  have q2 : q ^ 2 ≤ (1 - B) ^ 2 := pow_le_pow_left₀ q0.le q1 2
  rcases le_total 1 (C * (1 + B)) with c | c
  · linarith [mul_nonneg (sub_nonneg.2 c) (sq_nonneg q)]
  · linarith [mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 c)]

/-- From `q ^ 2` to `B q`. -/
private theorem scalar_two {B q C k : ℝ} (B0 : 0 < B) (Bq : B ≤ q) (B1 : B ≤ 1) (C0 : 0 ≤ C) (kB : B ^ 2 ≤ k) (h : q ^ 2 ≤ C * (1 + B) * q ^ 2 + k) : B * q ≤ C * q ^ 2 + k := by
  rcases le_total (q ^ 2) k with c | c
  · linarith [mul_nonneg C0 (sq_nonneg q), mul_le_mul_of_nonneg_right Bq (B0.le.trans Bq)]
  · have i1 := mul_nonneg (sub_nonneg.2 Bq) (by nlinarith : 0 ≤ q - B ^ 2)
    refine le_of_mul_le_mul_left (a := 1 + B) ?_ (by linarith)
    linarith [mul_le_mul_of_nonneg_left kB B0.le]

/-- The inequality of f), for all `0 ≤ j ≤ q`. It is linear in `j`. -/
private theorem scalar_all {A B q g C k m j : ℝ} (A0 : 0 ≤ A) (B0 : 0 < B) (B1 : 2 * B ≤ 1) (Bq : B ≤ q) (q1 : q ≤ 1 - B) (g0 : 0 < g) (g1 : g ≤ 1)
    (hg : g * (1 - B * q) = 1 - B * q - B * (1 + A)) (hC : C * (1 - B) = g * (1 + A - B)) (hk : A ≤ B ∧ k = B * (1 + A) - A ∨ B ≤ A ∧ k = A ^ 2) (mB : B ≤ m) (j0 : 0 ≤ j) (jq : j ≤ q) :
    (B + j) * q ≤ C * (q + B * j) * q + k + m * j := by
  have q0 := B0.trans_le Bq
  have C0 : 0 ≤ C := (pos_of_mul_pos_left (by rw [hC]; exact mul_pos g0 (by linarith)) (by linarith : 0 ≤ 1 - B)).le
  have kB : B ^ 2 ≤ k := by
    rcases hk with ⟨c, e⟩ | ⟨c, e⟩
    · rw [e]; linarith [mul_nonneg (sub_nonneg.2 c) (by linarith : 0 ≤ 1 - B)]
    · rw [e]; exact pow_le_pow_left₀ B0.le c 2
  have t1 := scalar_one A0 B0 B1 q0 q1 g0 g1 hg hC hk ((sq_nonneg B).trans kB)
  have t2 := scalar_two B0 Bq (by linarith) C0 kB t1
  refine le_of_mul_le_mul_left (a := q) ?_ q0
  linarith [mul_nonneg (sub_nonneg.2 jq) (sub_nonneg.2 t2), mul_nonneg j0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg j0 (sub_nonneg.2 mB)) q0.le]

/-! ## The letters -/

/-- A lower bound for `K`, without denominators. -/
private theorem sixteen {d x y s J U c₀ K : ℝ} (x0 : 0 < x) (x1 : x < 1) (y1 : y < 1) (X0 : 0 < x + y - 1) (s0 : 0 < s) (dx : 1 - x ≤ d) (dy : 1 - y ≤ d) (hc : c₀ * (d + (x + y - 1)) = d) (J0 : 0 ≤ J) (JU : J < U)
    (hU : y * U ≤ y * (x - c₀ * (1 + J)) - (x + y - 1) * (x - s)) (sx : s < x) (hK : K = d * (1 + J) - (1 - x) * x) :
    (1 - y) * s * U < (x ^ 2 - (1 - y) * U) * ((s - (1 - y) - J) * U + K) := by
  have U0 := J0.trans_lt JU
  have y0 : 0 < y := by linarith
  have a0 := sub_pos.2 x1
  have b0 := sub_pos.2 y1
  have d0 := a0.trans_le dx
  obtain ⟨A, hA⟩ : ∃ A, 1 - x = A * x := ⟨(1 - x) / x, by field_simp⟩
  obtain ⟨B, hB⟩ : ∃ B, 1 - y = B * x := ⟨(1 - y) / x, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q, U = q * x := ⟨U / x, by field_simp⟩
  obtain ⟨j, hj⟩ : ∃ j, J = j * x := ⟨J / x, by field_simp⟩
  have A0 : 0 < A := pos_of_mul_pos_left (hA ▸ a0) x0.le
  have B0 : 0 < B := pos_of_mul_pos_left (hB ▸ b0) x0.le
  have q0 : 0 < q := pos_of_mul_pos_left (hq ▸ U0) x0.le
  have j0 : 0 ≤ j := nonneg_of_mul_nonneg_left (hj ▸ J0) x0
  have xA : x * (1 + A) = 1 := by linarith
  have B1 : B < 1 := by refine lt_of_mul_lt_mul_right (a := x) ?_ x0.le; linarith
  -- `c₀`
  have T0 : 0 < d + (x + y - 1) := by linarith
  have cB : B ≤ c₀ := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ T0
    rw [hc]
    refine le_of_mul_le_mul_right (a := x) ?_ x0
    have : B * (d + (x + y - 1)) * x = (1 - y) * (d + (x + y - 1)) := by rw [hB]; ring
    rw [this]
    linarith [mul_nonneg X0.le (sub_nonneg.2 dy)]
  have c0 := B0.trans_le cB
  have cy : 1 - x ≤ c₀ * y := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ T0
    have : c₀ * y * (d + (x + y - 1)) = d * y := by linear_combination y * hc
    rw [this]
    linarith [mul_nonneg X0.le (sub_nonneg.2 dx)]
  -- `q`
  have q1 : q ≤ 1 - B * (1 + A) := by
    have i1 : U ≤ x - c₀ * (1 + J) := by
      refine le_of_mul_le_mul_left (a := y) ?_ y0
      linarith [mul_pos X0 (sub_pos.2 sx)]
    have i2 : U ≤ x - B := by linarith [mul_nonneg c0.le J0]
    refine le_of_mul_le_mul_right (a := x) ?_ x0
    have : (1 - B * (1 + A)) * x = x - B * (x * (1 + A)) := by ring
    rw [this, xA]; linarith
  have q2 : q ≤ 1 - B := by linarith [mul_pos B0 A0]
  have β1 : B * (1 + A) < 1 := by linarith
  have den : 1 - B * (1 - B * (1 + A)) ≤ 1 - B * q := by linarith [mul_le_mul_of_nonneg_left q1 B0.le]
  have den0 : 0 < 1 - B * q := by linarith [mul_pos B0 (mul_pos B0 (by linarith : 0 < 1 + A))]
  obtain ⟨g, hg'⟩ : ∃ g, g = 1 - B * (1 + A) / (1 - B * q) := ⟨_, rfl⟩
  have hg : g * (1 - B * q) = 1 - B * q - B * (1 + A) := by rw [hg']; field_simp
  have g0 : 0 < g := by
    refine pos_of_mul_pos_left (b := 1 - B * q) ?_ den0.le
    rw [hg]; linarith [mul_pos (sub_pos.2 β1) (sub_pos.2 B1)]
  have g1 : g ≤ 1 := by rw [hg']; linarith [div_pos (mul_pos B0 (by linarith : 0 < 1 + A)) den0]
  -- the lower bound for `s`
  have sc : y * (U + B * J) < (x + y - 1) * s := by
    have i1 : y * (U + c₀ * J) < (x + y - 1) * s := by linarith [mul_pos a0 a0]
    linarith [mul_nonneg (mul_nonneg y0.le (sub_nonneg.2 cB)) J0]
  obtain ⟨C, hC'⟩ : ∃ C, C = g * (1 + A - B) / (1 - B) := ⟨_, rfl⟩
  have hC : C * (1 - B) = g * (1 + A - B) := by rw [hC']; field_simp [(sub_pos.2 B1).ne']
  have sC : C * (U + B * J) < g * s := by
    refine lt_of_mul_lt_mul_left (a := x * (1 - B)) ?_ (mul_pos x0 (sub_pos.2 B1)).le
    have e1 : x + y - 1 = x * (1 - B) := by linarith
    have e2 : y = x * (1 + A - B) := by linarith
    rw [e1] at sc
    have e3 : x * (1 - B) * (C * (U + B * J)) = g * (y * (U + B * J)) := by
      have : x * (1 - B) * (C * (U + B * J)) = x * (C * (1 - B)) * (U + B * J) := by ring
      rw [this, hC, e2]; ring
    rw [e3]
    linarith [mul_lt_mul_of_pos_left sc g0]
  -- the claim for `g`
  suffices k : (1 - y + J) * U < g * s * U + K by
    have e1 : (x ^ 2 - (1 - y) * U) = x ^ 2 * (1 - B * q) := by rw [hB, hq]; ring
    have e2 : (1 - y) * s * U = x ^ 2 * (1 - B * q) * ((1 - g) * s * U) := by
      have : x ^ 2 * (1 - B * q) * ((1 - g) * s * U) = x ^ 2 * ((1 - B * q) - g * (1 - B * q)) * s * U := by ring
      rw [this, hg, hB]
      have : x ^ 2 * (1 - B * q - (1 - B * q - B * (1 + A))) * s * U = B * x * (x * (1 + A)) * s * U := by ring
      rw [this, xA]; ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left (by linarith) (mul_pos (pow_pos x0 2) den0)
  have gs := mul_pos (mul_pos g0 s0) U0
  have fin : ∀ M k m, M = m * x → B ≤ m → M - (1 - x) * x = k * x ^ 2 → M ≤ d → (A ≤ B ∧ k = B * (1 + A) - A ∨ B ≤ A ∧ k = A ^ 2) → M < U → (1 - y + J) * U < g * s * U + K := by
    intro M k m hM mB hk Md hk' c
    have mq : m < q := by refine lt_of_mul_lt_mul_right (a := x) ?_ x0.le; linarith
    have jq : j ≤ q := by refine le_of_mul_le_mul_right (a := x) ?_ x0; linarith
    have := scalar_all A0.le B0 (by linarith) (by linarith) q2 g0 g1 hg hC hk' mB j0 jq
    have i1 := mul_le_mul_of_nonneg_right this (sq_nonneg x)
    have e1 : (B + j) * q * x ^ 2 = (1 - y + J) * U := by rw [hB, hj, hq]; ring
    have e2 : (C * (q + B * j) * q + k + m * j) * x ^ 2 = C * (U + B * J) * U + (M - (1 - x) * x) + M * J := by rw [hk, hM, hj, hq]; ring
    rw [e1, e2] at i1
    have i2 := mul_lt_mul_of_pos_right sC U0
    have i3 := mul_le_mul_of_nonneg_right Md (by linarith : 0 ≤ 1 + J)
    linarith
  rcases le_total (1 - x) (1 - y) with ab | ab
  · rcases le_or_gt U (1 - y) with c | c
    · have i1 := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1 - y + J)
      have i2 := mul_le_mul_of_nonneg_right dy (by linarith : 0 ≤ 1 + J)
      linarith [mul_nonneg (sub_nonneg.2 ab) X0.le]
    · refine fin (1 - y) (B * (1 + A) - A) B hB le_rfl ?_ dy (.inl ⟨?_, rfl⟩) c
      · have : (B * (1 + A) - A) * x ^ 2 = B * x * (x * (1 + A)) - A * x * x := by ring
        rw [this, xA, ← hA, ← hB]; ring
      · refine le_of_mul_le_mul_right (a := x) ?_ x0; linarith
  · rcases le_or_gt U (1 - x) with c | c
    · have i1 := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1 - y + J)
      have i2 := mul_le_mul_of_nonneg_right dx (by linarith : 0 ≤ 1 + J)
      linarith [mul_nonneg (sub_nonneg.2 ab) a0.le]
    · have BA : B ≤ A := by refine le_of_mul_le_mul_right (a := x) ?_ x0; linarith
      refine fin (1 - x) (A ^ 2) A hA BA ?_ dx (.inr ⟨BA, rfl⟩) c
      have : A ^ 2 * x ^ 2 = (A * x) * (A * x) := by ring
      rw [this, ← hA]; ring

/-- If the first product is not positive, then `T / k` has a lower bound. -/
private theorem thirteen {a b d x E l W T k : ℝ} (hx : x = 1 - a) (b0 : 0 < b) (bd : b ≤ d) (E0 : 0 < E) (l0 : 0 < l) (W0 : 0 < W) (T0 : 0 < T) (k0 : 0 < k)
    (h1 : W - a * E ≤ T * l) (h2 : l * (x ^ 2 + W * (d - b)) ≤ b * (W + x * E)) (h3 : E * (a + k) ≤ W) : x ^ 2 * k ≤ b * T * (1 + k) := by
  have i1 : x ^ 2 * (W - a * E) ≤ b * T * (W + x * E) := by
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x), mul_le_mul_of_nonneg_left h2 T0.le, mul_nonneg T0.le (mul_nonneg l0.le (mul_nonneg W0.le (sub_nonneg.2 bd)))]
  by_contra! c
  have bT := mul_pos b0 T0
  have i2 : b * T < x ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := 1 + k) ?_ (by linarith)
    linarith [sq_nonneg x]
  have i3 := mul_lt_mul_of_pos_right c E0
  have i4 := mul_le_mul_of_nonneg_right i2.le (sub_nonneg.2 h3)
  rw [hx] at *
  linarith

/-- The upper bound for `T / k`, without denominators. -/
private theorem fifteen {x b s R K T U k : ℝ} (b0 : 0 < b) (s0 : 0 < s) (R0 : 0 < R) (K0 : 0 < K) (T0 : 0 < T) (TU : T ≤ U)
    (h : x ^ 2 * k ≤ b * T * (1 + k)) (hk : K + R * T ≤ s * k) : (x ^ 2 - b * U) * (R * U + K) ≤ b * s * U := by
  have U0 := T0.trans_le TU
  have N0 : 0 < R * U + K := add_pos (mul_pos R0 U0) K0
  have r0 := (mul_pos (mul_pos b0 s0) U0).le
  rcases le_or_gt (x ^ 2 - b * U) 0 with c | c
  · exact (mul_nonpos_of_nonpos_of_nonneg c N0.le).trans r0
  have c' : x ^ 2 - b * U ≤ x ^ 2 - b * T := by linarith [mul_le_mul_of_nonneg_left TU b0.le]
  have i1 : (x ^ 2 - b * T) * (K + R * T) ≤ s * (b * T) := by
    have := mul_le_mul_of_nonneg_left hk (c.le.trans c')
    have := mul_le_mul_of_nonneg_left h s0.le
    linarith
  refine le_of_mul_le_mul_left (a := T) ?_ T0
  have i2 := mul_le_mul_of_nonneg_right c' (mul_pos T0 N0).le
  have i3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left TU K0.le) (c.le.trans c')
  have i4 := mul_le_mul_of_nonneg_left i1 U0.le
  linarith

variable {d x y p e z r s h w t : ℝ}

/-- **The first product is positive**, if the bound for `b k i` by `b k j` holds. This is the hypothesis `ii`. Why: a failure gives two bounds for the quotient of `t y - w d` that contradict each other. -/
theorem branch_two (H : Hyp d x y p e z r s h w t) (ii : x * (x * (1 - z) - (1 - y) * e) ≤ w * d * (p * (1 - y) - d * (1 - z))) :
    0 < w * p * d - e * (1 - x) - t * (1 - z) * y := by
  by_contra! E1
  obtain ⟨α, F, M⟩ := H.mid
  have d0 := H.d_pos
  have h0 := H.h_pos
  have y0 := h0.trans H.hy
  have x0 := H.x_pos
  have a0 := sub_pos.2 H.x_lt
  have b0 := sub_pos.2 H.y_lt
  have L0 := sub_pos.2 H.z_lt
  have e0 : 0 < e := L0.trans_le H.eL
  have Y0 := H.Y_pos
  have Z0 := H.Z_pos
  have J0 : 0 ≤ s + h - 1 := by linarith [H.hv]
  have X0 : 0 < x + y - 1 := by linarith [H.J_lt]
  obtain ⟨V, hV⟩ : ∃ V, V = w * d := ⟨_, rfl⟩
  have V0 : 0 < V := hV ▸ mul_pos H.w_pos d0
  rw [← hV] at ii
  have S2 := H.S2
  rw [← hV] at S2
  obtain ⟨E, hE⟩ : ∃ E, e = E * (p - (1 - z)) := ⟨e / (p - (1 - z)), by field_simp⟩
  obtain ⟨l, hl⟩ : ∃ l, 1 - z = l * (p - (1 - z)) := ⟨(1 - z) / (p - (1 - z)), by field_simp⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, (V + d) * h = κ * (r - (1 - s)) := ⟨(V + d) * h / (r - (1 - s)), by field_simp⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t * y - V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, y * U = y * (F - (1 - x)) - (x + y - 1) * (x - s) := ⟨(y * (F - (1 - x)) - (x + y - 1) * (x - s)) / y, by field_simp⟩
  have E0 : 0 < E := pos_of_mul_pos_left (hE ▸ e0) Y0.le
  have l0 : 0 < l := pos_of_mul_pos_left (hl ▸ L0) Y0.le
  have κ0 : 0 < κ := pos_of_mul_pos_left (hκ ▸ mul_pos (add_pos V0 d0) h0) Z0.le
  have h1 : V - (1 - x) * E ≤ T * l := by
    refine le_of_mul_le_mul_right (a := p - (1 - z)) ?_ Y0
    have e1 : (V - (1 - x) * E) * (p - (1 - z)) = V * (p - (1 - z)) - (1 - x) * e := by rw [hE]; ring
    have e2 : T * l * (p - (1 - z)) = T * (1 - z) := by rw [mul_assoc, ← hl]
    rw [e1, e2, hT, hV]; linarith
  have h2 : l * (x ^ 2 + V * (d - (1 - y))) ≤ (1 - y) * (V + x * E) := by
    refine le_of_mul_le_mul_right (a := p - (1 - z)) ?_ Y0
    have e1 : l * (x ^ 2 + V * (d - (1 - y))) * (p - (1 - z)) = (1 - z) * (x ^ 2 + V * (d - (1 - y))) := by rw [mul_right_comm, ← hl]
    have e2 : (1 - y) * (V + x * E) * (p - (1 - z)) = (1 - y) * (V * (p - (1 - z)) + x * e) := by rw [hE]; ring
    rw [e1, e2]; linarith
  have h3 : E * ((1 - x) + (d - (1 - x) + κ)) ≤ V := by
    refine le_of_mul_le_mul_right (a := (r - (1 - s)) * (p - (1 - z))) ?_ (mul_pos Z0 Y0)
    have e1 : E * ((1 - x) + (d - (1 - x) + κ)) * ((r - (1 - s)) * (p - (1 - z))) = e * (d * (r - (1 - s)) + (V + d) * h) := by rw [hκ, hE]; ring
    have e2 := mul_le_mul_of_nonneg_left H.P10 d0.le
    rw [e1, hV]; linarith
  have k0 : 0 < d - (1 - x) + κ := by linarith [H.da]
  have T0 : 0 < T := pos_of_mul_pos_left ((by linarith [mul_pos E0 k0] : 0 < V - (1 - x) * E).trans_le h1) l0.le
  have t13 := thirteen (by ring) b0 H.db E0 l0 V0 T0 k0 h1 h2 h3
  have RT : (y - h) * T ≤ h * V + (1 - x) * (x - s) := by
    have := mul_nonneg V0.le (by linarith [H.r_lt, H.db] : 0 ≤ d + y - r)
    rw [hT]; linarith
  have TU : T ≤ U := by
    refine le_of_mul_le_mul_left (a := y) ?_ y0
    have := mul_le_mul_of_nonneg_left M.two y0.le
    rw [hU]
    have e1 : h * T = y * (t * h) - h * V := by rw [hT]; ring
    linarith
  have JU : s + h - 1 < U := by
    refine lt_of_mul_lt_mul_left (a := y) ?_ y0.le
    rw [hU]
    linarith [mul_pos a0 (sub_pos.2 H.sx), mul_lt_mul_of_pos_left M.hF y0]
  obtain ⟨K, hK⟩ : ∃ K, K = d * (1 + (s + h - 1)) - (1 - x) * x := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; linarith [mul_nonneg d0.le J0, mul_pos a0 a0, H.da]
  have hk : K + (y - h) * T ≤ s * (d - (1 - x) + κ) := by
    have := mul_nonneg κ0.le (by linarith [H.r_lt] : 0 ≤ s - (r - (1 - s)))
    rw [hK]; linarith
  have t15 := fifteen b0 H.s_pos (sub_pos.2 H.hy) K0 T0 TU t13 hk
  have A0 : 0 < d + (x + y - 1) := by linarith
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ * (d + (x + y - 1)) = d := ⟨d / (d + (x + y - 1)), by field_simp⟩
  have hF : F ≤ 1 - c₀ * (1 + (s + h - 1)) := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ A0
    have : (1 - c₀ * (1 + (s + h - 1))) * (d + (x + y - 1)) = d + (x + y - 1) - (c₀ * (d + (x + y - 1))) * (1 + (s + h - 1)) := by ring
    rw [this, hc, M.F1]
    linarith [mul_nonneg X0.le (sub_nonneg.2 H.r_lt)]
  have t16 := sixteen x0 H.x_lt H.y_lt X0 H.s_pos H.da H.db hc J0 JU (by rw [hU]; linarith [mul_le_mul_of_nonneg_left hF y0.le]) H.sx hK
  have e1 : s - (1 - y) - (s + h - 1) = y - h := by ring
  rw [e1] at t16
  linarith

/-- An instance of the hypotheses of `branch_two`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧ x * (x * (1 - z) - (1 - y) * e) ≤ w * d * (p * (1 - y) - d * (1 - z)) := by
  refine ⟨13 / 100, 89 / 100, 89 / 100, 47 / 50, 23 / 50, 49 / 50, 49 / 50, 4 / 5, 1 / 5, 1393 / 100, 243 / 100, by constructor <;> norm_num, by norm_num⟩

end MinimalityExtra.NonpositiveProduct.Numbers
