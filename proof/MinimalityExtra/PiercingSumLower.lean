module

public import MinimalityExtra.PiercingSumGuards

/-!
# A slide for small sums of the piercing numbers: the inequalities

The numbers `c`, `W`, `al` are as in `MinimalityExtra.PiercingSumGuards`. Suppose that `∑ c ≤ 2 / 5`, that `0 < al i j ≤ c i`, and that each positive guard gives its inequality `view`. Take the order `W k ≤ W j ≤ W i`. Then the slide of two sides with `r = 11 / 20` succeeds (`exists_slide`).

- `guard_ge`: a lower bound for a guard. `guard_long`: the guard `i j k` holds if `W j` is the largest.
- `bounds_first`: from the views `j i k` and `k i j`. `bounds_second`: from the view `i j k`. `bounds_third`: from the view `i k j`. Each step gives the guard for the next one.
- `slide_small`: the four conditions of the slide.
-/

@[expose] public section

namespace MinimalityExtra.PiercingSum

/-- A lower bound for a guard, with `π = p / (1 - p)` and `ξ = x / (1 + x)`. -/
theorem guard_ge {x p z e A B π ξ W₀ W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 < p) (z0 : 0 < z) (e0 : 0 < e) (A0 : 0 < A) (B0 : 0 < B) (Ax : A ≤ x) (ep : e ≤ p) (S : x + p ≤ 2 / 5) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (hπ : π * (1 - p) = p) (hξ : ξ * (1 + x) = x) (zx : z ≤ x) :
    (1 - x + z + A) * (1 - p + e + B) * (W₁ * (1 - x + z) * (1 - x - π) - W₀ * ξ - W₂ * z * π) ≤
      W₀ * x * ((1 - p + e + B) * x - (1 - x + z + A) * (1 - p + e)) + W₁ * (1 - x + z) * ((1 - p + e + B) * (1 - x + z) - (1 - x + z + A) * p) - W₂ * z * ((1 - x + A) * e - z * (1 - p + B)) := by
  have π0 : 0 < π := pos_of_mul_pos_left (hπ.symm ▸ hp) (by linarith)
  have ξ0 : 0 < ξ := pos_of_mul_pos_left (hξ.symm ▸ hx) (by linarith)
  have a0 : 0 < 1 - x + z := by linarith
  have ri : 0 < 1 - x + z + A := by linarith
  have rj : 0 < 1 - p + e + B := by linarith
  have k0 : 0 ≤ x * ((1 - p + e + B) * x - (1 - x + z + A) * (1 - p + e)) + (1 - x + z + A) * (1 - p + e + B) * ξ := by
    have h3 := mul_nonneg hx.le (mul_pos ri B0).le
    have h4 : 0 ≤ x * x + ξ * (1 - x + z + A) - x * (1 - x + z + A) := by
      have h2 := mul_nonneg (mul_pos ξ0 hx).le (by linarith : 0 ≤ (1 + x) - (1 - x + z + A))
      linarith [congrArg (x * ·) hξ, congrArg ((1 - x + z + A) * ·) hξ]
    linarith [mul_nonneg rj.le h4]
  have k1 : 0 ≤ (1 - p + e + B) * (1 - x + z) - (1 - x + z + A) * p - (1 - x + z + A) * (1 - p + e + B) * (1 - x - π) := by
    have h1 : 0 ≤ (1 - x + z) - (1 - x + z + A) * (1 - x) := by nlinarith [mul_nonneg hx.le z0.le, mul_nonneg (sub_nonneg.2 Ax) (by linarith : 0 ≤ 1 - x)]
    have h2 : 0 ≤ (1 - p + e + B) * π - p := by linarith [mul_nonneg π0.le (by linarith : 0 ≤ e + B)]
    linarith [mul_nonneg rj.le h1, mul_nonneg ri.le h2]
  have k2 : 0 ≤ (1 - x + z + A) * (1 - p + e + B) * π - ((1 - x + A) * e - z * (1 - p + B)) := by
    have h2 : 0 ≤ (1 - p + e + B) * π - e := by linarith [mul_nonneg π0.le (by linarith : 0 ≤ e + B)]
    linarith [mul_nonneg ri.le h2, mul_pos z0 rj]
  linarith [mul_nonneg w0.le k0, mul_nonneg (mul_pos w1 a0).le k1, mul_nonneg (mul_pos w2 z0).le k2]

theorem frac_le {p π y : ℝ} (hp : 0 ≤ p) (hy : p ≤ y) (h2 : y ≤ 2 / 5) (hπ : π * (1 - p) = p) : π ≤ y + y ^ 2 * (5 / 3) := by
  have : π ≤ p + p ^ 2 * (5 / 3) := by
    refine le_of_mul_le_mul_right (a := 1 - p) ?_ (by linarith)
    nlinarith [mul_nonneg (sq_nonneg p) (by linarith : 0 ≤ 2 / 5 - p)]
  nlinarith

theorem root_le {x ξ : ℝ} (hx : 0 ≤ x) (h2 : x ≤ 2 / 5) (hξ : ξ * (1 + x) = x) : ξ ≤ x - x ^ 2 * (5 / 7) := by
  refine le_of_mul_le_mul_right (a := 1 + x) ?_ (by linarith)
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 2 / 5 - x)]

/-- The case of a longest middle edge. -/
theorem guard_long {x p z e A B W₀ W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 < p) (z0 : 0 < z) (e0 : 0 < e) (A0 : 0 < A) (B0 : 0 < B) (Ax : A ≤ x) (ep : e ≤ p) (zx : z ≤ x) (S : x + p ≤ 2 / 5) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (l0 : W₀ ≤ W₁) (l2 : W₂ ≤ W₁) :
    0 < W₀ * x * ((1 - p + e + B) * x - (1 - x + z + A) * (1 - p + e)) + W₁ * (1 - x + z) * ((1 - p + e + B) * (1 - x + z) - (1 - x + z + A) * p) - W₂ * z * ((1 - x + A) * e - z * (1 - p + B)) := by
  obtain ⟨π, hπ⟩ : ∃ π, π * (1 - p) = p := ⟨p / (1 - p), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ * (1 + x) = x := ⟨x / (1 + x), div_mul_cancel₀ _ (by linarith)⟩
  refine lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by linarith)) ?_) (guard_ge hx hp z0 e0 A0 B0 Ax ep S w0 w1 w2 hπ hξ zx)
  have π0 : 0 < π := pos_of_mul_pos_left (hπ.symm ▸ hp) (by linarith)
  have ξ0 : 0 < ξ := pos_of_mul_pos_left (hξ.symm ▸ hx) (by linarith)
  have b1 := frac_le hp.le (by linarith : p ≤ 2 / 5 - x) (by linarith) hπ
  have b2 := root_le hx.le (by linarith) hξ
  have κ : 0 < 1 - x - π := by nlinarith
  have k : 0 < (1 - x) ^ 2 - ξ - π := by nlinarith
  have k' := mul_pos w1 k
  linarith [mul_nonneg w1.le (mul_pos z0 κ).le, mul_nonneg (sub_nonneg.2 l0) ξ0.le, mul_nonneg (sub_nonneg.2 l2) (mul_pos z0 π0).le, mul_nonneg w1.le (mul_nonneg (sub_nonneg.2 zx) π0.le)]

/-- The guards for the longest edge. The second edge has the squared length `W₁`, where `M ≤ W₁ ≤ 1`, and `u = W₀ * x`. -/
theorem guard_first {x p z e A B W₀ W₁ W₂ M v : ℝ} (hx : 0 < x) (hp : 0 < p) (z0 : 0 < z) (e0 : 0 < e) (A0 : 0 < A) (B0 : 0 < B) (Ax : A ≤ x) (ep : e ≤ p) (zx : z ≤ x) (S : x + p ≤ 2 / 5) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (l1 : W₁ ≤ 1) (l2 : W₂ ≤ 1) (hM : M ≤ W₁) (hv : W₀ * x ≤ v * (1 + x)) (h : ∀ π, π * (1 - p) = p → 0 < 1 - x - π ∧ 0 < M * (1 - x) ^ 2 - v - π) :
    0 < W₀ * x * ((1 - p + e + B) * x - (1 - x + z + A) * (1 - p + e)) + W₁ * (1 - x + z) * ((1 - p + e + B) * (1 - x + z) - (1 - x + z + A) * p) - W₂ * z * ((1 - x + A) * e - z * (1 - p + B)) := by
  obtain ⟨π, hπ⟩ : ∃ π, π * (1 - p) = p := ⟨p / (1 - p), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ * (1 + x) = x := ⟨x / (1 + x), div_mul_cancel₀ _ (by linarith)⟩
  refine lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by linarith)) ?_) (guard_ge hx hp z0 e0 A0 B0 Ax ep S w0 w1 w2 hπ hξ zx)
  have π0 : 0 < π := pos_of_mul_pos_left (hπ.symm ▸ hp) (by linarith)
  obtain ⟨κ, k⟩ := h π hπ
  have v1 : W₀ * ξ ≤ v := by
    refine le_of_mul_le_mul_right (a := 1 + x) ?_ (by linarith)
    rw [mul_assoc, hξ]; exact hv
  linarith [mul_nonneg w1.le (mul_pos z0 κ).le, mul_nonneg (sub_nonneg.2 hM) (sq_nonneg (1 - x)), mul_nonneg (mul_nonneg (sub_nonneg.2 l1) (by linarith : 0 ≤ 1 - x)) π0.le, mul_nonneg (sub_nonneg.2 l2) (mul_pos z0 π0).le, mul_nonneg (sub_nonneg.2 zx) π0.le]

/-- The first bounds. The numbers are `p = c i`, `q = c j`, `s = c k`, `w = W i / W j`, `m = W k / W j`. -/
theorem bounds_first {p q s w m e E A z : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (S : p + q + s ≤ 2 / 5) (hw : 1 ≤ w) (m0 : 0 < m) (m1 : m ≤ 1) (e0 : 0 < e) (eq : e ≤ q) (E0 : 0 < E) (Es : E ≤ s) (Ap : A ≤ p) (zp : z ≤ p)
    (h8 : 0 ≤ m * e * (1 - p + A) + q * A - w * p * (1 - q + e)) (h9 : 0 ≤ E * (1 - p + z) + m * s * z - w * p * (1 - s + E)) :
    w * p ≤ q * (m + p) ∧ w * p ≤ s * (1 + p) ∧ p * (1 - 2 * q) ≤ e ∧ p ≤ 147 / 1000 ∧ w * p ≤ 1 / 5 := by
  have up : p ≤ w * p := by nlinarith
  have a8 : w * p * (1 - q) - p * q ≤ e * (m - w * p) := by linarith [mul_nonneg (add_pos (mul_pos m0 e0) hq).le (sub_nonneg.2 Ap)]
  have a9 : w * p * (1 - s) - m * s * p ≤ E * (1 - w * p) := by linarith [mul_nonneg (add_pos E0 (mul_pos m0 hs)).le (sub_nonneg.2 zp)]
  have r8 : p * (1 - 2 * q) ≤ w * p * (1 - q) - p * q := by linarith [mul_nonneg (sub_nonneg.2 up) (by linarith : 0 ≤ 1 - q)]
  have r8' : 0 < p * (1 - 2 * q) := mul_pos hp (by linarith)
  have r9 : 0 < w * p * (1 - s) - m * s * p := by
    linarith [mul_nonneg (sub_nonneg.2 up) (by linarith : 0 ≤ 1 - s), mul_nonneg (sub_nonneg.2 m1) (mul_pos hs hp).le, mul_pos hp (by linarith : 0 < 1 - 2 * s)]
  have mu : 0 < m - w * p := pos_of_mul_pos_right (by linarith) e0.le
  have u1 : 0 < 1 - w * p := pos_of_mul_pos_right (by linarith) E0.le
  have b1 : w * p ≤ q * (m + p) := by linarith [mul_nonneg (sub_nonneg.2 eq) mu.le]
  have b2 : w * p ≤ s * (1 + p) := by linarith [mul_nonneg (sub_nonneg.2 Es) u1.le, mul_nonneg (sub_nonneg.2 m1) (mul_pos hs hp).le]
  have b1' : w * p ≤ q * (1 + p) := by linarith [mul_nonneg hq.le (sub_nonneg.2 m1)]
  have b3 : 2 * (w * p) ≤ (2 / 5 - p) * (1 + p) := by linarith [mul_nonneg (by linarith : 0 ≤ 2 / 5 - p - q - s) (by linarith : 0 ≤ 1 + p)]
  refine ⟨b1, b2, ?_, ?_, by nlinarith⟩
  · linarith [mul_nonneg e0.le (by nlinarith : 0 ≤ 1 - (m - w * p))]
  · by_contra! h; nlinarith

/-- The second bounds. -/
theorem bounds_second {p q s w m z B : ℝ} (hp : 0 < p) (hq : 0 < q) (S : p + q + s ≤ 2 / 5) (hw : 1 ≤ w) (m0 : 0 < m) (m1 : m ≤ 1) (z0 : 0 < z) (zp : z ≤ p) (Bq : B ≤ q)
    (b1 : w * p ≤ q * (m + p)) (b2 : w * p ≤ s * (1 + p)) (p1 : p ≤ 147 / 1000) (u1 : w * p ≤ 1 / 5) (h4 : 0 ≤ m * z * (1 - q + B) + w * p * B - q * (1 - p + z)) :
    q ≤ 161 / 1000 ∧ 4 / 5 ≤ m ∧ q * (1 - p - w * p) ≤ z * (m - q) := by
  have up : p ≤ w * p := by nlinarith
  have a : q * (1 - p - w * p) ≤ z * (m - q) := by linarith [mul_nonneg (add_pos (mul_pos m0 z0) (mul_pos (by linarith : 0 < w) hp)).le (sub_nonneg.2 Bq)]
  have mq : 0 < m - q := pos_of_mul_pos_right ((mul_pos hq (by linarith)).trans_le a) z0.le
  have b : q * (1 - w * p) ≤ m * p := by linarith [mul_nonneg (sub_nonneg.2 zp) mq.le]
  have q1 : q ≤ 161 / 1000 := by
    have c1 : 4 / 5 * q ≤ p := by linarith [mul_nonneg hq.le (sub_nonneg.2 u1), mul_nonneg (sub_nonneg.2 m1) hp.le]
    have s0 : 0 < s := pos_of_mul_pos_left ((mul_pos (by linarith : 0 < w) hp).trans_le b2) (by linarith)
    have c2 : p ≤ s * (1147 / 1000) := by linarith [mul_nonneg s0.le (sub_nonneg.2 p1)]
    linarith
  refine ⟨q1, ?_, a⟩
  have c : p * (w - q) ≤ m * q := by linarith
  have d : (1 - w * p) * (w - q) ≤ m ^ 2 := by
    have := mul_le_mul b c (mul_nonneg hp.le (by linarith)) (mul_pos m0 hp).le
    refine le_of_mul_le_mul_left ?_ (mul_pos hp hq)
    linarith
  have d' : 4 / 5 * (839 / 1000) ≤ (1 - w * p) * (w - q) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  by_contra! h
  nlinarith

/-- The excess of the altitude. -/
theorem bounds_third {p s w m A C : ℝ} (hp : 0 < p) (hw : 1 ≤ w) (m0 : 4 / 5 ≤ m) (A0 : 0 < A) (Cs : C ≤ s)
    (b2 : w * p ≤ s * (1 + p)) (p1 : p ≤ 147 / 1000) (u1 : w * p ≤ 1 / 5) (h : 0 ≤ A * (1 - s + C) + w * p * C - m * s * (1 - p + A)) : p - A ≤ 79 / 1000 := by
  have up : p ≤ w * p := by nlinarith
  have a : s * (m * (1 - p) - w * p + A * m) ≤ A := by linarith [mul_nonneg (add_pos A0 (mul_pos (by linarith : 0 < w) hp)).le (sub_nonneg.2 Cs)]
  have M : 4824 / 10000 ≤ m * (1 - p) - w * p := by nlinarith [mul_nonneg (sub_nonneg.2 m0) (by linarith : 0 ≤ 1 - p)]
  have Am := mul_pos A0 (by linarith : 0 < m)
  have b : p * (4824 / 10000 + A * m) ≤ A * (1 + p) := by
    have c1 := mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ 1 + p)
    have c2 := mul_nonneg (by linarith : 0 ≤ s * (1 + p) - p) (by linarith : 0 ≤ m * (1 - p) - w * p + A * m)
    linarith [mul_nonneg hp.le (sub_nonneg.2 M)]
  have c : A * (1 + p - p * m) ≤ A * (10294 / 10000) := mul_le_mul_of_nonneg_left (by nlinarith) A0.le
  linarith

/-- The slide with `r = 11 / 20`. -/
theorem slide_small {p q w m z e A : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 1 ≤ w) (m0 : 0 < m) (m1 : m ≤ 1) (z0 : 0 < z) (zp : z ≤ p) (e0 : 0 < e) (eq : e ≤ q)
    (p1 : p ≤ 147 / 1000) (u1 : w * p ≤ 1 / 5) (q1 : q ≤ 161 / 1000) (hz : q * (1 - p - w * p) ≤ z * (m - q)) (he : p * (1 - 2 * q) ≤ e) (hK : p - A ≤ 79 / 1000) :
    z < 1 - p + z - 11 / 20 * w * p ∧ 11 / 20 * w * e < 11 / 20 * w * (1 - q + e) - q ∧ m * e * (1 - q + e + 11 / 20 * (q - e)) < (11 / 20 * w * (1 - q + e) - q) * (1 - q + e) ∧
      (p - A) * (1 - q + e + 11 / 20 * q) * ((1 - p + z - 11 / 20 * w * p) * e + (11 / 20 * w * (1 - q + e) - q) * z) <
        9 / 20 * z * ((11 / 20 * w * (1 - q + e) - q) * ((1 - p + z) * (1 - q + e) - p * q) + m * e * (e * (p + 11 / 20 * (1 - p + z)) - z * (1 - q + e + 11 / 20 * q))) := by
  have up : p ≤ w * p := by nlinarith
  have b0 : 839 / 1000 ≤ 1 - q + e := by linarith
  have t1 : 11 / 20 * (1 - q + e) - q ≤ 11 / 20 * w * (1 - q + e) - q := by linarith [mul_nonneg (sub_nonneg.2 hw) (by linarith : 0 ≤ 1 - q + e)]
  obtain ⟨M, hM⟩ : ∃ M, M = 11 / 20 * w * (1 - q + e) - q := ⟨_, rfl⟩
  rw [← hM] at t1 ⊢
  have M1 : e * (11 / 20 - q) ≤ q * M := by
    have := mul_nonneg (by linarith : 0 ≤ 11 / 20 - 31 / 20 * q) (sub_nonneg.2 eq)
    linarith [mul_le_mul_of_nonneg_left t1 hq.le]
  have M2 : 12 / 5 * e ≤ M := by linarith
  have M0 : 0 < M := by linarith
  have zz : q * (1 - p - w * p) ≤ z * (1 - q) := by linarith [mul_nonneg z0.le (sub_nonneg.2 m1)]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.2 hw) (by linarith : 0 ≤ 1 - q)]
  · have k : m * e * (1 - q + e + 11 / 20 * (q - e)) ≤ e * (111 / 100 * (1 - q + e)) := mul_le_mul (by linarith [mul_nonneg e0.le (sub_nonneg.2 m1)]) (by linarith) (by linarith) e0.le
    linarith [mul_le_mul_of_nonneg_right M2 (by linarith : 0 ≤ 1 - q + e), mul_pos e0 (by linarith : 0 < 1 - q + e)]
  · have N : (1 - p + z - 11 / 20 * w * p) * e ≤ 61 / 20 * (M * z) := by
      have n0 : (1 - p + z - 11 / 20 * w * p) * e ≤ (1 - 11 / 20 * p) * e := mul_le_mul_of_nonneg_right (by linarith) e0.le
      have n1 : (1 - 11 / 20 * p) * (1 - q) ≤ 61 / 20 * ((11 / 20 - q) * (1 - p - w * p)) := by
        have := mul_nonneg (by linarith : 0 ≤ 11 / 20 - q) (sub_nonneg.2 u1)
        nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 q1)]
      have n2 : e * (11 / 20 - q) * (q * (1 - p - w * p)) ≤ q * M * (z * (1 - q)) := mul_le_mul M1 zz (mul_nonneg hq.le (by linarith)) (mul_pos hq M0).le
      refine n0.trans (le_of_mul_le_mul_left ?_ (mul_pos hq (by linarith : 0 < 1 - q)))
      linarith [mul_le_mul_of_nonneg_left n1 (mul_pos e0 hq).le]
    have Mz := mul_pos M0 z0
    have Q1 : 1 - q + e + 11 / 20 * q ≤ 108855 / 100000 := by linarith
    have Q0 : 0 < 1 - q + e + 11 / 20 * q := by linarith
    have L : (p - A) * (1 - q + e + 11 / 20 * q) * ((1 - p + z - 11 / 20 * w * p) * e + M * z) ≤ 79 / 1000 * (108855 / 100000) * (81 / 20 * (M * z)) := by
      refine mul_le_mul (mul_le_mul hK Q1 Q0.le (by norm_num)) (by linarith) ?_ (by norm_num)
      exact add_nonneg (mul_nonneg (by linarith) e0.le) Mz.le
    have D1 : 873 / 1000 ≤ (1 - p + z) * (1 - q + e) - p * q := by
      have z1 : q * (1 - p - w * p) ≤ z := by linarith [mul_pos z0 hq]
      have d := mul_nonneg (by linarith : 0 ≤ p - z) (by linarith : 0 ≤ q - e)
      have d1 : q * (p + w * p) ≤ 161 / 1000 * (347 / 1000) := mul_le_mul q1 (by linarith) (by linarith) (by norm_num)
      have d2 : p * q ≤ 147 / 1000 * (161 / 1000) := mul_le_mul p1 q1 hq.le (by norm_num)
      linarith
    have F : m * e * (z * (1 - q + e + 11 / 20 * q) - e * (p + 11 / 20 * (1 - p + z))) ≤ 67 / 1000 * M := by
      have f1 : z * (1 - q + e + 11 / 20 * q) ≤ 147 / 1000 * (108855 / 100000) := mul_le_mul (by linarith) Q1 Q0.le (by norm_num)
      have f0 : 0 < e * (p + 11 / 20 * (1 - p + z)) := mul_pos e0 (by linarith)
      have me : m * e ≤ e := by linarith [mul_nonneg e0.le (sub_nonneg.2 m1)]
      have f2 : m * e * (z * (1 - q + e + 11 / 20 * q) - e * (p + 11 / 20 * (1 - p + z))) ≤ m * e * (147 / 1000 * (108855 / 100000)) := mul_le_mul_of_nonneg_left (by linarith) (mul_pos m0 e0).le
      have f3 : e * (389 / 1000) ≤ 161 / 1000 * M := by linarith [mul_nonneg e0.le (sub_nonneg.2 q1), mul_nonneg M0.le (sub_nonneg.2 q1)]
      linarith
    linarith [mul_nonneg z0.le (mul_nonneg M0.le (sub_nonneg.2 D1)), mul_nonneg z0.le (sub_nonneg.2 F)]

/-- The conditions of the slide for the numbers `c`, `W`, `al`, multiplied by the denominators. -/
structure Slide (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ) (r : ℝ) (i j k : Fin 3) : Prop where
  first : W j * al i k < W j * (1 - c i + al i k) - r * W i * c i
  second : r * W i * al j k < r * W i * (1 - c j + al j k) - W j * c j
  third : W k * al j k * (1 - c j + al j k + r * (c j - al j k)) < (r * W i * (1 - c j + al j k) - W j * c j) * (1 - c j + al j k)
  fourth : (c i - al i j) * (1 - c j + al j k + r * c j) * ((W j * (1 - c i + al i k) - r * W i * c i) * al j k + (r * W i * (1 - c j + al j k) - W j * c j) * al i k) <
    (1 - r) * al i k * ((r * W i * (1 - c j + al j k) - W j * c j) * ((1 - c i + al i k) * (1 - c j + al j k) - c i * c j) + W k * al j k * (al j k * (c i + r * (1 - c i + al i k)) - al i k * (1 - c j + al j k + r * c j)))

set_option maxHeartbeats 400000 in
/-- **Small sums.** The slide succeeds in the order of the lengths. -/
theorem exists_slide {c W : Fin 3 → ℝ} {al : Fin 3 → Fin 3 → ℝ} (hW : ∀ l, 0 < W l) (h0 : ∀ i j, i ≠ j → 0 < al i j) (h1 : ∀ i j, i ≠ j → al i j ≤ c i) (S : c 0 + c 1 + c 2 ≤ 2 / 5)
    (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < guard c W al i j k → 0 ≤ view c W al i j k) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l1 : W j ≤ W i) (l2 : W k ≤ W j) : Slide c W al (11 / 20) i j k := by
  have hj := hW j
  have hp := (h0 i j hij).trans_le (h1 i j hij)
  have hq := (h0 j i hij.symm).trans_le (h1 j i hij.symm)
  have hs := (h0 k i hik.symm).trans_le (h1 k i hik.symm)
  rw [← sum_order c hij hjk hik] at S
  obtain ⟨w, hw⟩ : ∃ w, W i = W j * w := ⟨W i / W j, by field_simp⟩
  obtain ⟨m, hm⟩ : ∃ m, W k = W j * m := ⟨W k / W j, by field_simp⟩
  have w1 : 1 ≤ w := by by_contra! h; nlinarith
  have m1 : m ≤ 1 := by by_contra! h; nlinarith
  have m0 : 0 < m := pos_of_mul_pos_right (hm ▸ hW k) hj.le
  have w0 : 0 < w := by linarith
  have ik := h0 i k hik
  have ij := h0 i j hij
  have jk := h0 j k hjk
  have ji := h0 j i hij.symm
  have ki := h0 k i hik.symm
  have kj := h0 k j hjk.symm
  have ik' := h1 i k hik
  have ij' := h1 i j hij
  have jk' := h1 j k hjk
  have ji' := h1 j i hij.symm
  have ki' := h1 k i hik.symm
  have kj' := h1 k j hjk.symm
  have S1 : c j + c i ≤ 2 / 5 := by linarith only [S, hs]
  have S2 : c k + c i ≤ 2 / 5 := by linarith only [S, hq]
  have S3 : c i + c j ≤ 2 / 5 := by linarith only [S, hs]
  have S4 : c i + c k ≤ 2 / 5 := by linarith only [S, hq]
  have v8 : 0 ≤ W j * (m * al j k * (1 - c i + al i j) + c j * al i j - w * c i * (1 - c j + al j k)) := by
    have g := guard_long hq hp jk ik ji ij ji' ik' jk' S1 one_pos w0 m0 w1 (m1.trans w1)
    exact (V j i k hij.symm hik hjk ((mul_pos hj g).trans_eq (by simp only [guard, hw, hm]; ring))).trans_eq (by simp only [view, hw, hm]; ring)
  have v9 : 0 ≤ W j * (al k j * (1 - c i + al i k) + m * c k * al i k - w * c i * (1 - c k + al k j)) := by
    have g := guard_long hs hp kj ij ki ik ki' ij' kj' S2 m0 w0 one_pos (m1.trans w1) w1
    exact (V k i j hik.symm hij hjk.symm ((mul_pos hj g).trans_eq (by simp only [guard, hw, hm]; ring))).trans_eq (by simp only [view, hw, hm]; ring)
  obtain ⟨b1, b2, b3, p1, u1⟩ := bounds_first hp hq hs S w1 m0 m1 jk jk' kj kj' ij' ik' (of_mul hj v8) (of_mul hj v9)
  clear v8 v9
  have v4 : 0 ≤ W j * (m * al i k * (1 - c j + al j i) + w * c i * al j i - c j * (1 - c i + al i k)) := by
    have g := guard_first (M := 1) (v := (2 / 5 - c i) / 2) hp hq ik jk ij ji ij' jk' ik' S3 w0 one_pos m0 le_rfl m1 le_rfl (by
        have h1 := mul_nonneg hq.le (sub_nonneg.2 m1)
        have h2 := mul_nonneg (sub_nonneg.2 S) (by linarith only [hp] : 0 ≤ 1 + c i)
        linarith only [h1, h2, b1, b2]) fun π hπ => by
      have := frac_le hq.le (by linarith only [S3] : c j ≤ 2 / 5 - c i) (by linarith only [hp]) hπ
      constructor <;> nlinarith only [this, hp, p1]
    exact (V i j k hij hjk hik ((mul_pos hj g).trans_eq (by simp only [guard, hw, hm]; ring))).trans_eq (by simp only [view, hw, hm]; ring)
  obtain ⟨q1, m2, b4⟩ := bounds_second hp hq S w1 m0 m1 ik ik' ji' b1 b2 p1 u1 (of_mul hj v4)
  clear v4
  have v5 : 0 ≤ W j * (al i j * (1 - c k + al k i) + w * c i * al k i - m * c k * (1 - c i + al i j)) := by
    have g := guard_first (M := 4 / 5) (v := c j) hp hs ij kj ik ki ik' kj' ij' S4 w0 m0 one_pos m1 le_rfl m2 (by
        have h1 := mul_nonneg hq.le (sub_nonneg.2 m1)
        linarith only [h1, b1]) fun π hπ => by
      have : π ≤ 5 / 3 * c k := by
        refine le_of_mul_le_mul_right (a := 1 - c k) ?_ (by linarith only [S4, hp])
        have := mul_nonneg hs.le (by linarith only [S4, hp] : 0 ≤ 2 / 5 - c k)
        linarith only [this, hπ]
      constructor <;> nlinarith only [this, sq_nonneg (c i), S, hp, hq, hs]
    exact (V i k j hik hjk.symm hij ((mul_pos hj g).trans_eq (by simp only [guard, hw, hm]; ring))).trans_eq (by simp only [view, hw, hm]; ring)
  have b5 := bounds_third hp w1 m2 ij ki' b2 p1 u1 (of_mul hj v5)
  obtain ⟨s1, s2, s3, s4⟩ := slide_small hp hq w1 m0 m1 ik ik' jk jk' p1 u1 q1 b4 b3 b5
  constructor
  · have := mul_lt_mul_of_pos_left s1 hj
    rw [hw]; linarith only [this]
  · have := mul_lt_mul_of_pos_left s2 hj
    rw [hw]; linarith only [this]
  · have := mul_lt_mul_of_pos_left s3 hj
    rw [hw, hm]; linarith only [this]
  · have := mul_lt_mul_of_pos_left s4 hj
    rw [hw, hm]; linarith only [this]

/-- All hypotheses of `exists_slide` can be satisfied. -/
example : ∃ (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ), (∀ l, 0 < W l) ∧ (∀ i j, i ≠ j → 0 < al i j) ∧ (∀ i j, i ≠ j → al i j ≤ c i) ∧ c 0 + c 1 + c 2 ≤ 2 / 5 ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < guard c W al i j k → 0 ≤ view c W al i j k :=
  ⟨fun _ => 1 / 10, fun _ => 1, fun _ _ => 1 / 10, fun _ => one_pos, fun _ _ _ => by norm_num, fun _ _ _ => le_rfl, by norm_num, fun _ _ _ _ _ _ _ => by norm_num [view]⟩

end MinimalityExtra.PiercingSum
