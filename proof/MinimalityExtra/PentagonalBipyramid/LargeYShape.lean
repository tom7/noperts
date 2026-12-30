module

public import MinimalityExtra.PentagonalBipyramid.FiveRows

/-!
# The rows for `1 ≤ y`: facts about the shape

Abbreviations: `a = 1 + beta`, `R = 1 + r`, `k = n / R`, `T = 1 + x`, `m = n + t`, `B = b - m`, `c = b - t`, `D = beta - n`, `F = D + beta r`, `e = D - y r`,
`d = n - v`, `s = t + v`, `W = d (1 - l)`, `u = beta + l`, `J = T B + n - x + y r`.

* `J_le`, `c_le`: `T J ≤ x a (1 + k)` and `c / a ≤ 1 + k ^ 2 / (4 (1 + k))`.
* `W_gt`: `(t - p v) u < W`.
* `apn_gt`, `x_lt`: `F < a p n` and `x R < n`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.BranchRows

/-! ## The bound for `b - t` -/

/-- The second row without its metric numbers. -/
theorem J_core {n y beta x r q sig l v J e F : ℝ} (y1 : 1 ≤ y) (x0 : 0 < x) (r0 : 0 ≤ r) (beta0 : 0 < beta) (J0 : 0 ≤ J)
    (q0 : 0 ≤ q) (l0 : 0 ≤ l) (sig0 : 0 ≤ sig) (v0 : 0 ≤ v) (vn : v < n) (e0 : 0 ≤ e)
    (r2 : J * (y * F + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l) ≤ x * (1 + beta) * (n - v) * (e - (q + beta * sig) + y * (q - sig))) :
    J * (y * F) ≤ x * (1 + beta) * n * (e + (y - 1) * q) := by
  have y0 : 0 < y := by linarith
  have h1 : 0 ≤ J * (v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l) :=
    mul_nonneg J0 (add_nonneg (mul_nonneg v0 (by linarith)) (mul_nonneg (add_nonneg (mul_nonneg y0.le (by linarith)) v0) l0))
  have xa : 0 ≤ x * (1 + beta) := mul_nonneg x0.le (by linarith)
  have h2 : 0 ≤ x * (1 + beta) * (n - v) * ((beta + y) * sig) := mul_nonneg (mul_nonneg xa (by linarith)) (mul_nonneg (by linarith) sig0)
  have h3 : 0 ≤ x * (1 + beta) * v * (e + (y - 1) * q) := mul_nonneg (mul_nonneg xa v0) (add_nonneg e0 (mul_nonneg (by linarith) q0))
  linarith

/-- `T J R ≤ x a (R + n)`. -/
theorem J_le {n y beta x r q J e F R : ℝ} (n0 : 0 < n) (y1 : 1 ≤ y) (x0 : 0 < x) (beta0 : 0 < beta) (R0 : 0 < R) (r0 : 0 ≤ r) (hR : R = 1 + r)
    (he : e = beta - n - y * r) (hF : F = beta - n + beta * r) (F0 : 0 < F) (e0 : 0 ≤ e) (xn : x * n ≤ y * R)
    (qe : (1 + x) * q ≤ e) (h : J * (y * F) ≤ x * (1 + beta) * n * (e + (y - 1) * q)) :
    (1 + x) * J * R ≤ x * (1 + beta) * (R + n) := by
  have y0 : 0 < y := by linarith
  have xa : 0 ≤ x * (1 + beta) := mul_nonneg x0.le (by linarith)
  have h1 : (1 + x) * (J * (y * F)) ≤ x * (1 + beta) * (n * (x + y)) * e := by
    have g1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + x by linarith)
    have g2 := mul_le_mul_of_nonneg_left qe (mul_nonneg (mul_nonneg xa n0.le) (show 0 ≤ y - 1 by linarith))
    linarith
  have h2 : n * (x + y) ≤ y * (R + n) := by linarith
  have h3 : e * R ≤ F := by
    have : 0 ≤ r * (n + y * R) := mul_nonneg r0 (add_nonneg n0.le (mul_nonneg y0.le R0.le))
    rw [he, hF]; subst hR; linarith
  refine le_of_mul_le_mul_right ?_ (mul_pos y0 F0)
  have g3 := mul_le_mul_of_nonneg_left h1 R0.le
  have g4 : x * (1 + beta) * (n * (x + y)) * (e * R) ≤ x * (1 + beta) * (y * (R + n)) * F :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 xa) h3 (mul_nonneg e0 R0.le) (mul_nonneg xa (mul_nonneg y0.le (by linarith)))
  linarith

/-- `c / a ≤ (n + 2 R) ^ 2 / (4 R (R + n))`, multiplied out. -/
theorem c_le {n y beta b x t r R J : ℝ} (n0 : 0 < n) (y0 : 0 ≤ y) (x0 : 0 < x) (nb : n ≤ beta) (R0 : 0 < R) (r0 : 0 ≤ r)
    (hJ : J = (1 + x) * (b - (n + t)) + (n - x + y * r)) (h : (1 + x) * J * R ≤ x * (1 + beta) * (R + n)) :
    (b - t) * (4 * R * (R + n)) ≤ (1 + beta) * (n + 2 * R) ^ 2 := by
  have T0 : 0 < 1 + x := by linarith
  have a0 : 0 < 1 + beta := by linarith
  have h1 : (1 + x) ^ 2 * (b - t) * R ≤ x * (1 + beta) * (R + n) + (1 + x) * R * x * (1 + beta) := by
    have g1 : 0 ≤ (1 + x) * R * x * (beta - n) := mul_nonneg (mul_nonneg (mul_nonneg T0.le R0.le) x0.le) (by linarith)
    have g2 : 0 ≤ (1 + x) * R * (y * r) := mul_nonneg (mul_nonneg T0.le R0.le) (mul_nonneg y0 r0)
    subst hJ
    linarith
  have h2 : 4 * (R + n) * x * ((1 + x) * R + (R + n)) ≤ (n + 2 * R) ^ 2 * (1 + x) ^ 2 := by
    linarith [sq_nonneg (n * x - (n + 2 * R))]
  refine le_of_mul_le_mul_right ?_ (pow_pos T0 2)
  have g3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (R + n) by linarith)
  have g4 := mul_le_mul_of_nonneg_left h2 a0.le
  linarith

/-- The same with the quotients. -/
theorem c_div {n beta b t R : ℝ} (n0 : 0 < n) (beta0 : 0 < beta) (R0 : 0 < R) (h : (b - t) * (4 * R * (R + n)) ≤ (1 + beta) * (n + 2 * R) ^ 2) :
    (b - t) / (1 + beta) ≤ 1 + (n / R) ^ 2 / (4 * (1 + n / R)) := by
  have e : 1 + (n / R) ^ 2 / (4 * (1 + n / R)) = (n + 2 * R) ^ 2 / (4 * R * (R + n)) := by
    have h1 : R + n ≠ 0 := by linarith
    have h2 : 1 + n / R = (R + n) / R := by field_simp
    rw [h2]; field_simp; ring
  rw [e, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
  linarith

/-- In `k` with `k R = n`. -/
theorem c_k {n beta b t R k : ℝ} (R0 : 0 < R) (hk : k * R = n) (h : (b - t) * (4 * R * (R + n)) ≤ (1 + beta) * (n + 2 * R) ^ 2) :
    (b - t) * (4 * (1 + k)) ≤ (1 + beta) * (4 * (1 + k) + k ^ 2) := by
  refine le_of_mul_le_mul_right ?_ (pow_pos R0 2)
  subst hk
  linarith

/-! ## The sixth row -/

/-- `p < 5 / 8`. -/
theorem p_lt {beta x p : ℝ} (beta0 : 0 < beta) (p0 : 0 < p) (px : p ≤ x) (pb : p * beta ≤ 1) (U : (1 + beta) * p * x ≤ beta - x) : p < 5 / 8 := by
  have h1 : p * (1 + (1 + beta) * p) ≤ beta := by
    have := mul_le_mul_of_nonneg_right px (show 0 ≤ 1 + (1 + beta) * p from by have := mul_pos (show 0 < 1 + beta by linarith) p0; linarith)
    linarith
  have h3 : 0 ≤ beta * (1 - p) - p := nonneg_of_mul_nonneg_left (show 0 ≤ (beta * (1 - p) - p) * (1 + p) by linarith) (by linarith)
  have h4 : 0 < 1 - p := pos_of_mul_pos_right (show 0 < beta * (1 - p) by linarith) beta0.le
  have h5 : p ^ 2 + p ≤ 1 := by
    have g1 := mul_le_mul_of_nonneg_right pb h4.le
    have g2 := mul_nonneg p0.le h3
    linarith
  by_contra! h
  have := mul_self_le_mul_self (show (0 : ℝ) ≤ 5 / 8 by norm_num) h
  linarith

/-- `(1 + p) (1 + p b) - p ≤ 849 / 160`. -/
theorem Z_le {beta b t p k : ℝ} (p0 : 0 < p) (p1 : p < 5 / 8) (pb : p * beta ≤ 1) (t1 : t ≤ 1) (k0 : 0 < k) (k7 : k ≤ 7) (kp : k * p ≤ 1)
    (hc : (b - t) * (4 * (1 + k)) ≤ (1 + beta) * (4 * (1 + k) + k ^ 2)) : (1 + p) * (1 + p * b) - p ≤ 849 / 160 := by
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = k ^ 2 / (4 * (1 + k)) := ⟨_, rfl⟩
  have k1 : 0 < 4 * (1 + k) := by linarith
  have e : mu * (4 * (1 + k)) = k ^ 2 := by rw [hmu, div_mul_cancel₀ _ k1.ne']
  have mu0 : 0 ≤ mu := hmu ▸ div_nonneg (sq_nonneg _) k1.le
  have h1 : b - t ≤ (1 + beta) * (1 + mu) := by
    refine le_of_mul_le_mul_right ?_ k1
    have : (1 + beta) * (1 + mu) * (4 * (1 + k)) = (1 + beta) * (4 * (1 + k) + mu * (4 * (1 + k))) := by ring
    rw [this, e]; exact hc
  have h2 : 1 + p * b ≤ (1 + p) * (2 + mu) := by
    have g1 := mul_le_mul_of_nonneg_left h1 p0.le
    have g2 := mul_le_mul_of_nonneg_right pb (show 0 ≤ 1 + mu by linarith)
    have g3 := mul_le_mul_of_nonneg_left t1 p0.le
    linarith
  have h3 : (1 + p) * (1 + p * b) ≤ (1 + p) * ((1 + p) * (2 + mu)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  rcases le_total p (1 / 7) with hp | hp
  · have m1 : mu ≤ 49 / 32 := by
      rw [hmu, div_le_iff₀ k1]
      have := mul_nonneg (show 0 ≤ 7 - k by linarith) (show 0 ≤ 8 * k + 7 by linarith)
      linarith
    have g1 : (1 + p) ^ 2 ≤ 64 / 49 := by
      have := mul_self_le_mul_self (show 0 ≤ 1 + p by linarith) (show 1 + p ≤ 8 / 7 by linarith)
      linarith
    have g2 : (1 + p) ^ 2 * (2 + mu) ≤ 64 / 49 * (2 + 49 / 32) := mul_le_mul g1 (by linarith) (by linarith) (by norm_num)
    linarith
  · have m1 : mu * (4 * p * (1 + p)) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ k1
      have g1 : k * p * (k * p) ≤ 1 * 1 := mul_le_mul kp kp (mul_pos k0 p0).le zero_le_one
      have g2 := mul_le_mul_of_nonneg_left kp k0.le
      have g3 : mu * (4 * p * (1 + p)) * (4 * (1 + k)) = 4 * p * (1 + p) * (mu * (4 * (1 + k))) := by ring
      rw [g3, e]; linarith
    have g4 : 0 ≤ (5 - 8 * p) * (40 * p ^ 2 + 85 * p - 8) := mul_nonneg (by linarith) (by have := sq_nonneg p; linarith)
    refine le_of_mul_le_mul_right ?_ (show 0 < 160 * p by linarith)
    have g5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 160 * p by linarith)
    have g6 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 40 * (1 + p) by linarith)
    linarith

/-- The quadratic step: `(1 + p) (1 + p b) - p` would be more than `3 + 2 √2`. -/
theorem no_quadratic {p L t s : ℝ} (p0 : 0 < p) (L0 : 0 < L) (s0 : 0 < s) (t0 : 0 < t) (Z : (1 + p) * L - p ≤ 849 / 160)
    (h : t ^ 2 * (1 + p) + p ^ 2 * L * s ^ 2 ≤ p * s * t * ((1 + p) * L - p - 1)) : False := by
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + p) * L - p - 1 := ⟨_, rfl⟩
  rw [← hK] at h
  have h1 : 0 < K := by
    have g1 : 0 < t ^ 2 * (1 + p) := mul_pos (pow_pos t0 2) (by linarith)
    have g2 : 0 < p ^ 2 * L * s ^ 2 := mul_pos (mul_pos (pow_pos p0 2) L0) (pow_pos s0 2)
    exact pos_of_mul_pos_right (show 0 < p * s * t * K by linarith) (mul_pos (mul_pos p0 s0) t0).le
  have h2 : 4 * ((1 + p) * L) ≤ K ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos p0 2) (pow_pos s0 2))
    have g1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * (1 + p) by linarith)
    have g2 := sq_nonneg (2 * (1 + p) * t - p * s * K)
    linarith
  have h3 : K ≤ 689 / 160 := by linarith
  have h4 := mul_nonneg h1.le (sub_nonneg.2 h3)
  linarith

/-- **`(t - p v) (beta + l) < W`**, from the sixth row. -/
theorem W_gt {n beta b t p v l R W : ℝ} (beta0 : 0 < beta) (t0 : 0 < t) (t1 : t < 1) (p0 : 0 < p) (b0 : 0 ≤ b) (R1 : 1 ≤ R) (v0 : 0 ≤ v) (l0 : 0 ≤ l)
    (H2 : t ≤ p * n) (Z : (1 + p) * (1 + p * b) - p ≤ 849 / 160)
    (S6 : t * (n + t) * ((R - p * v) * (beta + l) - W) ≤ (R - t) * (t + v) * ((1 + p * b) * W - (R + p * t) * (beta + l))) :
    (t - p * v) * (beta + l) < W := by
  by_contra! h
  have u0 : 0 < beta + l := by linarith
  have Rt : 0 < R - t := by linarith
  have s0 : 0 < t + v := by linarith
  have n0 : 0 < n := pos_of_mul_pos_right (t0.trans_le H2) p0.le
  have L0 : 0 < 1 + p * b := by have := mul_nonneg p0.le b0; linarith
  have h1 : t * (n + t) ≤ (t + v) * ((1 + p * b) * (t - p * v) - (R + p * t)) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos Rt u0)
    have g1 := mul_le_mul_of_nonneg_left h (mul_pos t0 (add_pos n0 t0)).le
    have g2 := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_pos Rt s0).le L0.le)
    linarith
  refine no_quadratic (p := p) (L := 1 + p * b) (t := t) (s := t + v) p0 L0 s0 t0 Z ?_
  have g1 := mul_le_mul_of_nonneg_left h1 p0.le
  have g2 := mul_le_mul_of_nonneg_left H2 t0.le
  have g3 := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) (mul_pos p0 s0).le
  linarith

/-- The sixth row gives `F (1 + θ) ≤ p c n`, for `θ` with `θ (beta + b) = k beta`. -/
theorem pcn_ge {n beta b t p v l r R F W k th : ℝ} (n0 : 0 < n) (nb : n < beta) (t0 : 0 < t) (t1 : t < 1) (p0 : 0 < p) (r0 : 0 ≤ r)
    (hR : R = 1 + r) (hF : F = beta - n + beta * r) (F0 : 0 < F) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l) (hW : W = (n - v) * (1 - l))
    (pb : p * beta ≤ 1) (ten : beta * v ≤ b * t) (c0 : 0 < b - t) (k0 : 0 < k) (hk : k * R = n) (hth : th * (beta + b) = k * beta)
    (S6 : t * (n + t) * ((R - p * v) * (beta + l) - W) ≤ (R - t) * (t + v) * ((1 + p * b) * W - (R + p * t) * (beta + l))) :
    F * (1 + th) ≤ p * (b - t) * n := by
  have R1 : 1 ≤ R := by linarith
  have Rt : 0 < R - t := by linarith
  have s0 : 0 < t + v := by linarith
  have beta0 : 0 < beta := by linarith
  have th0 : 0 < th := pos_of_mul_pos_left (hth ▸ mul_pos k0 beta0) (by linarith)
  have pn1 : p * n < 1 := by have := mul_lt_mul_of_pos_left nb p0; linarith
  have X : F ≤ (R - p * v) * (beta + l) - W := by
    have g1 := mul_nonneg (show 0 ≤ 1 - p * beta by linarith) v0
    have g2 := mul_lt_mul_of_pos_left vn p0
    have g3 := mul_nonneg (show 0 ≤ R + (n - v) - p * v by linarith) l0
    subst hW hF hR
    linarith
  have Wn : W ≤ n := by
    have g1 := mul_nonneg (show 0 ≤ n - v by linarith) l0
    subst hW; linarith
  have h1 : th * (t + v) * (R - t) ≤ t * (n + t) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < beta + b by linarith)
    have g1 : beta * (t + v) ≤ t * (beta + b) := by linarith
    have g2 : k * (R - t) ≤ n + t := by have := mul_pos k0 t0; linarith
    have g3 := mul_le_mul g1 g2 (mul_pos k0 Rt).le (mul_nonneg t0.le (by linarith))
    have e : th * (t + v) * (R - t) * (beta + b) = th * (beta + b) * (t + v) * (R - t) := by ring
    rw [e, hth]; linarith
  have h2 : th * F ≤ (1 + p * b) * W - (R + p * t) * (beta + l) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos Rt s0)
    have g1 := mul_le_mul h1 X F0.le (mul_nonneg t0.le (by linarith))
    linarith
  have h3 : F ≤ R * (beta + l) - W := by
    have := mul_nonneg (mul_pos p0 (show 0 < beta + l by linarith)).le v0
    linarith
  have h4 := mul_le_mul_of_nonneg_left (show W ≤ beta + l by linarith) (mul_pos p0 t0).le
  have h5 := mul_le_mul_of_nonneg_left Wn (mul_pos p0 c0).le
  linarith

/-- **`F < a p n`.** -/
theorem apn_gt {n beta b t p F k th : ℝ} (nb : k ≤ beta) (t1 : t < 1) (F0 : 0 < F) (c0 : 0 < b - t) (k0 : 0 < k) (k7 : k ≤ 7) (th0 : 0 ≤ th)
    (hth : th * (beta + b) = k * beta) (h : F * (1 + th) ≤ p * (b - t) * n)
    (hc : (b - t) * (4 * (1 + k)) ≤ (1 + beta) * (4 * (1 + k) + k ^ 2)) : F < (1 + beta) * p * n := by
  by_contra! H
  have a0 : 0 < 1 + beta := by linarith
  have k1 : 0 < 1 + k := by linarith
  obtain ⟨c, hcc⟩ : ∃ c, c = b - t := ⟨_, rfl⟩
  rw [← hcc] at h hc c0
  have h1 : (1 + beta) * (1 + th) ≤ c := by
    refine le_of_mul_le_mul_left ?_ F0
    have g1 := mul_le_mul_of_nonneg_left h a0.le
    have g2 := mul_le_mul_of_nonneg_left H c0.le
    linarith
  have h2 : k * beta ≤ th * (1 + beta + c) := by
    rw [← hth]; exact mul_le_mul_of_nonneg_left (by linarith) th0
  have h3 : (1 + beta) ^ 2 * k ^ 2 ≤ (c ^ 2 - (1 + beta) ^ 2) * (1 + k) := by
    have g1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + beta + c by linarith)
    have g2 := mul_le_mul_of_nonneg_left h2 a0.le
    have g3 := mul_le_mul_of_nonneg_right (show (1 + beta) * (k * beta) ≤ c ^ 2 - (1 + beta) ^ 2 by linarith) k1.le
    have g4 := mul_nonneg (mul_pos a0 k0).le (show 0 ≤ beta - k by linarith)
    linarith
  -- `16 (1 + k) k ^ 2 ≤ 8 (1 + k) k ^ 2 + k ^ 4`
  have h4 : (c * (4 * (1 + k))) ^ 2 ≤ ((1 + beta) * (4 * (1 + k) + k ^ 2)) ^ 2 := pow_le_pow_left₀ (mul_pos c0 (by linarith)).le hc 2
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 * (1 + k) by linarith)
  have h6 : 0 < (1 + beta) ^ 2 * k ^ 2 * (8 * (1 + k) - k ^ 2) := by
    refine mul_pos (mul_pos (pow_pos a0 2) (pow_pos k0 2)) ?_
    have := mul_nonneg k0.le (show 0 ≤ 7 - k by linarith)
    linarith
  linarith

/-- **`x R < n`.** -/
theorem x_lt {n beta x p r R F : ℝ} (n0 : 0 < n) (x0 : 0 < x) (beta0 : 0 < beta) (hR : R = 1 + r) (hF : F = beta - n + beta * r)
    (U : (1 + beta) * p * x ≤ beta - x) (h : F < (1 + beta) * p * n) : x * R < n := by
  have g1 := mul_lt_mul_of_pos_left h x0
  have g2 := mul_le_mul_of_nonneg_left U n0.le
  refine lt_of_mul_lt_mul_right ?_ beta0.le
  subst hF hR
  linarith

/-- The two walls are met in the right order. -/
theorem wall_order {n y b x t r : ℝ} (n0 : 0 < n) (y0 : 0 ≤ y) (x0 : 0 < x) (r0 : 0 ≤ r) (B0 : 0 < b - (n + t)) (h : x * (1 + r) < n) :
    (1 + r) * x * (b - (n + t)) < n * ((b - (n + t)) + (n - x + y * r)) := by
  have g1 := mul_lt_mul_of_pos_right h B0
  have g2 := mul_nonneg x0.le r0
  have g3 := mul_nonneg n0.le (add_nonneg (show 0 ≤ n - x by linarith) (mul_nonneg y0 r0))
  linarith

/-! ## `r = 0` -/

/-- The row of the wall in its sharper form. -/
theorem wall_sharp {n beta N q l sig v L : ℝ} (beta0 : 0 < beta) (n0 : 0 < n) (N0 : 0 < N) (q0 : 0 ≤ q) (l0 : 0 ≤ l) (l1 : l < 1) (sig0 : 0 ≤ sig)
    (v0 : 0 ≤ v) (vn : v < n) (k0 : 0 < 1 + q - sig) (L0 : 0 < L)
    (h7 : (1 + L) * (1 + q - sig) ≤ (1 + beta) * (1 + q - sig) - (n - v) * (1 - l))
    (row : (1 + beta) * (q + sig * L) + N * l ≤ (1 + beta - N) * L) :
    (1 + beta) * sig ≤ 1 + beta - N ∧ (1 + beta) * q + N * l ≤ (1 + beta - N - (1 + beta) * sig) * (beta - n + v + (n - v) * l + n * q) := by
  have a0 : 0 < 1 + beta := by linarith
  have h1 : 0 ≤ (1 + beta - N - (1 + beta) * sig) * L := by
    have g1 := mul_nonneg a0.le q0
    have g2 := mul_nonneg N0.le l0
    linarith
  have h2 : 0 ≤ 1 + beta - N - (1 + beta) * sig := nonneg_of_mul_nonneg_left h1 L0
  obtain ⟨W, hW⟩ : ∃ W, W = (n - v) * (1 - l) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := hW ▸ mul_nonneg (by linarith) (by linarith)
  have Wn : W ≤ n := by
    have := mul_nonneg (sub_pos.2 vn).le l0
    rw [hW]; linarith
  rw [← hW] at h7
  have hL : L ≤ beta - W + n * q := by
    refine le_of_mul_le_mul_right ?_ k0
    have t5 : 0 ≤ n * q * (1 + q - sig) - W * (q - sig) := by
      rcases le_total sig q with h | h
      · have u1 := mul_nonneg (mul_nonneg n0.le q0) (sub_nonneg.2 h)
        have u2 := mul_nonneg (sub_nonneg.2 Wn) q0
        have u3 := mul_nonneg W0 sig0
        linarith
      · have u1 := mul_nonneg W0 (sub_nonneg.2 h)
        have u2 := mul_nonneg (mul_nonneg n0.le q0) k0.le
        linarith
    linarith
  refine ⟨by linarith, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left hL h2
  have e : beta - W + n * q = beta - n + v + (n - v) * l + n * q := by rw [hW]; ring
  rw [e] at h3
  linarith

/-! ## The hypotheses of each lemma hold together -/

example := J_core (n := 1) (y := 1) (beta := 2) (x := 1) (r := 0) (q := 0) (sig := 0) (l := 0) (v := 0) (J := 1) (e := 1) (F := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := J_le (n := 1) (y := 1) (beta := 2) (x := 1) (r := 0) (q := 0) (J := 1) (e := 1) (F := 1) (R := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := c_le (n := 1) (y := 1) (beta := 2) (b := 2) (x := 1 / 2) (t := 1 / 2) (r := 0) (R := 1) (J := 5 / 4)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := c_div (n := 1) (beta := 2) (b := 2) (t := 1 / 2) (R := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := c_k (n := 1) (beta := 2) (b := 2) (t := 1 / 2) (R := 1) (k := 1)
  (by norm_num) (by norm_num) (by norm_num)
example := p_lt (beta := 2) (x := 1 / 2) (p := 1 / 10)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := Z_le (beta := 2) (b := 2) (t := 1 / 2) (p := 1 / 10) (k := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := W_gt (n := 1) (beta := 3 / 2) (b := 3 / 2) (t := 1 / 10) (p := 1 / 2) (v := 0) (l := 0) (R := 1) (W := 2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := pcn_ge (n := 1) (beta := 11 / 10) (b := 2) (t := 1 / 100) (p := 1 / 2) (v := 0) (l := 0) (r := 0) (R := 1) (F := 1 / 10) (W := 1) (k := 1) (th := 11 / 31)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := apn_gt (n := 1) (beta := 11 / 10) (b := 2) (t := 1 / 100) (p := 1 / 2) (F := 1 / 10) (k := 1) (th := 11 / 31)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := x_lt (n := 1) (beta := 2) (x := 1 / 2) (p := 1 / 2) (r := 0) (R := 1) (F := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := wall_sharp (n := 1) (beta := 2) (N := 1) (q := 0) (l := 0) (sig := 0) (v := 0) (L := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra.PentagonalBipyramid.BranchRows
