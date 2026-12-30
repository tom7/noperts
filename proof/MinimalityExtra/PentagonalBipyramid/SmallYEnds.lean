module

public import MinimalityExtra.PentagonalBipyramid.SmallY

/-!
# The case `y ≤ 1`: the corner and small `n`

Two regions where `SmallY.Reduced` has no solution: a neighbourhood of the corner `n = 1`, `D = 0`, `y = 1`, and `n ≤ 1/10`.
For `n ≤ 1/10` also `v > 0` is handled: a solution with `y ≤ 1` satisfies `Worst`, so there is none.
-/

@[expose] public section

noncomputable section

namespace MinimalityExtra.PentagonalBipyramid.SmallY

open FiveRows

/-! ## The corner -/

/-- The bounds for `L` near the corner. -/
theorem cornerL {n y D x L : ℝ} (n1 : 19 / 20 ≤ n) (n2 : n ≤ 21 / 20) (y1 : 19 / 20 ≤ y) (y2 : y ≤ 1) (D0 : 0 < D) (D1 : D ≤ 1 / 20)
    (x2 : x ≤ n) (hL : L = min (n + D + y) (y * (1 + 1 / n))) :
    1854 / 1000 ≤ L ∧ L ≤ n + D + y ∧ y ≤ 513 / 1000 * L ∧ x + y ≤ 10784 / 10000 * L ∧ n / (1 + n) * L ≤ y := by
  have n0 : 0 < n := by linarith
  have e : y * (1 + 1 / n) * n = y * (n + 1) := by field_simp
  have a1 : 1854 / 1000 ≤ y * (1 + 1 / n) := by
    refine le_of_mul_le_mul_right ?_ n0
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 y1) (show 0 ≤ n + 1 by linarith)]
  have a2 : y ≤ 513 / 1000 * (y * (1 + 1 / n)) := by
    refine le_of_mul_le_mul_right ?_ n0
    have : 513 / 1000 * (y * (1 + 1 / n)) * n = 513 / 1000 * (y * (n + 1)) := by rw [mul_assoc, e]
    rw [this]
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 513 / 1000 * (n + 1) - n by linarith)]
  have a3 : x + y ≤ 10784 / 10000 * (y * (1 + 1 / n)) := by
    refine le_of_mul_le_mul_right ?_ n0
    have : 10784 / 10000 * (y * (1 + 1 / n)) * n = 10784 / 10000 * (y * (n + 1)) := by rw [mul_assoc, e]
    rw [this]
    have h1 := mul_le_mul_of_nonneg_right (show x + y ≤ n + y by linarith) n0.le
    nlinarith [mul_nonneg (sub_nonneg.2 y1) (show 0 ≤ 784 / 10000 * n + 10784 / 10000 by linarith),
      mul_nonneg (sub_nonneg.2 n2) (sub_nonneg.2 n1)]
  subst hL
  refine ⟨le_min (by linarith) a1, min_le_left _ _, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 513 / 1000)]
    exact le_min (by linarith) a2
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10784 / 10000)]
    exact le_min (by linarith) a3
  · have h1 : n / (1 + n) * (y * (1 + 1 / n)) = y := by field_simp; ring
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg n0.le (by linarith))) h1.le

/-- Near the corner the maximum in (12) is its second entry, and `g < 2.38`. -/
theorem cornerFirst {n y D g B x a L J c : ℝ} (n1 : 19 / 20 ≤ n) (n2 : n ≤ 21 / 20) (y1 : 19 / 20 ≤ y) (y2 : y ≤ 1) (D0 : 0 < D)
    (D1 : D ≤ 1 / 20) (g0 : 0 < g) (B0 : 0 < B) (hx : x = n - g * D) (x0 : 0 < x) (ha : a = 1 + (n + D)) (hc : c = n + B)
    (hJ : J = (1 + x) * B + g * D) (L1 : 1854 / 1000 ≤ L)
    (twelve : c * g ≤ B * x + (x * a * n - J * y + x * a * max 0 (B * L - n * (1 - y)) / (1 + x)) / L)
    (c4 : J * y ≤ x * a * n) (q : a * x * (1 + n) < (1 + g) * (c * n)) :
    n * (1 - y) ≤ B * L ∧ g ≤ 238 / 100 := by
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have x2 : x ≤ n := by linarith
  have T0 : 0 < 1 + x := by linarith
  have L0 : 0 < L := by linarith
  have a1 : 195 / 100 ≤ a := by linarith
  have a2 : a ≤ 21 / 10 := by linarith
  have a0 : 0 ≤ a := by linarith
  have xa : x * a ≤ 21 / 20 * (21 / 10) := mul_le_mul (by linarith) a2 a0 (by norm_num)
  have xa0 : 0 ≤ x * a := mul_nonneg x0.le a0
  have xaL : x * a / L ≤ 119 / 100 := by
    rw [div_le_iff₀ L0]; linarith
  have xan : x * a * n / L ≤ 119 / 100 * n := by
    have e : x * a * n / L = x * a / L * n := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right xaL (by linarith)
  have xT : x / (1 + x) ≤ 5122 / 10000 := by
    rw [div_le_iff₀ T0]; linarith
  have B1 : B ≤ 1189 / 1000 := by
    have h1 : (1 + x) * B ≤ J := by linarith
    have h2 := mul_le_mul h1 y1 (by norm_num) (show 0 ≤ J by have := mul_pos T0 B0; linarith)
    have h3 : x ≤ 5122 / 10000 * (1 + x) := by linarith
    have h4 : a * n ≤ 21 / 10 * (21 / 20) := mul_le_mul a2 n2 (by linarith) (by norm_num)
    have h5 := mul_le_mul h3 h4 (mul_nonneg a0 (by linarith)) (by linarith)
    have h6 : (1 + x) * (B * (19 / 20)) ≤ (1 + x) * (5122 / 10000 * (21 / 10 * (21 / 20))) := by linarith
    have := le_of_mul_le_mul_left h6 T0
    linarith
  have Jy : 0 ≤ J * y := mul_nonneg (show 0 ≤ J by have := mul_pos T0 B0; linarith) (by linarith)
  have Z : n * (1 - y) ≤ B * L := by
    by_contra hZ
    rw [not_le] at hZ
    have m : max 0 (B * L - n * (1 - y)) = 0 := max_eq_left (by linarith)
    rw [m, mul_zero, zero_div, add_zero] at twelve
    have B2 : B ≤ 284 / 10000 := by
      have h1 := mul_le_mul_of_nonneg_left L1 B0.le
      have h2 := mul_le_mul n2 (show 1 - y ≤ 1 / 20 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 21 / 20)
      linarith
    have h1 : (x * a * n - J * y) / L ≤ x * a * n / L := div_le_div_of_nonneg_right (by linarith) L0.le
    have h2 := mul_le_mul B2 (show x ≤ 21 / 20 by linarith) x0.le (by norm_num : (0:ℝ) ≤ 284 / 10000)
    have cg : c * g ≤ 128 / 100 := by linarith
    have g1 : g ≤ 135 / 100 := by
      have h3 := mul_le_mul_of_nonneg_right (show 19 / 20 ≤ c by linarith) g0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right g1 D0.le
    have x1 : 88 / 100 ≤ x := by linarith
    have h5 : 195 / 100 * (88 / 100) ≤ a * x := mul_le_mul a1 x1 (by norm_num) a0
    have h6 : (1 + g) * c ≤ 236 / 100 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ n by linarith)
    have h8 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1 + n by linarith)
    linarith
  refine ⟨Z, ?_⟩
  have m : max 0 (B * L - n * (1 - y)) ≤ B * L :=
    max_le (mul_pos B0 L0).le (by have := mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.2 y2); linarith)
  have h1 : (x * a * n - J * y + x * a * max 0 (B * L - n * (1 - y)) / (1 + x)) / L
      ≤ (x * a * n + x * a * (B * L) / (1 + x)) / L := by
    refine div_le_div_of_nonneg_right ?_ L0.le
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m xa0) T0.le
    linarith
  have e : (x * a * n + x * a * (B * L) / (1 + x)) / L = x * a * n / L + B * (x / (1 + x) * a) := by field_simp
  have h2 : x / (1 + x) * a ≤ 5122 / 10000 * (21 / 10) := mul_le_mul xT a2 a0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (show x + x / (1 + x) * a ≤ 2126 / 1000 by linarith) B0.le
  have B3 : B ≤ 556 / 1000 * c := by linarith
  have h4 : c * g ≤ c * (238 / 100) := by linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- (12) on the side `B L ≥ n (1 - y)`, with the letter `J`. -/
theorem twelveJ {n y g B x a L J c h : ℝ} (L0 : 0 < L) (T0 : 0 < 1 + x) (hc : c = n + B) (hJ : J = (1 + x) * B + h)
    (Z : n * (1 - y) ≤ B * L)
    (twelve : c * g ≤ B * x + (x * a * n - J * y + x * a * max 0 (B * L - n * (1 - y)) / (1 + x)) / L) :
    c * (1 + g) ≤ n - (1 + x * a / (1 + x) ^ 2) * h + (1 + x * a / (1 + x) ^ 2 - y / L) * J
      + x * a * n * (x + y) / ((1 + x) * L) := by
  rw [max_eq_right (by linarith)] at twelve
  have e : n - (1 + x * a / (1 + x) ^ 2) * h + (1 + x * a / (1 + x) ^ 2 - y / L) * J + x * a * n * (x + y) / ((1 + x) * L)
      = c + (B * x + (x * a * n - J * y + x * a * (B * L - n * (1 - y)) / (1 + x)) / L) := by
    have := T0.ne'
    have := L0.ne'
    rw [hc, hJ]; field_simp; ring
  rw [e]; linarith

/-- The two passes: `g < 1.19` near the corner. -/
theorem cornerG {n y D g x a L c : ℝ} (n1 : 19 / 20 ≤ n) (n2 : n ≤ 21 / 20) (y0 : 0 < y) (D0 : 0 < D)
    (D1 : D ≤ 1 / 20) (g0 : 0 < g) (g1 : g ≤ 238 / 100) (hx : x = n - g * D) (ha : a = 1 + (n + D)) (nc : n ≤ c)
    (L1 : 1854 / 1000 ≤ L) (yL : y ≤ 513 / 1000 * L) (XL : x + y ≤ 10784 / 10000 * L) (nL : n / (1 + n) * L ≤ y)
    (tj : c * (1 + g) ≤ n - (1 + x * a / (1 + x) ^ 2) * (g * D) + (1 + x * a / (1 + x) ^ 2 - y / L) * ((1 + x) * (c - n) + g * D)
      + x * a * n * (x + y) / ((1 + x) * L))
    (q : a * x * (1 + n) < (1 + g) * (c * n)) : g ≤ 119 / 100 := by
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have gD1 := mul_le_mul g1 D1 D0.le (by norm_num : (0:ℝ) ≤ 238 / 100)
  have x1 : 831 / 1000 ≤ x := by linarith
  have x2 : x ≤ n := by linarith
  have x0 : 0 < x := by linarith
  have T0 : 0 < 1 + x := by linarith
  have L0 : 0 < L := by linarith
  have a1 : 195 / 100 ≤ a := by linarith
  have a2 : a ≤ 21 / 10 := by linarith
  have a0 : 0 ≤ a := by linarith
  have c0 : 0 < c := by linarith
  have xT : x / (1 + x) ≤ 5122 / 10000 := by
    rw [div_le_iff₀ T0]; linarith
  have xTn : x / (1 + x) ≤ n / (1 + n) := by
    rw [div_le_div_iff₀ T0 (by linarith)]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = y / L := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = x / (1 + x) * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (x + y) / L := ⟨_, rfl⟩
  have w1 : w ≤ 513 / 1000 := by rw [hw, div_le_iff₀ L0]; exact yL
  have w2 : n / (1 + n) ≤ w := by rw [hw, le_div_iff₀ L0]; exact nL
  have w0 : 0 ≤ w := by rw [hw]; exact div_nonneg y0.le L0.le
  have z1 : z ≤ 10784 / 10000 := by rw [hz, div_le_iff₀ L0]; exact XL
  have k0 : 0 ≤ k := by rw [hk]; exact mul_nonneg (div_nonneg x0.le T0.le) a0
  have k1 : k ≤ 5122 / 10000 * (21 / 10) := hk ▸ mul_le_mul xT a2 a0 (by norm_num)
  have e : n - (1 + x * a / (1 + x) ^ 2) * (g * D) + (1 + x * a / (1 + x) ^ 2 - y / L) * ((1 + x) * (c - n) + g * D)
      + x * a * n * (x + y) / ((1 + x) * L)
      = c * ((1 + x) * (1 - w) + k) + n * ((w - x * (1 - w)) + k * (z - 1)) - w * (g * D) := by
    have := T0.ne'
    have := L0.ne'
    rw [hw, hk, hz]; field_simp; ring
  rw [e] at tj
  have F1 : (1 + x) * (1 - w) + k ≤ 2076 / 1000 := by
    have h1 : (1 + x) * (1 - w) ≤ (1 + n) * (1 - n / (1 + n)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (1 + n) * (1 - n / (1 + n)) = 1 := by
      have : (1 + n) ≠ 0 := by linarith
      field_simp; ring
    have h3 : k ≤ n / (1 + n) * a := hk ▸ mul_le_mul_of_nonneg_right xTn a0
    have h4 : n / (1 + n) * a ≤ 1076 / 1000 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have h5 := mul_le_mul n2 D1 D0.le (by norm_num : (0:ℝ) ≤ 21 / 20)
      have h6 := mul_nonneg (sub_nonneg.2 n2) (show 0 ≤ n by linarith)
      rw [ha]; linarith
    linarith
  have kz : k * (z - 1) ≤ 844 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_left (show z - 1 ≤ 784 / 10000 by linarith) k0
    linarith
  have wgD : 0 ≤ w * (g * D) := mul_nonneg w0 gD
  have step : ∀ x3 : ℝ, x3 ≤ x → w - x * (1 - w) ≤ 513 / 1000 - x3 * (487 / 1000) := by
    intro x3 h3
    have h1 := mul_nonneg (sub_nonneg.2 w1) (show 0 ≤ 1 + x by linarith)
    linarith
  -- first pass
  have g2 : g ≤ 127 / 100 := by
    have h1 : (w - x * (1 - w)) + k * (z - 1) ≤ 193 / 1000 := by linarith [step (831 / 1000) x1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n by linarith)
    have h3 := mul_le_mul_of_nonneg_left F1 c0.le
    have h4 : c * (1 + g) ≤ c * (227 / 100) := by linarith
    have := le_of_mul_le_mul_left h4 c0
    linarith
  have gD2 := mul_le_mul g2 D1 D0.le (by norm_num : (0:ℝ) ≤ 127 / 100)
  have x3 : 886 / 1000 ≤ x := by linarith
  have c1 : 156 / 100 ≤ c := by
    have xn : 933 / 1000 * n ≤ x := by linarith
    have h1 : 195 / 100 * (195 / 100) ≤ a * (1 + n) := mul_le_mul a1 (by linarith) (by norm_num) a0
    have h2 := mul_le_mul h1 xn (by linarith) (mul_nonneg a0 (by linarith))
    have h3 := mul_le_mul_of_nonneg_right (show 1 + g ≤ 227 / 100 by linarith) (mul_pos c0 (show 0 < n by linarith)).le
    have h4 : (195 / 100 * (195 / 100) * (933 / 1000)) * n ≤ (227 / 100 * c) * n := by linarith
    have := le_of_mul_le_mul_right h4 (by linarith)
    linarith
  -- second pass
  have h1 : (w - x * (1 - w)) + k * (z - 1) ≤ 166 / 1000 := by linarith [step (886 / 1000) x3]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n by linarith)
  have h3 := mul_le_mul_of_nonneg_left F1 c0.le
  have h4 : c * (1 + g) ≤ c * (219 / 100) := by linarith
  have := le_of_mul_le_mul_left h4 c0
  linarith

/-- The combination of (12), (18), `H1` and (16) which vanishes on `D = 0`, `g D = 0`, `t = 0`. -/
theorem cornerId {n y D g tau x a t W T : ℝ} (hx : x = n - g * D) (ha : a = 1 + (n + D)) (ht : t = tau * D)
    (hW : W = x * n + (1 + x) * t) (hT : T = 1 + x) (n0 : n ≠ 0) (T0 : T ≠ 0) (W0 : W ≠ 0) (t1 : 1 - t ≠ 0) (ny : n + y ≠ 0)
    (by0 : n + D + y ≠ 0) :
    (a * x * (1 + n) / (n * (1 - t)) + (D + g * D) * t / n)
      - (n - (1 + x * a / T ^ 2) * (g * D) + (1 + x * a / T ^ 2) * (a * x * n / W)
          - a * x * n / (n + D + y) * (y / W - (x + y) / T))
      + (W - y) / (n + y)
    = D * ((n - x * (1 + n + a) / T ^ 2 - (1 - y) * (y - n * x * (x + y) / T) / ((n + y) * (n + D + y)))
        + (-(a * (1 + n) / n) + (1 + x * a / T ^ 2) - (n ^ 2 - 1 - n * (g * D)) / T ^ 2
            + n / ((n + y) * T) * (n ^ 2 + n + y - 1 - n * (g * D))) * g
        + (a * x * (1 + n) / (n * (1 - t)) + (D + g * D) / n + ((1 + x * a / T ^ 2) - y / (n + D + y)) * a * T / W
            + T / (n + y)) * tau) := by
  have e1 : x * n = W - T * t := by rw [hW, hT]; ring
  field_simp
  subst hT ha hx hW ht
  ring

/-- The combination is positive near the corner. -/
theorem cornerPos {n y D g tau x a t W T : ℝ} (n1 : 19 / 20 ≤ n) (n2 : n ≤ 21 / 20) (y1 : 19 / 20 ≤ y) (y2 : y ≤ 1) (D0 : 0 < D)
    (D1 : D ≤ 1 / 20) (g0 : 0 < g) (g2 : g ≤ 119 / 100) (tau1 : 375 / 1000 ≤ tau) (t0 : 0 < t) (t1 : t < 1) (hx : x = n - g * D)
    (ha : a = 1 + (n + D)) (hT : T = 1 + x) (x3 : 89 / 100 ≤ x) (xn : 937 / 1000 * n ≤ x)
    (W0 : 0 < W) (W1 : W ≤ 1) :
    0 ≤ D * ((n - x * (1 + n + a) / T ^ 2 - (1 - y) * (y - n * x * (x + y) / T) / ((n + y) * (n + D + y)))
        + (-(a * (1 + n) / n) + (1 + x * a / T ^ 2) - (n ^ 2 - 1 - n * (g * D)) / T ^ 2
            + n / ((n + y) * T) * (n ^ 2 + n + y - 1 - n * (g * D))) * g
        + (a * x * (1 + n) / (n * (1 - t)) + (D + g * D) / n + ((1 + x * a / T ^ 2) - y / (n + D + y)) * a * T / W
            + T / (n + y)) * tau) := by
  have n0 : 0 < n := by linarith
  have y0 : 0 < y := by linarith
  have x0 : 0 < x := by linarith
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have gD2 := mul_le_mul g2 D1 D0.le (by norm_num : (0:ℝ) ≤ 119 / 100)
  have x2 : x ≤ n := by linarith
  have T0 : 0 < T := by linarith
  have a1 : 195 / 100 ≤ a := by linarith
  have a2 : a ≤ 21 / 10 := by linarith
  have a0 : 0 < a := by linarith
  have T1 : 189 / 100 ≤ T := by linarith
  have T2 : T ≤ 205 / 100 := by linarith
  have T20 : 0 < T ^ 2 := pow_pos T0 2
  have xT2 : x / T ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ T20, hT]
    have := mul_self_nonneg (x - 1)
    linarith
  have xT3 : 249 / 1000 ≤ x / T ^ 2 := by
    rw [le_div_iff₀ T20, hT]
    have := mul_nonneg (sub_nonneg.2 x3) (show 0 ≤ 21 / 20 - x by linarith)
    linarith
  have CD : -(41 / 1000) ≤ n - x * (1 + n + a) / T ^ 2 - (1 - y) * (y - n * x * (x + y) / T) / ((n + y) * (n + D + y)) := by
    have h1 : x * (1 + n + a) / T ^ 2 ≤ 1 / 4 * (1 + n + a) := by
      have e : x * (1 + n + a) / T ^ 2 = x / T ^ 2 * (1 + n + a) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right xT2 (by linarith)
    have h2 : 3 / 4 ≤ n * x * (x + y) / T := by
      rw [le_div_iff₀ T0]
      have h3 : 19 / 20 * (89 / 100) ≤ n * x := mul_le_mul n1 x3 (by norm_num) n0.le
      have h4 : 9 / 10 * T ≤ x + y := by linarith
      have h5 := mul_le_mul h3 h4 (by linarith) (mul_nonneg n0.le x0.le)
      linarith
    have h3 : (1 - y) * (y - n * x * (x + y) / T) / ((n + y) * (n + D + y)) ≤ 35 / 10000 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have h4 := mul_le_mul_of_nonneg_left (show y - n * x * (x + y) / T ≤ 1 / 4 by linarith) (sub_nonneg.2 y2)
      have h5 : 19 / 10 * (19 / 10) ≤ (n + y) * (n + D + y) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    linarith
  have K1 : 1485 / 1000 ≤ 1 + x * a / T ^ 2 := by
    have e : x * a / T ^ 2 = x / T ^ 2 * a := by ring
    have := mul_le_mul xT3 a1 (by norm_num) (div_nonneg x0.le T20.le)
    rw [e]; linarith
  have CH : -(226 / 100) ≤ -(a * (1 + n) / n) + (1 + x * a / T ^ 2) - (n ^ 2 - 1 - n * (g * D)) / T ^ 2
      + n / ((n + y) * T) * (n ^ 2 + n + y - 1 - n * (g * D)) := by
    have h1 : a * (1 + n) / n ≤ 4106 / 1000 := by
      rw [div_le_iff₀ n0]
      have h2 := mul_le_mul_of_nonneg_right (show a ≤ 1 + n + 1 / 20 by linarith) (show 0 ≤ 1 + n by linarith)
      have h3 := mul_nonneg (sub_nonneg.2 n1) (sub_nonneg.2 n2)
      linarith
    have ngD : 0 ≤ n * (g * D) := mul_nonneg n0.le gD
    have h2 : (n ^ 2 - 1 - n * (g * D)) / T ^ 2 ≤ 29 / 1000 := by
      rw [div_le_iff₀ T20]
      have h3 := pow_le_pow_left₀ n0.le n2 2
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 189 / 100) T1 2
      linarith
    have h3 : 393 / 1000 ≤ n / ((n + y) * T) * (n ^ 2 + n + y - 1 - n * (g * D)) := by
      have h4 : 226 / 1000 ≤ n / ((n + y) * T) := by
        rw [le_div_iff₀ (mul_pos (by linarith) T0)]
        have h5 := mul_le_mul (show n + y ≤ n + 1 by linarith) T2 T0.le (by linarith)
        linarith
      have h5 : 174 / 100 ≤ n ^ 2 + n + y - 1 - n * (g * D) := by
        have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19 / 20) n1 2
        have h7 := mul_le_mul n2 (show g * D ≤ 595 / 10000 by linarith) gD (by norm_num : (0:ℝ) ≤ 21 / 20)
        linarith
      have := mul_le_mul h4 h5 (by norm_num) (le_trans (by norm_num) h4)
      linarith
    linarith
  have CT : 806 / 100 ≤ a * x * (1 + n) / (n * (1 - t)) + (D + g * D) / n
      + ((1 + x * a / T ^ 2) - y / (n + D + y)) * a * T / W + T / (n + y) := by
    have h1 : 356 / 100 ≤ a * x * (1 + n) / (n * (1 - t)) := by
      rw [le_div_iff₀ (mul_pos n0 (by linarith))]
      have h2 : 195 / 100 * (195 / 100) ≤ a * (1 + n) := mul_le_mul a1 (by linarith) (by norm_num) a0.le
      have h3 := mul_le_mul h2 xn (by linarith) (mul_nonneg a0.le (by linarith))
      have := mul_nonneg n0.le t0.le
      linarith
    have h2 : 0 ≤ (D + g * D) / n := div_nonneg (by linarith) n0.le
    have h3 : 358 / 100 ≤ ((1 + x * a / T ^ 2) - y / (n + D + y)) * a * T / W := by
      rw [le_div_iff₀ W0]
      have h4 : y / (n + D + y) ≤ 513 / 1000 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h5 : 972 / 1000 ≤ (1 + x * a / T ^ 2) - y / (n + D + y) := by linarith
      have h6 : 195 / 100 * (189 / 100) ≤ a * T := mul_le_mul a1 T1 (by norm_num) a0.le
      have h7 := mul_le_mul h5 h6 (by norm_num) (le_trans (by norm_num) h5)
      linarith
    have h4 : 92 / 100 ≤ T / (n + y) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have key : ∀ A H C : ℝ, -(41 / 1000) ≤ A → -(226 / 100) ≤ H → 806 / 100 ≤ C → 0 < A + H * g + C * tau := by
    intro A H C hA hH hC
    have p1 := mul_le_mul_of_nonneg_right hH g0.le
    have p2 := mul_le_mul hC tau1 (by norm_num) (le_trans (by norm_num) hC)
    linarith
  exact mul_nonneg D0.le (key _ _ _ CD CH CT).le

/-- **The corner.** -/
theorem corner {n y D g B tau : ℝ} (h : Reduced n y D g B tau) (n1 : 19 / 20 ≤ n) (n2 : n ≤ 21 / 20) (D1 : D ≤ 1 / 20)
    (y1 : 19 / 20 ≤ y) : False := by
  have g0 := h.g_pos
  have n0 := h.n0
  have D0 := h.D0
  have B0 := h.B0
  have y2 := h.y1
  have y0 := h.y0
  have tau0 := h.tau0
  have h12 := h.twelve
  have h6 := h.six
  have h18 := h.eighteen
  have hq := h.q16
  have H1 := h.H1
  have c4 := h.c4
  have t1 := h.t_lt_one
  have x0 := h.x0
  dsimp only at h12
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = min (n + D + y) (y * (1 + 1 / n)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + (n + D) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = n + B := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + g * D := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tau * D := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = x * n + (1 + x) * t := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + x := ⟨_, rfl⟩
  rw [← hx] at h12 h6 h18 hq H1 c4 x0
  rw [← hL, ← ha, ← hc, ← hJ] at h12
  rw [show D * tau = t by rw [ht, mul_comm]] at h6
  rw [← hJ, ← hc] at h6
  rw [← hJ, ← ha, ← ht, ← hW] at h18
  rw [← ha, ← hc, ← ht] at hq
  rw [← ht, ← hW] at H1
  rw [← hJ, ← ha] at c4
  rw [← ht] at t1
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have x2 : x ≤ n := by linarith
  have t0 : 0 < t := ht ▸ mul_pos tau0 D0
  have T0 : 0 < T := by linarith
  have a0 : 0 < a := by linarith
  have c0 : 0 < c := by linarith
  have nc : n ≤ c := by linarith
  have J0 : 0 < J := by
    have := mul_pos (show 0 < 1 + x by linarith) B0
    linarith
  have W0 : 0 < W := by
    have := mul_pos x0 n0
    have := mul_pos (show 0 < 1 + x by linarith) t0
    linarith
  have W1 : W ≤ 1 := H1.trans y2
  obtain ⟨L1, Lle, yL, XL, nL⟩ := cornerL n1 n2 y1 y2 D0 D1 x2 hL
  have L0 : 0 < L := by linarith
  -- (16) without the factor `1 - t`
  have hq' : a * x * (1 + n) / (n * (1 - t)) + (D + g * D) * t / n < c * (1 + g) := by
    have h1 : a * x * (1 + n) / (1 - t) < (1 + g) * (c * n - t * D) := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have e : a * x * (1 + n) / (n * (1 - t)) = a * x * (1 + n) / (1 - t) / n := by rw [div_div, mul_comm n]
    have e2 : c * (1 + g) = ((1 + g) * (c * n - t * D)) / n + (D + g * D) * t / n := by
      field_simp; ring
    rw [e, e2]
    exact add_lt_add_left (div_lt_div_of_pos_right h1 n0) _
  have hq2 : a * x * (1 + n) < (1 + g) * (c * n) := by
    have h1 : (1 - t) * (c * n - t * D) ≤ c * n := by
      have h2 : 0 ≤ c * n - t * D := by
        have h3 := mul_le_mul t1.le D1 D0.le zero_le_one
        have h4 := mul_le_mul nc n1 (by norm_num) c0.le
        linarith
      have := mul_nonneg t0.le h2
      have := mul_nonneg t0.le D0.le
      linarith
    exact hq.trans_le (mul_le_mul_of_nonneg_left h1 (by linarith))
  obtain ⟨Z, g1⟩ := cornerFirst n1 n2 y1 y2 D0 D1 g0 B0 hx x0 ha hc hJ L1 h12 c4 hq2
  have tj := twelveJ (h := g * D) L0 (show 0 < 1 + x by linarith) hc hJ Z h12
  have g2 : g ≤ 119 / 100 := by
    refine cornerG n1 n2 y0 D0 D1 g0 g1 hx ha nc L1 yL XL nL ?_ hq2
    have e : (1 + x) * (c - n) + g * D = J := by rw [hJ, hc]; ring
    rw [e]; exact tj
  have gD2 := mul_le_mul g2 D1 D0.le (by norm_num : (0:ℝ) ≤ 119 / 100)
  have x3 : 89 / 100 ≤ x := by linarith
  have xn : 937 / 1000 * n ≤ x := by linarith
  have a1 : 195 / 100 ≤ a := by linarith
  have a2 : a ≤ 21 / 10 := by linarith
  -- `tau > 0.375`
  have c1 : 171 / 100 * n ≤ c := by
    have h1 : 4 * n ≤ a * (1 + n) := by
      have h2 := mul_le_mul_of_nonneg_right (show 1 + n ≤ a by linarith) (show 0 ≤ 1 + n by linarith)
      have := mul_self_nonneg (n - 1)
      linarith
    have h2 := mul_le_mul h1 xn (by linarith) (mul_nonneg a0.le (by linarith))
    have h3 := mul_le_mul_of_nonneg_right (show 1 + g ≤ 219 / 100 by linarith) (mul_pos c0 n0).le
    have h4 : (4 * (937 / 1000) * n) * n ≤ (219 / 100 * c) * n := by linarith
    have := le_of_mul_le_mul_right h4 n0
    linarith
  have tau1 : 375 / 1000 ≤ tau := by
    have h1 : B * y ≤ J * y / (x + y) := by
      rw [le_div_iff₀ (by linarith)]
      have h2 : B * (x + y) ≤ J := by
        have h3 := mul_le_mul_of_nonneg_left (show x + y ≤ 1 + x by linarith) B0.le
        linarith
      have := mul_le_mul_of_nonneg_right h2 y0.le
      linarith
    have h2 : B * y ≤ c * n * tau := by
      have := sq_nonneg t
      linarith
    have B1 : 415 / 1000 * c ≤ B := by linarith
    have h3 : 415 / 1000 * c * (19 / 20) ≤ B * y := mul_le_mul B1 y1 (by norm_num) B0.le
    have h4 : c * n * tau ≤ c * (21 / 20) * tau :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n2 c0.le) tau0.le
    have h5 : c * (415 / 1000 * (19 / 20)) ≤ c * (21 / 20 * tau) := by linarith
    have := le_of_mul_le_mul_left h5 c0
    linarith
  -- the combination is negative
  have tj' : c * (1 + g) ≤ n - (1 + x * a / T ^ 2) * (g * D) + (1 + x * a / T ^ 2) * (a * x * n / W)
      - a * x * n / (n + D + y) * (y / W - (x + y) / T) := by
    rw [← hT] at tj
    have K0 : 0 ≤ x * a / T ^ 2 := div_nonneg (mul_nonneg x0.le a0.le) (sq_nonneg _)
    have yL1 : y / L ≤ 1 := by rw [div_le_one L0]; linarith
    have J1 : J ≤ a * x * n / W := by rw [le_div_iff₀ W0]; exact h18
    have h1 := mul_le_mul_of_nonneg_left J1 (show 0 ≤ 1 + x * a / T ^ 2 by linarith)
    have br : 0 ≤ y / W - (x + y) / T := by
      rw [sub_nonneg, div_le_div_iff₀ T0 W0]
      have h2 := mul_le_mul_of_nonneg_left H1 x0.le
      have h3 := mul_le_mul_of_nonneg_left W1 y0.le
      rw [hT]; linarith
    have h2 : a * x * n / (n + D + y) * (y / W - (x + y) / T) ≤ a * x * n / L * (y / W - (x + y) / T) := by
      refine mul_le_mul_of_nonneg_right ?_ br
      exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg a0.le x0.le) n0.le) L0 Lle
    have h3 : (1 + x * a / T ^ 2 - y / L) * J ≤ (1 + x * a / T ^ 2 - y / L) * (a * x * n / W) :=
      mul_le_mul_of_nonneg_left J1 (by linarith)
    have e : (1 + x * a / T ^ 2 - y / L) * (a * x * n / W) + x * a * n * (x + y) / (T * L)
        = (1 + x * a / T ^ 2) * (a * x * n / W) - a * x * n / L * (y / W - (x + y) / T) := by
      have := T0.ne'
      have := W0.ne'
      have := L0.ne'
      field_simp; ring
    linarith
  have neg : (a * x * (1 + n) / (n * (1 - t)) + (D + g * D) * t / n)
      - (n - (1 + x * a / T ^ 2) * (g * D) + (1 + x * a / T ^ 2) * (a * x * n / W)
          - a * x * n / (n + D + y) * (y / W - (x + y) / T))
      + (W - y) / (n + y) < 0 := by
    have : (W - y) / (n + y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  rw [cornerId hx ha ht hW hT n0.ne' T0.ne' W0.ne' (by linarith) (by linarith) (by linarith)] at neg
  have pos := cornerPos n1 n2 y1 y2 D0 D1 g0 g2 tau1 t0 t1 hx ha hT x3 xn W0 W1
  exact absurd neg (not_lt.2 pos)

/-! ## Small `n` -/

/-- `L` is at least `x (1 + n)`. -/
theorem smallL {n y D x L : ℝ} (n0 : 0 < n) (D0 : 0 ≤ D) (x2 : x ≤ n) (xy : x * n ≤ y)
    (hL : L = min (n + D + y) (y * (1 + 1 / n))) : x * (1 + n) ≤ L := by
  rw [hL]
  refine le_min (by linarith) ?_
  refine le_of_mul_le_mul_right ?_ n0
  have e : y * (1 + 1 / n) * n = y * (n + 1) := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right xy (show 0 ≤ 1 + n by linarith)
  linarith

/-- The bound of (12) used for small `n`. -/
theorem smallTwelve {n y D g B x a L c : ℝ} (n0 : 0 < n) (y1 : y ≤ 1) (y0 : 0 ≤ y) (D0 : 0 ≤ D) (g0 : 0 ≤ g) (B0 : 0 ≤ B)
    (x0 : 0 < x) (x2 : x ≤ n) (a0 : 0 ≤ a) (L0 : 0 < L) (xL : x * (1 + n) ≤ L)
    (twelve : c * g ≤ B * x + (x * a * n - ((1 + x) * B + g * D) * y + x * a * max 0 (B * L - n * (1 - y)) / (1 + x)) / L) :
    c * g ≤ B * n * (1 + a) + a * n / (1 + n) := by
  have T0 : 0 < 1 + x := by linarith
  have xa : 0 ≤ x * a := mul_nonneg x0.le a0
  have m : max 0 (B * L - n * (1 - y)) ≤ B * L :=
    max_le (mul_nonneg B0 L0.le) (by have := mul_nonneg n0.le (sub_nonneg.2 y1); linarith)
  have J0 : 0 ≤ ((1 + x) * B + g * D) * y := mul_nonneg (add_nonneg (mul_nonneg T0.le B0) (mul_nonneg g0 D0)) y0
  have h1 : (x * a * n - ((1 + x) * B + g * D) * y + x * a * max 0 (B * L - n * (1 - y)) / (1 + x)) / L
      ≤ (x * a * n + x * a * (B * L)) / L := by
    refine div_le_div_of_nonneg_right ?_ L0.le
    have h2 := div_le_self (mul_nonneg xa (le_max_left 0 (B * L - n * (1 - y)))) (show 1 ≤ 1 + x by linarith)
    have h3 := mul_le_mul_of_nonneg_left m xa
    linarith
  have e : (x * a * n + x * a * (B * L)) / L = x * a * n / L + x * a * B := by field_simp
  have h4 : x * a * n / L ≤ a * n / (1 + n) := by
    rw [div_le_div_iff₀ L0 (by linarith)]
    have := mul_le_mul_of_nonneg_left xL (mul_nonneg a0 n0.le)
    linarith
  have h5 : B * x * (1 + a) ≤ B * n * (1 + a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x2 B0) (by linarith)
  linarith

/-- The numbers for `c ≤ 2 n`, with `d = D / n`, `k = c / n`. -/
theorem smallNum {n d k : ℝ} (n0 : 0 < n) (n1 : n ≤ 1 / 10) (d0 : 0 < d) (d1 : d < 1) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (h1 : 66 / 100 * (d + 1) * (1 + n) < (k - 1) * (22 / 100) + 1 + n * d)
    (h2 : 66 / 100 * k < ((k - 1) * (22 / 100) + 1 + n * d) * d) : False := by
  have nd : n * d ≤ 1 / 10 * d := mul_le_mul_of_nonneg_right n1 d0.le
  have h3 : 66 / 100 * (d + 1) < (k - 1) * (22 / 100) + 1 := by
    have := mul_nonneg n0.le (show 0 ≤ 66 / 100 * (d + 1) - d by linarith)
    linarith
  have h4 : 66 / 100 * k < ((k - 1) * (22 / 100) + 1 + d / 10) * d :=
    h2.trans_le (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  rcases le_or_gt k (12 / 10) with a | a
  · have d2 : d < 59 / 100 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 d2.le), mul_nonneg d0.le (sub_nonneg.2 d2.le)]
  rcases le_or_gt k (16 / 10) with b | b
  · have d2 : d < 72 / 100 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 a.le) (sub_nonneg.2 d2.le), mul_nonneg d0.le (sub_nonneg.2 d2.le)]
  · have d2 : d < 86 / 100 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 b.le) (sub_nonneg.2 d2.le), mul_nonneg d0.le (sub_nonneg.2 d2.le)]

/-- There is no solution with `c ≤ 2 n`. -/
theorem smallA {n D g x a c : ℝ} (n0 : 0 < n) (n1 : n ≤ 1 / 10) (D0 : 0 < D) (hx : x = n - g * D)
    (ha : a = 1 + (n + D)) (nc : n ≤ c) (c2 : c ≤ 2 * n) (tw : c * g ≤ (c - n) * n * (1 + a) + a * n / (1 + n))
    (pb : (n + D) * (1 + n) * D < c * n) (q : a * x * (1 + n) < (1 + g) * (c * n)) : False := by
  have a0 : 0 < a := by linarith
  have Dn : D < n := by
    by_contra h
    rw [not_lt] at h
    have h1 := mul_le_mul (show 2 * n ≤ n + D by linarith) h n0.le (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + n by linarith) (mul_nonneg (show 0 ≤ n + D by linarith) D0.le)
    have h3 := mul_le_mul_of_nonneg_right c2 n0.le
    linarith
  have an : a * n / (1 + n) ≤ n + n * D := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (mul_nonneg n0.le n0.le) D0.le
    have := mul_nonneg n0.le n0.le
    rw [ha]; linarith
  have m : (c - n) * n * (1 + a) ≤ (c - n) * (22 / 100) := by
    have h1 := mul_le_mul n1 (show 1 + a ≤ 22 / 10 by linarith) (by linarith) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 nc)
    linarith
  have cg : c * g ≤ (c - n) * (22 / 100) + n + n * D := by linarith
  have gD : g * D ≤ 66 / 100 * n := by
    by_contra h
    rw [not_le] at h
    have c0 : 0 < c := by linarith
    have h1 := mul_lt_mul_of_pos_left h c0
    have h2 : 66 / 100 * n * c < ((c - n) * (22 / 100) + n + n * D) * D := by
      have := mul_le_mul_of_nonneg_right cg D0.le
      linarith
    have h3 : 66 / 100 * (n + D) * (1 + n) < (c - n) * (22 / 100) + n + n * D := by
      have h4 : 66 / 100 * ((n + D) * (1 + n) * D) < 66 / 100 * (c * n) := mul_lt_mul_of_pos_left pb (by norm_num)
      have h5 : (66 / 100 * (n + D) * (1 + n)) * D < (c * g) * D := by linarith
      exact (lt_of_mul_lt_mul_right h5 D0.le).trans_le cg
    obtain ⟨d, hd⟩ : ∃ d, D = d * n := ⟨D / n, (div_mul_cancel₀ _ n0.ne').symm⟩
    obtain ⟨k, hk⟩ : ∃ k, c = k * n := ⟨c / n, (div_mul_cancel₀ _ n0.ne').symm⟩
    subst hd hk
    have d0 : 0 < d := pos_of_mul_pos_left D0 n0.le
    have d1 : d < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) n0.le
    have k1 : 1 ≤ k := le_of_mul_le_mul_right (by rwa [one_mul]) n0
    have k2 : k ≤ 2 := le_of_mul_le_mul_right c2 n0
    refine smallNum n0 n1 d0 d1 k1 k2 ?_ ?_
    · refine lt_of_mul_lt_mul_right ?_ n0.le
      linarith
    · refine lt_of_mul_lt_mul_right ?_ (mul_nonneg n0.le n0.le)
      linarith
  have x1 : 34 / 100 * n ≤ x := by linarith
  have h1 : c + c * g ≤ 34 / 100 := by
    have h2 := mul_le_mul_of_nonneg_left (show D ≤ 1 / 10 by linarith) n0.le
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 n0.le
  have h4 : 1 * (34 / 100 * n) ≤ a * (1 + n) * x := by
    have h5 : 1 ≤ a * (1 + n) := by
      have := mul_le_mul (show 1 ≤ a by linarith) (show 1 ≤ 1 + n by linarith) zero_le_one a0.le
      linarith
    exact mul_le_mul h5 x1 (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- The bounds for `c ≥ 2 n`: successive improvements. -/
theorem smallB {n y D g B tau x a c t : ℝ} (n0 : 0 < n) (n1 : n ≤ 1 / 10) (y0 : 0 < y) (D0 : 0 < D) (g0 : 0 < g)
    (hx : x = n - g * D) (x0 : 0 < x) (ha : a = 1 + (n + D)) (hc : c = n + B) (c2 : 2 * n ≤ c) (ht : t = tau * D)
    (H1 : x * n + (1 + x) * t ≤ y) (six : ((1 + x) * B + g * D) * y / (x + y) ≤ c * n * tau - t ^ 2)
    (tw : c * g ≤ B * n * (1 + a) + a * n / (1 + n)) (c4 : ((1 + x) * B + g * D) * y ≤ x * a * n) (D2 : D ^ 2 < n)
    (q : a * x * (1 + n) < (1 + g) * (c * n)) :
    8 / 10 ≤ c ∧ 7 / 10 ≤ B ∧ g ≤ 34 / 10 * n ∧ D ≤ 14 / 10 * n ^ 2 ∧ 95 / 100 * n ≤ x ∧ y ≤ 16 / 10 * n ^ 2 := by
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have x2 : x ≤ n := by linarith
  have a0 : 0 < a := by linarith
  have c0 : 0 < c := by linarith
  have B0 : n ≤ B := by linarith
  have T0 : 0 < 1 + x := by linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + g * D := ⟨_, rfl⟩
  rw [← hJ] at six c4
  have BJ : B ≤ J := by
    have := mul_nonneg x0.le (show 0 ≤ B by linarith)
    linarith
  have J0 : 0 < J := by linarith
  have ty : t ≤ y := by
    have h1 := mul_pos x0 n0
    have h2 : 0 ≤ t := ht ▸ (by
      have htau : 0 ≤ tau := by
        by_contra h
        rw [not_le] at h
        have h3 := mul_neg_of_pos_of_neg (mul_pos c0 n0) h
        have h4 := div_nonneg (mul_nonneg J0.le y0.le) (show 0 ≤ x + y by linarith)
        have := sq_nonneg t
        linarith
      exact mul_nonneg htau D0.le)
    have := mul_nonneg x0.le h2
    linarith
  -- `J D ≤ c n (x + y)`
  have JD : J * D ≤ c * n * (x + y) := by
    have h1 : J * y ≤ c * n * tau * (x + y) := by
      rw [← div_le_iff₀ (by linarith)]
      have := sq_nonneg t
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 D0.le
    have h3 : c * n * tau * (x + y) * D = c * n * (x + y) * t := by rw [ht]; ring
    have h4 := mul_le_mul_of_nonneg_left ty (mul_nonneg (mul_nonneg c0.le n0.le) (show 0 ≤ x + y by linarith))
    have h5 : (J * D) * y ≤ (c * n * (x + y)) * y := by linarith
    exact le_of_mul_le_mul_right h5 y0
  -- `D` from a bound for `c / B` and one for `x + y`
  have stepD : ∀ k s : ℝ, 0 ≤ k → c ≤ k * B → x + y ≤ s → D ≤ k * s * n := by
    intro k s k0 ck xs
    have h1 := mul_le_mul_of_nonneg_right BJ D0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck n0.le) (show 0 ≤ x + y by linarith)
    have h3 := mul_le_mul_of_nonneg_left xs (mul_nonneg (mul_nonneg k0 (show 0 ≤ B by linarith)) n0.le)
    have h4 : B * D ≤ B * (k * s * n) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have stepy : ∀ b k : ℝ, 0 < b → b ≤ B → a * n ≤ k * b → y ≤ k * n := by
    intro b k b0 bB ak
    have h1 := mul_le_mul_of_nonneg_right (bB.trans BJ) y0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x2 a0.le) n0.le
    have h3 := mul_le_mul_of_nonneg_left ak n0.le
    have h4 : b * y ≤ b * (k * n) := by linarith
    exact le_of_mul_le_mul_left h4 b0
  -- `c + c g` from below, when `x ≥ lam n`
  have stepc : ∀ lam : ℝ, 0 ≤ lam → lam * n ≤ x → lam * (a * (1 + n)) ≤ c + c * g := by
    intro lam l0 lx
    have h1 := mul_le_mul_of_nonneg_left lx (mul_nonneg a0.le (show 0 ≤ 1 + n by linarith))
    have h2 : (lam * (a * (1 + n))) * n ≤ (c + c * g) * n := by linarith
    exact le_of_mul_le_mul_right h2 n0
  have a1 : 1 ≤ a * (1 + n) := by
    have := mul_le_mul (show 1 ≤ a by linarith) (show 1 ≤ 1 + n by linarith) zero_le_one a0.le
    linarith
  have D1 : D ≤ 317 / 1000 := by
    by_contra h
    rw [not_le] at h
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 317 / 1000) h.le 2
    linarith
  have Bc : B ≤ c := by linarith
  have an : a * n / (1 + n) ≤ n + n * D := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (mul_nonneg n0.le n0.le) D0.le
    have := mul_nonneg n0.le n0.le
    rw [ha]; linarith
  -- from `x = n - g D`
  have gDb : ∀ A Dc : ℝ, n * (1 + a) ≤ A → D ≤ Dc * c → g * D ≤ A * D + (n + n * D) * Dc := by
    intro A Dc hA hD
    have h1 : c * g ≤ c * A + (n + n * D) := by
      have h2 := mul_le_mul Bc hA (mul_nonneg n0.le (by linarith)) c0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right h1 D0.le
    have h4 := mul_le_mul_of_nonneg_left hD (show 0 ≤ n + n * D from add_nonneg n0.le (mul_nonneg n0.le D0.le))
    have h5 : c * (g * D) ≤ c * (A * D + (n + n * D) * Dc) := by linarith
    exact le_of_mul_le_mul_left h5 c0
  -- first round
  have aA : a ≤ 142 / 100 := by linarith
  have y2 : y ≤ 142 / 100 * n :=
    stepy n _ n0 B0 (by have := mul_le_mul_of_nonneg_right aA n0.le; linarith)
  have D3 : D ≤ 2 * (242 / 1000) * n := stepD 2 _ (by norm_num) (by linarith) (by linarith)
  have D4 : D ≤ 485 / 10000 := by linarith
  have aB : a ≤ 115 / 100 := by linarith
  have nA : n * (1 + a) ≤ 215 / 1000 := by
    have := mul_le_mul n1 (show 1 + a ≤ 215 / 100 by linarith) (by linarith) (by norm_num)
    linarith
  have nD1 : n + n * D ≤ 105 / 1000 := by
    have := mul_le_mul n1 (show 1 + D ≤ 105 / 100 by linarith) (by linarith) (by norm_num)
    linarith
  have nD2 : n + n * D ≤ 105 / 100 * n := by
    have := mul_le_mul_of_nonneg_left (show D ≤ 5 / 100 by linarith) n0.le
    linarith
  have cg1 : c * g ≤ c * (215 / 1000) + 105 / 1000 := by
    have := mul_le_mul Bc nA (mul_nonneg n0.le (by linarith)) c0.le
    linarith
  have x3 : 64 / 100 * n ≤ x := by
    have h1 := gDb _ (242 / 1000) nA (by linarith)
    have h2 := mul_le_mul_of_nonneg_right nD2 (show (0:ℝ) ≤ 242 / 1000 by norm_num)
    linarith
  have c3 : 44 / 100 ≤ c := by
    have h1 := stepc _ (by norm_num) x3
    have h2 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 64 / 100 by norm_num)
    linarith
  have B3 : 34 / 100 ≤ B := by linarith
  -- second round
  have y3 : y ≤ 34 / 100 * n := stepy _ _ (by norm_num) B3 (by
    have := mul_le_mul aB n1 n0.le (by norm_num)
    linarith)
  have D5 : D ≤ 13 / 10 * (134 / 1000) * n := stepD _ _ (by norm_num) (by linarith) (by linarith)
  have x4 : 92 / 100 * n ≤ x := by
    have h1 := gDb _ (40 / 100 * n) nA (by
      have := mul_le_mul_of_nonneg_left c3 n0.le
      linarith)
    have h2 := mul_le_mul_of_nonneg_right nD1 (show 0 ≤ 40 / 100 * n by linarith)
    linarith
  have c5 : 67 / 100 ≤ c := by
    have h1 := stepc _ (by norm_num) x4
    have h2 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 92 / 100 by norm_num)
    linarith
  have B5 : 57 / 100 ≤ B := by linarith
  -- third round
  have y4 : y ≤ 21 / 100 * n := stepy (57 / 100) (21 / 100) (by norm_num) B5 (by
    have := mul_le_mul aB n1 n0.le (by norm_num)
    linarith)
  have D6 : D ≤ 118 / 100 * (121 / 100 * n) * n := stepD _ _ (by norm_num) (by linarith) (by linarith)
  have D7 : D ≤ 143 / 100 * n ^ 2 := by linarith
  have n2 : n ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ n0.le n1 2
    linarith
  have D8 : D ≤ 15 / 1000 := by linarith
  have aC : a ≤ 1115 / 1000 := by linarith
  have anb : a * n / (1 + n) ≤ 1015 / 1000 * n := by
    have := mul_le_mul_of_nonneg_left (show D ≤ 15 / 1000 from D8) n0.le
    linarith
  have gb : ∀ b : ℝ, 0 < b → b ≤ c → g ≤ n * (2115 / 1000 + 1015 / 1000 / b) := by
    intro b b0 bc
    have h1 : B * n * (1 + a) ≤ c * (n * (2115 / 1000)) := by
      have := mul_le_mul Bc (mul_le_mul_of_nonneg_left (show 1 + a ≤ 2115 / 1000 by linarith) n0.le)
        (mul_nonneg n0.le (by linarith)) c0.le
      linarith
    have h2 : 1015 / 1000 * n ≤ c * (n * (1015 / 1000 / b)) := by
      have h3 := mul_le_mul_of_nonneg_right bc (mul_nonneg n0.le (div_nonneg (by norm_num : (0:ℝ) ≤ 1015 / 1000) b0.le))
      have e : b * (n * (1015 / 1000 / b)) = 1015 / 1000 * n := by field_simp
      linarith
    have h4 : c * g ≤ c * (n * (2115 / 1000 + 1015 / 1000 / b)) := by linarith
    exact le_of_mul_le_mul_left h4 c0
  have g1 : g ≤ 364 / 100 * n := by
    have h1 := gb _ (by norm_num) c5
    have h2 := mul_le_mul_of_nonneg_left (show 2115 / 1000 + 1015 / 1000 / (67 / 100) ≤ (364 / 100 : ℝ) by norm_num) n0.le
    linarith
  have x5 : ∀ G : ℝ, g ≤ G * n → 0 ≤ G → G ≤ 364 / 100 → 94 / 100 * n ≤ x := by
    intro G gG G0 G1
    have h1 := mul_le_mul gG D7 D0.le (mul_nonneg G0 n0.le)
    have h2 := mul_le_mul_of_nonneg_right G1 (mul_nonneg n0.le (sq_nonneg n))
    have h3 := mul_le_mul_of_nonneg_left n2 n0.le
    linarith
  have x6 := x5 _ g1 (by norm_num) le_rfl
  have c6 : 8 / 10 ≤ c := by
    have h1 := stepc _ (by norm_num) x6
    have h2 : (1 + n) * (1 + n) ≤ a * (1 + n) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show g ≤ 364 / 100 * n by linarith) c0.le
    have h4 : 94 / 100 * (1 + 2 * n) ≤ c * (1 + 364 / 100 * n) := by
      have := sq_nonneg n
      linarith
    by_contra h
    rw [not_le] at h
    have := mul_lt_mul_of_pos_right h (show 0 < 1 + 364 / 100 * n by linarith)
    linarith
  have B6 : 7 / 10 ≤ B := by linarith
  have g2 : g ≤ 34 / 10 * n := by
    have h1 := gb _ (by norm_num) c6
    have h2 := mul_le_mul_of_nonneg_left (show 2115 / 1000 + 1015 / 1000 / (8 / 10) ≤ (34 / 10 : ℝ) by norm_num) n0.le
    linarith
  have y5 : y ≤ 16 / 100 * n := stepy _ _ (by norm_num) B6 (by
    have := mul_le_mul aC n1 n0.le (by norm_num)
    linarith)
  have y6 : y ≤ 16 / 10 * n ^ 2 := by
    have h1 := stepy (7 / 10) (16 / 10 * n) (by norm_num) B6 (by
      have := mul_le_mul_of_nonneg_right (show a ≤ 112 / 100 by linarith) n0.le
      linarith)
    linarith
  have D9 : D ≤ 115 / 100 * (116 / 100 * n) * n := stepD _ _ (by norm_num) (by linarith) (by linarith)
  have D10 : D ≤ 14 / 10 * n ^ 2 := by
    have := sq_nonneg n
    linarith
  refine ⟨c6, B6, g2, D10, ?_, y6⟩
  have h1 := mul_le_mul g2 D10 D0.le (show 0 ≤ 34 / 10 * n by linarith)
  have h3 := mul_le_mul_of_nonneg_left n2 n0.le
  linarith

set_option maxHeartbeats 1000000 in
/-- The last step for small `n`, with `u = 1 - B`: (16) against the sharp form of (12). -/
theorem smallC {n y D g B tau x a c t : ℝ} (n0 : 0 < n) (n1 : n ≤ 1 / 10) (y0 : 0 < y) (D0 : 0 < D) (g0 : 0 < g)
    (hx : x = n - g * D) (ha : a = 1 + (n + D)) (hc : c = n + B) (ht : t = tau * D)
    (H1 : x * n + (1 + x) * t ≤ y) (tau0 : 0 < tau) (six : ((1 + x) * B + g * D) * y / (x + y) ≤ c * n * tau - t ^ 2)
    (c4 : ((1 + x) * B + g * D) * y ≤ x * a * n) (q : a * x * (1 + n) < (1 + g) * (c * n))
    (sharp : y < 1 → c * g ≤ B * x + max ((x * a * n - ((1 + x) * B + g * D) * y) / min (n + D + y) (y * (1 + 1 / n)))
      (B * (x * a * n - ((1 + x) * B + g * D) * y) / (n * (1 - y))))
    (c8 : 8 / 10 ≤ c) (g2 : g ≤ 34 / 10 * n) (D10 : D ≤ 14 / 10 * n ^ 2) (x6 : 95 / 100 * n ≤ x)
    (y6 : y ≤ 16 / 10 * n ^ 2) (hB : B < 1 + D) : False := by
  have n2 : n ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ n0.le n1 2
    linarith
  have nn : 0 < n ^ 2 := pow_pos n0 2
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have x2 : x ≤ n := by linarith
  have x0 : 0 < x := by linarith
  have T0 : 0 < 1 + x := by linarith
  have t0 : 0 < t := ht ▸ mul_pos tau0 D0
  have y3 : y ≤ 16 / 1000 := by linarith
  have D1 : D ≤ 15 / 1000 := by linarith
  have a0 : 0 < a := by linarith
  have c0 : 0 < c := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - B := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + g * D := ⟨_, rfl⟩
  rw [← hJ] at six c4 sharp
  have eJ : J = 1 + n - (1 + x) * u := by rw [hJ, hu, hx]; ring
  have J7 : 7 / 10 ≤ J := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + x by linarith) (show 0 ≤ B by linarith)
    linarith
  have J0 : 0 < J := by linarith
  have nh : g * D ≤ 34 / 10 * n * D := mul_le_mul_of_nonneg_right g2 D0.le
  have xy : x * n ≤ y := by
    have := mul_nonneg T0.le t0.le
    linarith
  -- `n (x + y) ≤ y (1 + n)`
  have yX : n * (x + y) ≤ y * (1 + n) := by linarith
  have c11 : c ≤ 113 / 100 := by linarith
  -- `t` from above and from below
  have tD : J * y * D ≤ c * n * t * (x + y) := by
    have h1 : J * y ≤ c * n * tau * (x + y) := by
      rw [← div_le_iff₀ (by linarith)]
      have := sq_nonneg t
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 D0.le
    have e : c * n * tau * (x + y) * D = c * n * t * (x + y) := by rw [ht]; ring
    linarith
  have JD : J * n * D ≤ c * n * t * (1 + n) := by
    have h1 := mul_le_mul_of_nonneg_left yX (mul_nonneg J0.le D0.le)
    have h2 := mul_le_mul_of_nonneg_right tD (show 0 ≤ 1 + n by linarith)
    have h3 : (J * n * D) * (x + y) ≤ (c * n * t * (1 + n)) * (x + y) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have JD2 : J * D ≤ c * t * (1 + n) := by
    refine le_of_mul_le_mul_right ?_ n0
    linarith
  have ty : t ≤ y - n ^ 2 + n * (g * D) := by
    have h1 := mul_nonneg x0.le t0.le
    have e : x * n = n ^ 2 - n * (g * D) := by rw [hx]; ring
    linarith
  have nhD : n * (g * D) ≤ 34 / 10 * n ^ 2 * D := by
    have := mul_le_mul_of_nonneg_left nh n0.le
    linarith
  have Jy : J * (y - n ^ 2) ≤ n ^ 2 * (D + (1 + x) * u) := by
    have h1 : x * a * n ≤ a * n ^ 2 := by
      have := mul_le_mul_of_nonneg_right x2 (mul_nonneg a0.le n0.le)
      linarith
    have e : a * n ^ 2 - J * n ^ 2 = n ^ 2 * (D + (1 + x) * u) := by rw [eJ, ha]; ring
    linarith
  have u0 : 0 < u := by
    by_contra h
    rw [not_lt] at h
    have J1 : 1 + n ≤ J := by
      have := mul_nonpos_of_nonneg_of_nonpos T0.le h
      linarith
    have h1 : y - n ^ 2 ≤ n ^ 2 * D := by
      have h2 : J * (y - n ^ 2) ≤ J * (n ^ 2 * D) := by
        have h3 := mul_nonpos_of_nonneg_of_nonpos T0.le h
        have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ J by linarith) (mul_nonneg nn.le D0.le)
        have h5 := mul_nonpos_of_nonneg_of_nonpos nn.le h3
        linarith
      exact le_of_mul_le_mul_left h2 J0
    have t2 : t ≤ 44 / 10 * n ^ 2 * D := by linarith
    have h6 := mul_le_mul_of_nonneg_right J1 D0.le
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul c11 t2 t0.le (by norm_num)) (show 0 ≤ 1 + n by linarith)
    have h8 : (1 + n) * D ≤ (1 + n) * (113 / 100 * (44 / 10 * n ^ 2 * D)) := by linarith
    have h9 := le_of_mul_le_mul_left h8 (show 0 < 1 + n by linarith)
    have h10 := mul_le_mul_of_nonneg_right n2 D0.le
    linarith
  have Tu : (1 + x) * u ≤ 11 / 10 * u := mul_le_mul_of_nonneg_right (by linarith) u0.le
  have y7 : y - n ^ 2 ≤ n ^ 2 * (143 / 100 * D + 158 / 100 * u) := by
    have h1 : J * (y - n ^ 2) ≤ J * (n ^ 2 * (143 / 100 * D + 158 / 100 * u)) := by
      have h2 := mul_le_mul_of_nonneg_right J7 (show 0 ≤ n ^ 2 * (143 / 100 * D + 158 / 100 * u) by positivity)
      have h3 := mul_le_mul_of_nonneg_left Tu nn.le
      have h4 := mul_nonneg nn.le D0.le
      have h5 := mul_nonneg nn.le u0.le
      linarith
    exact le_of_mul_le_mul_left h1 J0
  have D2 : D ≤ 31 / 10 * n ^ 2 * u := by
    have t2 : t ≤ n ^ 2 * (483 / 100 * D + 158 / 100 * u) := by linarith
    have h1 := mul_le_mul_of_nonneg_right J7 D0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul c11 t2 t0.le (by norm_num)) (show 0 ≤ 1 + n by linarith)
    have h3 : c * t * (1 + n) ≤ 113 / 100 * (n ^ 2 * (483 / 100 * D + 158 / 100 * u)) * (11 / 10) := by
      refine h2.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
      positivity
    have h4 := mul_le_mul_of_nonneg_right n2 D0.le
    have h5 := mul_nonneg nn.le u0.le
    linarith
  have nu : 0 ≤ n ^ 2 * u := mul_nonneg nn.le u0.le
  have hD : g * D ≤ 106 / 10 * n ^ 3 * u := by
    have h1 := mul_le_mul g2 D2 D0.le (show 0 ≤ 34 / 10 * n by linarith)
    have := mul_nonneg n0.le nu
    linarith
  -- (16)
  have low : (1 + n) ^ 2 - 14 / 100 * u < c + c * g := by
    have h1 : a * (1 + n) * x < (c + c * g) * n := by linarith
    have h2 : a * (1 + n) * (g * D) ≤ 124 / 100 * (106 / 10 * n ^ 3 * u) := by
      have h3 := mul_le_mul (show a ≤ 1115 / 1000 by linarith) (show 1 + n ≤ 11 / 10 by linarith) (by linarith) (by norm_num)
      exact mul_le_mul (h3.trans (by norm_num)) hD gD (by norm_num)
    have h4 : (1 + n) ^ 2 * n ≤ a * (1 + n) * n := by
      have := mul_le_mul_of_nonneg_right (show 1 + n ≤ a by linarith) (mul_nonneg (show 0 ≤ 1 + n by linarith) n0.le)
      linarith
    have h5 : a * (1 + n) * x = a * (1 + n) * n - a * (1 + n) * (g * D) := by rw [hx]; ring
    have h6 := mul_le_mul_of_nonneg_right n2 (mul_nonneg n0.le u0.le)
    have h7 : ((1 + n) ^ 2 - 14 / 100 * u) * n < (c + c * g) * n := by
      have := mul_nonneg n0.le u0.le
      linarith
    exact lt_of_mul_lt_mul_right h7 n0.le
  -- the sharp form of (12)
  have E0 : 0 ≤ x * a * n - J * y := by linarith
  have E1 : x * a * n - J * y ≤ 18 / 10 * (n ^ 2 * u) := by
    have h1 : x * a * n - J * y ≤ D * n ^ 2 + (1 + x) * u * y := by
      have h2 := mul_le_mul_of_nonneg_left (show n ^ 2 - n * (g * D) ≤ y by
        have e : x * n = n ^ 2 - n * (g * D) := by rw [hx]; ring
        linarith) (show 0 ≤ 1 + n by linarith)
      have h3 := mul_nonneg (mul_nonneg n0.le D0.le) gD
      have e : x * a * n - J * y = D * n ^ 2 + (1 + x) * u * y - n * D * (g * D)
          - ((1 + n) * y - (1 + n) * (n ^ 2 - n * (g * D))) := by
        rw [eJ, ha, hx]; ring
      linarith
    have h4 := mul_le_mul_of_nonneg_right D2 nn.le
    have h5 := mul_le_mul (show (1 + x) * u ≤ 11 / 10 * u from Tu) y6 y0.le (by positivity)
    have h6 := mul_le_mul_of_nonneg_right n2 nu
    linarith
  have nu2 : n * (n * u) ≤ 1 / 10 * (n * u) := mul_le_mul_of_nonneg_right n1 (mul_nonneg n0.le u0.le)
  have nu1 : n * u ≤ 1 / 10 * u := mul_le_mul_of_nonneg_right n1 u0.le
  have B1 : B ≤ 1 := by linarith
  have Lx : 95 / 100 * n ≤ min (n + D + y) (y * (1 + 1 / n)) := by
    refine le_min (by linarith) ?_
    refine le_of_mul_le_mul_right ?_ n0
    have e : y * (1 + 1 / n) * n = y * (n + 1) := by field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right x6 n0.le
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ n + 1 by linarith) y0.le
    linarith
  have m : max ((x * a * n - J * y) / min (n + D + y) (y * (1 + 1 / n))) (B * (x * a * n - J * y) / (n * (1 - y)))
      ≤ 19 / 100 * u := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) Lx)]
      have h1 := mul_le_mul_of_nonneg_left Lx (show 0 ≤ 19 / 100 * u by linarith)
      have := mul_nonneg n0.le u0.le
      linarith
    · rw [div_le_iff₀ (mul_pos n0 (by linarith))]
      have h1 := mul_le_mul_of_nonneg_right B1 E0
      have h2 := mul_le_mul_of_nonneg_left (show 984 / 1000 ≤ 1 - y by linarith) (show 0 ≤ 19 / 100 * u * n by positivity)
      have := mul_nonneg n0.le u0.le
      linarith
  have s := sharp (by linarith)
  have h1 : c + B * x ≤ 1 + 2 * n - u := by
    have h2 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ B by linarith)
    have h3 := mul_nonneg u0.le n0.le
    have e : B = 1 - u := by linarith
    rw [e] at h2
    rw [hc, e]; linarith
  linarith

/-- **Small `n`.** -/
theorem smallN {n y D g B tau : ℝ} (h : Reduced n y D g B tau) (n1 : n ≤ 1 / 10) : False := by
  have g0 := h.g_pos
  have n0 := h.n0
  have D0 := h.D0
  have B0 := h.B0
  have y1 := h.y1
  have y0 := h.y0
  have tau0 := h.tau0
  have h12 := h.twelve
  have hS := h.sharp
  have h6 := h.six
  have hq := h.q16
  have hpb := h.pb
  have H1 := h.H1
  have c4 := h.c4
  have t1 := h.t_lt_one
  have x0 := h.x0
  have xy := h.xn_le
  have B1 := h.B_lt
  dsimp only at h12 hS
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + (n + D) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = n + B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tau * D := ⟨_, rfl⟩
  rw [← hx] at h12 hS h6 hq H1 c4 x0 xy
  rw [← ha, ← hc] at h12 hS
  rw [show D * tau = t by rw [ht, mul_comm], ← hc] at h6
  rw [← ha, ← hc, ← ht] at hq
  rw [← hc, ← ht] at hpb
  rw [← ht] at H1 t1
  rw [← ha] at c4
  have gD : 0 ≤ g * D := (mul_pos g0 D0).le
  have x2 : x ≤ n := by linarith
  have t0 : 0 < t := ht ▸ mul_pos tau0 D0
  have a0 : 0 < a := by linarith
  have c0 : 0 < c := by linarith
  have nc : n ≤ c := by linarith
  have low : (1 - t) * (c * n - t * D) ≤ c * n := by
    have h0 : 0 < c * n - t * D := by
      have h1 : 0 < (1 - t) * (c * n - t * D) :=
        lt_trans (mul_pos (mul_pos (by linarith) (by linarith)) D0) hpb
      exact pos_of_mul_pos_right h1 (by linarith)
    have := mul_nonneg t0.le h0.le
    have := mul_nonneg t0.le D0.le
    linarith
  have pb : (n + D) * (1 + n) * D < c * n := hpb.trans_le low
  have q : a * x * (1 + n) < (1 + g) * (c * n) := hq.trans_le (mul_le_mul_of_nonneg_left low (by linarith))
  obtain ⟨L, hL⟩ : ∃ L, L = min (n + D + y) (y * (1 + 1 / n)) := ⟨_, rfl⟩
  rw [← hL] at h12
  have L0 : 0 < L := by
    rw [hL]; exact lt_min (by linarith) (mul_pos y0 (add_pos one_pos (div_pos one_pos n0)))
  have tw := smallTwelve n0 y1 y0.le D0.le g0.le B0.le x0 x2 a0.le L0 (smallL n0 D0.le x2 xy hL) h12
  have D2 : D ^ 2 < n := by
    have h1 : c * n ≤ a * n := mul_le_mul_of_nonneg_right (by linarith) n0.le
    have h2 := pb.trans_le h1
    have h3 : (1 + n) * D ^ 2 + n ^ 2 * D < (1 + n) * n := by rw [ha] at h2; linarith
    have h4 := mul_nonneg (sq_nonneg n) D0.le
    have h5 : (1 + n) * D ^ 2 < (1 + n) * n := by linarith
    exact lt_of_mul_lt_mul_left h5 (by linarith)
  rcases le_total c (2 * n) with c2 | c2
  · have e1 : c - n = B := by linarith
    exact smallA n0 n1 D0 hx ha nc c2 (by rw [e1]; exact tw) pb q
  · obtain ⟨c8, B7, g2, D10, x6, y6⟩ := smallB n0 n1 y0 D0 g0 hx x0 ha hc c2 ht H1 h6 tw c4 D2 q
    exact smallC n0 n1 y0 D0 g0 hx ha hc ht H1 tau0 h6 c4 q hS c8 g2 D10 x6 y6 B1

/-- No solution with `y ≤ 1`, `n ≤ 1/10` and `Worst`. -/
theorem smallN_of_worst (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) (n1 : S.n ≤ 1 / 10)
    (worst : Worst S.n S.beta S.b S.x S.t S.r) : False := by
  obtain ⟨tau, h⟩ := reduced_of_solution S M0 y1 worst
  exact smallN h n1

/-! ## Small `n` with `v > 0` -/

/-- If the constant coefficient of `Q` in `v` is not positive and `n ≤ 1/10`, then neither is the linear one (`kap ≥ beta`). -/
theorem smallV {n beta b t r kap J : ℝ} (n0 : 0 < n) (n1 : n ≤ 1 / 10) (nb : n < beta) (D2 : (beta - n) ^ 2 < n * (1 + n))
    (bt : beta * t < n) (t0 : 0 < t) (r0 : 0 ≤ r) (tR : t ≤ 1 + r) (b1 : 1 ≤ b) (kb : beta ≤ kap)
    (Jb : t ≤ 25 / 100 → 40 / 100 * b ≤ J) (six : J * (beta - n + beta * r) ≤ b * t * (1 + n))
    (c0 : (1 + r - t) * (b * n - t * beta) ≤ kap * (1 + r + n) * (beta - n + beta * r)) :
    (1 + r - t) * (b * n - t * beta - b * t) + t * (n + t) * beta
      - kap * ((1 + r + n) * t + (1 + r - t) * (beta - n + beta * r)) ≤ 0 := by
  have beta0 : 0 < beta := n0.trans nb
  have kap0 : 0 ≤ kap := beta0.le.trans kb
  have beta1 : beta ≤ 45 / 100 := by
    by_contra h
    rw [not_le] at h
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 35 / 100) (show 35 / 100 ≤ beta - n by linarith) 2
    have h2 := mul_le_mul n1 (show 1 + n ≤ 11 / 10 by linarith) (by linarith) (by norm_num)
    linarith
  have F0 : 0 ≤ beta - n + beta * r := by have := mul_nonneg beta0.le r0; linarith
  -- the bound for the linear coefficient
  have ub : (1 + r - t) * (b * n - t * beta - b * t) + t * (n + t) * beta
      - kap * ((1 + r + n) * t + (1 + r - t) * (beta - n + beta * r))
      ≤ kap * ((n + t) * (beta - n + beta * r) - (1 + r + n) * t) + t * ((n + t) * beta - (1 + r - t) * b) := by
    linarith
  refine ub.trans ?_
  have mb : (n + t) * beta ≤ 145 / 1000 := by
    have := mul_le_mul n1 beta1 beta0.le (by norm_num)
    linarith
  rcases le_total t (25 / 100) with th | th
  · have h1 : (n + t) * beta - (1 + r - t) * b ≤ 0 := by
      have := mul_le_mul (show 75 / 100 ≤ 1 + r - t by linarith) b1 zero_le_one (by linarith)
      linarith
    have h2 : (n + t) * (beta - n + beta * r) - (1 + r + n) * t ≤ 0 := by
      have J1 := Jb th
      have h3 := mul_le_mul_of_nonneg_right J1 F0
      have h4 : b * (40 / 100 * (beta - n + beta * r)) ≤ b * (t * (1 + n)) := by linarith
      have h5 := le_of_mul_le_mul_left h4 (by linarith)
      have h6 := mul_le_mul_of_nonneg_right (show n + t ≤ 35 / 100 by linarith) F0
      have h7 := mul_le_mul_of_nonneg_left (show 1 + n ≤ 11 / 10 by linarith) t0.le
      have h8 := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + r + n by linarith) t0.le
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos kap0 h2
    have := mul_nonpos_of_nonneg_of_nonpos t0.le h1
    linarith
  · have t1 : t < 1 := by
      have h1 := mul_lt_mul_of_pos_right nb t0
      by_contra h
      rw [not_lt] at h
      have := mul_le_mul_of_nonneg_left h n0.le
      linarith
    have D3 : (beta - n) * t ≤ n * (1 - t) := by linarith
    have rm : r * ((n + t) * beta - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r0 (by linarith)
    -- `(1 + r + n) t - m F ≥ t m`
    have key : (n + t) * (beta - n + beta * r) - (1 + r + n) * t + (if 85 / 100 ≤ t then t * (n + t) else 0) ≤ 0 := by
      have tt := mul_le_mul_of_nonneg_left th t0.le
      have nm : n * (n + t) ≤ 1 / 10 * (1 / 10 + t) := mul_le_mul n1 (by linarith) (by linarith) (by norm_num)
      have nD : (n + t) * ((beta - n) * t) ≤ (n + t) * (n * (1 - t)) := mul_le_mul_of_nonneg_left D3 (by linarith)
      split_ifs with h
      · have h1 : n * (n + t) ≤ t * t := by
          have := mul_le_mul_of_nonneg_left h t0.le
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 t1.le)
        have h3 : ((n + t) * (beta - n) - t * (1 - t)) * t ≤ 0 := by linarith
        have h4 := nonpos_of_mul_nonpos_left h3 t0
        linarith
      · have h1 : n * (n + t) ≤ t * t * (1 + n) := by
          have h5 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + n by linarith) (mul_self_nonneg t)
          linarith
        have h2 : (n + t) * (n * (1 - t)) ≤ t * t * (1 + n) := by
          have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith) (mul_nonneg n0.le (show 0 ≤ n + t by linarith))
          linarith
        have h3 : ((n + t) * (beta - n) - (1 + n) * t) * t ≤ 0 := by linarith
        have h4 := nonpos_of_mul_nonpos_left h3 t0
        linarith
    rcases le_total (15 / 100) (1 + r - t) with R | R
    · have h1 : (n + t) * beta - (1 + r - t) * b ≤ 0 := by
        have := mul_le_mul R b1 zero_le_one (by linarith)
        linarith
      have h2 : (n + t) * (beta - n + beta * r) - (1 + r + n) * t ≤ 0 := by
        have : 0 ≤ (if 85 / 100 ≤ t then t * (n + t) else 0) := by
          split_ifs
          · exact mul_nonneg t0.le (by linarith)
          · exact le_rfl
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos kap0 h2
      have := mul_nonpos_of_nonneg_of_nonpos t0.le h1
      linarith
    · have th2 : 85 / 100 ≤ t := by linarith
      rw [ite_eq_left th2] at key
      have h2 := mul_le_mul_of_nonneg_left (show (n + t) * (beta - n + beta * r) - (1 + r + n) * t ≤ -(t * (n + t)) by linarith) kap0
      have h3 := mul_le_mul_of_nonneg_right kb (mul_nonneg t0.le (show 0 ≤ n + t by linarith))
      have h4 : 0 ≤ t * ((1 + r - t) * b) := mul_nonneg t0.le (mul_nonneg (by linarith) (by linarith))
      linarith

/-- For a solution with `y ≤ 1` and `n ≤ 1/10`, `v > 0` is not worse than `v = 0`: `Worst` holds. -/
theorem worst_of_small (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) (n1 : S.n ≤ 1 / 10) :
    Worst S.n S.beta S.b S.x S.t S.r := by
  have five := fiveMore S M0
  have x0 := S.x0
  have B00 := five.B0
  have J00 := five.J0
  have U22 := five.U22
  obtain ⟨n, y, beta, b, x, t, p, r, j, n0, y0, beta0, t0, p0, r0, pj, jx, pbeta, Rpn, b1, yb, B0, e0, wall, H1', H2, H3, H4⟩ := S
  obtain ⟨q, l, sig, v, q0, l0, sig0, v0, vn, l1, S1, S2, S3, S4, S6, S9⟩ := M0
  dsimp only at *
  have yr0 := mul_pos y0 r0
  have nb : n < beta := by linarith
  have b0 : 0 ≤ b := by linarith
  have tR : t ≤ 1 + r := by linarith
  have F0 : 0 < beta - n + beta * r := by have := mul_pos beta0 r0; linarith
  have U0 : 0 < beta - x := (mul_pos (mul_pos (by linarith : 0 < 1 + beta) p0) x0).trans U22
  have h16 := sixteenZero t0.le n0.le p0.le b0 v0 vn.le l0 tR Rpn.le five.sixteen
  have k1 : (1 + beta) * x / (beta - x) * p < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one U0]; linarith
  have kp : max ((1 + beta) * x / (beta - x)) beta * p < 1 := by
    rw [max_mul_of_nonneg _ _ p0.le]; exact max_lt k1 (by linarith)
  have qm := qPos t0 n0.le v0 p0 (beta0.le.trans (le_max_right _ _)) kp tR F0 h16
  have qb := qPos t0 n0.le v0 p0 beta0.le (by linarith) tR F0 h16
  have ca : b - t ≤ 1 + beta := by
    have h := (five.eighteen y1).2
    have : 0 ≤ x * (beta - n) / (1 + x) := div_nonneg (mul_nonneg x0.le (by linarith)) (by linarith)
    linarith
  have bt : beta * t < n := by
    have h1 := mul_le_mul_of_nonneg_left H2 beta0.le
    have h2 := mul_lt_mul_of_pos_right pbeta n0
    linarith
  -- `D ^ 2 < n (1 + n)`
  have D2 : (beta - n) ^ 2 < n * (1 + n) := by
    have s0 : 0 < t + v := by linarith
    have R1 : 0 < 1 + r - t := by
      rcases tR.lt_or_eq with h | h
      · linarith
      · have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith) beta0.le
        have h2 := mul_le_mul_of_nonneg_right vn.le n0.le
        linarith
    have h1 : beta * (beta - n + beta * r) < b * (n - v) - t * beta := by
      have h2 : (1 + r - t) * (t + v) * (beta * (beta - n + beta * r))
          < (1 + r - t) * (t + v) * (b * (n - v) - t * beta) := by
        unfold Q at qb
        have h3 : 0 < beta * (t * (n + t) * (beta - n + beta * r)) :=
          mul_pos beta0 (mul_pos (mul_pos t0 (by linarith)) F0)
        have h4 : 0 ≤ beta * v * ((1 + r - t) * (t + v)) := mul_nonneg (mul_nonneg beta0.le v0) (mul_pos R1 s0).le
        linarith
      exact lt_of_mul_lt_mul_left h2 (mul_pos R1 s0).le
    have h2 : b * (n - v) - t * beta ≤ (1 + beta) * n := by
      have h3 := mul_le_mul_of_nonneg_left (show n - v ≤ n by linarith) b0
      have h4 := mul_le_mul_of_nonneg_right ca n0.le
      have h5 := mul_le_mul_of_nonneg_left nb.le t0.le
      linarith
    have h3 : beta * (beta - n) ≤ beta * (beta - n + beta * r) :=
      mul_le_mul_of_nonneg_left (by have := mul_pos beta0 r0; linarith) beta0.le
    linarith
  -- (6) at `v = 0`
  have eJ : (1 + x) * (b - (n + t)) + (n - x + y * r) = J n y (b - t) x r := by unfold J; ring
  have eF : beta - n + beta * r = F n (beta - n) r := by unfold F; ring
  have J0r : 0 < J n y (b - t) x r := eJ ▸ J00
  have X0 : 0 < x + y := by linarith
  have d0 : 0 < n - v := by linarith
  have s0 : 0 < t + v := by linarith
  have six0 : J n y (b - t) x r * (y * F n (beta - n) r + v * (beta + y)) / (x + y) + (1 + beta) * (n - v) * (v + y * r)
      + (t + v) ^ 2 * beta ≤ b * (t + v) * (n - v) := by
    have h := five.six
    dsimp only at h
    rw [eJ, eF] at h
    exact sixZero (x := y * r) (Y := y * (n - v + (1 + r)) + v) J0r.le X0.le l0
      (add_nonneg (mul_nonneg y0.le (by linarith)) v0) (mul_nonneg (mul_nonneg b0 s0.le) d0.le) h
  have ayr : (1 + beta) * (y * r) ≤ b * t := by
    have h := five.nine y1
    dsimp only at h
    have h1 : 0 ≤ beta * n * v := mul_nonneg (mul_nonneg beta0.le n0.le) v0
    have h2 : 0 ≤ (b - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ beta * (2 * t * v + t ^ 2) := mul_nonneg beta0.le (add_nonneg (mul_nonneg (by linarith) v0) (sq_nonneg _))
    have h4 : 0 ≤ (t + v) ^ 2 * l := mul_nonneg (sq_nonneg _) l0
    have h5 : 0 ≤ (b - 1) * (1 + x) * y * (beta - n + beta * r + (n - v + (1 + r)) * l) / (x + y) := by
      refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) y0.le) ?_) X0.le
      exact add_nonneg F0.le (mul_nonneg (by linarith) l0)
    have h6 : (n - v) * ((1 + beta) * (y * r)) ≤ b * t * ((n - v) * (1 - l)) := by linarith
    have h7 : 0 ≤ b * t * (n - v) * l := mul_nonneg (mul_nonneg (mul_nonneg b0 t0.le) d0.le) l0
    refine le_of_mul_le_mul_left ?_ d0
    linarith
  have Jb : (1 + x) * (b - 1) ≤ J n y (b - t) x r := by
    have e : J n y (b - t) x r - (1 + x) * (b - 1) = (y * (1 + r) - x * (n + t) - t) + (1 - y) := by unfold J; ring
    linarith
  have h6 := sixV (J := J n y (b - t) x r) (X := x + y) (a := 1 + beta) rfl rfl n0 x0.le y0 y1 beta0.le t0.le b1 v0 Jb nb.le
    ayr (by rw [eF]; exact six0)
  rw [← eJ] at h6
  -- `x n < y`
  have yrt : y * r < t := by
    have h1 : 0 ≤ ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (y * (beta - n + beta * r)) / (x + y) :=
      div_nonneg (mul_nonneg J00.le (mul_nonneg y0.le F0.le)) X0.le
    have h2 : b * t * n - t ^ 2 * beta < (1 + beta) * n * t := by
      have h3 := mul_le_mul_of_nonneg_right ca (mul_nonneg t0.le n0.le)
      have h4 := mul_lt_mul_of_pos_left nb (mul_pos t0 t0)
      linarith
    have h5 : (1 + beta) * n * (y * r) < (1 + beta) * n * t := by linarith
    exact lt_of_mul_lt_mul_left h5 (mul_nonneg (by linarith) n0.le)
  have xy : x * n ≤ y := by
    have h1 : x * (n + t) < y := by linarith
    have := mul_pos x0 t0
    linarith
  have sx : ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (beta - n + beta * r) ≤ b * t * (1 + n) := by
    obtain ⟨K, hK⟩ : ∃ K, K = (1 + x) * (b - (n + t)) + (n - x + y * r) := ⟨_, rfl⟩
    rw [← hK] at h6 ⊢
    have K0 : 0 ≤ K := hK ▸ J00.le
    have h1 : K * (y * (beta - n + beta * r)) / (x + y) ≤ b * t * n := by
      have h2 : 0 ≤ (1 + beta) * n * (y * r) := mul_nonneg (mul_nonneg (by linarith) n0.le) yr0.le
      have h3 : 0 ≤ t ^ 2 * beta := mul_nonneg (sq_nonneg _) beta0.le
      linarith
    rw [div_le_iff₀ X0] at h1
    have h2 := mul_le_mul_of_nonneg_left (show n * (x + y) ≤ y * (1 + n) by linarith) (mul_nonneg K0 F0.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + n by linarith)
    have h4 : (K * (beta - n + beta * r)) * (n * (x + y)) ≤ (b * t * (1 + n)) * (n * (x + y)) := by linarith
    exact le_of_mul_le_mul_right h4 (mul_pos n0 X0)
  have Jlow : t ≤ 25 / 100 → 40 / 100 * b ≤ (1 + x) * (b - (n + t)) + (n - x + y * r) := by
    intro th
    have x1 : x ≤ 45 / 100 := by
      have h1 : beta ≤ 45 / 100 := by
        by_contra h
        rw [not_le] at h
        have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 35 / 100) (show 35 / 100 ≤ beta - n by linarith) 2
        have h2 := mul_le_mul n1 (show 1 + n ≤ 11 / 10 by linarith) (by linarith) (by norm_num)
        linarith
      linarith
    rcases le_total 1 (b - (n + t)) with h | h
    · have := mul_nonneg x0.le (sub_nonneg.2 h)
      linarith
    · have := mul_le_mul_of_nonneg_right x1 (sub_nonneg.2 h)
      linarith
  -- conclude
  unfold Worst
  by_contra hw
  rw [not_lt] at hw
  have c1 := smallV (J := (1 + x) * (b - (n + t)) + (n - x + y * r)) n0 n1 nb D2 bt t0 r0.le tR b1 (le_max_right _ _) Jlow sx hw
  rw [qExpand] at qm
  have h1 := mul_nonpos_of_nonpos_of_nonneg c1 v0
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + r - t by linarith)
    (show 0 ≤ b + max ((1 + beta) * x / (beta - x)) beta from add_nonneg b0 (beta0.le.trans (le_max_right _ _)))) (sq_nonneg v)
  have h3 := mul_nonpos_of_nonneg_of_nonpos t0.le (sub_nonpos.2 hw)
  linarith

/-- There is no solution with `y ≤ 1` and `n ≤ 1/10`. -/
theorem no_solution_small (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) (n1 : S.n ≤ 1 / 10) : False :=
  smallN_of_worst S M0 y1 n1 (worst_of_small S M0 y1 n1)

end MinimalityExtra.PentagonalBipyramid.SmallY
