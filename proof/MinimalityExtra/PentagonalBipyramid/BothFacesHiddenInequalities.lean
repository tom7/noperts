module

public import Mathlib

@[expose] public section

/-!
# Two inequalities in the reduced letters

The last region of the case where the faces `045`, `046` are hidden needs two inequalities between positive numbers; no geometry is used. With
`B = w + g`, `R = 1 + r`, `p = P / r`, `b = be p`, `s = y / b`. They are `sweepInequality` and `outlineInequality`, by the sign of `reducedP1`.

`outlineInequality` follows from the stronger `outlineInequality_strong`, which uses neither the sign of `reducedP1` nor the last two hypotheses of `Reduced`.
`sweepInequality` rescales `w, g, y` by `z / P`: `W = w z / P`, `C = g z / P`, `Z = y z / P`, `v = (w + g) r / P`.
-/

namespace MinimalityExtra.PentagonalBipyramid

/-! ## The letters -/

/-- The hypotheses on the reduced letters. -/
structure Reduced (w g r y P z be q b s : ℝ) : Prop where
  w0 : 0 < w
  g0 : 0 < g
  r0 : 0 < r
  y0 : 0 < y
  P0 : 0 < P
  z0 : 0 < z
  be0 : 0 < be
  q0 : 0 < q
  hb : b = be * (P / r)
  hs : s = y / b
  h1 : 1 + w < P
  h2 : P < z * y
  h3 : P < z * g
  h4 : P * y ≤ (w + g) * (1 + r) * r
  h5 : g + (w + g) * r < be * (w - (w + g) * s)
  h6 : w + y < q
  h7 : P / r / (w + g) < q * z
  h8 : w + y ≤ b

/-- The expression whose sign separates the two claims. -/
noncomputable def reducedP1 (w g r P z be s : ℝ) : ℝ := (be * z - 1) * (g + (w + g) * r) - be * (P / r - (w + g)) * (1 + r - s)

/-! ## The inequality for `0 ≤ reducedP1` -/

private lemma two_bounds {x t d r m k : ℝ} (x0 : 0 < x) (d0 : 0 < d) (r0 : 0 < r) (m0 : 0 < m) (k0 : 0 < k)
    (h5 : t * (d + r) < k * r * m) (hx : x * r * m < 1) : x * t * d / k < x * m * d ∧ x * t * d / k < 1 := by
  have key : x * t * d / k * (d + r) < x * m * d * r := by
    have e : x * t * d / k * (d + r) = x * d * (t * (d + r)) / k := by ring
    rw [e, div_lt_iff₀ k0]
    have := mul_lt_mul_of_pos_left h5 (mul_pos x0 d0)
    linear_combination this
  have h1 : x * t * d / k < x * m * d := by
    refine lt_of_mul_lt_mul_right (key.trans_le ?_) (add_pos d0 r0).le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨h1, ?_⟩
  have h2 : x * t * d / k * (d + r) < 1 * (d + r) := by
    refine key.trans ?_
    have : x * r * m * d < d := by simpa using mul_lt_mul_of_pos_right hx d0
    have e : x * m * d * r = x * r * m * d := by ring
    linarith
  exact lt_of_mul_lt_mul_right h2 (add_pos d0 r0).le

private lemma square_cert {x a d r m : ℝ} (a0 : 0 < a) (d0 : 0 < d) (r0 : 0 < r) (m0 : 0 < m) (m1 : m < 1) (had : a + d = 1) :
    0 ≤ d + r + x ^ 2 * d / ((1 - m) * (1 + r)) - (2 + m) * x * d := by
  have n0 : 0 < 1 - m := by linarith
  have R0 : 0 < 1 + r := by linarith
  have e : d + r + x ^ 2 * d / ((1 - m) * (1 + r)) - (2 + m) * x * d
      = a * r + d / ((1 - m) * (1 + r)) * (x - (1 - m) * (1 + r) * (1 + m / 2)) ^ 2 + d * (1 + r) * m ^ 2 * (3 + m) / 4 := by
    obtain rfl : a = 1 - d := by linarith
    field_simp
    ring
  rw [e]
  positivity

private lemma small_first {x a r z m k : ℝ} (r0 : 0 < r) (z0 : 0 < z) (m0 : 0 < m) (m1 : m < 1) (ha : k * r * m = a)
    (hz : k * x < z * ((1 - m) * (1 + r))) : 4 * x * a / (1 + r) ≤ z * r := by
  rw [div_le_iff₀ (by linarith)]
  have h1 : 4 * m * (1 - m) ≤ 1 := by nlinarith only [sq_nonneg (1 - 2 * m)]
  have h2 := mul_le_mul_of_nonneg_left hz.le (show (0 : ℝ) ≤ 4 * r * m by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ z * r * (1 + r) by positivity)
  subst ha
  linear_combination h2 + h3

private lemma small_second {x z d r m k : ℝ} (x0 : 0 < x) (r0 : 0 < r) (d0 : 0 < d) (m1 : m < 1) (k0 : 0 < k)
    (hz : k * x < z * ((1 - m) * (1 + r))) : x ^ 2 * d / ((1 - m) * (1 + r)) < x * z * d / k := by
  have nR : 0 < (1 - m) * (1 + r) := mul_pos (by linarith) (by linarith)
  rw [div_lt_div_iff₀ nR k0]
  have := mul_lt_mul_of_pos_left hz (mul_pos x0 d0)
  linear_combination this

private lemma z_bound {x y z P r m k : ℝ} (z0 : 0 < z) (k0 : 0 < k) (h2 : P < z * y) (hxn : x ≤ (1 - m) * P)
    (hy : y * k ≤ 1 + r) (m1 : m < 1) : k * x < z * ((1 - m) * (1 + r)) := by
  have n0 : 0 < 1 - m := by linarith
  have h1 : k * P < z * (1 + r) := by
    have a := mul_lt_mul_of_pos_left h2 k0
    have b := mul_le_mul_of_nonneg_left hy z0.le
    linear_combination a + b
  have h3 := mul_le_mul_of_nonneg_left hxn k0.le
  have h4 := mul_lt_mul_of_pos_left h1 n0
  linear_combination h3 + h4

private lemma small_bracket {x a d r : ℝ} (x0 : 0 < x) (a0 : 0 < a) (r0 : 0 < r) (r1 : r ≤ 1) (had : a + d = 1) :
    0 ≤ x * (2 * d + 4 * a / (1 + r) - (1 + r)) := by
  have R0 : 0 < 1 + r := by linarith
  have e : 2 * d + 4 * a / (1 + r) - (1 + r) = (1 - r) * (1 + r + 2 * a) / (1 + r) := by
    obtain rfl : d = 1 - a := by linarith
    field_simp
    ring
  rw [e]
  have : 0 ≤ 1 - r := by linarith
  positivity

private lemma large_first {x y z P r : ℝ} (r0 : 0 < r) (y0 : 0 < y) (h2 : P < z * y)
    (hxy : x * y * r < P) : x * r ^ 2 < z * r := by
  refine lt_of_mul_lt_mul_right ?_ y0.le
  have a := mul_lt_mul_of_pos_right hxy r0
  have b := mul_lt_mul_of_pos_right h2 r0
  linear_combination a + b

/-- The second inequality without the sign of `reducedP1` and without the hypotheses on `q * z` and `b`. -/
private theorem outlineInequality_strong {w g r y P z be q b s : ℝ} (w0 : 0 < w) (g0 : 0 < g) (r0 : 0 < r) (y0 : 0 < y) (z0 : 0 < z) (be0 : 0 < be)
    (hb : b = be * (P / r)) (hs : s = y / b) (h1 : 1 + w < P) (h2 : P < z * y) (h3 : P < z * g)
    (h4 : P * y ≤ (w + g) * (1 + r) * r) (h5 : g + (w + g) * r < be * (w - (w + g) * s)) (h6 : w + y < q)
    {T : ℝ} (T0 : 0 < T) (hT : T * (P / r) + w ≤ P) (hTq : T * q ≤ 1) :
    s + (T * (b + g) + r) / be < T * (z * g - P) + z * r + (1 + r) + T * y / be := by
  have P0 : 0 < P := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = P / r := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ div_pos P0 r0
  have hpr : p * r = P := by rw [hp]; exact div_mul_cancel₀ P r0.ne'
  obtain ⟨B, hB⟩ : ∃ B, B = w + g := ⟨_, rfl⟩
  have B0 : 0 < B := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = T * p := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ mul_pos T0 p0
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / be := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = w / B := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = g / B := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = p / B := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = w / P := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos w0 B0
  have d0 : 0 < d := hd ▸ div_pos g0 B0
  have k0 : 0 < k := hk ▸ div_pos p0 B0
  have m0 : 0 < m := hm ▸ div_pos w0 P0
  have m1 : m < 1 := by rw [hm, div_lt_one P0]; linarith
  have had : a + d = 1 := by rw [ha, hd, ← add_div, ← hB, div_self B0.ne']
  have krm : k * r * m = a := by
    rw [hk, hm, ha, ← hpr]
    field_simp
  have hxn : x ≤ (1 - m) * P := by
    have : (1 - m) * P = P - w := by rw [hm]; field_simp
    rw [this, hx, hp]; linarith
  have hxq : x * (w + y) < p := by
    have e : x * q ≤ p := by
      have := mul_le_mul_of_nonneg_right hTq p0.le
      rw [hx]; linear_combination this
    exact (mul_lt_mul_of_pos_left h6 x0).trans_le e
  have hxrm : x * r * m < 1 := by
    have e : x * r * m = x * w / p := by
      rw [hm, ← hpr]
      field_simp
    rw [e, div_lt_one p0]
    have := mul_pos x0 y0
    linear_combination hxq + this
  have h5' : s + t * (d + r) < a := by
    have hbs : be * s = y / p := by
      rw [hs, hb, ← hp]
      field_simp
    have e : a - (s + t * (d + r)) = (be * (w - B * s) - (g + B * r)) / (be * B) := by
      rw [ha, hd, ht]
      field_simp
      ring
    have : 0 < a - (s + t * (d + r)) := by
      rw [e]
      exact div_pos (by rw [hB]; linarith) (mul_pos be0 B0)
    linarith
  have s0 : 0 < s := by
    rw [hs, hb, ← hp]; positivity
  have h5'' : t * (d + r) < k * r * m := by rw [krm]; linarith
  obtain ⟨b1, b2⟩ := two_bounds x0 d0 r0 m0 k0 h5'' hxrm
  -- the difference of the two sides
  have F : T * (z * g - P) + z * r + (1 + r) + T * y / be - (s + (T * (b + g) + r) / be)
      = (1 + r - s - r * t) + z * r + x * z * d / k - x * (1 + r) + x * t * y / p - x * t * d / k := by
    have eT : T = x / p := by rw [hx]; field_simp
    have eg : g = d * B := by rw [hd]; field_simp
    have ek : B = p / k := by rw [hk]; field_simp
    rw [hb, ← hp, ht, eg, ek, ← hpr, eT]
    field_simp
    ring
  have F9 : d + r + z * r + x * z * d / k - x * (1 + r) - x * t * d / k
      < T * (z * g - P) + z * r + (1 + r) + T * y / be - (s + (T * (b + g) + r) / be) := by
    rw [F]
    have h6' : 0 < x * t * y / p := by positivity
    have h7 : 0 ≤ t * d := by positivity
    have e : d + r = 1 + r - a := by linarith
    have e2 : t * (d + r) = t * d + r * t := by ring
    linarith
  rw [← sub_pos]
  refine lt_trans' F9 ?_
  rcases le_or_gt r 1 with r1 | r1
  · have hy : y * k ≤ 1 + r := by
      rw [hk, ← mul_div_assoc, div_le_iff₀ B0]
      refine le_of_mul_le_mul_right ?_ r0
      rw [hB]
      linear_combination h4 + y * hpr
    have hz := z_bound z0 k0 h2 hxn hy m1
    have c1 := small_first (x := x) r0 z0 m0 m1 krm hz
    have c2 := small_second x0 r0 d0 m1 k0 hz
    have c3 := square_cert (x := x) a0 d0 r0 m0 m1 had
    have c4 := small_bracket x0 a0 r0 r1 had
    linear_combination c1 + c2 + c3 + c4 + b1
  · have hxy : x * y * r < P := by
      have : x * y < p := by
        have := mul_pos x0 w0
        linear_combination hxq + this
      rw [← hpr]; exact mul_lt_mul_of_pos_right this r0
    have c1 := large_first r0 y0 h2 hxy
    have c2 : x * r < x * z * d / k := by
      have e : x * z * d / k = x * (z * g) / p := by
        rw [hd, hk]; field_simp
      rw [e, lt_div_iff₀ p0]
      have := mul_lt_mul_of_pos_left h3 x0
      rw [← hpr] at this
      linear_combination this
    have c3 : 0 ≤ x * (r ^ 2 - 1) := mul_nonneg x0.le (by nlinarith only [r1])
    linear_combination c1 + c2 + c3 + b2 + d0 + r1

/-- The inequality for `0 ≤ reducedP1`. -/
theorem outlineInequality : ∀ w g r y P z be q b s : ℝ, Reduced w g r y P z be q b s → 0 ≤ reducedP1 w g r P z be s →
  ∀ T : ℝ, 0 < T → T * (P / r) + w ≤ P → T * q ≤ 1 → s + (T * (b + g) + r) / be < T * (z * g - P) + z * r + (1 + r) + T * y / be := by
  intro w g r y P z be q b s R _ T T0 hT hTq
  exact outlineInequality_strong R.w0 R.g0 R.r0 R.y0 R.z0 R.be0 R.hb R.hs R.h1 R.h2 R.h3 R.h4 R.h5 R.h6 T0 hT hTq

/-! ## The inequality for `reducedP1 < 0`: the scaled letters -/

private lemma sign_bound {W C Z v z t : ℝ} (v0 : 0 < v) (C1 : 1 < C) (E0 : 0 < z * v)
    (h12 : t * (C + z * v + v * Z) < W) (h13 : v * (z - t) * (C + z * v) < (1 - v) * (W + C - t * v * Z + z * v)) :
    z * v * (z * v + v) < W + C - t * v * Z := by
  have a : (1 + t) * (C + z * v) < W + C - t * v * Z + z * v := by linear_combination h12
  have b := mul_lt_mul_of_pos_left a v0
  have c : (z * v + v) * (C + z * v) < W + C - t * v * Z + z * v := by linear_combination b + h13
  have d : z * v ≤ (z * v + v) * C :=
    (le_add_of_nonneg_right v0.le).trans (le_mul_of_one_le_right (add_pos E0 v0).le C1.le)
  linear_combination c + d

private lemma sq_bound {W C Z v z t : ℝ} (t0 : 0 < t) (v0 : 0 < v) (v1 : v < 1) (W0 : 0 < W) (C1 : 1 < C) (Z1 : 1 < Z)
    (E0 : 0 < z * v) (h12 : t * (C + z * v + v * Z) < W)
    (h13 : v * (z - t) * (C + z * v) < (1 - v) * (W + C - t * v * Z + z * v)) : (z * v + v) ^ 2 < W + 1 := by
  rcases le_or_gt (z * v + v) 1 with hM | hM
  · have : (z * v + v) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hM
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = z * v := ⟨_, rfl⟩
  rw [← hE] at E0 h12 hM ⊢
  have hvz : v * (z - t) = E - v * t := by rw [hE]; ring
  rw [hvz, ← hE] at h13
  have tv0 : 0 < t * v := mul_pos t0 v0
  have s1 : (E + v - 1) * (C + E) < (1 - v) * W + v * t * (C + (E + v) - 1) := by
    have : (1 - v) * (t * v) * 1 ≤ (1 - v) * (t * v) * Z :=
      mul_le_mul_of_nonneg_left Z1.le (mul_nonneg (by linarith) tv0.le)
    linear_combination h13 + this
  have CM : 0 < C + (E + v) := by linarith
  have s2 : t * (C + (E + v)) < W := by
    have : v * 1 ≤ v * Z := mul_le_mul_of_nonneg_left Z1.le v0.le
    have := mul_le_mul_of_nonneg_left (show C + (E + v) ≤ C + E + v * Z by linarith) t0.le
    linarith
  have s3 : v * t * (C + (E + v) - 1) * (C + (E + v)) ≤ v * W * (C + (E + v) - 1) := by
    have := mul_le_mul_of_nonneg_left s2.le (mul_nonneg v0.le (show 0 ≤ C + (E + v) - 1 by linarith))
    linear_combination this
  have s4 : (E + v - 1) * (C + (E + v)) < W := by
    refine lt_of_mul_lt_mul_right (a := C + E) ?_ (by linarith)
    have := mul_lt_mul_of_pos_right s1 CM
    linear_combination this + s3
  have s5 : (E + v - 1) * (1 + (E + v)) ≤ (E + v - 1) * (C + (E + v)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linear_combination s4 + s5

private lemma e_bound {W C v z P w r : ℝ} (r0 : 0 < r) (W0 : 0 < W) (C1 : 1 < C) (w0 : 0 < w) (h1 : 1 + w < P)
    (E0 : 0 < z * v) (hER : P < z * v * (1 + r)) (hrS : r * (W + C) = z * v) (hvW : v * W = z * v * (w / P)) :
    (W + 1) / (W + 1 + z * v) < z * v - v * W := by
  have P0 : 0 < P := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = z * v := ⟨_, rfl⟩
  rw [← hE] at E0 hER hrS hvW ⊢
  have C0 : 0 < C := by linarith
  have S0 : 0 < W + C := by linarith
  have D0 : 0 < W + 1 + E := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = E - v * W := ⟨_, rfl⟩
  rw [← hd]
  have h : 1 < d * (1 + r) := by
    have e : d * (1 + r) = E * (1 + r) * (P - w) / P := by
      rw [hd, hvW]; field_simp
    rw [e, lt_div_iff₀ P0, one_mul]
    have a := mul_lt_mul_of_pos_right hER (show 0 < P - w by linarith)
    have b := mul_le_mul_of_nonneg_left (show 1 ≤ P - w by linarith) P0.le
    linear_combination a + b
  have d0 : 0 < d := pos_of_mul_pos_left (lt_trans one_pos h) (by linarith)
  have a : W + C < d * (W + C + E) := by
    have := mul_lt_mul_of_pos_right h S0
    rw [← hrS]
    linear_combination this
  rw [div_lt_iff₀ D0]
  refine lt_of_mul_lt_mul_right (a := W + C + E) ?_ (by linarith)
  have b := mul_lt_mul_of_pos_right a D0
  have c := mul_le_mul_of_nonneg_left (show W + 1 ≤ W + C by linarith) E0.le
  linear_combination b + c

private lemma v_bound {W v z : ℝ} (v0 : 0 < v) (W0 : 0 < W) (E0 : 0 < z * v) (h15 : (z * v + v) ^ 2 < W + 1)
    (h16 : (W + 1) / (W + 1 + z * v) < z * v - v * W) : 3 / 5 < z * v ∧ v < 2 / 5 := by
  obtain ⟨E, hE⟩ : ∃ E, E = z * v := ⟨_, rfl⟩
  rw [← hE] at E0 h15 h16 ⊢
  have D0 : 0 < W + 1 + E := by linarith
  have h16' := (div_lt_iff₀ D0).1 h16
  have hE35 : 3 / 5 < E := by
    by_contra h
    have h : E ≤ 3 / 5 := not_lt.1 h
    have vW : 0 < v * W := mul_pos v0 W0
    have a : W + 1 < E * (W + 1 + E) := by
      have := mul_pos vW D0
      linear_combination h16' + this
    have b : E * (W + 1 + E) ≤ 3 / 5 * (W + 1 + 3 / 5) := mul_le_mul h (by linarith) D0.le (by norm_num)
    linarith
  refine ⟨hE35, ?_⟩
  by_contra hv
  have hv : 2 / 5 ≤ v := not_lt.1 hv
  obtain ⟨M, hM⟩ : ∃ M, M = E + v := ⟨_, rfl⟩
  rw [← hM] at h15
  have M1 : 1 < M := by linarith
  have M2E : 0 < M ^ 2 + E := by positivity
  have a : M ^ 2 / (M ^ 2 + E) < (W + 1) / (W + 1 + E) := by
    rw [div_lt_div_iff₀ M2E D0]
    have := mul_lt_mul_of_pos_right h15 E0
    linear_combination this
  have b : E - v * W < M - v * M ^ 2 := by
    have := mul_lt_mul_of_pos_left h15 v0
    linear_combination this - hM
  have c := (div_lt_iff₀ M2E).1 (a.trans (h16.trans b))
  have d : M < (1 - v * M) * (M ^ 2 + E) := by
    refine lt_of_mul_lt_mul_left (a := M) ?_ (by linarith)
    linear_combination c
  have p1 : 0 < 1 - v * M := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) M2E.le
    linarith
  have p2 : 1 - v * M ≤ 1 - 2 / 5 * M := by
    have := mul_le_mul_of_nonneg_right hv (show 0 ≤ M by linarith)
    linarith
  have e : M < (1 - 2 / 5 * M) * (M ^ 2 + M - 2 / 5) :=
    d.trans_le (mul_le_mul p2 (by linarith) M2E.le (p1.le.trans p2))
  obtain ⟨u, rfl⟩ : ∃ u, M = 1 + u := ⟨M - 1, by ring⟩
  have u0 : 0 < u := by linarith
  have u3 : 0 < u ^ 3 := pow_pos u0 3
  nlinarith only [e, u3, sq_nonneg (1 - 2 * u), sq_nonneg u]

private lemma f_bound {w y P z q W : ℝ} (w0 : 0 < w) (y0 : 0 < y) (z0 : 0 < z) (P0 : 0 < P) (q0 : 0 < q) (h1 : 1 + w < P)
    (h2 : P < z * y) (h6 : w + y < q) (hW : W * P = w * z) : W < (q * z - 1) / (1 + q) := by
  rw [lt_div_iff₀ (by linarith)]
  refine lt_of_mul_lt_mul_right (a := P) ?_ P0.le
  have a : w * z + P < q * z := by
    have := mul_lt_mul_of_pos_right h6 z0
    linear_combination this + h2
  have b : q * z ≤ q * z * (P - w) := le_mul_of_one_le_right (mul_pos q0 z0).le (by linarith)
  have e : W * (1 + q) * P = w * z * (1 + q) := by rw [← hW]; ring
  rw [e]
  linear_combination a + b

private lemma x_bound {W v z P w q : ℝ} (v0 : 0 < v) (v25 : v < 2 / 5) (W0 : 0 < W) (q0 : 0 < q) (P1 : 1 < P)
    (E35 : 3 / 5 < z * v) (hN : 1 < v * (q * z)) (hW : W * P = w * z) (z0 : 0 < z)
    (hf : W < (q * z - 1) / (1 + q))
    (h16 : (W + 1) / (W + 1 + z * v) < z * v - v * W) :
    1 < v * (q * z - 1) ^ 2 / (q * W) ∧ z * v * (1 - v) ^ 2 / v < v * (q * z - 1) ^ 2 / (q * W) * W
      ∧ z * v * (1 - v) ^ 2 < v * (q * z - 1) ^ 2 / (q * W) * w / q := by
  obtain ⟨E, hE⟩ : ∃ E, E = z * v := ⟨_, rfl⟩
  rw [← hE] at E35 h16 ⊢
  obtain ⟨N, hN'⟩ : ∃ N, N = q * z := ⟨_, rfl⟩
  rw [← hN'] at hN hf ⊢
  have N0 : 0 < N := hN' ▸ mul_pos q0 z0
  have N1 : 1 < N := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.1 h) v0.le
    linarith
  have E0 : 0 < E := by linarith
  have v1 : 0 < 1 - v := by linarith
  have iN : 1 / N < v := by rw [div_lt_iff₀ N0]; exact hN
  have u : 1 - v < 1 - 1 / N := by linarith
  have u2 : (1 - v) ^ 2 < (1 - 1 / N) ^ 2 := pow_lt_pow_left₀ u v1.le two_ne_zero
  have P0 : 0 < P := by linarith
  have XW : v * (N - 1) ^ 2 / (q * W) * W = E * N * (1 - 1 / N) ^ 2 := by
    have e : E * q = v * N := by rw [hE, hN']; ring
    obtain rfl : E = v * N / q := by rw [eq_div_iff q0.ne']; exact e
    field_simp
  have Xwq : v * (N - 1) ^ 2 / (q * W) * w / q = E * P * (1 - 1 / N) ^ 2 := by
    have ew : w = W * P / z := by rw [eq_div_iff z0.ne']; exact hW.symm
    have ev : v = E / z := by rw [eq_div_iff z0.ne', hE, mul_comm]
    have eq' : q = N / z := by rw [eq_div_iff z0.ne']; exact hN'.symm
    rw [ew, ev, eq']
    field_simp
  have c1 : E * (1 - v) ^ 2 / v < v * (N - 1) ^ 2 / (q * W) * W := by
    rw [XW, div_lt_iff₀ v0]
    have a : (1 - v) ^ 2 < (1 - 1 / N) ^ 2 * (N * v) :=
      u2.trans_le (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
    have := mul_lt_mul_of_pos_left a E0
    linear_combination this
  have c2 : E * (1 - v) ^ 2 < v * (N - 1) ^ 2 / (q * W) * w / q := by
    rw [Xwq]
    have a : (1 - v) ^ 2 < P * (1 - 1 / N) ^ 2 :=
      u2.trans_le (le_mul_of_one_le_left (sq_nonneg _) P1.le)
    have := mul_lt_mul_of_pos_left a E0
    linear_combination this
  refine ⟨?_, c1, c2⟩
  rcases le_or_gt (2 / 3) E with h | h
  · obtain ⟨f, hf'⟩ : ∃ f, f = (N - 1) / (1 + q) / W := ⟨_, rfl⟩
    have f1 : 1 < f := by rw [hf', one_lt_div W0]; exact hf
    have eX : v * (N - 1) ^ 2 / (q * W) = f * ((v * N + E) * (1 - 1 / N)) := by
      have e : E * q = v * N := by rw [hE, hN']; ring
      obtain rfl : E = v * N / q := by rw [eq_div_iff q0.ne']; exact e
      rw [hf']
      field_simp
      ring
    have a : (1 + E) * (1 - v) ≤ (v * N + E) * (1 - 1 / N) :=
      mul_le_mul (by linarith) u.le v1.le (by linarith)
    have b : 1 ≤ (1 + E) * (1 - v) := by
      have := mul_le_mul (show (5 : ℝ) / 3 ≤ 1 + E by linarith) (show (3 : ℝ) / 5 ≤ 1 - v by linarith) (by norm_num)
        (by linarith)
      linarith
    rw [eX]
    exact one_lt_mul_of_lt_of_le f1 (b.trans a)
  · have D0 : 0 < W + 1 + E := by linarith
    have q1 : (3 : ℝ) / 5 ≤ (W + 1) / (W + 1 + E) := by
      rw [le_div_iff₀ D0]; linarith
    have vW : v * W < 1 / 15 := by linarith
    have a : E * (1 - v) ^ 2 < v * (N - 1) ^ 2 / (q * W) * W * v := (div_lt_iff₀ v0).1 c1
    have b : (3 : ℝ) / 5 * (9 / 25) ≤ E * (1 - v) ^ 2 := by
      have s : (9 : ℝ) / 25 ≤ (1 - v) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) (show (3 : ℝ) / 5 ≤ 1 - v by linarith) 2
        linarith
      exact mul_le_mul E35.le s (by norm_num) E0.le
    by_contra hX
    have hX := not_lt.1 hX
    have := mul_le_mul_of_nonneg_right hX (mul_pos v0 W0).le
    linarith

private lemma xxu {W C v E X U wq : ℝ} (v0 : 0 < v) (v25 : v < 2 / 5) (C1 : 1 < C) (E35 : 3 / 5 < E) (X1 : 1 < X)
    (a : E * (1 - v) ^ 2 / v < X * W) (b : E * (1 - v) ^ 2 < X * wq) (hU : U = (W + C) * wq) :
    E * (7 / 20 + 3 * E / 10) < X ^ 2 * U := by
  have E0 : 0 < E := by linarith
  have X0 : 0 < X := by linarith
  have v1 : (3 : ℝ) / 5 < 1 - v := by linarith
  have s2 : (9 : ℝ) / 25 < (1 - v) ^ 2 := by
    have := pow_lt_pow_left₀ v1 (by norm_num) two_ne_zero
    linarith
  have s4 : (81 : ℝ) / 250 < (1 - v) ^ 4 / v := by
    rw [lt_div_iff₀ v0]
    have := pow_lt_pow_left₀ v1 (by norm_num) (show 4 ≠ 0 by norm_num)
    linarith
  have XS : E * (1 - v) ^ 2 / v + 1 < X * (W + C) := by
    have := le_mul_of_one_le_right X0.le C1.le
    linear_combination a + X1 + this
  have prod := mul_lt_mul'' b XS (by positivity) (by positivity)
  have e1 : E * (1 - v) ^ 2 * (E * (1 - v) ^ 2 / v + 1) = E * ((1 - v) ^ 2 + E * ((1 - v) ^ 4 / v)) := by ring
  have e2 : X * wq * (X * (W + C)) = X ^ 2 * U := by rw [hU]; ring
  rw [e1, e2] at prod
  refine lt_trans (mul_lt_mul_of_pos_left ?_ E0) prod
  have := mul_lt_mul_of_pos_left s4 E0
  linarith

private lemma final_cert {X U K E M : ℝ} (X1 : 1 < X) (E35 : 3 / 5 < E) (M0 : 0 < M) (ME : M < E + 2 / 5)
    (hK : 2 * (E * M / (1 + M)) < K) (hU : E * (7 / 20 + 3 * E / 10) < X ^ 2 * U) :
    E * M / (1 + M) < (X - 1) * K + U := by
  have M1 : 0 < 1 + M := by linarith
  have E0 : 0 < E := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = E * M / (1 + M) := ⟨_, rfl⟩
  rw [← hV] at hK ⊢
  have V0 : 0 ≤ V := hV ▸ by positivity
  have hVU : V < X ^ 2 * U := by
    refine lt_trans' hU ?_
    rw [hV, div_lt_iff₀ M1]
    have c : M < (7 / 20 + 3 * E / 10) * (1 + M) := by
      have j : 0 < E - 3 / 5 := by linarith
      have key : E + 2 / 5 < (7 / 20 + 3 * E / 10) * (1 + (E + 2 / 5)) := by nlinarith only [mul_pos j j, j]
      rcases le_or_gt 1 (7 / 20 + 3 * E / 10) with h | h
      · have := le_mul_of_one_le_left M1.le h
        linarith
      · have := mul_nonneg (show 0 ≤ 1 - (7 / 20 + 3 * E / 10) by linarith) (show 0 ≤ E + 2 / 5 - M by linarith)
        linear_combination this + key
    have := mul_lt_mul_of_pos_left c E0
    linear_combination this
  have X0 : 0 < X := by linarith
  refine lt_of_mul_lt_mul_left (a := X ^ 2) ?_ (sq_nonneg X)
  have a : 0 ≤ (X - 1) * X ^ 2 * (K - 2 * V) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have b : 0 ≤ (X - 1) ^ 2 * (2 * X + 1) * V := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) V0
  linear_combination hVU + a + b

private lemma reduce_step {D f M L r Y X J A : ℝ} (f1 : 1 < f) (M0 : 0 < M) (L0 : 0 < L) (r0 : 0 < r)
    (hD : f * (1 + M) < D) (h14 : r * M < L) (J0 : 0 < J) (A0 : 0 < A) (eX : f * M = X * (J * (1 + 1 / A)))
    (hY : Y < X * (L + r / (1 + M))) : J * (1 + 1 / A) * Y < (D - 1) * (L + r / D) := by
  have M1 : 0 < 1 + M := by linarith
  have MD : 1 + M < D := (le_mul_of_one_le_left M1.le f1.le).trans_lt hD
  have D0 : 0 < D := by linarith
  have a : J * (1 + 1 / A) * Y < f * M * (L + r / (1 + M)) := by
    have := mul_lt_mul_of_pos_left hY (show 0 < J * (1 + 1 / A) by positivity)
    rw [eX]
    linear_combination this
  refine a.trans ?_
  have b : r * M / (1 + M) ≤ (D - 1) * (r / D) := by
    have e : (D - 1) * (r / D) - r * M / (1 + M) = r * (D - (1 + M)) / (D * (1 + M)) := by
      field_simp
      ring
    have : 0 ≤ r * (D - (1 + M)) / (D * (1 + M)) :=
      div_nonneg (mul_nonneg r0.le (by linarith)) (mul_pos D0 M1).le
    linarith
  have c : (f * (1 + M) - 1) * L ≤ (D - 1) * L := mul_le_mul_of_nonneg_right (by linarith) L0.le
  have d : r * M / (1 + M) < L := by
    rw [div_lt_iff₀ M1]
    exact h14.trans_le (le_mul_of_one_le_right L0.le (by linarith))
  have e := mul_pos (show 0 < f - 1 by linarith) (sub_pos.2 d)
  have i : f * M * (L + r / (1 + M)) + (f - 1) * (L - r * M / (1 + M)) = (f * (1 + M) - 1) * L + r * M / (1 + M) := by
    ring
  rw [mul_add (D - 1)]
  linarith

/-- The first inequality, without the last hypothesis of `Reduced`. -/
private theorem sweepInequality_strong {w g r y P z be q b s : ℝ} (w0 : 0 < w) (g0 : 0 < g) (r0 : 0 < r) (y0 : 0 < y) (z0 : 0 < z) (be0 : 0 < be)
    (q0 : 0 < q) (hb : b = be * (P / r)) (hs : s = y / b) (h1 : 1 + w < P) (h2 : P < z * y) (h3 : P < z * g)
    (h4 : P * y ≤ (w + g) * (1 + r) * r) (h5 : g + (w + g) * r < be * (w - (w + g) * s)) (h6 : w + y < q)
    (h7 : P / r / (w + g) < q * z) (hsign : reducedP1 w g r P z be s < 0)
    {J h c D Y : ℝ} (hJ : J = 1 / (1 + q)) (hh : h = q / (1 + q)) (hc : c = h * be * z) (hD : D = c - be * J)
    (hY : Y = 1 + r - s / h - w / q) : 1 < D ∧ J * (c + h * be) * Y < (D - 1) * (r + (1 - s) * D) := by
  have P0 : 0 < P := by linarith
  have B0 : 0 < w + g := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / be := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ by positivity
  obtain ⟨W, hW⟩ : ∃ W, W = w * z / P := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = g * z / P := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y * z / P := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (w + g) * r / P := ⟨_, rfl⟩
  have W0 : 0 < W := hW ▸ by positivity
  have v0 : 0 < v := hv ▸ by positivity
  have C1 : 1 < C := by rw [hC, one_lt_div P0]; linarith
  have Z1 : 1 < Z := by rw [hZ, one_lt_div P0]; linarith
  have E0 : 0 < z * v := mul_pos z0 v0
  have s0 : 0 < s := by rw [hs, hb]; positivity
  have hbs : be * s = y * r / P := by
    rw [hs, hb]; field_simp
  have hs' : s = t * (y * r / P) := by
    rw [← hbs, ht]; field_simp
  -- the scaled form of the fifth hypothesis
  have h12 : t * (C + z * v + v * Z) < W := by
    have e : W - t * (C + z * v + v * Z) = (be * (w - (w + g) * s) - (g + (w + g) * r)) * (z / (be * P)) := by
      rw [hs', ht, hW, hC, hv, hZ]
      field_simp
      ring
    have : 0 < W - t * (C + z * v + v * Z) := by
      rw [e]; exact mul_pos (by linarith) (by positivity)
    linarith
  have tW : t < W := by
    have a : (1 : ℝ) ≤ C + z * v + v * Z := by
      have := mul_pos v0 (lt_trans one_pos Z1)
      linarith
    exact (le_mul_of_one_le_right t0.le a).trans_lt h12
  have Wz : W < z := by
    rw [hW, div_lt_iff₀ P0, mul_comm z]
    exact mul_lt_mul_of_pos_right (by linarith) z0
  have tz : t < z := tW.trans Wz
  have sa : s < 1 := by
    have : (w + g) * s < w := by
      by_contra hc'
      have := mul_nonpos_of_nonneg_of_nonpos be0.le (sub_nonpos.2 (not_lt.1 hc'))
      have := mul_pos B0 r0
      linarith
    by_contra hc'
    have := le_mul_of_one_le_right B0.le (not_lt.1 hc')
    linarith
  have v1 : v < 1 := by
    have bz : 1 < be * z := by
      have := mul_lt_mul_of_pos_left tz be0
      rwa [ht, mul_one_div_cancel be0.ne'] at this
    have a : 0 < (be * z - 1) * (g + (w + g) * r) := mul_pos (by linarith) (by positivity)
    have b' : 0 < be * (P / r - (w + g)) * (1 + r - s) := by
      unfold reducedP1 at hsign; linarith
    have c' : 0 < P / r - (w + g) := by
      have := pos_of_mul_pos_left b' (by linarith : 0 ≤ 1 + r - s)
      exact pos_of_mul_pos_right this be0.le
    rw [hv, div_lt_one P0]
    exact (lt_div_iff₀ r0).1 (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = W + C := ⟨_, rfl⟩
  have S0 : 0 < S := by linarith
  have hrS : r * S = z * v := by rw [hS, hW, hC, hv]; field_simp
  have hsS : s * S = t * v * Z := by rw [hs', hS, hW, hC, hv, hZ]; field_simp
  have h13 : v * (z - t) * (C + z * v) < (1 - v) * (W + C - t * v * Z + z * v) := by
    have e : (1 - v) * (W + C - t * v * Z + z * v) - v * (z - t) * (C + z * v)
        = -reducedP1 w g r P z be s * (z * v / (be * P)) := by
      unfold reducedP1
      rw [hs', ht, hW, hC, hv, hZ]
      field_simp
      ring
    have : 0 < -reducedP1 w g r P z be s * (z * v / (be * P)) := mul_pos (by linarith) (div_pos E0 (mul_pos be0 P0))
    linarith
  have h14 := sign_bound v0 C1 E0 h12 h13
  have h15 := sq_bound t0 v0 v1 W0 C1 Z1 E0 h12 h13
  have hER : P < z * v * (1 + r) := by
    have e : z * v * (1 + r) = z * ((w + g) * (1 + r) * r) / P := by rw [hv]; field_simp
    rw [e, lt_div_iff₀ P0]
    have a := mul_le_mul_of_nonneg_left h4 z0.le
    have b' := mul_lt_mul_of_pos_left h2 P0
    linear_combination a + b'
  have h16 := e_bound r0 W0 C1 w0 h1 E0 hER (hS ▸ hrS) (show v * W = z * v * (w / P) by rw [hW]; ring)
  obtain ⟨E35, v25⟩ := v_bound v0 W0 E0 h15 h16
  have hN : 1 < v * (q * z) := by
    have := mul_lt_mul_of_pos_left h7 v0
    have e : v * (P / r / (w + g)) = 1 := by rw [hv]; field_simp
    rwa [e] at this
  have N1 : 1 < q * z := by
    by_contra h
    have := mul_le_mul v1.le (not_lt.1 h) (mul_pos q0 z0).le zero_le_one
    linarith
  have WP : W * P = w * z := by rw [hW]; field_simp
  have hf := f_bound w0 y0 z0 P0 q0 h1 h2 h6 WP
  obtain ⟨X1, XW, Xwq⟩ := x_bound v0 v25 W0 q0 (by linarith : 1 < P) E35 hN WP z0 hf h16
  obtain ⟨E, hE⟩ : ∃ E, E = z * v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = v * (q * z - 1) ^ 2 / (q * W) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = E + v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = W + C - t * v * Z := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (q * z - 1) / (1 + q) := ⟨_, rfl⟩
  obtain ⟨f, hf'⟩ : ∃ f, f = A / W := ⟨_, rfl⟩
  rw [← hE, ← hX] at XW Xwq
  rw [← hX] at X1
  rw [← hE] at h14 E35 hrS
  rw [← hM, ← hH] at h14
  have E0' : 0 < E := by linarith
  have M0 : 0 < M := by linarith
  have M1 : 0 < 1 + M := by linarith
  have A0 : 0 < A := hA ▸ div_pos (by linarith) (by linarith)
  have f1 : 1 < f := by rw [hf', one_lt_div W0, hA]; exact hf
  have hHS : H = S * (1 - s) := by rw [hH, ← hS, ← hsS]; ring
  have H0 : 0 < H := hHS ▸ mul_pos S0 (by linarith)
  have hK : 2 * (E * M / (1 + M)) < H + E / (1 + M) := by
    have e : H + E / (1 + M) - 2 * (E * M / (1 + M)) = (H - E * M) + E * (M ^ 2 - M + 1) / (1 + M) := by
      field_simp
      ring
    have a : 0 < E * (M ^ 2 - M + 1) / (1 + M) :=
      div_pos (mul_pos E0' (by nlinarith only [sq_nonneg (M - 1 / 2)])) M1
    linarith
  obtain ⟨wq, hwq⟩ : ∃ wq, wq = w / q := ⟨_, rfl⟩
  have Xwq' : E * (1 - v) ^ 2 < X * wq := by rw [hwq, ← mul_div_assoc]; exact Xwq
  have hU : E * (7 / 20 + 3 * E / 10) < X ^ 2 * (S * wq) :=
    xxu (W := W) (C := C) (v := v) (E := E) (X := X) (U := S * wq) (wq := wq) v0 v25 C1 E35 X1 XW Xwq' (by rw [hS])
  rw [hwq] at hU
  have h23 := final_cert X1 E35 M0 (by linarith) hK hU
  have eD : D = be * A := by
    rw [hD, hc, hh, hJ, hA]; field_simp
  have J0 : 0 < J := hJ ▸ by positivity
  have hDf : f * (1 + M) < D := by
    have e : D = f * (W / t) := by
      rw [eD, hf', ht]; field_simp
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    rw [lt_div_iff₀ t0]
    have a : t * (1 + M) ≤ t * (C + z * v + v * Z) := by
      refine mul_le_mul_of_nonneg_left ?_ t0.le
      have := le_mul_of_one_le_right v0.le Z1.le
      rw [← hE]; linarith
    linarith
  have hL : r * M < 1 - s := by
    refine lt_of_mul_lt_mul_left (a := S) ?_ S0.le
    have e : S * (r * M) = E * M := by rw [← hrS]; ring
    linarith
  have eX : f * M = X * (J * (1 + 1 / A)) := by
    have eM : M = v * (z + 1) := by rw [hM, hE]; ring
    have eA : A + 1 = q * (z + 1) / (1 + q) := by rw [hA]; field_simp; ring
    have eX' : X = v * A ^ 2 * (1 + q) ^ 2 / (q * W) := by
      rw [hX, hA]; field_simp
    have e1 : 1 + 1 / A = (A + 1) / A := by field_simp
    rw [e1, eA, eX', hf', eM, hJ]
    field_simp
  have hSY : S * Y < S * (X * ((1 - s) + r / (1 + M))) := by
    have e1 : S * (X * ((1 - s) + r / (1 + M))) = X * (H + E / (1 + M)) := by
      rw [hHS, ← hrS]; ring
    have e2 : S * Y = H + E - S * (s / q) - S * (w / q) := by
      have esh : s / h = s + s / q := by rw [hh]; field_simp; ring
      rw [hY, esh, hHS, ← hrS]; ring
    have e3 : E = E / (1 + M) + E * M / (1 + M) := by field_simp
    have a : 0 < S * (s / q) := mul_pos S0 (div_pos s0 q0)
    rw [e1, e2]
    linear_combination h23 + a + e3
  have key := reduce_step f1 M0 (by linarith : 0 < 1 - s) r0 hDf hL J0 A0 eX (lt_of_mul_lt_mul_left hSY S0.le)
  have D1 : 1 < D := by
    have := one_lt_mul_of_lt_of_le f1 (show 1 ≤ 1 + M by linarith)
    linarith
  refine ⟨D1, ?_⟩
  have D0 : 0 < D := by linarith
  have l : J * (c + h * be) * Y = J * (1 + 1 / A) * Y * D := by
    have e : c + h * be = D * (1 + 1 / A) := by
      have eJh : h = 1 - J := by rw [hh, hJ]; field_simp; ring
      have : c + h * be = D + be := by rw [hD, eJh]; ring
      rw [this, eD]; field_simp
    rw [e]; ring
  have rr : (D - 1) * (r + (1 - s) * D) = (D - 1) * ((1 - s) + r / D) * D := by
    field_simp
    ring
  rw [l, rr]
  exact mul_lt_mul_of_pos_right key D0

/-- The inequality for `reducedP1 < 0`. -/
theorem sweepInequality : ∀ w g r y P z be q b s : ℝ, Reduced w g r y P z be q b s → reducedP1 w g r P z be s < 0 →
  ∀ J h c D Y : ℝ, J = 1 / (1 + q) → h = q / (1 + q) → c = h * be * z → D = c - be * J → Y = 1 + r - s / h - w / q →
    1 < D ∧ J * (c + h * be) * Y < (D - 1) * (r + (1 - s) * D) := by
  intro w g r y P z be q b s R hsign J h c D Y hJ hh hc hD hY
  exact sweepInequality_strong R.w0 R.g0 R.r0 R.y0 R.z0 R.be0 R.q0 R.hb R.hs R.h1 R.h2 R.h3 R.h4 R.h5 R.h6 R.h7 hsign hJ hh hc hD hY

/-- The hypotheses of `sweepInequality` hold somewhere. -/
example : ∃ w g r y P z be q b s : ℝ, Reduced w g r y P z be q b s ∧ reducedP1 w g r P z be s < 0 :=
  ⟨52 / 100, 387 / 1000, 453 / 1000, 387 / 1000, 1521 / 1000, 394 / 100, 176 / 100, 95 / 100,
    176 / 100 * (1521 / 1000 / (453 / 1000)), 387 / 1000 / (176 / 100 * (1521 / 1000 / (453 / 1000))),
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by unfold reducedP1; norm_num⟩

end MinimalityExtra.PentagonalBipyramid
