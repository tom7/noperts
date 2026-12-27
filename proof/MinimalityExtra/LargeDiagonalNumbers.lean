module

public import MinimalityExtra.SmallDiagonalNumbers

/-!
# One coefficient larger than one, and a large diagonal coefficient: the numbers

The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k`. The coefficient `r` is larger than `1`, and `(r - 1) * (x + y - 1) < d * (s + h)`. The piercing numbers are `G`, `k`, `Q`, for `i`, `j`, `k`.

- `Large`: what is used about these numbers, for a solid that is not locally Rupert.
- `Large.h_lt_z`, `Large.th_lt`, `Large.W_lt`, `Large.ratio`, `Large.R_le`, `Large.d_lt_r`: simple bounds. The last one says that the diagonal coefficient `d` is smaller than `r`.
- `vertex_second`: the second product for the view from `p i` to `A j`. It is positive for every solid that is not locally Rupert: `Large.vertex_second`, `Small.vertex_second`.
- `Large.h_third`, `Large.first`, `Large.m_gt`, `Large.w_gt`, `Large.guard`: what follows from `w * r ≤ s`. The first product for this view and its guard are then positive, too.
- `Large.wr`: if this view does not apply, then `s < w * r`.
-/

@[expose] public section

namespace MinimalityExtra.OneLargeCoefficient

/-- What is used about a solid that is not locally Rupert, with `1 < r` and `(r - 1) * (x + y - 1) < d * (s + h)`. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k` (up to a factor). The numbers `G`, `k`, `Q` are the piercing numbers for `i`, `j`, `k`. The other case is `Small`. -/
structure Large (d x y p e z r s h w t G k Q : ℝ) : Prop where
  d0 : 0 < d
  p0 : 0 < p
  e0 : 0 < e
  s0 : 0 < s
  h0 : 0 < h
  w0 : 0 < w
  t0 : 0 < t
  r1 : 1 < r
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  s1 : s < 1
  /-- The sums of the diagonal and one more coefficient. -/
  da : 1 - x ≤ d
  db : 1 - y ≤ d
  ep : 1 - p ≤ e
  ez : 1 - z ≤ e
  hv : 1 - s ≤ h
  X0 : 0 < x + y - 1
  Y0 : 0 < p + z - 1
  /-- The faces. -/
  m01 : d * e < x * p
  m12 : e * h < z * s
  skj : k * (r + s + h - 1) < s
  /-- The piercing numbers. -/
  G0 : 0 < G
  k0 : 0 < k
  Q0 : 0 < Q
  eG : d = G * (d + (x + y - 1))
  ek : e = k * (e + (p + z - 1))
  eQ : h = Q * (r + s + h - 1)
  sum : G + k + Q ≤ 1
  /-- The diagonal coefficient `d` is large. -/
  high : (r - 1) * (x + y - 1) < d * (s + h)
  /-- Three views through two piercing points, with two comparisons for each view. -/
  P10 : k ≤ w * (1 - k - Q)
  P20 : t * Q ≤ w * (1 - k - Q)
  P12 : k ≤ t * (1 - G - k)
  P02 : w * G ≤ t * (1 - G - k)
  P01 : w * G ≤ 1 - G - Q
  P21 : t * Q ≤ 1 - G - Q
  /-- The view from `p j` to `A i`: `A k` is higher than `p i`, and at least as high as `A i`. -/
  up : (1 - x) * s < t * y * h + w * d * (r - 1)
  view : t * y * (y - h) ≤ w * d * (r - d) + (1 - x) * (x - s)
  /-- The view from `p i` to `A k`: `A k` is not higher than `A j` or `p j`. -/
  kj : w * (r - 1) * (r - p) + s * (s - e) ≤ t * h * (z - h)
  kB : w * (r - 1) * r + t * h * h ≤ s * (1 - s)

variable {d x y p e z r s h w t G k Q : ℝ}

/-! ## Polynomials -/

/-- A concave quadratic polynomial between `0` and `N / D`, compared with its value at `N / D`. -/
theorem concave_le {a b c D N q : ℝ} (D0 : 0 < D) (N0 : 0 < N) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (q0 : 0 ≤ q) (h : q * D ≤ N) : q * (a * D ^ 2 + b * (N * D) - c * N ^ 2) ≤ N * D * (a + b * q - c * q ^ 2) := by
  have k1 := mul_nonneg (mul_nonneg D0.le a0) (sub_nonneg.2 h)
  have k2 := mul_nonneg (mul_nonneg (mul_nonneg c0 q0) N0.le) (sub_nonneg.2 h)
  linarith

/-- A polynomial with positive coefficients in `R` and `J`. -/
theorem poly_first {R J h : ℝ} (R0 : 0 ≤ R) (J0 : 0 ≤ J) (h0 : 0 < h) (h1 : h < 1) :
    0 < J ^ 4 + J ^ 3 * (3 * R + 2 * (2 - h)) + J ^ 2 * (3 * R ^ 2 + 4 * (2 - h) * R + (h ^ 2 + 5 * (1 - h))) + J * (R ^ 3 + 2 * (2 - h) * R ^ 2 + (h ^ 2 + 6 * (1 - h)) * R + ((1 - h) ^ 2 + 1)) + R ^ 2 * (1 - h) + R * (1 - h) ^ 2 + h * (1 - h) := by
  have g := sub_pos.2 h1
  have g2 : 0 < 2 - h := by linarith
  positivity

/-- A polynomial that is not negative for `1 / 3 ≤ h`. -/
theorem poly_third' {r s h : ℝ} (r1 : 1 ≤ r) (s0 : 0 < s) (s1 : s ≤ 1) (hv : 1 - s ≤ h) (h3 : 1 / 3 ≤ h) (hR : (r - 1) * (r + s + h - 1) ≤ s * h) :
    0 ≤ s * (r + s) * (r * (r + s + h - 1) + s * h - (r + s - 1)) - (1 - h) * (r + s - 1) * (r * (r + s + h - 1) + s * h) := by
  have R0 := sub_nonneg.2 r1
  have J0 : 0 ≤ h - (1 - s) := by linarith
  have h0 : 0 < h := by linarith
  have T1 : 1 ≤ r + s + h - 1 := by linarith
  have rT : 1 + (h - (1 - s)) ≤ r * (r + s + h - 1) := by linarith [mul_nonneg R0 (by linarith : 0 ≤ r + s + h - 1)]
  have Z0 : s ≤ r + s - 1 := by linarith
  have k1 : s * ((h - (1 - s)) * (1 + (h - (1 - s)) + s * h)) ≤ (h - (1 - s)) * (r + s - 1) * (r * (r + s + h - 1) + s * h) := by
    have := mul_le_mul Z0 (by linarith : 1 + (h - (1 - s)) + s * h ≤ r * (r + s + h - 1) + s * h) (by linarith [mul_pos s0 h0]) (by linarith)
    linarith [mul_le_mul_of_nonneg_left this J0]
  have k2 : 0 ≤ h * (1 + s) - s ^ 2 + (h - s) * (r - 1) + (h - (1 - s)) * (1 + (h - (1 - s)) + s * h) := by
    have b := mul_nonneg J0 (by linarith [mul_pos s0 h0] : 0 ≤ 1 + (h - (1 - s)) + s * h)
    rcases le_total s h with c | c
    · have a1 := mul_nonneg (sub_nonneg.2 c) R0
      have a2 := mul_nonneg s0.le (sub_nonneg.2 c)
      linarith
    · have a1 : r - 1 ≤ s * h := by linarith [mul_nonneg R0 (sub_nonneg.2 T1)]
      have a2 := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 a1)
      have a3 : 0 ≤ h ^ 2 + s * (2 * h ^ 2 + 2 * h - 1) := by
        rcases le_total 0 (2 * h ^ 2 + 2 * h - 1) with e | e
        · exact add_nonneg (sq_nonneg h) (mul_nonneg s0.le e)
        · linarith [mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 e), mul_nonneg (sub_nonneg.2 h3) (by linarith : 0 ≤ h + 1)]
      linarith
  have e : s * (r + s) * (r * (r + s + h - 1) + s * h - (r + s - 1)) - (1 - h) * (r + s - 1) * (r * (r + s + h - 1) + s * h) =
      s * (h * (1 + s) - s ^ 2 + (h - s) * (r - 1)) + (h - (1 - s)) * (r + s - 1) * (r * (r + s + h - 1) + s * h) := by ring
  rw [e]
  linarith [mul_nonneg s0.le k2]

/-- An inequality of degree four in the ratio of `R` and `s`. -/
theorem poly_length {R s : ℝ} (R0 : 0 ≤ R) (s0 : 0 < s) : 24 * s ^ 3 * (s + R) < (s + 2 / 3 * R) * (5 * s + 3 * R) * (5 * s ^ 2 - 3 * s * R + 24 / 5 * R ^ 2) := by
  have e : (s + 2 / 3 * R) * (5 * s + 3 * R) * (5 * s ^ 2 - 3 * s * R + 24 / 5 * R ^ 2) - 24 * s ^ 3 * (s + R) =
      s ^ 2 * ((s - 11 / 3 * R) ^ 2 + 14 / 9 * R ^ 2) + 122 / 5 * (s * R ^ 3) + 48 / 5 * R ^ 4 := by ring
  have k : 0 < s ^ 2 * ((s - 11 / 3 * R) ^ 2 + 14 / 9 * R ^ 2) := by
    refine mul_pos (by positivity) ?_
    rcases R0.eq_or_lt with c | c
    · rw [← c]; norm_num; positivity
    · positivity
  have k2 : 0 ≤ 122 / 5 * (s * R ^ 3) + 48 / 5 * R ^ 4 := by positivity
  linarith

/-- The last polynomial for the guard, for `J = 0`. -/
theorem poly_guard_zero {R h : ℝ} (R0 : 0 ≤ R) (h0 : 0 ≤ h) (h3 : h ≤ 1 / 3) (Rh : R ≤ h) :
    0 ≤ -R ^ 3 * h / 5 + 5 * R ^ 2 * h ^ 3 / 4 - 3 * R ^ 2 * h ^ 2 / 4 - 3 * R ^ 2 * h / 20 + 49 * R * h ^ 3 / 20 - 7 * R * h ^ 2 / 20 + R * h / 20 - 5 * h ^ 5 / 4 + 4 * h ^ 4 - 13 * h ^ 3 / 10 + 3 * h ^ 2 / 20 := by
  obtain ⟨l, hl⟩ : ∃ l, l = h - R := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - 3 * h := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by linarith
  have k0 : 0 ≤ k := by linarith
  have e : -R ^ 3 * h / 5 + 5 * R ^ 2 * h ^ 3 / 4 - 3 * R ^ 2 * h ^ 2 / 4 - 3 * R ^ 2 * h / 20 + 49 * R * h ^ 3 / 20 - 7 * R * h ^ 2 / 20 + R * h / 20 - 5 * h ^ 5 / 4 + 4 * h ^ 4 - 13 * h ^ 3 / 10 + 3 * h ^ 2 / 20 =
      1 / 180 * l ^ 2 + 1 / 180 * (k ^ 3 * R * l) + 1 / 5 * (h * R * l) + 1 / 5 * (h * R ^ 2 * l) + 1 / 18 * (h * k ^ 3 * R) + 4 / 5 * (h ^ 2 * R * l) + 13 / 90 * (h ^ 2 * k ^ 3) + 11 / 10 * (h ^ 3 * R ^ 2) + 1 / 10 * h ^ 4 +
        33 / 20 * (h ^ 4 * R) + 53 / 20 * h ^ 5 := by rw [hl, hk]; ring
  rw [e]; positivity

/-- The last polynomial for the guard: the coefficient of `J`. -/
theorem poly_guard_slope {R J h : ℝ} (R0 : 0 ≤ R) (J0 : 0 ≤ J) (h0 : 0 ≤ h) (h3 : h ≤ 1 / 3) :
    0 ≤ 5 * J ^ 3 * R ^ 2 / 4 + 5 * J ^ 3 * R * h / 4 + 5 * J ^ 3 * R / 4 + 5 * J ^ 3 * h / 4 + 5 * J ^ 2 * R ^ 3 / 2 + 31 * J ^ 2 * R ^ 2 / 5 - 5 * J ^ 2 * R * h ^ 2 + 6 * J ^ 2 * R * h + 49 * J ^ 2 * R / 10 - 5 * J ^ 2 * h ^ 3 / 4 - 5 * J ^ 2 * h ^ 2 / 2 + 19 * J ^ 2 * h / 4 + 6 * J ^ 2 / 5 + 5 * J * R ^ 4 / 4 - 5 * J * R ^ 3 * h / 2 + 123 * J * R ^ 3 / 20 - 15 * J * R ^ 2 * h ^ 2 / 2 + 37 * J * R ^ 2 * h / 20 +
      219 * J * R ^ 2 / 20 + 5 * J * R * h ^ 3 / 2 - 86 * J * R * h ^ 2 / 5 + 73 * J * R * h / 10 + 169 * J * R / 20 + 5 * J * h ^ 4 / 2 - 5 * J * h ^ 3 / 2 - 36 * J * h ^ 2 / 5 + 59 * J * h / 20 + 12 * J / 5 - 5 * R ^ 4 * h / 4 + 6 * R ^ 4 / 5 - 5 * R ^ 3 * h ^ 2 / 2 - 37 * R ^ 3 * h / 20 + 24 * R ^ 3 / 5 + 5 * R ^ 2 * h ^ 3 - 259 * R ^ 2 * h ^ 2 / 20 - R ^ 2 * h / 4 + 36 * R ^ 2 / 5 +
        5 * R * h ^ 4 / 2 + 69 * R * h ^ 3 / 20 - 15 * R * h ^ 2 - R * h / 5 + 24 * R / 5 - 5 * h ^ 5 / 4 + 5 * h ^ 4 - 14 * h ^ 3 / 5 - 91 * h ^ 2 / 20 - 11 * h / 20 + 6 / 5 := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - 3 * h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have e : 5 * J ^ 3 * R ^ 2 / 4 + 5 * J ^ 3 * R * h / 4 + 5 * J ^ 3 * R / 4 + 5 * J ^ 3 * h / 4 + 5 * J ^ 2 * R ^ 3 / 2 + 31 * J ^ 2 * R ^ 2 / 5 - 5 * J ^ 2 * R * h ^ 2 + 6 * J ^ 2 * R * h + 49 * J ^ 2 * R / 10 - 5 * J ^ 2 * h ^ 3 / 4 - 5 * J ^ 2 * h ^ 2 / 2 + 19 * J ^ 2 * h / 4 + 6 * J ^ 2 / 5 + 5 * J * R ^ 4 / 4 - 5 * J * R ^ 3 * h / 2 + 123 * J * R ^ 3 / 20 - 15 * J * R ^ 2 * h ^ 2 / 2 + 37 * J * R ^ 2 * h / 20 +
      219 * J * R ^ 2 / 20 + 5 * J * R * h ^ 3 / 2 - 86 * J * R * h ^ 2 / 5 + 73 * J * R * h / 10 + 169 * J * R / 20 + 5 * J * h ^ 4 / 2 - 5 * J * h ^ 3 / 2 - 36 * J * h ^ 2 / 5 + 59 * J * h / 20 + 12 * J / 5 - 5 * R ^ 4 * h / 4 + 6 * R ^ 4 / 5 - 5 * R ^ 3 * h ^ 2 / 2 - 37 * R ^ 3 * h / 20 + 24 * R ^ 3 / 5 + 5 * R ^ 2 * h ^ 3 - 259 * R ^ 2 * h ^ 2 / 20 - R ^ 2 * h / 4 + 36 * R ^ 2 / 5 +
        5 * R * h ^ 4 / 2 + 69 * R * h ^ 3 / 20 - 15 * R * h ^ 2 - R * h / 5 + 24 * R / 5 - 5 * h ^ 5 / 4 + 5 * h ^ 4 - 14 * h ^ 3 / 5 - 91 * h ^ 2 / 20 - 11 * h / 20 + 6 / 5 =
      451 / 972 + 1045 / 324 * R + 1583 / 270 * R ^ 2 + 703 / 180 * R ^ 3 + 47 / 60 * R ^ 4 + 3863 / 1620 * J + 169 / 20 * (J * R) + 161 / 15 * (J * R ^ 2) + 319 / 60 * (J * R ^ 3) + 5 / 4 * (J * R ^ 4) + 623 / 540 * J ^ 2 + 49 / 10 * (J ^ 2 * R) +
        31 / 5 * (J ^ 2 * R ^ 2) + 5 / 2 * (J ^ 2 * R ^ 3) + 5 / 4 * (J ^ 3 * R) + 5 / 4 * (J ^ 3 * R ^ 2) + 3377 / 4860 * k + 2501 / 1620 * (k * R) + 361 / 270 * (k * R ^ 2) + 161 / 180 * (k * R ^ 3) + 5 / 12 * (k * R ^ 4) + 13 / 60 * (k * J * R ^ 2) + 5 / 6 * (k * J * R ^ 3) + 5 / 108 * (k ^ 3 * J ^ 2) +
        35 / 972 * k ^ 4 + 5 / 162 * (k ^ 4 * R) + 5 / 324 * (k ^ 4 * J) + 5 / 972 * k ^ 5 + 37 / 90 * (h * J) + 83 / 45 * (h * J * R) + 47 / 12 * (h * J ^ 2) + 13 / 3 * (h * J ^ 2 * R) + 5 / 4 * (h * J ^ 3) + 5 / 4 * (h * J ^ 3 * R) + 191 / 108 * (h * k) + 1093 / 270 * (h * k * R) +
        577 / 180 * (h * k * R ^ 2) + 5 / 6 * (h * k * R ^ 3) + 1471 / 540 * (h * k * J) + 233 / 45 * (h * k * J * R) + 5 / 2 * (h * k * J * R ^ 2) + 5 / 4 * (h * k * J ^ 2) + 5 / 3 * (h * k * J ^ 2 * R) + 223 / 810 * (h * k ^ 2) + 407 / 540 * (h * k ^ 2 * R) + 5 / 9 * (h * k ^ 2 * R ^ 2) + 5 / 18 * (h * k ^ 2 * J * R) + 5 / 36 * (h ^ 2 * k ^ 2 * J) := by rw [hk]; ring
  rw [e]; positivity

/-- **The last inequality for the guard.** -/
theorem guard_bound {e R J h : ℝ} (e0 : 0 < e) (R0 : 0 ≤ R) (J0 : 0 ≤ J) (h0 : 0 < h) (h3 : h ≤ 1 / 3) (vJ : J ≤ h) (hR : R * (1 + R + J) ≤ (1 - h + J) * h)
    (he : (1 - h + J) * h + R * J - e * (h * (R + h) - (1 + R) * J) ≤ (1 + R) * e ^ 2) :
    (h - J) * (1 + R + J - h) ^ 2 ≤ (1 + R + J - h) * (e * (1 + R + J)) ^ 2 + h * (h - J) * (3 / 5 * (1 + R + J) + h) := by
  have r0 : 0 < 1 + R := by linarith
  have T0 : 0 < 1 + R + J := by linarith
  have Z0 : 0 < 1 + R + J - h := by linarith
  have v0 := sub_nonneg.2 vJ
  have Rh : R ≤ h := by linarith [mul_nonneg R0 (add_nonneg R0 J0), mul_nonneg v0 h0.le]
  have k1 : (1 + R + J) * (1 + R) * e ^ 2 ≤ (e * (1 + R + J)) ^ 2 := by linarith [mul_nonneg (mul_nonneg T0.le J0) (sq_nonneg e)]
  rcases le_or_gt (h * (R + h) - (1 + R) * J) 0 with b | b
  · have a1 : (1 - h + J) * h + R * J ≤ (1 + R) * e ^ 2 := by linarith [mul_nonneg e0.le (neg_nonneg.2 b)]
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 T0.le) Z0.le
    have a3 := mul_le_mul_of_nonneg_left k1 Z0.le
    have a4 : (h - J) * (h * R) ≤ (1 + R + J) * J * (1 + R + J - h) := by
      have b1 : h * R ≤ (1 + R + J) * J := by linarith [mul_nonneg h0.le h0.le, mul_nonneg J0 J0]
      have b2 := mul_le_mul (by linarith : h - J ≤ 1 + R + J - h) b1 (mul_nonneg h0.le R0) Z0.le
      linarith
    have a5 := mul_nonneg (mul_nonneg v0 J0) Z0.le
    have a6 : 0 ≤ h * (h - J) * (3 / 5 * (1 + R + J) + h) := by positivity
    have a7 := mul_le_mul_of_nonneg_left a4 Z0.le
    have a8 := mul_nonneg a5 Z0.le
    linarith
  · obtain ⟨E, hE⟩ : ∃ E, E = (1 + R) / 5 + 5 / 4 * ((1 - h + J) * h + R * J) := ⟨_, rfl⟩
    have E0 : 0 < E := by rw [hE]; have : 0 < 1 - h + J := by linarith
                          positivity
    -- the mean of two numbers is at least the root of their product
    have a1 : (1 + R) * ((1 - h + J) * h + R * J) - E * (h * (R + h) - (1 + R) * J) ≤ (1 + R) ^ 2 * e ^ 2 := by
      rcases le_total E ((1 + R) * e) with c | c
      · have b1 := mul_le_mul c c E0.le (by positivity)
        have b2 : (1 + R) * ((1 - h + J) * h + R * J) ≤ E * E := by
          have := sq_nonneg ((1 + R) / 5 - 5 / 4 * ((1 - h + J) * h + R * J))
          rw [hE]; linarith
        linarith [mul_pos E0 b]
      · linarith [mul_le_mul_of_nonneg_right c b.le, mul_le_mul_of_nonneg_left he r0.le]
    have a2 := mul_le_mul_of_nonneg_left a1 (mul_pos Z0 T0).le
    have a3 := mul_le_mul_of_nonneg_left k1 (mul_pos r0 Z0).le
    have F : 0 ≤ (1 + R) * ((h - J) * (1 + R + J - h) * (J * (1 + R + J - h) - h * R) + (1 + R + J) * (1 + R + J - h) ^ 2 * J + (h - J) * h * (3 / 5 * (1 + R + J) + h)) - (1 + R + J - h) * (1 + R + J) * (h * (R + h) - (1 + R) * J) * E := by
      have c1 := mul_nonneg r0.le (poly_guard_zero R0 h0.le h3 Rh)
      have c2 := mul_nonneg J0 (poly_guard_slope R0 J0 h0.le h3)
      have c3 := mul_nonneg (mul_nonneg (mul_nonneg r0.le (by linarith : 0 ≤ 1 / 4 + 3 / 2 * h)) h0.le) (sub_nonneg.2 hR)
      refine (add_nonneg (add_nonneg c1 c2) c3).trans_eq ?_
      rw [hE]; ring
    refine le_of_mul_le_mul_left ?_ r0
    linarith

/-! ## The view from `p i` to `A j` -/

/-- **The second product for the view from `p i` to `A j`.** The last condition is a comparison of the heights of `A k` and `A j` in another view. -/
theorem vertex_second (w0 : 0 ≤ w) (t0 : 0 < t) (z0 : 0 < z) (h0 : 0 < h) (hz : h < z) (p1 : p ≤ 1) (pr : p ≤ r) (m12 : e * h < z * s) (kj : e < s → s * (s - e) ≤ t * h * (z - h)) (e0 : 0 < e) : 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) := by
  have k1 := mul_nonneg (mul_nonneg w0 (sub_nonneg.2 p1)) (sub_nonneg.2 pr)
  have k2 := mul_pos (mul_pos t0 z0) (sub_pos.2 hz)
  rcases lt_or_ge e s with c | c
  · have a1 := mul_le_mul_of_nonneg_left (kj c) z0.le
    have a2 := mul_lt_mul_of_pos_right m12 (sub_pos.2 c)
    have : 0 < h * (e * (e - s) + t * z * (z - h)) := by linarith
    linarith [pos_of_mul_pos_right this h0.le]
  · linarith [mul_nonneg e0.le (sub_nonneg.2 c)]

/-- The edge from the tip to `p k` is short: `A k` is not on the side of `p k` in the view from `p i` to `A k`. -/
theorem th_lt (d0 : 0 < d) (X0 : 0 < x + y - 1) (T0 : 0 < r + s + h - 1) (eG : d = G * (d + (x + y - 1))) (eQ : h = Q * (r + s + h - 1)) (high : (r - 1) * (x + y - 1) < d * (s + h)) (P21 : t * Q ≤ 1 - G - Q) : t * h < s := by
  have V0 : 0 < d + (x + y - 1) := by linarith
  have k1 : r - 1 < G * (r + s + h - 1) := by
    refine lt_of_mul_lt_mul_right (a := d + (x + y - 1)) ?_ V0.le
    have : G * (r + s + h - 1) * (d + (x + y - 1)) = d * (r + s + h - 1) := by linear_combination (-(r + s + h - 1)) * eG
    rw [this]; linarith
  have k2 := mul_le_mul_of_nonneg_right P21 T0.le
  have k3 : t * Q * (r + s + h - 1) = t * h := by linear_combination (-t) * eQ
  rw [k3] at k2
  linarith

/-- The second product for `Small`. -/
theorem Small.vertex_second (S : Small d x y p e z r s h w t G k Q) (O : Ordinary p e z r s h w t G Q) : 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) := by
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  refine OneLargeCoefficient.vertex_second S.w0.le S.t0 S.z0 S.h0 (S.h_lt_z O) S.p1.le (S.p1.trans S.r1).le S.m12 (fun c => ?_) S.e0
  have k1 : G * (r + s + h - 1) ≤ r - 1 := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ S.V0
    have : G * (r + s + h - 1) * (d + (x + y - 1)) = d * (r + s + h - 1) := by linear_combination (-(r + s + h - 1)) * S.eG
    rw [this]; linarith [S.low]
  have k2 : s ≤ (1 - G - Q) * (r + s + h - 1) := by linarith [S.eQ]
  have k3 := mul_le_mul_of_nonneg_right k2 (sub_pos.2 c).le
  have k4 := mul_le_mul_of_nonneg_right (by linarith [O.kj, S.rp] : (1 - G - Q) * (s - e) ≤ t * Q * (z - h)) T0.le
  have k5 : t * Q * (z - h) * (r + s + h - 1) = t * h * (z - h) := by linear_combination (-(t * (z - h))) * S.eQ
  rw [k5] at k4
  linarith

namespace Large

section
variable (S : Large d x y p e z r s h w t G k Q)
include S

/-! ## Simple inequalities -/

theorem x0 : 0 < x := by linarith [S.X0, S.y1]
theorem y0 : 0 < y := by linarith [S.X0, S.x1]
theorem z0 : 0 < z := by linarith [S.Y0, S.p1]
theorem r0 : 0 < r := by linarith [S.r1]
theorem R0 : 0 < r - 1 := sub_pos.2 S.r1
theorem Z0 : 0 < r + s - 1 := by linarith [S.r1, S.s0]
theorem T1 : 1 < r + s + h - 1 := by linarith [S.r1, S.hv]
theorem T0 : 0 < r + s + h - 1 := by linarith [S.T1]
theorem V0 : 0 < d + (x + y - 1) := add_pos S.d0 S.X0
theorem f0 : 0 < 1 - k - Q := pos_of_mul_pos_right (S.k0.trans_le S.P10) S.w0.le
theorem k1 : k < 1 := by linarith [S.f0, S.Q0]

theorem kp_eq : k * p - (1 - z) = (1 - k) * (e - (1 - z)) := by linear_combination (-1) * S.ek

theorem L_le : 1 - z ≤ k * p := by
  linarith [S.kp_eq, mul_nonneg (sub_pos.2 S.k1).le (sub_nonneg.2 S.ez)]

theorem kp_le : k * p - (1 - z) ≤ k * z := by
  have k1 := mul_le_mul_of_nonneg_right S.k1.le (sub_pos.2 S.z1).le
  have k2 := mul_le_mul_of_nonneg_left S.p1.le S.k0.le
  linarith

theorem e_eq : (1 - k) * e = k * (p + z - 1) := by linear_combination S.ek

theorem Rrp : 0 < w * (r - 1) * (r - p) := mul_pos (mul_pos S.w0 S.R0) (by linarith [S.r1, S.p1])

/-- The product for `P01`, without the piercing numbers. -/
theorem P01' : w * d * (r + s + h - 1) ≤ (x + y - 1) * (r + s - 1) - d * h := by
  have k1 := mul_le_mul_of_nonneg_right S.P01 (mul_pos S.V0 S.T0).le
  have e1 : w * G * ((d + (x + y - 1)) * (r + s + h - 1)) = w * d * (r + s + h - 1) := by linear_combination (-(w * (r + s + h - 1))) * S.eG
  have e2 : (1 - G - Q) * ((d + (x + y - 1)) * (r + s + h - 1)) = (x + y - 1) * (r + s - 1) - d * h := by linear_combination (r + s + h - 1) * S.eG + (d + (x + y - 1)) * S.eQ
  rwa [e1, e2] at k1

theorem m02 : d * h < (x + y - 1) * (r + s - 1) := by linarith [S.P01', mul_pos (mul_pos S.w0 S.d0) S.T0]

theorem th_lt : t * h < s := OneLargeCoefficient.th_lt S.d0 S.X0 S.T0 S.eG S.eQ S.high S.P21

theorem h_lt_z : h < z := by
  by_contra! c
  have k1 := mul_nonneg (mul_pos S.t0 S.h0).le (sub_nonneg.2 c)
  have k2 : 0 < s * (e - s) := by linarith [S.kj, S.Rrp]
  have k3 := pos_of_mul_pos_right k2 S.s0.le
  linarith [S.m12, mul_le_mul_of_nonneg_left c S.s0.le, mul_pos k3 S.h0]

/-- The square of `p i`, times `d`, is less than `s * (x + y - 1)`. -/
theorem W_lt : w * d < s * (x + y - 1) := by
  refine lt_of_mul_lt_mul_right (a := r + s + h - 1) ?_ S.T0.le
  have k1 := mul_lt_mul_of_pos_left S.high S.h0
  have k2 := mul_nonneg (mul_nonneg S.s0.le S.X0.le) (by linarith [S.hv] : 0 ≤ h - (1 - s))
  have k3 : (x + y - 1) * (r - 1) * h < d * h * (s + h) := by linarith
  have sh : 0 < s + h := add_pos S.s0 S.h0
  -- compare `d * h` with `(x + y - 1) * (r - 1) * h / (s + h)`
  refine lt_of_mul_lt_mul_right (a := s + h) ?_ sh.le
  have k4 := mul_le_mul_of_nonneg_right S.P01' sh.le
  have k5 := mul_nonneg k2 S.T0.le
  linarith

/-- Both comparisons in the view from `p i` to `A k` together, without `t`. -/
theorem eliminate : w * (r - 1) * (r * z - p * h) ≤ s * (h * (e - (1 - z)) - (h - (1 - s)) * z) := by
  have k1 := mul_le_mul_of_nonneg_left S.kj S.h0.le
  have k2 := mul_le_mul_of_nonneg_left S.kB (sub_pos.2 S.h_lt_z).le
  linarith

theorem w_le : w * (r - 1) ≤ s := by
  have k1 := mul_le_mul_of_nonneg_left S.r1.le (mul_pos S.w0 S.R0).le
  have k2 := mul_pos (mul_pos S.t0 S.h0) S.h0
  linarith [S.kB, mul_pos S.s0 S.s0]

/-- A bound for the ratio of `r - 1` and `s`. -/
theorem ratio : k * (r - 1) * z * (r + s + h - 1) ≤ s * h * (k * p - (1 - z)) := by
  have z0 := S.z0
  have K := sub_pos.2 S.k1
  have T0 := S.T0
  have wR := mul_pos S.w0 S.R0
  have k1 := mul_le_mul_of_nonneg_left S.eliminate K.le
  have e1 : (1 - k) * (r * z - p * h) = (1 - k - Q) * (r + s + h - 1) * z - (1 - k) * ((h - (1 - s)) * z) + h * (z - p + k * p) := by linear_combination (-z) * S.eQ
  have k2 := mul_nonneg wR.le (mul_nonneg S.h0.le (by linarith [S.L_le, S.p1] : 0 ≤ z - p + k * p))
  have k3 := mul_nonneg (mul_nonneg K.le (mul_nonneg (by linarith [S.hv] : 0 ≤ h - (1 - s)) z0.le)) (sub_nonneg.2 S.w_le)
  have e2 : (1 - k) * (w * (r - 1) * (r * z - p * h)) = w * (r - 1) * ((1 - k - Q) * (r + s + h - 1) * z) - w * (r - 1) * ((1 - k) * ((h - (1 - s)) * z)) + w * (r - 1) * (h * (z - p + k * p)) := by linear_combination w * (r - 1) * e1
  have e3 : (1 - k) * (s * (h * (e - (1 - z)) - (h - (1 - s)) * z)) = s * h * (k * p - (1 - z)) - (1 - k) * ((h - (1 - s)) * z) * s := by linear_combination (-(s * h)) * S.kp_eq
  rw [e2, e3] at k1
  have k4 := mul_le_mul_of_nonneg_right S.P10 (mul_pos (mul_pos S.R0 T0) z0).le
  linarith

/-- The number `r - 1` is at most `Q * s`. -/
theorem R_le : (r - 1) * (r + s + h - 1) ≤ s * h := by
  have k1 := S.ratio
  have k2 := mul_le_mul_of_nonneg_left S.kp_le (mul_pos S.s0 S.h0).le
  refine le_of_mul_le_mul_right ?_ (mul_pos S.k0 S.z0)
  linarith

theorem R_lt : r - 1 < s := by
  have k1 := mul_lt_mul_of_pos_left S.T1 S.R0
  have : h < 1 := S.h_lt_z.trans S.z1
  linarith [S.R_le, mul_lt_mul_of_pos_left this S.s0]

theorem second : 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) :=
  OneLargeCoefficient.vertex_second S.w0.le S.t0 S.z0 S.h0 S.h_lt_z S.p1.le (S.p1.trans S.r1).le S.m12 (fun _ => by linarith [S.kj, S.Rrp]) S.e0

/-- **The diagonal coefficient `d` is smaller than the large coefficient.** -/
theorem d_lt_r : d < r := by
  by_contra! c
  have r0 := S.r0
  have Z0 := S.Z0
  have X0 := S.X0
  have y0 := S.y0
  have v0 := sub_pos.2 S.s1
  have a0 := sub_pos.2 S.x1
  have t0 := S.t0
  have hr : h * r < (x + y - 1) * (r + s - 1) := (mul_le_mul_of_nonneg_left c S.h0.le).trans_lt (by linarith [S.m02])
  -- `y` is much larger than `h`
  have k1 : (x + y - 1) * (1 - s) < r * (y - h) := by linarith [mul_pos r0 a0]
  have k2 : (1 - s) ^ 2 < (r + s - 1) * (y - h) := by
    refine lt_of_mul_lt_mul_left (a := r) ?_ r0.le
    have a1 := mul_lt_mul_of_pos_left k1 Z0
    have a2 := mul_lt_mul_of_pos_right hr v0
    have a3 := mul_le_mul_of_nonneg_right S.hv (mul_pos r0 v0).le
    linarith
  have ty : t * y * 4 < r + s - 1 := by
    have a1 := S.view
    have a2 := mul_nonneg (mul_pos S.w0 S.d0).le (sub_nonneg.2 c)
    have a3 := sq_nonneg (1 - s - 2 * (1 - x))
    have a4 := mul_lt_mul_of_pos_left k2 (mul_pos t0 y0)
    have a5 := mul_le_mul_of_nonneg_left (by linarith : t * y * (y - h) * 4 ≤ (1 - s) ^ 2) Z0.le
    exact lt_of_mul_lt_mul_right (by linarith : t * y * 4 * (1 - s) ^ 2 < (r + s - 1) * (1 - s) ^ 2) (sq_nonneg _)
  have ed : e * d ≤ t * (x + y - 1) := by
    have K := sub_pos.2 S.k1
    have a1 := mul_le_mul_of_nonneg_right S.P12 S.V0.le
    have a2 : t * (1 - G - k) * (d + (x + y - 1)) = t * ((x + y - 1) - k * (d + (x + y - 1))) := by linear_combination t * S.eG
    rw [a2] at a1
    have a3 := mul_nonneg (mul_pos t0 S.k0).le S.d0.le
    have a4 := mul_le_mul_of_nonneg_right (by linarith [S.p1, S.z1] : p + z - 1 ≤ 1) (mul_pos S.k0 S.d0).le
    have a5 := mul_pos S.k0 X0
    refine le_of_mul_le_mul_left ?_ K
    have a6 : (1 - k) * (e * d) = k * (p + z - 1) * d := by linear_combination d * S.e_eq
    rw [a6]; linarith
  have Xy : x + y - 1 ≤ y := by linarith
  have er : e * r ≤ t * y := by linarith [mul_le_mul_of_nonneg_left c S.e0.le, mul_le_mul_of_nonneg_left Xy t0.le]
  have thr : t * h * r ≤ t * y * (r + s - 1) := by
    linarith [mul_le_mul_of_nonneg_left hr.le t0.le, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Xy Z0.le) t0.le]
  have k3 : (e + t * h) * r < s * r := by
    have a1 := mul_lt_mul_of_pos_right ty (by linarith : 0 < r + s)
    have a2 := mul_nonneg (by linarith [S.R_lt] : 0 ≤ s - (r - 1)) (by linarith [S.s0] : 0 ≤ r + s)
    have a3 := mul_nonneg S.s0.le (by linarith [S.r1, S.s1] : 0 ≤ r - s)
    linarith
  have k4 := lt_of_mul_lt_mul_right k3 r0.le
  have k5 := mul_le_mul_of_nonneg_left (by linarith [S.z1, S.hv] : z - h ≤ s) (mul_pos t0 S.h0).le
  linarith [S.kj, S.Rrp, mul_lt_mul_of_pos_left k4 S.s0]

/-! ## The edge from the tip to `p i` is short -/

section
variable {q : ℝ} (hq : q * (1 - k) = k)
include hq

theorem q_pos : 0 < q := pos_of_mul_pos_left (hq.symm ▸ S.k0) (sub_pos.2 S.k1).le

theorem e_q : e = q * (p + z - 1) := by
  refine mul_left_cancel₀ (sub_pos.2 S.k1).ne' ?_
  rw [S.e_eq]; linear_combination (-(p + z - 1)) * hq

theorem e_le_q : e ≤ q := by
  rw [S.e_q hq]
  exact mul_le_of_le_one_right (S.q_pos hq).le (by linarith [S.p1, S.z1])

/-- The product for `P10`. -/
theorem r10 : q * (r + s + h - 1) ≤ w * (r + s - 1 - h * q) := by
  have k1 := mul_le_mul_of_nonneg_right S.P10 (mul_pos S.T0 (by linarith [S.q_pos hq] : 0 < 1 + q)).le
  have e1 : k * ((r + s + h - 1) * (1 + q)) = q * (r + s + h - 1) := by linear_combination (-(r + s + h - 1)) * hq
  have e2 : w * (1 - k - Q) * ((r + s + h - 1) * (1 + q)) = w * (r + s - 1 - h * q) := by linear_combination w * (r + s + h - 1) * hq + w * (1 + q) * S.eQ
  rwa [e1, e2] at k1

/-- The product for `P20`. -/
theorem r20 : t * h * (1 + q) ≤ w * (r + s - 1 - h * q) := by
  have k1 := mul_le_mul_of_nonneg_right S.P20 (mul_pos S.T0 (by linarith [S.q_pos hq] : 0 < 1 + q)).le
  have e1 : t * Q * ((r + s + h - 1) * (1 + q)) = t * h * (1 + q) := by linear_combination (-(t * (1 + q))) * S.eQ
  have e2 : w * (1 - k - Q) * ((r + s + h - 1) * (1 + q)) = w * (r + s - 1 - h * q) := by linear_combination w * (r + s + h - 1) * hq + w * (1 + q) * S.eQ
  rwa [e1, e2] at k1

theorem F0 : 0 < r + s - 1 - h * q := pos_of_mul_pos_right ((mul_pos (S.q_pos hq) S.T0).trans_le (S.r10 hq)) S.w0.le

omit hq in
theorem D0 : 0 < r * (r + s + h - 1) + s * h := add_pos (mul_pos S.r0 S.T0) (mul_pos S.s0 S.h0)

variable (c : w * r ≤ s)
include c

/-- An upper bound for the ratio `q = k / (1 - k)`. -/
theorem q_le : q * (r * (r + s + h - 1) + s * h) ≤ s * (r + s - 1) := by
  linarith [mul_le_mul_of_nonneg_left (S.r10 hq) S.r0.le, mul_le_mul_of_nonneg_right c (S.F0 hq).le]

theorem q_lt : q < s := by
  have k1 := mul_lt_mul_of_pos_right S.r1 S.T0
  have k2 := mul_lt_mul_of_pos_left (by linarith [S.h0, mul_pos S.s0 S.h0] : r + s - 1 < r * (r + s + h - 1) + s * h) S.s0
  exact lt_of_mul_lt_mul_right ((S.q_le hq c).trans_lt k2) S.D0.le

/-- An upper bound for `t`. -/
theorem t_le : r * (t * h * (1 + q)) ≤ s * (r + s - 1 - h * q) := by
  linarith [mul_le_mul_of_nonneg_left (S.r20 hq) S.r0.le, mul_le_mul_of_nonneg_right c (S.F0 hq).le]

/-- A lower bound for `e`. -/
theorem e_gt : r * (1 + q) * (s - e) < (r + s - 1 - h * q) * (z - h) := by
  have q1 : 0 < 1 + q := by linarith [S.q_pos hq]
  have k1 := mul_lt_mul_of_pos_left (by linarith [S.kj, S.Rrp] : s * (s - e) < t * h * (z - h)) (mul_pos S.r0 q1)
  have k2 := mul_le_mul_of_nonneg_right (S.t_le hq c) (sub_pos.2 S.h_lt_z).le
  exact lt_of_mul_lt_mul_left (by linarith : s * (r * (1 + q) * (s - e)) < s * ((r + s - 1 - h * q) * (z - h))) S.s0.le

theorem e_gt' : r * (1 + q) * (s - e) < (r + s - 1 - h * q) * (1 - h) :=
  (S.e_gt hq c).trans_le (mul_le_mul_of_nonneg_left (by linarith [S.z1]) (S.F0 hq).le)

/-- **The coefficient `h` is small.** -/
theorem h_third : h < 1 / 3 := by
  by_contra! h3
  have q0 := S.q_pos hq
  have k1 : r * (1 + q) * (s - q) < (r + s - 1 - h * q) * (1 - h) :=
    (mul_le_mul_of_nonneg_left (by linarith [S.e_le_q hq]) (mul_pos S.r0 (by linarith)).le).trans_lt (S.e_gt' hq c)
  have N0 := mul_pos S.s0 S.Z0
  have a0 : 0 ≤ s * (1 - s) + (h - (1 - s)) * (r + s - 1) := add_nonneg (mul_pos S.s0 (sub_pos.2 S.s1)).le (mul_nonneg (by linarith [S.hv]) S.Z0.le)
  have B := poly_third' S.r1.le S.s0 S.s1.le S.hv h3 S.R_le
  have K := concave_le (b := r * s - r + h * (1 - h)) S.D0 N0 a0 S.r0.le q0.le (S.q_le hq c)
  have e1 : (s * (1 - s) + (h - (1 - s)) * (r + s - 1)) * (r * (r + s + h - 1) + s * h) ^ 2 + (r * s - r + h * (1 - h)) * (s * (r + s - 1) * (r * (r + s + h - 1) + s * h)) - r * (s * (r + s - 1)) ^ 2 =
      r * (r + s + h - 1) * (s * (r + s) * (r * (r + s + h - 1) + s * h - (r + s - 1)) - (1 - h) * (r + s - 1) * (r * (r + s + h - 1) + s * h)) := by ring
  rw [e1] at K
  have k2 := nonneg_of_mul_nonneg_right ((mul_nonneg q0.le (mul_nonneg (mul_pos S.r0 S.T0).le B)).trans K) (mul_pos N0 S.D0)
  linarith

/-- **The first product for the view from `p i` to `A j`.** -/
theorem first : w * r * (1 - p) + e * (1 - s) < t * h * z := by
  by_contra! C
  have q0 := S.q_pos hq
  have qs := S.q_lt hq c
  have s0 := S.s0
  have v0 := sub_pos.2 S.s1
  have h1 : 0 < 1 - h := by linarith [S.h_lt_z, S.z1]
  have q1 : 0 < 1 + q := by linarith
  have u0 := mul_pos S.t0 S.h0
  have svq : 0 < s - (1 - s) * q := by linarith [mul_lt_mul_of_pos_right (by linarith : 1 - s < 1) q0]
  have k1 := mul_le_mul_of_nonneg_left (C.trans (add_le_add_left (mul_le_mul_of_nonneg_right c (sub_pos.2 S.p1).le) _)) (mul_pos s0 q0).le
  have k2 := mul_le_mul_of_nonneg_left (by linarith [S.kj, S.Rrp] : s * (s - e) ≤ t * h * (z - h)) svq.le
  rw [S.e_q hq] at k1 k2
  have k3 := mul_nonneg (sub_pos.2 S.z1).le (add_nonneg (mul_pos (mul_pos s0 s0) q0).le (mul_pos u0 (sub_pos.2 qs)).le)
  have k4 : s ^ 3 - s ^ 2 * q * (1 + (1 - s)) ≤ t * h * ((1 - h) * (s - (1 - s) * q) - s * q) := by linarith
  have J0 : 0 ≤ h - (1 - s) := by linarith [S.hv]
  have pol := poly_first S.R0.le J0 S.h0 (sub_pos.1 h1)
  have N0 := mul_pos s0 S.Z0
  rcases le_or_gt ((1 - h) * (s - (1 - s) * q) - s * q) 0 with B | B
  · have a1 : 0 < s - q * (1 + (1 - s)) := by
      refine pos_of_mul_pos_left (b := r * (r + s + h - 1) + s * h) ?_ S.D0.le
      have b1 := mul_le_mul_of_nonneg_right (S.q_le hq c) (by linarith : 0 ≤ 1 + (1 - s))
      have b2 : (r + s - 1) * (1 + (1 - s)) < r * (r + s + h - 1) + s * h := by
        linarith [mul_pos S.R0 (by linarith [S.T1] : 0 < r + s + h - 1 - (1 - s)), mul_le_mul_of_nonneg_right S.hv s0.le, S.h0]
      linarith [mul_lt_mul_of_pos_left b2 s0]
    linarith [mul_pos (mul_pos s0 s0) a1, mul_nonneg u0.le (neg_nonneg.2 B)]
  · have k5 := mul_le_mul_of_nonneg_left k4 (mul_pos S.r0 q1).le
    have k6 := mul_le_mul_of_nonneg_right (S.t_le hq c) B.le
    have a0 : 0 ≤ s ^ 2 * (s * (1 - s) + (h - (1 - s)) * (r + s - 1)) := mul_nonneg (sq_nonneg s) (add_nonneg (mul_pos s0 v0).le (mul_nonneg J0 S.Z0.le))
    have c0 : 0 ≤ r * s ^ 2 * (1 + (1 - s)) + s * h * ((1 - h) * (1 - s) + s) := by
      have := S.r0; have := S.h0
      positivity
    have K := concave_le (b := r * s ^ 3 - r * s ^ 2 * (1 + (1 - s)) + s * ((r + s - 1) * ((1 - h) * (1 - s) + s) + h * (1 - h) * s)) S.D0 N0 a0 c0 q0.le (S.q_le hq c)
    have e1 : s ^ 2 * (s * (1 - s) + (h - (1 - s)) * (r + s - 1)) * (r * (r + s + h - 1) + s * h) ^ 2 +
        (r * s ^ 3 - r * s ^ 2 * (1 + (1 - s)) + s * ((r + s - 1) * ((1 - h) * (1 - s) + s) + h * (1 - h) * s)) * (s * (r + s - 1) * (r * (r + s + h - 1) + s * h)) -
        (r * s ^ 2 * (1 + (1 - s)) + s * h * ((1 - h) * (1 - s) + s)) * (s * (r + s - 1)) ^ 2 =
        r * (r + s + h - 1) * s ^ 2 * ((h - (1 - s)) ^ 4 + (h - (1 - s)) ^ 3 * (3 * (r - 1) + 2 * (2 - h)) + (h - (1 - s)) ^ 2 * (3 * (r - 1) ^ 2 + 4 * (2 - h) * (r - 1) + (h ^ 2 + 5 * (1 - h))) +
          (h - (1 - s)) * ((r - 1) ^ 3 + 2 * (2 - h) * (r - 1) ^ 2 + (h ^ 2 + 6 * (1 - h)) * (r - 1) + ((1 - h) ^ 2 + 1)) + (r - 1) ^ 2 * (1 - h) + (r - 1) * (1 - h) ^ 2 + h * (1 - h)) := by ring
    rw [e1] at K
    have k7 := pos_of_mul_pos_right ((mul_pos q0 (mul_pos (mul_pos (mul_pos S.r0 S.T0) (pow_pos s0 2)) pol)).trans_le K) (mul_pos N0 S.D0).le
    linarith

/-- A lower bound for `e + p - 1`. -/
theorem m_gt : h < (e + p - 1) * (r + s - 1) := by
  have q0 := S.q_pos hq
  have r0 := S.r0
  have Z0 := S.Z0
  have J0 : 0 ≤ h - (1 - s) := by linarith [S.hv]
  have h1 : 0 < 1 - h := by linarith [S.h_lt_z, S.z1]
  have k1 := S.e_gt hq c
  have k2 : r * (q * (e + p - 1)) = r * (e * (1 + q) - q * z) := by linear_combination (-r) * S.e_q hq
  have k3 := mul_nonneg (sub_pos.2 S.z1).le (add_nonneg (S.F0 hq).le (mul_pos r0 q0).le)
  have k4 : s * (1 - s) + (h - (1 - s)) * (r + s - 1) + (r * s + h * (1 - h) - r) * q < r * (q * (e + p - 1)) := by rw [k2]; linarith
  have A : 0 ≤ (r * (r + s + h - 1) + s * h) * (s * (1 - s) + (h - (1 - s)) * (r + s - 1)) + s * ((r + s - 1) * (r * s + h * (1 - h) - r) - h * r) := by
    have R0 := S.R0.le
    have := S.h0
    have e : (r * (r + s + h - 1) + s * h) * (s * (1 - s) + (h - (1 - s)) * (r + s - 1)) + s * ((r + s - 1) * (r * s + h * (1 - h) - r) - h * r) =
        (h - (1 - s)) ^ 3 * (r - 1 + 1) + (h - (1 - s)) ^ 2 * (2 * (r - 1) ^ 2 + (r - 1) * (1 - h) + 3 * (r - 1) + (1 - h) + 1) + (h - (1 - s)) * ((r - 1) ^ 3 + (r - 1) ^ 2 * (1 - h) + 2 * (r - 1) ^ 2 + 2 * (r - 1) * (1 - h) + (r - 1) + (1 - h)) := by ring
    rw [e]; positivity
  have a0 : 0 ≤ s * (1 - s) + (h - (1 - s)) * (r + s - 1) := add_nonneg (mul_pos S.s0 (sub_pos.2 S.s1)).le (mul_nonneg J0 Z0.le)
  have k5 : h * (r * q) ≤ (r + s - 1) * (s * (1 - s) + (h - (1 - s)) * (r + s - 1) + (r * s + h * (1 - h) - r) * q) := by
    refine le_of_mul_le_mul_left ?_ S.s0
    linarith [mul_nonneg (sub_nonneg.2 (S.q_le hq c)) a0, mul_nonneg q0.le A]
  exact lt_of_mul_lt_mul_right (by linarith [mul_lt_mul_of_pos_left k4 Z0] : h * (r * q) < (e + p - 1) * (r + s - 1) * (r * q)) (mul_pos r0 q0).le

/-- The edge from the tip to `p i` is not very short. -/
theorem w_gt : 3 / 5 < w := by
  by_contra! W
  have q0 := S.q_pos hq
  have s0 := S.s0
  have R0 := S.R0
  have Z0 := S.Z0
  have T0 := S.T0
  have F0 := S.F0 hq
  have h3 := S.h_third hq c
  have q1 : 0 < 1 + q := by linarith
  have k1 : s ^ 2 + w * (r - 1) ^ 2 ≤ s * q + t * h * s := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith [S.p1] : r - 1 ≤ r - p) (mul_pos S.w0 R0).le
    have a2 := mul_le_mul_of_nonneg_left (S.e_le_q hq) s0.le
    have a3 := mul_le_mul_of_nonneg_left (by linarith [S.z1, S.hv] : z - h ≤ s) (mul_pos S.t0 S.h0).le
    linarith [S.kj]
  have k2 : (1 + q) * (s ^ 2 - s * q) ≤ w * (s * (r + s - 1 - h * q) - (r - 1) ^ 2 * (1 + q)) := by
    linarith [mul_le_mul_of_nonneg_left k1 q1.le, mul_le_mul_of_nonneg_left (S.r20 hq) s0.le]
  have k3 : 0 < (1 + q) * (s ^ 2 - s * q) := mul_pos q1 (by linarith [mul_lt_mul_of_pos_left (S.q_lt hq c) s0])
  have k4 := mul_le_mul_of_nonneg_right W (pos_of_mul_pos_right (k3.trans_le k2) S.w0.le).le
  have RT := S.R_le
  have R3 : 3 * (r - 1) ≤ s := by linarith [mul_lt_mul_of_pos_left S.T1 R0, mul_lt_mul_of_pos_left h3 s0]
  have D : q * (5 * (r + s + h - 1) + 3 * h) ≤ 3 * (r + s - 1) := by linarith [S.r10 hq, mul_le_mul_of_nonneg_right W F0.le]
  have D0 : 0 < 5 * (r + s + h - 1) + 3 * h := by linarith [S.h0]
  have N0 : 0 < 3 * (r + s - 1) := by linarith
  have a0 : 0 ≤ s ^ 2 + 3 / 5 * (r - 1) ^ 2 - 3 / 5 * s * (r + s - 1) := by linarith [mul_nonneg s0.le (sub_nonneg.2 R3), sq_nonneg (r - 1), mul_pos s0 s0]
  have K := concave_le (b := s ^ 2 + 3 / 5 * (r - 1) ^ 2 - s + 3 / 5 * s * h) D0 N0 a0 s0.le q0.le D
  have pol := poly_length R0.le s0
  have k5 : 0 < (5 * (r + s + h - 1) + 3 * h) * (5 * s ^ 2 - 3 * s * (r - 1) + 24 / 5 * (r - 1) ^ 2) - 24 * s * (s + (r - 1)) := by
    have M0 : 0 < 5 * s ^ 2 - 3 * s * (r - 1) + 24 / 5 * (r - 1) ^ 2 := by linarith [mul_nonneg s0.le (sub_nonneg.2 R3), sq_nonneg (r - 1), mul_pos s0 s0]
    have b1 : (s + 2 / 3 * (r - 1)) * (5 * s + 3 * (r - 1)) ≤ s ^ 2 * (5 * (r + s + h - 1) + 3 * h) := by
      have c1 : (r + s + h - 1) * (5 * s + 3 * (r - 1)) ≤ s * (5 * (r + s + h - 1) + 3 * h) := by linarith
      have c2 : s + 2 / 3 * (r - 1) ≤ s * (r + s + h - 1) := by
        have : 2 / 3 ≤ s := by linarith [S.hv]
        have d1 := mul_le_mul_of_nonneg_right this R0.le
        have d2 := mul_nonneg s0.le (by linarith [S.hv] : 0 ≤ s + h - 1)
        linarith
      have c3 := mul_le_mul_of_nonneg_right c2 (by linarith : 0 ≤ 5 * s + 3 * (r - 1))
      linarith [mul_le_mul_of_nonneg_left c1 s0.le]
    have b2 := mul_le_mul_of_nonneg_right b1 M0.le
    exact pos_of_mul_pos_right (by linarith : 0 < s ^ 2 * ((5 * (r + s + h - 1) + 3 * h) * (5 * s ^ 2 - 3 * s * (r - 1) + 24 / 5 * (r - 1) ^ 2) - 24 * s * (s + (r - 1)))) (sq_nonneg s)
  have e1 : (s ^ 2 + 3 / 5 * (r - 1) ^ 2 - 3 / 5 * s * (r + s - 1)) * (5 * (r + s + h - 1) + 3 * h) ^ 2 + (s ^ 2 + 3 / 5 * (r - 1) ^ 2 - s + 3 / 5 * s * h) * (3 * (r + s - 1) * (5 * (r + s + h - 1) + 3 * h)) - s * (3 * (r + s - 1)) ^ 2 =
      (r + s + h - 1) * ((5 * (r + s + h - 1) + 3 * h) * (5 * s ^ 2 - 3 * s * (r - 1) + 24 / 5 * (r - 1) ^ 2) - 24 * s * (s + (r - 1))) := by ring
  rw [e1] at K
  have k6 := pos_of_mul_pos_right ((mul_pos q0 (mul_pos T0 k5)).trans_le K) (mul_pos N0 D0).le
  linarith

/-- The inequality for the guard, without `d`, `x`, `y`. -/
theorem guard_core : (r + s - 1) * z * (1 - s) ≤ e * (r + s - 1) * (w * (r + s + h - 1)) + (e + p - 1) * (1 - s) * (w * (r + s + h - 1) + h) := by
  have q0 := S.q_pos hq
  have r0 := S.r0
  have Z0 := S.Z0
  have T0 := S.T0
  have e0 := S.e0
  have v0 := sub_pos.2 S.s1
  have J0 : 0 ≤ h - (1 - s) := by linarith [S.hv]
  have h1 : 0 < 1 - h := by linarith [S.h_lt_z, S.z1]
  have eq := S.e_le_q hq
  have k1 : s * h + (r - 1) * (h - (1 - s)) - e * (h * (r - 1 + h) - r * (h - (1 - s))) ≤ r * e ^ 2 := by
    have a1 := S.e_gt' hq c
    have a2 : (1 + e) * (r * (s - e) + h * (1 - h)) ≤ (1 - h) * (r + s + h - 1) := by
      rcases le_total 0 (r * (s - e) + h * (1 - h)) with b | b
      · linarith [mul_le_mul_of_nonneg_right eq b]
      · linarith [mul_nonneg (by linarith : 0 ≤ 1 + e) (neg_nonneg.2 b), mul_pos h1 T0]
    linarith
  have G := guard_bound (e := e) (R := r - 1) (J := h - (1 - s)) (h := h) e0 S.R0.le J0 S.h0 (S.h_third hq c).le (by linarith) (by linarith [S.R_le]) (by linarith)
  have k2 : e * (r + s + h - 1) ≤ w * (r + s - 1) := by
    linarith [S.r10 hq, mul_le_mul_of_nonneg_right eq T0.le, mul_pos S.w0 (mul_pos S.h0 q0)]
  have k3 := mul_le_mul_of_nonneg_left k2 (mul_pos (mul_pos e0 Z0) T0).le
  have k4 := mul_le_mul_of_nonneg_right (S.w_gt hq c).le T0.le
  have k5 := mul_le_mul (S.m_gt hq c).le (by linarith : 3 / 5 * (r + s + h - 1) + h ≤ w * (r + s + h - 1) + h) (by linarith [S.h0]) (S.h0.trans (S.m_gt hq c)).le
  have k6 := mul_le_mul_of_nonneg_left k5 v0.le
  have k7 := mul_le_mul_of_nonneg_left S.z1.le (mul_pos (mul_pos Z0 Z0) v0).le
  refine le_of_mul_le_mul_left ?_ Z0
  linarith

/-- **The guard of the view from `p i` to `A j`.** The numbers `n` and `m` are the products of the normal of the face `p j`, `A i`, `A k` with `p i` and `p k`. -/
theorem guard {n m : ℝ} (ji : d * n + x + y * m = 1) (jk : r * n + s + h * m = 1) : 0 ≤ e + z * m - (1 - p) * n := by
  have Z0 := S.Z0
  have a0 := sub_pos.2 S.x1
  have v0 := sub_pos.2 S.s1
  have D : 0 < r * y - d * h := by
    have := mul_le_mul (by linarith [S.x1] : x + y - 1 ≤ y) (by linarith [S.s1] : r + s - 1 ≤ r) Z0.le S.y0.le
    linarith [S.m02]
  have m0 : 0 < e + p - 1 := pos_of_mul_pos_left (S.h0.trans (S.m_gt hq c)) Z0.le
  have k1 := mul_le_mul_of_nonneg_left (S.guard_core hq c) S.d0.le
  have k2 := mul_nonneg S.e0.le (sub_nonneg.2 S.P01')
  have k3 := mul_nonneg (mul_pos m0 v0).le (sub_nonneg.2 S.P01')
  have k4 : 0 ≤ (1 - x) * (e * r + z * r + (1 - p) * h - (1 - p) * (1 - s)) := by
    refine mul_nonneg a0.le ?_
    have b1 := mul_nonneg (sub_pos.2 S.p1).le (by linarith [S.hv] : 0 ≤ h - (1 - s))
    linarith [mul_pos S.e0 S.r0, mul_pos S.z0 S.r0]
  have k5 : 0 ≤ e * ((r + s - 1) * (x + y - 1) - d * h) + (e + p - 1) * (1 - s) * (x + y - 1) - z * d * (1 - s) := by
    refine nonneg_of_mul_nonneg_right (a := r + s - 1) ?_ Z0
    linarith [mul_nonneg k2 Z0.le]
  have em : m * (r * y - d * h) = r * (1 - x) - d * (1 - s) := by linear_combination r * ji - d * jk
  have en : n * (r * y - d * h) = (1 - s) * y - (1 - x) * h := by linear_combination y * jk - h * ji
  refine nonneg_of_mul_nonneg_left (b := r * y - d * h) ?_ D
  have e1 : (e + z * m - (1 - p) * n) * (r * y - d * h) = e * (r * y - d * h) + z * (r * (1 - x) - d * (1 - s)) - (1 - p) * ((1 - s) * y - (1 - x) * h) := by linear_combination z * em - (1 - p) * en
  rw [e1]; linarith

end

/-- **The edge from the tip to `p i` is not short.** The last condition says that the view from `p i` to `A j` does not apply. -/
theorem wr {n m : ℝ} (ji : d * n + x + y * m = 1) (jk : r * n + s + h * m = 1)
    (vj : 0 ≤ e + z * m - (1 - p) * n → 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) → t * h * z ≤ w * r * (1 - p) + e * (1 - s)) : s < w * r := by
  by_contra! c
  have hq : k / (1 - k) * (1 - k) = k := div_mul_cancel₀ _ (sub_pos.2 S.k1).ne'
  exact (S.first hq c).not_ge (vj (S.guard hq c ji jk) S.second)

end

end Large

end MinimalityExtra.OneLargeCoefficient
