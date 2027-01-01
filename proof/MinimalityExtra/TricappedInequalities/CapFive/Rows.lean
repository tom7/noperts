module

public import MinimalityExtra.TricappedInequalities.CapFive.Reduction
public import Mathlib.Tactic.FieldSimp

/-!
# One cap above another: the heights divided by `b + z`

`Failure` collects what the rows and the failure of the goal give for `th = z / (b + z)`, `v = b / Y`, `ph = b F / (b + z) + w th` and
`Xb = X / (b + z)`. The rest of the file are the bounds from these facts, one lemma for each step.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

/-- What a failure gives. `d = s D / b`, `sb = s r / b`; `f0` is the value of `B f` at the corner of the rows `c1`, `ten`, `E'`. -/
structure Failure (p q r s D e a w b k P B J G x d sb f0 th v ph Xb : ℝ) : Prop where
  th0 : 0 ≤ th
  th1 : th < 1
  v0 : 0 < v
  v1 : v < 1
  f0J : J * f0 = e * G + q * b * x
  xX : x ≤ Xb
  phX : e * G + q * b * Xb ≤ B * J * ph
  phA : ph - w * th ≤ Xb
  goal : v * ((s * P + p * B) * x - (k * e - b * D)) +
    (1 - v) * (-(k * e - b * D - a * f0) + (b * (P + B) - a * B * w + (k * e - b * D)) * th) ≤ 0
  ml : p * x - d + (d * (1 - v) - a * sb) * ph - r * (s - d) * th ≤ 0
  mlneg : d * (1 - v) - a * sb < 0 → p * x - d + (d * (1 - v) - a * sb) * (q + w * th) - r * (s - d) * th ≤ 0

variable {p q r s D e t a w b k P B J G : ℝ}

theorem Shape.x_le (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (rho0 : 0 ≤ rho) : x ≤ q := by
  have h := mul_pos (sub_pos.2 S.p1) (sub_pos.2 S.q1)
  have : 0 ≤ p * (q - x) := by rw [mul_sub, hx, S.hk]; linarith
  linarith [nonneg_of_mul S.p0 this]

/-- **The reduction.** If all rows hold and the goal fails, then the normalized numbers satisfy `Failure`. -/
theorem Shape.failure (S : Shape p q r s D e t a w b k P B J G) {rho x d sb f0 Y z F X E : ℝ} (hx : p * x = k - rho) (rho0 : 0 ≤ rho)
    (hrho : a ≤ rho * s) (hd : b * d = s * D) (hsb : b * sb = s * r) (hf : J * f0 = e * G + q * b * x) (bY : b < Y) (DY : D < Y) (z0 : 0 ≤ z)
    (c1 : 0 ≤ s * X - E) (A : 0 ≤ X - b * F) (ten : 0 ≤ (a - rho * s) * X + (1 + rho) * E - (k - rho) * (b + z))
    (E' : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - e * G)
    (ML : 0 ≤ s * D + s * (1 - (1 - D / Y) * w) * z - s * (D - b * (1 - (1 - D / Y)) - a * r) * F - (p - s * (1 - D / Y)) * X - (1 - D / Y) * E)
    (goal : (P + B) * (E + (Y - b) * z) + a * B * (X + (Y - b) * F) - (k * e - b * D) * (Y + z) ≤ 0) :
    ∃ th v ph Xb, Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb := by
  have b0 := S.b0
  have Y0 : 0 < Y := b0.trans bY
  obtain ⟨N, hN⟩ : ∃ N, N = b + z := ⟨_, rfl⟩
  have N0 : 0 < N := by linarith
  obtain ⟨th, hth⟩ : ∃ th, z = th * N := ⟨z / N, by field_simp⟩
  obtain ⟨Xb, hX⟩ : ∃ Xb, X = Xb * N := ⟨X / N, by field_simp⟩
  obtain ⟨Eb, hE⟩ : ∃ Eb, E = Eb * N := ⟨E / N, by field_simp⟩
  obtain ⟨Fb, hF⟩ : ∃ Fb, b * F = Fb * N := ⟨b * F / N, by field_simp⟩
  obtain ⟨v, hv⟩ : ∃ v, v * Y = b := ⟨b / Y, by field_simp⟩
  obtain ⟨g, hg⟩ : ∃ g, g = D / Y := ⟨_, rfl⟩
  have hgY : g * Y = D := by rw [hg]; field_simp
  have hb : b = (1 - th) * N := by linear_combination -hN - hth
  subst hX hE
  rw [← hg] at ML
  rw [← hN] at ten
  have th0 : 0 ≤ th := nonneg_of_mul N0 (by linarith)
  have th1 : th < 1 := by
    by_contra h
    linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) N0.le]
  have v0 : 0 < v := by
    by_contra h
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) Y0.le]
  have v1 : v < 1 := by
    by_contra h
    linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) Y0.le]
  have g0 : 0 < g := by rw [hg]; exact div_pos S.D0 Y0
  have g1 : g < 1 := by rw [hg, div_lt_one Y0]; exact DY
  have n1 : 0 ≤ s * Xb - Eb := nonneg_of_mul N0 (by linarith)
  have n2 : 0 ≤ (a - rho * s) * Xb + (1 + rho) * Eb - (k - rho) := nonneg_of_mul N0 (by linarith)
  have n3 : 0 ≤ b * (G - B * r) * th + B * J * Fb - b * J * Xb + b * r * Eb - e * G * (1 - th) := by
    refine nonneg_of_mul N0 (le_of_le_of_eq (mul_nonneg b0.le E') ?_)
    linear_combination b * (G - B * r) * hth + B * J * hF - e * G * hb
  have n4 : Fb ≤ Xb := by
    have : 0 ≤ Xb - Fb := nonneg_of_mul N0 (by linarith)
    linarith
  have hgb : s * g = d * v := by
    have : (b * Y) * (s * g - d * v) = 0 := by linear_combination b * s * hgY - v * Y * hd - s * D * hv
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos b0 Y0).ne'
    · linarith
  have n5 : 0 ≤ d * (1 - th) + s * (1 - (1 - g) * w) * th - (d * (1 - v) - a * sb) * Fb - (p - s * (1 - g)) * Xb - (1 - g) * Eb := by
    refine nonneg_of_mul b0 (nonneg_of_mul N0 (le_of_le_of_eq (mul_nonneg b0.le ML) ?_))
    linear_combination s * D * hb + b * s * (1 - (1 - g) * w) * hth - s * (D - b * (1 - (1 - g)) - a * r) * hF - N * (1 - th) * hd +
      N * Fb * (hd + b * hgb - a * hsb)
  have n7 : v * (P + B) * Eb + (1 - v) * b * (P + B) * th + a * B * v * Xb + a * B * (1 - v) * Fb - (k * e - b * D) * (1 - th + v * th) ≤ 0 := by
    have h := mul_nonneg b0.le (neg_nonneg.2 goal)
    have : 0 ≤ -(v * (P + B) * Eb + (1 - v) * b * (P + B) * th + a * B * v * Xb + a * B * (1 - v) * Fb - (k * e - b * D) * (1 - th + v * th)) := by
      refine nonneg_of_mul Y0 (nonneg_of_mul N0 (le_of_le_of_eq h ?_))
      linear_combination (-(b * (P + B) * (Y - b)) + (k * e - b * D) * b) * hth - a * B * (Y - b) * hF + (k * e - b * D) * Y * hb +
        N * ((P + B) * Eb - b * (P + B) * th + a * B * Xb - a * B * Fb - (k * e - b * D) * th) * hv
    linarith
  have xX : x ≤ Xb := by
    have h := mul_nonneg (show 0 ≤ 1 + rho by linarith) n1
    have : 0 ≤ p * (Xb - x) := by 
      have e1 : (p - a - s) * Xb = 0 := by rw [S.ha]; ring
      rw [mul_sub, hx]; linarith
    linarith [nonneg_of_mul S.p0 this]
  have xE : s * x ≤ Eb := by
    have h := mul_nonneg (sub_nonneg.2 hrho) (sub_nonneg.2 xX)
    have : 0 ≤ (1 + rho) * (Eb - s * x) := by
      have e1 : (a - p + s) * x = 0 := by rw [S.ha]; ring
      linarith
    linarith [nonneg_of_mul (show 0 < 1 + rho by linarith) this]
  have phX : e * G + q * b * Xb ≤ B * J * (Fb + w * th) := by
    have h := mul_nonneg (mul_pos b0 S.r0).le n1
    have e1 : B * J * (Fb + w * th) - (e * G + q * b * Xb) = b * (G - B * r) * th + B * J * Fb - b * J * Xb + b * r * Eb - e * G * (1 - th) +
        b * r * (s * Xb - Eb) := by
      rw [S.hG, S.hB, S.hJ, S.hb, S.hw, S.ht]; ring
    linarith
  have ph0 : f0 ≤ B * (Fb + w * th) := by
    have h := mul_nonneg (mul_pos S.q0 b0).le (sub_nonneg.2 xX)
    have : 0 ≤ J * (B * (Fb + w * th) - f0) := by linarith
    linarith [nonneg_of_mul S.J0 this]
  have a0 := S.a0
  have sbd : sb ≤ 1 := by
    have : 0 ≤ b * (1 - sb) := by linarith [S.hb, S.t0]
    linarith [nonneg_of_mul b0 this]
  have sb0 : 0 ≤ sb := nonneg_of_mul b0 (by rw [hsb]; exact (mul_pos S.s0 S.r0).le)
  have pos1 : 0 ≤ (p - s * (1 - g)) := by linarith [S.sp, mul_pos S.s0 g0]
  have pos2 : 0 ≤ (1 - g) * (Eb - s * x) := mul_nonneg (by linarith) (by linarith)
  have wsb : 0 ≤ w * a * sb * th := mul_nonneg (mul_nonneg (mul_pos S.w0 a0).le sb0) th0
  refine ⟨th, v, Fb + w * th, Xb, th0, th1, v0, v1, hf, xX, phX, by linarith, ?_, ?_, fun hneg => ?_⟩
  · have B0 := S.B0
    have h1 := mul_nonneg (mul_pos v0 (show 0 < P + B by linarith [S.P1])).le (sub_nonneg.2 xE)
    have h2 := mul_nonneg (mul_pos (mul_pos a0 B0) v0).le (sub_nonneg.2 xX)
    have h3 := mul_nonneg (mul_pos a0 (sub_pos.2 v1)).le (sub_nonneg.2 ph0)
    have e1 : v * ((s * P + p * B) * x) = v * (P + B) * (s * x) + a * B * v * x := by rw [S.ha]; ring
    linarith
  · have h1 := mul_nonneg pos1 (sub_nonneg.2 xX)
    have e1 : s * (1 - (1 - g) * w) * th = s * (1 - w) * th + d * v * w * th := by linear_combination w * th * hgb
    have e2 : r = 1 - w := by linarith [S.hw]
    rw [e2]
    linarith
  · have h0 : 0 ≤ p - s * (1 - g) + (d * (1 - v) - a * sb) := by
      have d0 : 0 ≤ d := nonneg_of_mul b0 (by rw [hd]; exact (mul_pos S.s0 S.D0).le)
      have := mul_nonneg a0.le (sub_nonneg.2 sbd)
      linarith [S.ha]
    have h1 := mul_nonneg h0 (sub_nonneg.2 xX)
    have h2 := mul_nonneg (neg_nonneg.2 hneg.le) (sub_nonneg.2 n4)
    have h3 := mul_nonneg (neg_nonneg.2 hneg.le) (sub_nonneg.2 (S.x_le hx rho0))
    have e1 : s * (1 - (1 - g) * w) * th = s * (1 - w) * th + d * v * w * th := by linear_combination w * th * hgb
    have e2 : r = 1 - w := by linarith [S.hw]
    rw [e2]
    linarith

section bounds

variable {x d sb f0 th v ph Xb : ℝ}

theorem Failure.T0 (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb) (x0 : 0 < x)
    (V0 : 0 < (s * P + p * B) * x - (k * e - b * D)) :
    0 ≤ f0 ∧ 0 < k * e - b * D - a * f0 ∧ (k * e - b * D - a * f0 + (b + r * B)) * th ≤ k * e - b * D - a * f0 ∧
      v * ((s * P + p * B) * x - (k * e - b * D)) ≤ (1 - v) * (k * e - b * D - a * f0) := by
  have b0 := S.b0
  have f00 : 0 ≤ f0 := nonneg_of_mul S.J0 (by rw [f.f0J]; have := S.e0; have := S.G0; have := S.q0; positivity)
  have af := mul_nonneg S.a0.le f00
  have h1 := mul_pos f.v0 V0
  have v1 := sub_pos.2 f.v1
  have hK : b + r * B + (k * e - b * D) ≤ b * (P + B) - a * B * w + (k * e - b * D) := by
    have h2 := mul_pos b0 (sub_pos.2 S.P1)
    have h3 := mul_pos (mul_pos (sub_pos.2 S.at') S.w0) S.B0
    have h4 : b - r = t * w := by rw [S.hb, S.ht, S.hw]; ring
    have h5 : (b - r) * B = t * w * B := by rw [h4]
    linarith
  have h2 : 0 < (k * e - b * D - a * f0) - (b * (P + B) - a * B * w + (k * e - b * D)) * th := by
    by_contra h
    linarith [mul_nonneg v1.le (neg_nonneg.2 (not_lt.1 h)), f.goal]
  have h3 := mul_le_mul_of_nonneg_right hK f.th0
  have rB := mul_pos S.r0 S.B0
  have h4 : 0 ≤ (b + r * B + (k * e - b * D)) * th := mul_nonneg (by linarith [S.W0]) f.th0
  have h5 := mul_nonneg af f.th0
  refine ⟨f00, by linarith, by linarith, ?_⟩
  have h6 : 0 ≤ (1 - v) * ((b * (P + B) - a * B * w + (k * e - b * D)) * th) := mul_nonneg v1.le (by linarith)
  linarith [f.goal]

/-- The bound of `th` by any `T` above the excess `T0`. -/
theorem th_le {T0 T c th : ℝ} (c0 : 0 < c) (T0p : 0 < T0) (h : (T0 + c) * th ≤ T0) (hT : T0 ≤ T) (th1 : th < 1) : th ≤ T / (T + c) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_nonneg (sub_nonneg.2 hT) (sub_pos.2 th1).le]

/-- The bound of `v`. -/
theorem v_le {T0 T V V0 v : ℝ} (v0 : 0 < v) (hv : v * V0 ≤ (1 - v) * T0) (v1 : v < 1) (hT : T0 ≤ T) (hV : V ≤ V0 + T) (Vp : 0 < V) : v ≤ T / V := by
  rw [le_div_iff₀ Vp]
  linarith [mul_le_mul_of_nonneg_left hV v0.le, mul_nonneg (sub_pos.2 v1).le (sub_nonneg.2 hT)]

theorem Shape.T0_le (S : Shape p q r s D e t a w b k P B J G) {f0 psi : ℝ} (h1 : psi ≤ e) (h2 : psi ≤ f0) :
    k * e - b * D - a * f0 ≤ q * e - b * D - t * psi := by
  have e1 : t = (1 - p) + a := by rw [S.ht, S.ha]; ring
  have e2 : k = q - (1 - p) := by rw [S.hk]; ring
  rw [e1, e2]
  linarith [mul_nonneg (sub_pos.2 S.p1).le (sub_nonneg.2 h1), mul_nonneg S.a0.le (sub_nonneg.2 h2)]

theorem Shape.V_le (S : Shape p q r s D e t a w b k P B J G) {X c : ℝ} (x0 : 0 < x) (hX : X ≤ p * x) :
    X * (B + (s * D + q * s)) - c ≤ ((s * P + p * B) * x - (k * e - b * D)) + (q * e - b * D - c) := by
  have h1 : 0 < B + (s * D + q * s) := by linarith [S.B0, mul_pos S.s0 S.D0, mul_pos S.q0 S.s0]
  have h2 := mul_le_mul_of_nonneg_right hX h1.le
  have h3 := mul_pos (sub_pos.2 S.kq) S.e0
  have h4 : 0 ≤ s * x * ((1 - p) * (q + D - 1)) :=
    mul_nonneg (mul_pos S.s0 x0).le (mul_pos (sub_pos.2 S.p1) (by linarith [S.qD1])).le
  have e1 : s * P * x = s * x * ((1 - p) * (q + D - 1)) + p * x * (s * D + q * s) := by rw [S.hP, S.hk]; ring
  linarith

theorem Failure.f0_le (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb) : f0 ≤ B * ph := by
  have h := mul_nonneg (mul_pos S.q0 S.b0).le (sub_nonneg.2 f.xX)
  have : 0 ≤ J * (B * ph - f0) := by linarith [f.f0J, f.phX]
  linarith [nonneg_of_mul S.J0 this]

theorem Shape.ft_le (S : Shape p q r s D e t a w b k P B J G) {X : ℝ} (hf : J * f0 = e * G + q * b * x) (h : X ≤ x) :
    (e * G + q * (b * X)) / J ≤ f0 := by
  rw [div_le_iff₀ S.J0]
  linarith [mul_nonneg (mul_pos S.q0 S.b0).le (sub_nonneg.2 h)]

theorem Failure.f1_le (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb) {ft : ℝ}
    (h : ft ≤ f0) : ft / B ≤ ph := by
  rw [div_le_iff₀ S.B0]
  linarith [f.f0_le S]

theorem Failure.f3_le (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb) {T : ℝ}
    (h : th ≤ T) : (e * G - q * (b * (w * T))) / (e * J + b * (r * s)) ≤ ph := by
  have b0 := S.b0
  have h0 : 0 < e * J + b * (r * s) := by linarith [mul_pos S.e0 S.J0, mul_pos b0 S.rs0]
  rw [div_le_iff₀ h0]
  have h1 := mul_le_mul_of_nonneg_left f.phA (mul_pos S.q0 b0).le
  have h2 := mul_nonneg (mul_pos (mul_pos S.q0 b0) S.w0).le (sub_nonneg.2 h)
  have e1 : B * J * ph = ph * (e * J + b * (r * s)) + q * b * ph := by rw [S.hB, S.hJ]; ring
  linarith [f.phX]

theorem Failure.f2_le (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb) {X : ℝ}
    (h : X ≤ x) (xq : x ≤ q) : (D * G + q * (q * X)) / (J * (q + D)) ≤ ph := by
  have q0 := S.q0
  have H0 : 0 < q + D := by linarith [S.D0]
  rw [div_le_iff₀ (mul_pos S.J0 H0)]
  have h1 : 0 ≤ (q * e - b * D) * (G - q * x) := by
    refine mul_nonneg (by linarith [S.W0, mul_pos (sub_pos.2 S.kq) S.e0]) ?_
    have h2 := mul_le_mul_of_nonneg_left xq q0.le
    have h3 := mul_pos (show 0 < 1 - q by linarith [S.q1]) q0
    have e1 : G = q + r * (1 - q) := by rw [S.hG, S.hw]; ring
    linarith [mul_pos S.r0 (show 0 < 1 - q by linarith [S.q1])]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_pos q0 q0).le) S.B0.le
  have h5 := mul_le_mul_of_nonneg_left (f.f0_le S) (mul_pos S.J0 H0).le
  have h6 : B * (D * G + q * (q * X)) ≤ B * (ph * (J * (q + D))) := by
    have e1 : J * (q + D) * f0 = (q + D) * (e * G + q * b * x) := by rw [← f.f0J]; ring
    have e2 : (q + D) * (e * G + q * b * x) - B * (D * G + q * q * x) = (q * e - b * D) * (G - q * x) := by rw [S.hB]; ring
    linarith
  exact le_of_mul_le_mul_left h6 S.B0

/-- The rows from `ML` with a positive coefficient of `ph`. -/
theorem ml_pos {m mu' mu f ph px d X c h : ℝ} (hm : 0 < mu') (hmu : mu' ≤ mu) (hf : f ≤ ph) (ph0 : 0 ≤ ph) (hX : X ≤ px) (hc : h ≤ c)
    (ml : px - d + mu * ph - h ≤ 0) (e : m = mu' * f) : 0 ≤ c + (d - X) - m := by
  rw [e]
  linarith [mul_nonneg (sub_nonneg.2 hmu) ph0, mul_nonneg hm.le (sub_nonneg.2 hf)]

/-- The row from `ML` for each sign of the coefficient. -/
theorem ml_neg {mu' mu ph px d X c h A A' : ℝ} (hmu : mu' ≤ mu) (ph0 : 0 ≤ ph) (hX : X ≤ px) (hc : h ≤ c) (A0 : 0 ≤ A) (hA : A ≤ A')
    (ml : px - d + mu * ph - h ≤ 0) (ml' : mu < 0 → px - d + mu * A - h ≤ 0) : 0 ≤ c + (d - X) - min mu' 0 * A' := by
  have h1 := mul_nonneg (neg_nonneg.2 (min_le_right mu' 0)) (A0.trans hA)
  rcases lt_or_ge mu 0 with h0 | h0
  · have h2 := mul_le_mul_of_nonneg_right ((min_le_left mu' 0).trans hmu) A0
    have h3 := mul_nonneg (neg_nonneg.2 (min_le_right mu' 0)) (sub_nonneg.2 hA)
    linarith [ml' h0]
  · linarith [mul_nonneg h0 ph0]

theorem cost_le {r s d th T : ℝ} (r0 : 0 < r) (th0 : 0 ≤ th) (h : th ≤ T) : r * (s - d) * th ≤ T * (r * (s - min s d)) := by
  have h1 := mul_nonneg (mul_nonneg r0.le (sub_nonneg.2 (min_le_right s d))) th0
  have h2 := mul_nonneg (mul_nonneg r0.le (sub_nonneg.2 (min_le_left s d))) (sub_nonneg.2 h)
  linarith

/-- **The clause for the corner** `q = r = 1/2`, `t = 0`, `d = 1`, where all rows become equalities. -/
theorem corner (S : Shape p q r s D e t a w b k P B J G) {ta c X U H Fq Z ft psi T V v' mu cost : ℝ} (hta : t = r * ta) (hc : c = ta + s)
    (bd : d ≤ 1) (d0 : 0 ≤ d) (sb0 : 0 ≤ sb) (D' : 0 ≤ q + D - 1 - ta) (eq : e ≤ q) (X0 : 0 ≤ X) (X1 : X ≤ q)
    (hX : X = q - t * U) (hft : J * ft = e * G + q * (b * X)) (hT : T = q * e - b * D - t * psi) (T0 : 0 < T)
    (hV : 0 < V → v' * V = T) (hH : J * H = q * (G - b * U)) (hF : Fq = q + t * H) (hZ : J * B * Z = b * (G - q * X))
    (hmu : mu = d * (1 - v') - t * sb) (th0 : 0 ≤ th) (hth : (T + (b + r * B)) * th ≤ T) (psi0 : 0 ≤ psi)
    (hcost : cost = r * (s - d) * th) (ml : 0 < V → 0 < mu → X - d + mu * (ft / B) - cost ≤ 0) :
    0 ≤ 0 - (c + psi - U * (q + b) + d * H - sb * Fq) ∨ 0 ≤ d * Z - q ∨ 0 ≤ d * Fq - V ∨ 0 ≤ 0 - mu := by
  have b0 := S.b0
  have B0 := S.B0
  have J0 := S.J0
  have q0 := S.q0
  have t0 := S.t0
  obtain ⟨f, hf⟩ : ∃ f, f = ft / B := ⟨_, rfl⟩
  have hfB : B * f = ft := by rw [hf]; field_simp
  rw [← hf] at ml
  have Gq : 0 ≤ G - q * X := by
    have h2 := mul_le_mul_of_nonneg_left X1 q0.le
    have h3 := mul_pos (show 0 < 1 - q by linarith [S.q1]) q0
    have e1 : G = q + r * (1 - q) := by rw [S.hG, S.hw]; ring
    linarith [mul_pos S.r0 (show 0 < 1 - q by linarith [S.q1])]
  have Z0 : 0 ≤ Z := nonneg_of_mul (mul_pos J0 B0) (by rw [hZ]; exact mul_nonneg b0.le Gq)
  have f00 : 0 ≤ f := nonneg_of_mul (mul_pos J0 B0) (by
    have : J * B * f = e * G + q * (b * X) := by rw [← hft, ← hfB]; ring
    rw [this]; have := S.e0; have := S.G0; positivity)
  have nine : (q + b) * f = Fq - (q - e) * Z := by
    have h : (J * B) * ((q + b) * f - (Fq - (q - e) * Z)) = 0 := by
      have h1 : J * (B * f) = e * G + q * (b * X) := by rw [hfB, hft]
      have h2 : t * U = q - X := by linarith
      have h3 : J + t * G = G + q * b := by rw [S.hJ, S.hG, S.hb, S.hw, S.ht]; ring
      rw [hF]
      have h4 := S.hB
      linear_combination (q + b) * h1 - B * t * hH + (q - e) * hZ + B * q * b * h2 - B * q * h3 - (q * G + q * b * X) * h4
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_pos J0 B0).ne'
    · linarith
  have qe := mul_nonneg (sub_nonneg.2 eq) Z0
  have qb0 : 0 < q + b := by linarith
  have Fq0 : 0 ≤ Fq := by linarith [mul_nonneg qb0.le f00]
  by_contra hn
  rw [not_or, not_or, not_or] at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have V0 : 0 < V := by linarith [mul_nonneg d0 Fq0]
  have mu0 : 0 < mu := by linarith
  have hv := hV V0
  have v0 : 0 ≤ v' := by
    by_contra h
    linarith [mul_nonneg (neg_nonneg.2 (not_le.1 h).le) V0.le]
  have m := ml V0 mu0
  have T1 : T ≤ 1 := by
    have h1 := mul_nonneg t0.le psi0
    have h2 := mul_pos b0 S.D0
    have h3 := mul_le_mul_of_nonneg_left eq q0.le
    have h4 := mul_pos (show 0 < 1 - q by linarith [S.q1]) q0
    linarith [S.q1]
  have hq : (q + b) * th ≤ 1 := by
    have rB := mul_pos S.r0 B0
    have h1 := mul_le_mul_of_nonneg_left hth qb0.le
    have h2 := mul_nonneg b0.le (sub_nonneg.2 T1)
    have h3 := mul_pos (show 0 < 1 - q by linarith [S.q1]) T0
    have : 0 ≤ (T + (b + r * B)) * (1 - (q + b) * th) := by linarith
    linarith [nonneg_of_mul (by linarith) this]
  have hcs : (q + b) * cost ≤ b * (1 - d) := by
    have h1 : r * (s - d) ≤ b * (1 - d) := by
      have h2 := mul_nonneg t0.le (sub_nonneg.2 bd)
      have h3 := mul_nonneg (mul_nonneg S.r0.le d0) (show 0 ≤ 1 - s by linarith [S.ht])
      have e1 : b * (1 - d) = t * (1 - d) + r * s * (1 - d) := by rw [S.hb]; ring
      linarith
    have h4 := mul_nonneg b0.le (sub_nonneg.2 bd)
    have h5 := mul_le_mul_of_nonneg_right h1 (mul_nonneg qb0.le th0)
    have h6 := mul_nonneg h4 (sub_nonneg.2 hq)
    rw [hcost]
    linarith
  have g1 := mul_nonneg (sub_nonneg.2 eq) (show 0 ≤ q - d * Z by linarith)
  have g2 := mul_nonneg v0 (show 0 ≤ V - d * Fq by linarith)
  have g3 := mul_pos t0 (show 0 < c + psi - U * (q + b) + d * H - sb * Fq by linarith)
  have g4 := mul_nonneg b0.le D'
  have g5 := mul_nonneg (add_nonneg (mul_nonneg d0 v0) (mul_nonneg t0.le sb0)) qe
  have g6 := mul_le_mul_of_nonneg_left m qb0.le
  have e1 : (q + b) * (mu * f) = mu * (Fq - (q - e) * Z) := by rw [← nine]; ring
  have e2 : (q + b) * X = (q + b) * q - t * (q + b) * U := by rw [hX]; ring
  have e3 : b * ta = t * c := by rw [S.hb, hc]; linear_combination (-s) * hta
  have e4 : mu * (Fq - (q - e) * Z) = d * (q + t * H) - d * (q - e) * Z - (d * v' + t * sb) * Fq + (d * v' + t * sb) * ((q - e) * Z) := by
    rw [hmu, ← hF]; ring
  linarith

/-- All rows from `ML` for one lower bound `X` of `p x`. -/
theorem Failure.rows (S : Shape p q r s D e t a w b k P B J G) (f : Failure p q r s D e a w b k P B J G x d sb f0 th v ph Xb)
    (T0p : 0 < k * e - b * D - a * f0)
    (hth : (k * e - b * D - a * f0 + (b + r * B)) * th ≤ k * e - b * D - a * f0)
    (hv : v * ((s * P + p * B) * x - (k * e - b * D)) ≤ (1 - v) * (k * e - b * D - a * f0)) (ph0 : 0 ≤ ph) (d0 : 0 ≤ d) (sb0 : 0 ≤ sb)
    {X T V mu T' : ℝ} (hX : X ≤ p * x) (hT : k * e - b * D - a * f0 ≤ T) (hV : V ≤ ((s * P + p * B) * x - (k * e - b * D)) + T) (Vp : 0 < V)
    (hmu : mu = d * (1 - T / V) - t * sb) (hT' : T' = T / (T + (b + r * B))) :
    (∀ g ≤ ph, 0 < mu → X - d + mu * g - r * (s - d) * th ≤ 0) ∧
    (∀ g ≤ ph, 0 < mu → 0 ≤ T' * (r * (s - min s d)) + (d - X) - mu * g) ∧
    (∀ g ≤ ph, 0 < mu → 0 ≤ r * (s - min s d) + (d - X) - mu * g) ∧
    0 ≤ T' * (r * (s - min s d)) + (d - X) - min mu 0 * (q + w * T') ∧
    0 ≤ r * (s - min s d) + (d - X) - min mu 0 * (q + w) := by
  have c0 : 0 < b + r * B := by linarith [S.b0, mul_pos S.r0 S.B0]
  have h1 : th ≤ T' := by rw [hT']; exact th_le c0 T0p hth hT f.th1
  have h2 := v_le f.v0 hv f.v1 hT hV Vp
  have h3 : mu ≤ d * (1 - v) - a * sb := by
    rw [hmu]
    linarith [mul_nonneg d0 (sub_nonneg.2 h2), mul_nonneg (sub_pos.2 S.at').le sb0]
  have h4 := cost_le (s := s) (d := d) S.r0 f.th0 h1
  have h5 := cost_le (s := s) (d := d) S.r0 f.th0 f.th1.le
  rw [one_mul] at h5
  have wth := mul_nonneg S.w0.le f.th0
  have A0 : 0 ≤ q + w * th := by linarith [S.q0]
  refine ⟨fun g hg m0 => ?_, fun g hg m0 => ml_pos m0 h3 hg ph0 hX h4 f.ml rfl, fun g hg m0 => ml_pos m0 h3 hg ph0 hX h5 f.ml rfl,
    ml_neg h3 ph0 hX h4 A0 (by linarith [mul_le_mul_of_nonneg_left h1 S.w0.le]) f.ml f.mlneg,
    ml_neg h3 ph0 hX h5 A0 (by linarith [mul_le_mul_of_nonneg_left f.th1.le S.w0.le]) f.ml f.mlneg⟩
  have := ml_pos m0 h3 hg ph0 hX le_rfl f.ml rfl
  linarith

end bounds

end MinimalityExtra.TricappedCapFive
