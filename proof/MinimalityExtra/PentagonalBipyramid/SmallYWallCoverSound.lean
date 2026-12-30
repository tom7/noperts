module

public import MinimalityExtra.PentagonalBipyramid.SmallYWallEnd
public import MinimalityExtra.PentagonalBipyramid.SmallYCoverSound
public import MinimalityExtra.PentagonalBipyramid.SmallYWallCover

/-!
# The wall case of `y ≤ 1`: soundness of the test of the cover
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.SmallY.Cover.Wall

open SmallY.WallEnd

/-! ## Real inequalities -/

/-- `A = a x / (D (1 + g))`. -/
noncomputable def Av (n D g x : ℝ) : ℝ := x * (1 + n + D) / (1 + g) / D

theorem Av_mul {n D g x : ℝ} (D0 : 0 < D) (g0 : 0 < g) : Av n D g x * D * (1 + g) = x * (1 + n + D) := by
  unfold Av; field_simp

theorem Av_eq {n D g x : ℝ} (D0 : 0 < D) (g0 : 0 < g) : (1 + (n + D)) * x / (D + D * g) = Av n D g x := by
  unfold Av
  rw [show D + D * g = D * (1 + g) by ring]
  field_simp; ring

/-- (c1) for the first kind. -/
theorem costI {n D g x B t : ℝ} (D0 : 0 < D) (g0 : 0 < g) (t1 : t < 1) (h : 0 < C1 n D g x B t 0) :
    t * (n + B + D + t + Av n D g x) - (n + D - Av n D g x) * (t * ((n + t) / (1 - t))) < (n + B) * n - Av n D g x * D := by
  unfold C1 at h
  rw [Av_eq D0 g0] at h
  generalize Av n D g x = A at *
  have u0 : 0 < 1 - t := by linarith
  rw [← sub_pos]
  have e : (n + B) * n - A * D - (t * (n + B + D + t + A) - (n + D - A) * (t * ((n + t) / (1 - t))))
      = ((1 + 0 - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
        - A * ((1 + 0 + n) * t + (1 + 0 - t) * (D + (n + D) * 0))) / (1 - t) := by
    field_simp; ring
  rw [e]
  exact div_pos h u0

/-- (c1) for the second kind. -/
theorem costII {n D g x B t z : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (t0 : 0 < t)
    (hz : z = x * n + (1 + x) * t - 1) (h : 0 < C1 n D g x B t z) :
    Av n D g x * (D + (n + D) * z) + t * (n + B + D + t + Av n D g x) + (Av n D g x - (n + D)) * (t / x) < (n + B) * n := by
  unfold C1 at h
  rw [Av_eq D0 g0] at h
  generalize Av n D g x = A at *
  obtain ⟨s, hs⟩ : ∃ s, s = t / x := ⟨_, rfl⟩
  have hs' : s * x = t := by rw [hs]; field_simp
  rw [← hs, ← sub_pos]
  have q : 0 < x * (n + t) := mul_pos x0 (by linarith)
  refine pos_of_mul_pos_right (a := x * (n + t)) (h.trans_eq ?_) q.le
  subst hz
  linear_combination (n + t) * (n + D - A) * (-hs')

theorem cancel {n D g x B A : ℝ} (n0 : 0 < n) (hx : x = n - D * g) (eA : A * D * (1 + g) = x * (1 + n + D)) :
    (1 + g) / n * ((n + B) * n - A * D) = B * (1 + g) + n * g + g * D + g * D * (1 + D) / n - 1 - D := by
  have e : (1 + g) / n * ((n + B) * n - A * D) = (1 + g) * (n + B) - A * D * (1 + g) / n := by field_simp
  rw [e, eA, hx]; field_simp; ring

/-- The row (c1) for the first kind, `A ≥ beta`. -/
theorem rowI_big {n D g x B t A ρ s : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (hx : x = n - D * g) (B0 : 0 < B)
    (A0 : 0 ≤ A) (eA : A * D * (1 + g) = x * (1 + n + D)) (s0 : 0 ≤ s) (st : s ≤ t) (ρt : ρ * D ≤ t) (t1 : t < 1)
    (Ab : n + D ≤ A) (h : t * (n + B + D + t + A) - (n + D - A) * (t * ((n + t) / (1 - t))) < (n + B) * n - A * D) :
    (1 + n + D) * (x / n) * ρ + (1 + g) * (s + s * (B + D + s) / n) + ρ * (A * D - (n + D) * D) * (1 + g) * (1 + s / n)
      < B * (1 + g) + n * g + g * D + g * D * (1 + D) / n - 1 - D := by
  have k0 : 0 < (1 + g) / n := by positivity
  have t0 : 0 ≤ t := s0.trans st
  have h1 : n + s ≤ (n + t) / (1 - t) := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_nonneg (show 0 ≤ n + s by linarith) t0
    linarith
  have h2 : ρ * D * (n + s) ≤ t * ((n + t) / (1 - t)) := mul_le_mul ρt h1 (by linarith) t0
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ A - (n + D) by linarith)
  have h4 : s * (n + B + D + s) ≤ t * (n + B + D + t) := mul_le_mul st (by linarith) (by linarith) t0
  have h5 := mul_le_mul_of_nonneg_right ρt A0
  have h6 : s * (n + B + D + s) + ρ * D * A + (A - (n + D)) * (ρ * D * (n + s)) < (n + B) * n - A * D := by linarith
  have h7 := mul_lt_mul_of_pos_left h6 k0
  rw [cancel n0 hx eA] at h7
  refine lt_of_eq_of_lt ?_ h7
  have e : (1 + n + D) * (x / n) * ρ = ρ * (A * D * (1 + g)) / n := by rw [eA]; field_simp
  rw [e]; field_simp; ring

/-- The row (c1) for the first kind. -/
theorem rowI {n D g x B t A ρ s θ : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (hx : x = n - D * g) (B0 : 0 < B)
    (A0 : 0 ≤ A) (eA : A * D * (1 + g) = x * (1 + n + D)) (s0 : 0 ≤ s) (st : s ≤ t) (ρt : ρ * D ≤ t)
    (tθ : t ≤ θ) (θ1 : θ < 1) (br : max 0 (n + D - A) * (n + θ) * (1 / (1 - θ)) ≤ n + B + D + s + A)
    (h : t * (n + B + D + t + A) - (n + D - A) * (t * ((n + t) / (1 - t))) < (n + B) * n - A * D) :
    (1 + n + D) * (x / n) * ρ + (1 + g) * (s + s * (B + D + s) / n)
        - max 0 (n + D - A) * (1 + g) * max s (ρ * D) * (1 + θ / n) * (1 / (1 - θ))
      < B * (1 + g) + n * g + g * D + g * D * (1 + D) / n - 1 - D := by
  have k0 : 0 < (1 + g) / n := by positivity
  have t0 : 0 ≤ t := s0.trans st
  have P0 := le_max_left 0 (n + D - A)
  have P1 := le_max_right 0 (n + D - A)
  generalize max 0 (n + D - A) = P at *
  have T0 := le_max_left s (ρ * D)
  have T1 := le_max_right s (ρ * D)
  have T2 : max s (ρ * D) ≤ t := max_le st ρt
  generalize max s (ρ * D) = T at *
  have o0 : 0 < 1 / (1 - θ) := one_div_pos.2 (by linarith)
  have h1 : (n + t) / (1 - t) ≤ (n + θ) * (1 / (1 - θ)) := by
    rw [← div_eq_mul_one_div]
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have f0 : 0 ≤ (n + t) / (1 - t) := div_nonneg (by linarith) (by linarith)
  have h2 : (n + D - A) * (t * ((n + t) / (1 - t))) ≤ P * (t * ((n + θ) * (1 / (1 - θ)))) :=
    mul_le_mul P1 (mul_le_mul_of_nonneg_left h1 t0) (mul_nonneg t0 f0) P0
  have o1 : θ * (1 / (1 - θ)) = 1 / (1 - θ) - 1 := by
    have : 1 - θ ≠ 0 := by linarith
    field_simp; ring
  generalize 1 / (1 - θ) = o at *
  have h3 := mul_le_mul_of_nonneg_right T2 (sub_nonneg.2 br)
  have h4 := mul_nonneg t0 (sub_nonneg.2 st)
  have h5 := mul_nonneg (sub_nonneg.2 T0) (show 0 ≤ n + B + D + s by linarith)
  have h6 := mul_nonneg (sub_nonneg.2 T1) A0
  have h7 : s * (n + B + D + s) + ρ * D * A - P * (T * ((n + θ) * o)) < (n + B) * n - A * D := by linarith
  have h8 := mul_lt_mul_of_pos_left h7 k0
  rw [cancel n0 hx eA] at h8
  refine lt_of_eq_of_lt ?_ h8
  have e : (1 + n + D) * (x / n) * ρ = ρ * (A * D * (1 + g)) / n := by rw [eA]; field_simp
  rw [e]; clear o1 h2; field_simp; ring

/-- The row (c1) for the second kind. The cost is a quadratic function of `t` that increases from `s` on. -/
theorem rowII {n D g x B t A ρ s σ : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (hx : x = n - D * g) (B0 : 0 < B)
    (A0 : 0 ≤ A) (eA : A * D * (1 + g) = x * (1 + n + D)) (s0 : 0 ≤ s) (sσ : s ≤ σ) (σt : σ ≤ t) (ρσ : ρ * D ≤ σ)
    (inc : n + D ≤ A * ((n + D) * (1 + x) * x + x + 1) + x * (n + B + D + (s + s)))
    (h : A * (D + (n + D) * (x * n + (1 + x) * t - 1)) + t * (n + B + D + t + A) + (A - (n + D)) * (t / x) < (n + B) * n) :
    (1 + n + D) * (x / n) * ((n + D) * ((x * n + (1 + x) * σ - 1) / D)) + (1 + n + D) * (1 + x) * ρ / n
        + (1 + g) * (s + s * (B + D + s) / n) - (n + D) * (σ / x) * (1 + g) / n
      < B * (1 + g) + n * g + g * D + g * D * (1 + D) / n - 1 - D := by
  have k0 : 0 < (1 + g) / n := by positivity
  have σ0 : 0 ≤ σ := s0.trans sσ
  obtain ⟨p, hp⟩ : ∃ p, p = t / x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = σ / x := ⟨_, rfl⟩
  have hp' : p * x = t := by rw [hp]; field_simp
  have hq' : q * x = σ := by rw [hq]; field_simp
  have qp : q ≤ p := by rw [hp, hq]; exact div_le_div_of_nonneg_right σt x0.le
  rw [← hp] at h
  have h1 := mul_nonneg (sub_nonneg.2 qp) (sub_nonneg.2 inc)
  have h2 := mul_nonneg (sub_nonneg.2 σt) (show 0 ≤ t + σ - (s + s) by linarith)
  have h3 : A * (D + (n + D) * (x * n + (1 + x) * σ - 1)) + σ * (n + B + D + σ + A) + (A - (n + D)) * q < (n + B) * n := by
    refine lt_of_le_of_lt ?_ h
    have e : (p - q) * (A * ((n + D) * (1 + x) * x + x + 1) + x * (n + B + D + (s + s)) - (n + D))
        = (t - σ) * (A * ((n + D) * (1 + x) + 1) + (n + B + D + (s + s))) + (p - q) * (A - (n + D)) := by
      rw [← hp', ← hq']; ring
    rw [e] at h1
    linarith
  have h4 : s * (n + B + D + s) ≤ σ * (n + B + D + σ) := mul_le_mul sσ (by linarith) (by linarith) σ0
  have h5 : ρ * D * (A * ((1 + x) / x)) ≤ A * σ + A * q := by
    have e : A * σ + A * q = σ * (A * ((1 + x) / x)) := by rw [hq]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ρσ (mul_nonneg A0 (by positivity))
  have h7 : A * ((n + D) * (x * n + (1 + x) * σ - 1)) + s * (n + B + D + s) + ρ * D * (A * ((1 + x) / x)) - (n + D) * q
      < (n + B) * n - A * D := by linarith
  have h8 := mul_lt_mul_of_pos_left h7 k0
  rw [cancel n0 hx eA] at h8
  refine lt_of_eq_of_lt ?_ h8
  rw [← hq]
  generalize x * n + (1 + x) * σ - 1 = z
  have e1 : (1 + n + D) * (x / n) * ((n + D) * (z / D)) = (1 + g) / n * (A * ((n + D) * z)) := by
    have : (1 + g) / n * (A * ((n + D) * z)) = A * D * (1 + g) * ((n + D) * z) / (n * D) := by field_simp
    rw [this, eA]; field_simp
  have e2 : (1 + n + D) * (1 + x) * ρ / n = (1 + g) / n * (ρ * D * (A * ((1 + x) / x))) := by
    have : (1 + g) / n * (ρ * D * (A * ((1 + x) / x))) = A * D * (1 + g) * (ρ * (1 + x)) / (n * x) := by field_simp
    rw [this, eA]; field_simp
  rw [e1, e2]; field_simp; ring

/-- A function `p v + q / v + r` with `q ≥ 0` that is negative at the two ends of an interval. -/
theorem conv_neg {p q r u v w : ℝ} (q0 : 0 ≤ q) (u0 : 0 < u) (uv : u ≤ v) (vw : v ≤ w) (hu : u * p + q / u + r < 0)
    (hw : w * p + q / w + r < 0) : v * p + q / v + r < 0 := by
  have v0 : 0 < v := u0.trans_le uv
  have w0 : 0 < w := v0.trans_le vw
  have h1 : q / v ≤ q * (u + w - v) / (u * w) := by
    rw [div_le_div_iff₀ v0 (by positivity)]
    have := mul_nonneg q0 (mul_nonneg (sub_nonneg.2 uv) (sub_nonneg.2 vw))
    linarith
  have h2 := linear_pos (A := -(p - q / (u * w))) (E := -(q * (u + w) / (u * w) + r)) uv vw
    (by have : q / u = q * (u + w - u) / (u * w) := by field_simp; ring
        rw [this] at hu
        have e : u * p + q * (u + w - u) / (u * w) + r = u * (p - q / (u * w)) + (q * (u + w) / (u * w) + r) := by ring
        linarith)
    (by have : q / w = q * (u + w - w) / (u * w) := by field_simp; ring
        rw [this] at hw
        have e : w * p + q * (u + w - w) / (u * w) + r = w * (p - q / (u * w)) + (q * (u + w) / (u * w) + r) := by ring
        linarith)
  have e : q * (u + w - v) / (u * w) = q * (u + w) / (u * w) - v * (q / (u * w)) := by ring
  linarith

/-- (6) for the first kind: a bound of `t / D`. -/
theorem sixI {n D g x B t : ℝ} (h : BranchI n D g x B t) :
    ((1 + x) * B + g * D) / (n + B) * ((x * n + (1 + x) * t) / (x + (x * n + (1 + x) * t)) / n) + t * t / ((n + B) * n) ≤ t / D := by
  have n0 := h.n0
  have D0 := h.D0
  have x0 := h.x0
  have t0 := h.t0
  have B0 := h.B0
  have W0 : 0 < x * n + (1 + x) * t := by positivity
  have six := h.six
  generalize x * n + (1 + x) * t = W at *
  have e : D * (t / D) = t := mul_div_cancel₀ _ D0.ne'
  have k := six_div (n := n) (y := W) (D := D) (B := B) (tau := t / D) (x := x) (J := (1 + x) * B + g * D) n0 B0 (by
    rw [div_le_iff₀ (by linarith)]
    refine le_of_mul_le_mul_left (a := D) ?_ D0
    have e1 : D * (((n + B) * n * (t / D) - (D * (t / D)) ^ 2) * (x + W)) = (x + W) * ((n + B) * n * (D * (t / D)) - D * (D * (t / D)) ^ 2) := by
      ring
    rw [e1, e]; linarith)
  rwa [e] at k

/-- (6) for the second kind: a bound of `t / D`. -/
theorem sixII {n D g x B t : ℝ} (h : BranchII n D g x B t) :
    ((1 + x) * B + g * D) / (n + B) / (n * (1 + x)) + (1 + n + D) * (x * n + (1 + x) * t - 1) / ((n + B) * D)
      + t * t / ((n + B) * n) ≤ t / D := by
  have n0 := h.n0
  have D0 := h.D0
  have x0 := h.x0
  have B0 := h.B0
  have g0 := h.g0
  have six := h.six
  have z0 : 0 ≤ x * n + (1 + x) * t - 1 := by linarith [h.W1]
  generalize x * n + (1 + x) * t - 1 = z at *
  have J0 : 0 ≤ (1 + x) * B + g * D := by positivity
  have h1 : ((1 + x) * B + g * D) * D ≤ ((1 + x) * B + D * g + z) * (D + (n + D) * z) := by
    have e : (1 + x) * B + D * g = (1 + x) * B + g * D := by ring
    rw [e]
    exact mul_le_mul (by linarith) (by have := mul_nonneg (show 0 ≤ n + D by linarith) z0; linarith) D0.le (by linarith)
  have h2 := h1.trans six
  have e : ((1 + x) * B + g * D) / (n + B) / (n * (1 + x)) + (1 + n + D) * z / ((n + B) * D) + t * t / ((n + B) * n)
      = (((1 + x) * B + g * D) * D + (1 + x) * ((1 + n + D) * n * z + D * (t * t))) / ((n + B) * n * D * (1 + x)) := by
    have : n + B ≠ 0 := by positivity
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) D0]
  have := mul_le_mul_of_nonneg_right h2 D0.le
  linarith

/-- The numbers in the row (12) divided by `L`, with `X = x a`, `w = x a / (1 + x)`. -/
structure Rw (n y D g B x X w r XR q : ℝ) : Prop where
  rA : y / (n + D + y) ≤ r
  rC : n / (n + 1) ≤ r
  r1 : r ≤ 1
  hXR : XR = X * (n / (n + D + y)) ∨ XR = X * n / y * (n / (n + 1))
  qA : (1 - y) * (n / (n + D + y)) ≤ q
  qC : (1 - y) * (n * n / (y * (n + 1))) ≤ q
  tw : (n + B) * g ≤ B * x + XR - ((1 + x) * B + g * D) * r + w * max 0 (B - q)

theorem rw_of_P12 {n D g x B y : ℝ} (n0 : 0 < n) (y0 : 0 < y) (y1 : y ≤ 1) (D0 : 0 < D) (h : 0 ≤ P12 n D g x B y) :
    ∃ r XR q, Rw n y D g B x (x * (1 + n + D)) (x / (1 + x) * (1 + n + D)) r XR q := by
  unfold P12 at h
  have L0 : 0 < min (n + D + y) (y * (1 + n) / n) := lt_min (by linarith) (by positivity)
  have hL : min (n + D + y) (y * (1 + n) / n) = n + D + y ∨ min (n + D + y) (y * (1 + n) / n) = y * (1 + n) / n := by
    rcases min_cases (n + D + y) (y * (1 + n) / n) with h | h
    · exact .inl h.1
    · exact .inr h.1
  have lA := min_le_left (n + D + y) (y * (1 + n) / n)
  have lC := min_le_right (n + D + y) (y * (1 + n) / n)
  generalize min (n + D + y) (y * (1 + n) / n) = Lv at *
  have iA : 1 / (n + D + y) ≤ 1 / Lv := one_div_le_one_div_of_le L0 lA
  have iC : n / (y * (n + 1)) ≤ 1 / Lv := by
    have := one_div_le_one_div_of_le L0 lC
    rwa [one_div_div, add_comm 1 n] at this
  have yL : y ≤ Lv := by
    rcases hL with h | h <;> rw [h]
    · linarith
    · rw [le_div_iff₀ n0]; linarith
  have y2 : 0 ≤ 1 - y := by linarith
  have tw := twelve_div (n := n) (y := y) (B := B) (x := x) (a := 1 + n + D) (J := (1 + x) * B + g * D) L0
  have h1 := div_nonneg h L0.le
  have e : ((B * x - (n + B) * g) * Lv + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * y
      + x * (1 + (n + D)) / (1 + x) * max 0 (B * Lv - n * (1 - y))) / Lv
      = (B * x - (n + B) * g) + (x * (1 + n + D) * n - ((1 + x) * B + g * D) * y
        + x * (1 + n + D) * max 0 (B * Lv - n * (1 - y)) / (1 + x)) / Lv := by
    generalize max 0 (B * Lv - n * (1 - y)) = m
    rw [show x * (1 + (n + D)) / (1 + x) * m = x * (1 + n + D) * m / (1 + x) by ring]
    generalize x * (1 + n + D) * m / (1 + x) = k
    field_simp; ring
  rw [e, tw] at h1
  refine ⟨y / Lv, x * (1 + n + D) * n / Lv, n * (1 - y) / Lv, ?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · rw [div_eq_mul_one_div, div_eq_mul_one_div y Lv]; exact mul_le_mul_of_nonneg_left iA y0.le
  · rw [div_eq_mul_one_div y Lv, show n / (n + 1) = y * (n / (y * (n + 1))) by field_simp]
    exact mul_le_mul_of_nonneg_left iC y0.le
  · rw [div_le_one L0]; exact yL
  · rcases hL with h | h <;> rw [h]
    · left; ring
    · right; field_simp; ring
  · have := mul_le_mul_of_nonneg_left iA (show 0 ≤ (1 - y) * n by positivity)
    calc _ = (1 - y) * n * (1 / (n + D + y)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_left iC (show 0 ≤ (1 - y) * n by positivity)
    calc _ = (1 - y) * n * (n / (y * (n + 1))) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- The numbers in the row (12) for the second kind, divided by `D L`; `z = x n + (1 + x) t - 1`, `V = 1 / L`. -/
structure Rz (n D g B x X w z V XR : ℝ) : Prop where
  vA : 1 / (n + D + 1) ≤ V
  vC : n / (n + 1 + z) ≤ V
  hXR : XR = X * (n / (n + D + 1)) ∨ XR = X * (n * (n / (n + 1 + z)))
  tw : (n + B) * g + n * (z / D) + ((1 + x) * B + g * D + z) * ((1 + (n + D) * (z / D)) * V)
    ≤ B * x + w * B * (1 - z / D) + XR * (1 - z / D)

theorem rz_of_G12 {n D g x B z : ℝ} (n0 : 0 < n) (D0 : 0 < D) (B0 : 0 < B) (hx : x = n - D * g) (z0 : 0 ≤ z)
    (h : 0 ≤ G12 n D x B (1 + z) z) :
    ∃ V XR, Rz n D g B x (x * (1 + n + D)) (x / (1 + x) * (1 + n + D)) z V XR := by
  unfold G12 at h
  have e0 : min (n + D + (1 + z)) ((1 + z) * (1 + n) / n) = min (n + D + 1) ((n + 1 + z) / n) + z := by
    rw [← min_add_add_right]
    congr 1
    · ring
    · field_simp; ring
  rw [e0] at h
  have L0 : 0 < min (n + D + 1) ((n + 1 + z) / n) := lt_min (by linarith) (by positivity)
  have hL : min (n + D + 1) ((n + 1 + z) / n) = n + D + 1 ∨ min (n + D + 1) ((n + 1 + z) / n) = (n + 1 + z) / n := by
    rcases min_cases (n + D + 1) ((n + 1 + z) / n) with h | h
    · exact .inl h.1
    · exact .inr h.1
  have lA := min_le_left (n + D + 1) ((n + 1 + z) / n)
  have lC := min_le_right (n + D + 1) ((n + 1 + z) / n)
  generalize min (n + D + 1) ((n + 1 + z) / n) = Lv at *
  have em : max 0 (B * (Lv + z) - n * (1 - (1 + z)) - (n + B) * z) = B * Lv := by
    rw [show B * (Lv + z) - n * (1 - (1 + z)) - (n + B) * z = B * Lv by ring]
    exact max_eq_right (by positivity)
  rw [em] at h
  refine ⟨1 / Lv, x * (1 + n + D) * n / Lv, one_div_le_one_div_of_le L0 lA, ?_, ?_, ?_⟩
  · have := one_div_le_one_div_of_le L0 lC
    rwa [one_div_div] at this
  · rcases hL with h | h <;> rw [h]
    · left; ring
    · right; field_simp
  · have h1 := div_nonneg h (mul_pos D0 L0).le
    rw [← sub_nonneg]
    refine h1.trans_eq ?_
    rw [show x * (1 + (n + D)) / (1 + x) * (B * Lv * (D - z)) = x / (1 + x) * (1 + n + D) * (B * Lv * (D - z)) by ring]
    generalize x / (1 + x) * (1 + n + D) = w
    have hh : n - x = g * D := by linarith
    rw [hh]
    field_simp; ring

/-- `(1 + beta z / D) / (1 + (1 + z) / n)` increases with `z`. -/
theorem kZ_mono {n D ν β δ z y : ℝ} (ν0 : 0 < ν) (νn : ν ≤ n) (βb : β ≤ n + D) (D0 : 0 < D) (Dδ : D ≤ δ)
    (y0 : 0 ≤ y) (yz : y ≤ z) :
    (1 + β * (y / δ)) * (ν / (ν + 1 + y)) ≤ (1 + (n + D) * (z / D)) * (n / (n + 1 + z)) := by
  have n0 : 0 < n := ν0.trans_le νn
  have h1 : 1 + β * (y / δ) ≤ 1 + (n + D) * (y / D) := by
    have := mul_le_mul βb (div_le_div_of_nonneg_left y0 D0 Dδ) (div_nonneg y0 (D0.le.trans Dδ)) (by linarith)
    linarith
  have h2 : ν / (ν + 1 + y) ≤ n / (n + 1 + y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right νn (show 0 ≤ 1 + y by linarith)
    linarith
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  have e : ∀ s, 0 ≤ s → (1 + (n + D) * (s / D)) * (n / (n + 1 + s)) = n * (D + (n + D) * s) / (D * (n + 1 + s)) := fun s s0 => by
    have : n + 1 + s ≠ 0 := by linarith
    field_simp
  have z0 := y0.trans yz
  rw [e y y0, e z z0, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_nonneg (mul_pos n0 D0).le (mul_nonneg (sub_nonneg.2 yz) (show 0 ≤ (n + D) * (n + 1) - D by
    have : 0 < (n + D) * n := by positivity
    linarith))
  linarith

/-! ## The bounds -/

section bounds
variable {X : Box} {n D g x B t : ℝ} (h : Base n D g x B t) (b : In X n 1 D g B) (z : 0 < X.n0) (d : 0 < X.D0)
include h b

omit b in
theorem hx' : x = n - g * D := by have := h.hx; linarith

theorem xl_b : L (xl X) x := by
  rw [hx' h]; exact L_sub b.n0 (hh_ok b) (by rw [← hx' h]; exact h.x0.le)
theorem x1_b : U (x1 X) x := by
  rw [hx' h]; exact U_sub b.n1 (hl_ok b) (by rw [← hx' h]; exact h.x0.le)
include z in
theorem xh_b : U (xh X) x :=
  U_mn (x1_b h b) ((U_dU b.y1 b.n0 z).mono h.x0.le (by rw [le_div_iff₀ h.n0]; exact h.xn1.le))
omit h in
theorem ah_b : U (ah X) (1 + n + D) := U_add (U_add U_one b.n1) b.D1

include z in
theorem xaL_b : L (xaL X) (x * (1 + n + D)) := by
  have N0 := N_pos z
  have D0 := h.D0.le
  have g0 := h.g0.le
  have hx := hx' h
  have k := xa_mono (g := g) N0 b.n0.le D0 (by rw [← hx]; exact h.x0)
  rw [← hx] at k
  refine L.mono ?_ k
  refine cond_cases (P := fun c => L c _) _ (fun e => ?_) (fun _ => ?_)
  · refine (L_mL (L_subMax (L_self X.n0) hh_ok') (L_add (L_add L_one (L_self X.n0)) (L_self X.D1))).mono ?_
    exact xa_low N0 D0 b.D1.le g0 b.g1.le (le_of_ble e (U_self _) (L_mL (L_self X.g1) (L_add L_one (L_self X.n0))))
  · exact L_mL (L_subMax (L_self X.n0) (hh_ok b)) (L_add (L_add L_one (L_self X.n0)) b.D0)

omit b in
theorem a_b : 0 < 1 + n + D := by linarith [h.n0, h.D0]
omit b in
theorem xa_b : 0 < x * (1 + n + D) := mul_pos h.x0 (a_b h)

include z in
theorem xaU_b : U (xaU X) (x * (1 + n + D)) := by
  have k1 := U_mU (xh_b h b z) (ah_b b)
  refine cond_cases (P := fun c => U c _) _ (fun e => U_mn k1 ?_) (fun _ => k1)
  have c : (X.n1 : ℝ) / 16777216 ≤ (X.g0 : ℝ) / 16777216 * (1 + (X.n1 : ℝ) / 16777216
      + ((X.D0 : ℝ) / 16777216 + (X.D0 : ℝ) / 16777216)) :=
    le_of_ble e (U_self X.n1) (L_mL (L_self X.g0) (L_add (L_add L_one (L_self X.n1)) (L_add (L_self X.D0) (L_self X.D0))))
  have x0 : 0 < n - g * D := by rw [← hx' h]; exact h.x0
  have k := xa_high h.n0 b.n1.le (by positivity) b.D0.le (by positivity) b.g0.le x0 c
  rw [← hx' h] at k
  have k0 : 0 ≤ (X.n1 : ℝ) / 16777216 - (X.g0 : ℝ) / 16777216 * ((X.D0 : ℝ) / 16777216) := by
    have := mul_le_mul b.g0.le b.D0.le (by positivity) h.g0.le
    have := b.n1.le
    linarith
  exact (U_mU (U_sub (U_self X.n1) (L_mL (L_self X.g0) (L_self X.D0)) k0)
    (U_add (U_add U_one (U_self X.n1)) (U_self X.D0))).mono (xa_b h).le k

omit b in
theorem w_b : 0 ≤ x / (1 + x) * (1 + n + D) := by
  have x0 := h.x0
  have := a_b h
  positivity

include z in
theorem Wh_b : U (Wh X) (x / (1 + x) * (1 + n + D)) := by
  have x0 := h.x0
  have xb := xh_b h b z
  have x2 := xb.le
  refine U_mn ?_ ?_
  · refine U_mU ((U_dU (U_self (xh X)) (L_add L_one (L_self (xh X))) ?_).mono (by positivity) ?_) (ah_b b)
    · simp only [Nat.add_eq]; omega
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · rw [div_mul_eq_mul_div]
    refine U_dU (xaU_b h b z) (L_add L_one (xl_b h b)) ?_
    simp only [Nat.add_eq]; omega

theorem ul_b : L (ul X) (((1 + x) * B + g * D) / (n + B)) := by
  have x0 := h.x0
  have g0 := mul_pos h.g0 h.D0
  have n0 := h.n0
  have B0 : 0 ≤ (X.B0 : ℝ) / 16777216 := by positivity
  have e1 : (X.B0 : ℝ) / 16777216 ≤ 1 := b.B0.le.trans h.B1.le
  have n1 := b.n1.le
  refine L.mono ?_ (jc_B n0 x0 (hx' h) B0 b.B0.le)
  refine (L_dL (L_add (L_mL (L_self X.B0) (L_add L_one (L_self X.n1)))
    (L_mL (hl_ok b) (L_sub L_one (U_self X.B0) (by linarith)))) (U_add (U_self X.n1) (U_self X.B0)) (by linarith)).mono ?_
  rw [hx' h]
  exact jc_low n0 n1 g0.le B0 e1

omit h in
theorem cn_b : U (cn X) ((n + B) * n) := U_mU (U_add b.n1 b.B1) b.n1

omit b in
theorem A_b : 0 ≤ Av n D g x := by
  have := (xa_b h).le; have := h.g0; have := h.D0
  unfold Av; positivity

include z in
theorem AD_b : L (AD X) (Av n D g x * D) := by
  have g0 := h.g0
  have e : Av n D g x * D = x * (1 + n + D) / (1 + g) := by unfold Av; exact div_mul_cancel₀ _ h.D0.ne'
  rw [e]
  exact L_dL (xaL_b h b z) (U_add U_one b.g1) (by linarith)
include z in
theorem Al_b : L (Al X) (Av n D g x) := by
  have g0 := h.g0
  exact L_dL (L_dL (xaL_b h b z) (U_add U_one b.g1) (by linarith)) b.D1 h.D0

include z in
theorem xn_b : L (xn X) (x / n) := by
  have e : x / n = 1 - g * D / n := by
    have := h.n0
    rw [hx' h]; field_simp
  rw [e]
  exact L_sub L_one (U_dU (U_mU b.g1 b.D1) b.n0 z) (by rw [← e]; exact (div_pos h.x0 h.n0).le)
include z in
theorem axn_b : L (axn X) ((1 + n + D) * (x / n)) := L_mL (L_add (L_add L_one b.n0) b.D0) (xn_b h b z)

theorem qd_b {k : ℕ} {s : ℝ} (hs : L k s) : L (qd X k) ((1 + g) * (s + s * (B + D + s) / n)) :=
  L_mL (L_add L_one b.g0) (L_add hs (L_dL (L_mL hs (L_add (L_add b.B0 b.D0) hs)) b.n1 h.n0))

theorem Wl_b {k : ℕ} {s : ℝ} (hs : L k s) : L (Wl X k) (x * n + (1 + x) * s) := by
  rw [mul_comm (1 + x) s]
  exact L_add (L_mL (xl_b h b) b.n0) (L_mL hs (L_add L_one (xl_b h b)))

include z in
theorem testE_ok (e : testE X = true) : False := by
  have x0 := h.x0
  have a1 := xh_b h b z
  have a2 := xl_b h b
  revert e
  unfold testE
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ => ?_)
  · exact lt_irrefl _ (lt_of_blt e a1 a2)
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ e => ?_)
  · have := le_of_ble e a1 (L_zero le_rfl)
    linarith
  · have := le_of_ble e U_one (L_mL a2 b.n0)
    linarith [h.xn1]

/-! ### The row (12) -/

variable {r XR q : ℝ}

section twelve
variable {Y : ℕ} (Y0 : 0 < Y) (k : Rw n ((Y : ℝ) / 16777216) D g B x (x * (1 + n + D)) (x / (1 + x) * (1 + n + D)) r XR q)
include k

theorem rY_b : L (rY X Y) r := by
  have n0 := h.n0
  have D0 := h.D0
  have y0 : 0 ≤ (Y : ℝ) / 16777216 := by positivity
  have N0 : 0 ≤ (X.n0 : ℝ) / 16777216 := by positivity
  refine L_mx ?_ ?_
  · exact (L_dL (L_self Y) (U_add (U_add b.n1 b.D1) (U_self Y)) (by linarith)).mono k.rA
  · refine (L_dL (L_self X.n0) (U_add (U_self X.n0) U_one) (by linarith)).mono (le_trans ?_ k.rC)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := b.n0.le
    linarith

include z Y0 in
theorem XY_b : U (XY X Y) XR := by
  have n0 := h.n0
  have D0 := h.D0
  have y0 : 0 < (Y : ℝ) / 16777216 := by have : (0:ℝ) < Y := by exact_mod_cast Y0
                                         positivity
  have xa := xaU_b h b z
  have n1 := b.n1.le
  have m1 := n1_pos b z
  have N1 : 0 < (X.n1 : ℝ) / 16777216 := n0.trans_le n1
  rcases k.hXR with e | e
  · refine U_mx (.inl ?_) e
    refine U_mU xa ((U_dU (U_self X.n1) (L_add (L_add (L_self X.n1) b.D0) (L_self Y)) ?_).mono (by positivity) ?_)
    · exact Nat.lt_of_lt_of_le m1 (by simp only [Nat.add_eq]; omega)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ D + (Y : ℝ) / 16777216 by linarith)
      linarith
  · refine U_mx (.inr ?_) e
    refine U_mU (U_dU (U_mU xa b.n1) (L_self Y) Y0) ((U_dU (U_self X.n1) (L_add (L_self X.n1) L_one) ?_).mono (by positivity) ?_)
    · exact Nat.lt_of_lt_of_le m1 (by simp only [Nat.add_eq]; omega)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith

include Y0 in
theorem qY_b (y1 : (Y : ℝ) / 16777216 ≤ 1) : L (qY X Y) q := by
  have n0 := h.n0
  have D0 := h.D0
  have y0 : 0 < (Y : ℝ) / 16777216 := by have : (0:ℝ) < Y := by exact_mod_cast Y0
                                         positivity
  have N0 : 0 ≤ (X.n0 : ℝ) / 16777216 := by positivity
  have n1 := b.n0.le
  have hA := k.qA
  have hC := k.qC
  have s0 := U_self Y
  generalize (Y : ℝ) / 16777216 = y at *
  have y2 : 0 ≤ 1 - y := by linarith
  have s := L_sub L_one s0 y2
  have f : ∀ {c v}, L c v → (1 - y) * v ≤ q → L (mL (Nat.sub 16777216 Y) c) q := fun h k => (L_mL s h).mono k
  refine cond_cases (P := fun c => L (mL (Nat.sub 16777216 Y) c) q) _ (fun _ => ?_) (fun _ => ?_)
  · refine f (L_dL (L_mL (L_self X.n0) (L_self X.n0)) (U_mU s0 (U_add (U_self X.n0) U_one)) (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ y2) hC
    generalize (X.n0 : ℝ) / 16777216 = N at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul n1 n1 N0 n0.le
    have h2 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ N * n by positivity)
    have h3 := mul_le_mul_of_nonneg_left (show N * N + N * n * N ≤ n * n + N * n * n by linarith) y0.le
    linarith
  · refine f (L_dL (L_self X.n0) (U_add (U_add (U_self X.n0) b.D1) s0) (by linarith)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ y2) hA
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ D + y by linarith)
    linarith

include z Y0 in
theorem F1_ok (y1 : (Y : ℝ) / 16777216 ≤ 1) {β : ℕ} (e : F1 X Y β = true) :
    0 < (g + r - x * (1 - r)) * ((β : ℝ) / 16777216) + (n * g + g * D * r - XR)
      - x / (1 + x) * (1 + n + D) * max 0 ((β : ℝ) / 16777216 - q) := by
  have mr : U (Nat.sub 16777216 (rY X Y)) (1 - r) := U_sub U_one (rY_b h b k) (by have := k.r1; linarith)
  have := lt_of_blt e (U_add (U_add (U_mU (U_mU (U_self β) (xh_b h b z)) mr) (XY_b h b z Y0 k))
      (U_mU (Wh_b h b z) (U_subMax (U_self β) (qY_b h b Y0 k y1))))
    (L_add (L_mL (L_add b.n0 (L_self β)) b.g0) (L_mL (L_add (L_self β) (hl_ok b)) (rY_b h b k)))
  linarith
end twelve

/-! ### The row (c1) -/

omit h b in
theorem crn_ok {E N m e : ℕ} (m0 : 0 < m) (c : crn X E N m e = true) :
    (m : ℝ) / 16777216 * ((X.g1 : ℝ) / 16777216) + (X.g1 : ℝ) / 16777216 * ((e : ℝ) / 16777216)
      + (X.g1 : ℝ) / 16777216 * ((e : ℝ) / 16777216) * (1 + (e : ℝ) / 16777216) / ((m : ℝ) / 16777216)
      + (X.B1 : ℝ) / 16777216 * (1 + (X.g1 : ℝ) / 16777216) + (N : ℝ) / 16777216
      < 1 + (e : ℝ) / 16777216 + (E : ℝ) / 16777216 := by
  have G : U X.g1 ((X.g1 : ℝ) / 16777216) := U_self _
  have G2 := U_mU G (U_self e)
  exact lt_of_blt c (U_add (U_add (U_add (U_add (U_mU (U_self m) G) G2)
    (U_dU (U_mU G2 (U_add U_one (U_self e))) (L_self m) m0)) (U_mU (U_self X.B1) (U_add U_one G))) (U_self N))
    (L_add (L_add L_one (L_self e)) (L_self E))

include z in
theorem crns_ok {E N : ℕ} {ε ν : ℝ} (hE : L E ε) (hN : U N ν) (c : crns X E N = true)
    (row : ε - ν < B * (1 + g) + n * g + g * D + g * D * (1 + D) / n - 1 - D) : False := by
  obtain ⟨c0, c1⟩ := both_true c
  obtain ⟨c00, c01⟩ := both_true c0
  obtain ⟨c10, c11⟩ := both_true c1
  have m1 := n1_pos b z
  have k00 := crn_ok z c00
  have k01 := crn_ok z c01
  have k10 := crn_ok m1 c10
  have k11 := crn_ok m1 c11
  have N0 := N_pos z
  have n0 := h.n0
  have D0 := h.D0
  have g0 := h.g0
  have B0 := h.B0
  have G := b.g1.le
  have B1 := b.B1.le
  have a1 := b.n0.le
  have a2 := b.n1.le
  have a3 := b.D0.le
  have a4 := b.D1.le
  have hE := hE.le
  have hN := hN.le
  have G0 := g0.le.trans G
  generalize (X.g1 : ℝ) / 16777216 = γ at *
  generalize (X.B1 : ℝ) / 16777216 = β at *
  generalize (X.n0 : ℝ) / 16777216 = n0' at *
  generalize (X.n1 : ℝ) / 16777216 = n1' at *
  have D00 : 0 ≤ (X.D0 : ℝ) / 16777216 := by positivity
  generalize (X.D0 : ℝ) / 16777216 = d0 at *
  generalize (X.D1 : ℝ) / 16777216 = d1 at *
  generalize (E : ℝ) / 16777216 = E' at *
  generalize (N : ℝ) / 16777216 = N' at *
  have D1 : 0 ≤ d1 := D0.le.trans a4
  have r0 := conv_neg (p := γ) (q := γ * d0 * (1 + d0)) (r := γ * d0 + β * (1 + γ) + N' - (1 + d0 + E')) (by positivity) N0 a1 a2
    (by linarith) (by linarith)
  have r1 := conv_neg (p := γ) (q := γ * d1 * (1 + d1)) (r := γ * d1 + β * (1 + γ) + N' - (1 + d1 + E')) (by positivity) N0 a1 a2
    (by linarith) (by linarith)
  have f : ∀ s, γ * s * (1 + s) / n = γ / n * s + γ / n * s * s := fun s => by ring
  rw [f] at r0 r1
  have r2 := quad_pos (A := -(n * γ + β * (1 + γ) + N' - (1 + E'))) (P := 1 - γ - γ / n) (Q := γ / n) (div_nonneg G0 n0.le) a3 a4
    (by linarith) (by linarith)
  have h1 : g * D * (1 + D) / n ≤ γ * D * (1 + D) / n := by
    refine div_le_div_of_nonneg_right ?_ n0.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right G D0.le) (by linarith)
  rw [f D] at h1
  have h2 := mul_le_mul B1 (show 1 + g ≤ 1 + γ by linarith) (by linarith) (B0.le.trans B1)
  have h3 := mul_le_mul_of_nonneg_left G n0.le
  have h4 := mul_le_mul_of_nonneg_right G D0.le
  linarith

end bounds

/-! ## The first kind -/

section first
variable {X : Box} {n D g x B t : ℝ} (h : BranchI n D g x B t) (b : In X n 1 D g B) (z : 0 < X.n0) (d : 0 < X.D0)
include h b z

theorem VI_b {r : ℕ} (hr : L r (t / D)) : L (VI X r) ((x * n + (1 + x) * t) / x) := by
  have x0 := h.x0
  have hx := xh_b h.toBase b z
  have x1 := hx.le
  have e : L (mL r X.D0) t := by
    have := L_mL hr b.D0
    rwa [div_mul_cancel₀ _ h.D0.ne'] at this
  refine (L_add b.n0 (L_dL (L_mL e (L_add L_one (L_self (xh X)))) (U_self (xh X)) (by linarith))).mono ?_
  have k : (x * n + (1 + x) * t) / x = n + t * (1 + x) / x := by field_simp
  rw [k]
  generalize ((xh X : ℕ) : ℝ) / 16777216 = X' at *
  have : t * (1 + X') / X' ≤ t * (1 + x) / x := by
    rw [div_le_div_iff₀ (by linarith) x0]
    have := mul_le_mul_of_nonneg_left x1 h.t0.le
    linarith
  linarith

theorem stepI_b {r : ℕ} (hr : L r (t / D)) : L (stepI X r) (t / D) := by
  have x0 := h.x0
  have n0 := h.n0
  have t0 := h.t0
  have B0 := h.B0
  refine L_mx hr ?_
  have e : L (mL r X.D0) t := by
    have := L_mL hr b.D0
    rwa [div_mul_cancel₀ _ h.D0.ne'] at this
  have v := VI_b h b z hr
  have W0 : 0 < x * n + (1 + x) * t := by positivity
  have V0 : 0 ≤ ((VI X r : ℕ) : ℝ) / 16777216 := by positivity
  have k : L (dL (VI X r) (Nat.add 16777216 (VI X r))) ((x * n + (1 + x) * t) / (x + (x * n + (1 + x) * t))) := by
    refine (L_dL (L_self (VI X r)) (U_add U_one (U_self (VI X r))) (by linarith)).mono ?_
    have v1 := v.le
    generalize ((VI X r : ℕ) : ℝ) / 16777216 = V at *
    generalize x * n + (1 + x) * t = W at *
    rw [le_div_iff₀ x0] at v1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine (L_add (L_dL (L_mL (ul_b h.toBase b) k) b.n1 n0) (L_dL (L_mL e e) (cn_b b) (by positivity))).mono ?_
  have := sixI h
  rwa [← mul_div_assoc] at this

theorem rI_b : L (rI X) (t / D) := by
  have x0 := h.x0
  have n0 := h.n0
  have t0 := h.t0
  have B0 := h.B0
  have g0 := h.g0
  have D0 := h.D0
  refine stepI_b h b z (stepI_b h b z (stepI_b h b z ?_))
  refine (L_dL (ul_b h.toBase b) (U_add U_one b.n1) (by linarith)).mono (le_trans ?_ (sixI h))
  have k : 1 / (1 + n) ≤ (x * n + (1 + x) * t) / (x + (x * n + (1 + x) * t)) / n := by
    rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
    have : 0 < (1 + x) * t := by positivity
    linarith
  have k1 : 0 ≤ t * t / ((n + B) * n) := by positivity
  have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ ((1 + x) * B + g * D) / (n + B) by positivity)
  rw [← div_eq_mul_one_div] at k2
  linarith

theorem tI_b : L (tI X) t := by
  have := L_mL (rI_b h b z) b.D0
  rwa [div_mul_cancel₀ _ h.D0.ne'] at this

theorem testW_ok (e : testW X = true) : False := by
  have := lt_of_blt e U_one (Wl_b h.toBase b (tI_b h b z))
  linarith [h.W1]

theorem test12I_ok (e : test12I X = true) : False := by
  obtain ⟨Y0, e⟩ := both_true e
  obtain ⟨e1, e2⟩ := both_true e
  have Y0 : 0 < Wl X (tI X) := Nat.le_of_ble_eq_true Y0
  have hY := (Wl_b h.toBase b (tI_b h b z)).le
  have y0 : (0:ℝ) < (Wl X (tI X) : ℝ) / 16777216 := by
    have : (0:ℝ) < Wl X (tI X) := by exact_mod_cast Y0
    positivity
  have P := P12_down h.n0 h.D0 h.g0 h.x0 h.hx h.B0 (cc_of_C1 h.n0 h.D0 h.g0 h.x0 h.B0 h.t0 h.bt h.c1) h.W1 y0 hY h.twelve
  have y1 := hY.trans h.W1
  obtain ⟨r, XR, q, k⟩ := rw_of_P12 h.n0 y0 y1 h.D0 P
  have := concave_pos (w_b h.toBase) b.B0.le b.B1.le (F1_ok h.toBase b z Y0 k y1 e1) (F1_ok h.toBase b z Y0 k y1 e2)
  have := k.tw
  linarith

omit b z in
theorem t_lt : t < 1 := by
  have := h.W1
  have := mul_pos h.x0 h.n0
  have := mul_pos h.x0 h.t0
  linarith

omit z in
include d in
theorem th_b : U (th X) t := by
  have x0 := h.x0
  have D0 := h.D0
  have n0 := h.n0
  have t0 := h.t0
  have B0 := h.B0
  have g0 := h.g0
  have a := h.xn1
  refine U_mn ?_ ?_
  · refine (U_dU (U_sub U_one (L_mL (xl_b h.toBase b) b.n0) (by linarith)) (L_add L_one (xl_b h.toBase b)) ?_).mono t0.le ?_
    · simp only [Nat.add_eq]; omega
    · rw [le_div_iff₀ (by linarith)]
      linarith [h.W1]
  · refine (U_dU (cn_b b) b.D0 d).mono t0.le ?_
    rw [le_div_iff₀ D0]
    have W0 : 0 < x * n + (1 + x) * t := by positivity
    have six := h.six
    have k : 0 < ((1 + x) * B + D * g) * ((x * n + (1 + x) * t) * D) := by positivity
    have k1 : 0 < t * ((n + B) * n - D * t) := by
      have := pos_of_mul_pos_right (k.trans_le six) (by linarith)
      linarith
    have := pos_of_mul_pos_right k1 t0.le
    linarith

include d in
theorem testCI_ok (e : testCI X = true) : False := by
  have hb := h.toBase
  have D0 := h.D0
  have g0 := h.g0
  have c := costI D0 g0 (t_lt h) h.c1
  have eA := Av_mul (n := n) (x := x) D0 g0
  have A0 := A_b hb
  have aA := Al_b hb b z
  have aD := AD_b hb b z
  have hr := rI_b h b z
  have ht := tI_b h b z
  have ρ1 : ((rI X : ℕ) : ℝ) / 16777216 * D ≤ t := by
    have := hr.le
    rwa [le_div_iff₀ D0] at this
  have ax := axn_b hb b z
  have base := L_add (L_mL ax (L_self (rI X))) (qd_b hb b (L_self (tI X)))
  revert e
  unfold testCI
  refine cond_cases (P := fun c => c = true → False) _ (fun a e => ?_) (fun a => ?_)
  · have Ab := le_of_ble a (U_add b.n1 b.D1) aA
    have k0 : 0 ≤ Av n D g x * D - (n + D) * D := by
      have := mul_nonneg (sub_nonneg.2 Ab) D0.le
      linarith
    have k := L_add base (L_mL (L_mL (L_mL (L_self (rI X)) (L_sub aD (U_mU (U_add b.n1 b.D1) b.D1) k0)) (L_add L_one b.g0))
      (L_add L_one (L_dL (L_self (tI X)) b.n1 h.n0)))
    have := rowI_big h.n0 D0 g0 h.hx h.B0 A0 eA (by positivity) ht.le ρ1 (t_lt h) Ab c
    exact crns_ok hb b z k U_zero e (by linarith)
  · refine cond_cases (P := fun c => c = true → False) _ (fun a1 => ?_) (fun _ e => by cases e)
    refine cond_cases (P := fun c => c = true → False) _ (fun a2 e => ?_) (fun _ e => by cases e)
    have a1' : th X < 16777216 := Nat.le_of_ble_eq_true a1
    have θ1 : ((th X : ℕ) : ℝ) / 16777216 < 1 := by
      have : ((th X : ℕ) : ℝ) < 16777216 := by exact_mod_cast a1'
      linarith
    have uP : U (pA X) (max 0 (n + D - Av n D g x)) := U_subMax (U_add b.n1 b.D1) aA
    have uθ := U_self (th X)
    have uo : U (oh X) (1 / (1 - ((th X : ℕ) : ℝ) / 16777216)) :=
      U_dU U_one (L_sub L_one uθ (by linarith)) (Nat.sub_pos_of_lt a1')
    have br := le_of_ble a2 (U_mU (U_mU uP (U_add b.n1 uθ)) uo) (L_add (L_add (L_add (L_add b.n0 b.B0) b.D0) (L_self (tI X))) aA)
    have uT : U (mx (tI X) (mU (rI X) X.D1)) (max (((tI X : ℕ) : ℝ) / 16777216) (((rI X : ℕ) : ℝ) / 16777216 * D)) := by
      rcases max_cases (((tI X : ℕ) : ℝ) / 16777216) (((rI X : ℕ) : ℝ) / 16777216 * D) with ⟨e, _⟩ | ⟨e, _⟩
      · exact U_mx (.inl (U_self (tI X))) e
      · exact U_mx (.inr (U_mU (U_self (rI X)) b.D1)) e
    have k := U_mU (U_mU (U_mU (U_mU uP (U_add U_one b.g1)) uT) (U_add U_one (U_dU uθ b.n0 z))) uo
    refine crns_ok hb b z base k e ?_
    exact rowI h.n0 D0 g0 h.hx h.B0 A0 eA (by positivity) ht.le ρ1 (th_b h b d).le θ1 br c

include d in
theorem leafI_ok {k : ℕ} (e : leafI k X = true) : False := by
  revert e
  unfold leafI
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testCI_ok h b z d) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test12I_ok h b z) (fun _ => ?_)
  exact cond_cases (P := fun c => c = true → False) _ (fun _ => testW_ok h b z) (fun _ => testE_ok h.toBase b z)

end first

/-! ## The second kind -/

section second
variable {X : Box} {n D g x B t : ℝ} (h : BranchII n D g x B t) (b : In X n 1 D g B) (z : 0 < X.n0)
include h b

omit b in
theorem tw_le : (1 - x * n) / (1 + x) ≤ t := by
  have x0 := h.x0
  rw [div_le_iff₀ (by linarith)]
  linarith [h.W1]

include z in
theorem tw_b : L (tw X) ((1 - x * n) / (1 + x)) := by
  have x0 := h.x0
  have hx := xh_b h.toBase b z
  exact L_dL (L_sub L_one (U_mU hx b.n1) (by linarith [h.xn1])) (U_add U_one hx) (by linarith)

include z in
/-- `σ` stands for `t` or for `max (r D) ((1 - x n) / (1 + x))`. -/
theorem tS_b {r : ℕ} {σ : ℝ} (h1 : L r (σ / D)) (h2 : (1 - x * n) / (1 + x) ≤ σ) : L (tS X r) σ := by
  refine L_mx ((tw_b h b z).mono h2) ?_
  have := L_mL h1 b.D0
  rwa [div_mul_cancel₀ _ h.D0.ne'] at this

include z in
theorem zS_b {r : ℕ} {σ : ℝ} (h1 : L r (σ / D)) (h2 : (1 - x * n) / (1 + x) ≤ σ) : L (zS X r) (x * n + (1 + x) * σ - 1) := by
  refine L_sub (Wl_b h.toBase b (tS_b h b z h1 h2)) U_one ?_
  have x0 := h.x0
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

include z in
theorem bs_b : L (bs X) (((1 + x) * B + g * D) / (n + B) / (n * (1 + x))) := by
  have x0 := h.x0
  have n0 := h.n0
  exact L_dL (ul_b h.toBase b) (U_mU b.n1 (U_add U_one (xh_b h.toBase b z))) (by positivity)

include z in
theorem stepII_b {r : ℕ} (hr : L r (t / D)) : L (stepII X r) (t / D) := by
  have n0 := h.n0
  have D0 := h.D0
  have B0 := h.B0
  have ht := tS_b h b z hr (tw_le h)
  have hz := zS_b h b z hr (tw_le h)
  exact L_mx hr ((L_add (L_add (bs_b h b z) (L_dL (L_mL (L_add (L_add L_one b.n0) b.D0) hz)
    (U_mU (U_add b.n1 b.B1) b.D1) (by positivity))) (L_dL (L_mL ht ht) (cn_b b) (by positivity))).mono (sixII h))

include z in
theorem rII_b : L (rII X) (t / D) := by
  have n0 := h.n0
  have D0 := h.D0
  have B0 := h.B0
  have t0 := h.t0
  have z0 : 0 ≤ x * n + (1 + x) * t - 1 := by linarith [h.W1]
  refine stepII_b h b z (stepII_b h b z (L_mx ((bs_b h b z).mono (le_trans ?_ (sixII h))) ?_))
  · have k1 : 0 ≤ t * t / ((n + B) * n) := by positivity
    have k2 : 0 ≤ (1 + n + D) * (x * n + (1 + x) * t - 1) / ((n + B) * D) := by positivity
    linarith
  · exact (L_dL (tw_b h b z) b.D1 D0).mono (div_le_div_of_nonneg_right (tw_le h) D0.le)

include z in
theorem testA_ok (e : testA X = true) : False := by
  have k := le_of_ble e (U_add b.n1 b.D1) (Al_b h.toBase b z)
  have D0 := h.D0
  have g0 := h.g0
  have Ab := h.Ab
  have eA := Av_mul (n := n) (x := x) D0 g0
  have := mul_le_mul_of_nonneg_right k (show 0 ≤ D * (1 + g) by positivity)
  linarith

section twelve
variable {y V XR : ℝ} {Z : ℕ} (hZ : L Z y) (yD : y ≤ D)
  (k : Rz n D g B x (x * (1 + n + D)) (x / (1 + x) * (1 + n + D)) y V XR)
include hZ k

include z in
theorem kZ_b : L (kZ X Z) ((1 + (n + D) * (y / D)) * V) := by
  have n0 := h.n0
  have D0 := h.D0
  have y0 := hZ.pos
  have N0 := N_pos z
  have hf : L (Nat.add 16777216 (mL (Nat.add X.n0 X.D0) (dL Z X.D1))) (1 + (n + D) * (y / D)) :=
    L_add L_one (L_mL (L_add b.n0 b.D0) (L_dL hZ b.D1 D0))
  refine cond_cases (P := fun c => L (mL _ c) _) _ (fun _ => ?_) (fun _ => ?_)
  · have D1 := D0.trans_le b.D1.le
    refine L.mono (L_mL (L_add L_one (L_mL (L_add (L_self X.n0) (L_self X.D0)) (L_dL (L_self Z) (U_self X.D1) D1)))
      (L_dL (L_self X.n0) (U_add (U_add (U_self X.n0) U_one) (U_self Z)) (by positivity))) ?_
    refine (kZ_mono N0 b.n0.le (add_le_add b.n0.le b.D0.le) D0 b.D1.le (by positivity) hZ.le).trans ?_
    exact mul_le_mul_of_nonneg_left k.vC (by positivity)
  · exact L_mL hf ((L_dL L_one (U_add (U_add b.n1 b.D1) U_one) (by linarith)).mono k.vA)

include z in
theorem XZ_b : U (XZ X Z) XR := by
  have n0 := h.n0
  have D0 := h.D0
  have y0 := hZ.pos
  have xa := xaU_b h.toBase b z
  have n1 := b.n1.le
  have m1 := n1_pos b z
  have N1 : 0 < (X.n1 : ℝ) / 16777216 := n0.trans_le n1
  have Z0 : 0 ≤ (Z : ℝ) / 16777216 := by positivity
  rcases k.hXR with e | e <;> rw [e] <;> refine U_mU xa ?_
  · refine U_mx (.inl ?_) rfl
    refine (U_dU (U_self X.n1) (L_add (L_add (L_self X.n1) b.D0) L_one) ?_).mono (by positivity) ?_
    · simp only [Nat.add_eq]; omega
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ D + 1 by linarith)
      linarith
  · refine U_mx (.inr ?_) rfl
    refine U_mU b.n1 ((U_dU (U_self X.n1) (L_add (L_add (L_self X.n1) L_one) (L_self Z)) ?_).mono (by positivity) ?_)
    · simp only [Nat.add_eq]; omega
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left hZ.le n0.le
      have h2 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ 1 + y by linarith)
      linarith

include z yD in
theorem F2_ok {β : ℕ} (e : F2 X Z β = true) :
    0 < (g + (1 + x) * ((1 + (n + D) * (y / D)) * V) - x - x / (1 + x) * (1 + n + D) * (1 - y / D)) * ((β : ℝ) / 16777216)
      + (n * g + n * (y / D) + (g * D + y) * ((1 + (n + D) * (y / D)) * V) - XR * (1 - y / D)) := by
  have D0 := h.D0
  have zd := L_dL hZ b.D1 D0
  have ue : U (Nat.sub 16777216 (dL Z X.D1)) (1 - y / D) := U_sub U_one zd (by
    have : y / D ≤ 1 := by rwa [div_le_one D0]
    linarith)
  have := lt_of_blt e (U_add (U_add (U_mU (U_self β) (xh_b h.toBase b z)) (U_mU (U_mU (Wh_b h.toBase b z) (U_self β)) ue))
      (U_mU (XZ_b h b z hZ k) ue))
    (L_add (L_add (L_mL (L_add b.n0 (L_self β)) b.g0) (L_mL b.n0 zd))
      (L_mL (L_add (L_add (L_mL (L_self β) (L_add L_one (xl_b h.toBase b))) (hl_ok b)) hZ) (kZ_b h b z hZ k)))
  linarith
end twelve

include z in
theorem test12II_ok (e : test12II X = true) : False := by
  obtain ⟨e1, e2⟩ := both_true e
  have hZ := zS_b h b z (rII_b h b z) (tw_le h)
  have h12 := h.twelve
  have yD := h.zD
  have ew : x * n + (1 + x) * t = 1 + (x * n + (1 + x) * t - 1) := by ring
  have hG : 0 ≤ G12 n D x B (1 + (x * n + (1 + x) * t - 1)) (x * n + (1 + x) * t - 1) := by rwa [← ew]
  generalize x * n + (1 + x) * t - 1 = y at *
  obtain ⟨V, XR, k⟩ := rz_of_G12 h.n0 h.D0 h.B0 h.hx hZ.pos hG
  have := linear_pos b.B0.le b.B1.le (F2_ok h b z hZ yD k e1) (F2_ok h b z hZ yD k e2)
  have := k.tw
  linarith

include z in
theorem testCII_ok (e : testCII X = true) : False := by
  obtain ⟨e0, e⟩ := both_true e
  obtain ⟨e1, e2⟩ := both_true e
  have hb := h.toBase
  have D0 := h.D0
  have g0 := h.g0
  have x0 := h.x0
  have n0 := h.n0
  have c := costII n0 D0 g0 x0 h.t0 rfl h.c1
  have eA := Av_mul (n := n) (x := x) D0 g0
  have hr := rII_b h b z
  have hxl := xl_b hb b
  have hx2 : L (mL (xl X) (Nat.add 16777216 (xl X))) (x * (1 + x)) := L_mL hxl (L_add L_one hxl)
  have m2 : 0 < mL (xl X) (Nat.add 16777216 (xl X)) := Nat.le_of_ble_eq_true e0
  have m1 : 0 < xl X := by
    by_contra k
    have k : xl X = 0 := by omega
    rw [k] at m2
    have : mL 0 (Nat.add 16777216 0) = 0 := by unfold mL; rw [Nat.mul_eq, zero_mul]; rfl
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max (((rII X : ℕ) : ℝ) / 16777216 * D) ((1 - x * n) / (1 + x)) := ⟨_, rfl⟩
  have σ1 : ((rII X : ℕ) : ℝ) / 16777216 * D ≤ σ := by rw [hσ]; exact le_max_left _ _
  have σ2 : (1 - x * n) / (1 + x) ≤ σ := by rw [hσ]; exact le_max_right _ _
  have σt : σ ≤ t := by
    rw [hσ]
    refine max_le ?_ (tw_le h)
    have := hr.le
    rwa [le_div_iff₀ D0] at this
  have hrσ : L (rII X) (σ / D) := (L_self (rII X)).mono (by rwa [le_div_iff₀ D0])
  have hs := tS_b h b z hrσ σ2
  have hz := zS_b h b z hrσ σ2
  have ss := L_self (tS X (rII X))
  have inc := le_of_ble e1 (U_add b.n1 b.D1) (L_add (L_mL (Al_b hb b z)
    (L_add (L_add (L_mL (L_mL (L_add b.n0 b.D0) (L_add L_one hxl)) hxl) hxl) L_one))
    (L_mL hxl (L_add (L_add (L_add b.n0 b.B0) b.D0) (L_add ss ss))))
  have row := rowII n0 D0 g0 x0 h.hx h.B0 (A_b hb) eA (by positivity) hs.le σt σ1 inc c
  have hE := L_add (L_add (L_mL (axn_b hb b z) (L_mL (L_add b.n0 b.D0) (L_dL hz b.D1 D0)))
    (L_dL (L_mL (L_mL (L_add (L_add L_one b.n0) b.D0) (L_add L_one hxl)) (L_self (rII X))) b.n1 n0)) (qd_b hb b ss)
  have hT : U (tx X (rII X)) (σ / x) := by
    rcases max_cases (((rII X : ℕ) : ℝ) / 16777216 * D) ((1 - x * n) / (1 + x)) with ⟨e, _⟩ | ⟨e, _⟩
    · refine U_mx (.inl (U_dU (U_mU (U_self (rII X)) b.D1) hxl m1)) ?_
      rw [hσ, e]
    · refine U_mx (.inr (U_dU (U_sub U_one (L_mL hxl b.n0) (by linarith [h.xn1])) hx2 m2)) ?_
      rw [hσ, e, div_div, mul_comm (1 + x) x]
  have hN := U_dU (U_mU (U_mU (U_add b.n1 b.D1) hT) (U_add U_one b.g1)) b.n0 z
  exact crns_ok hb b z hE hN e2 row

include z in
theorem leafII_ok {k : ℕ} (e : leafII k X = true) : False := by
  revert e
  unfold leafII
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testCII_ok h b z) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test12II_ok h b z) (fun _ => ?_)
  exact cond_cases (P := fun c => c = true → False) _ (fun _ => testA_ok h b z) (fun _ => testE_ok h.toBase b z)

end second

/-! ## Soundness -/

/-- If the test of a cover succeeds, and no leaf that passes `leaf` has the point, then no box of the list has the point. -/
theorem run_sound {leaf : ℕ → Box → Bool} {n y D g B : ℝ}
    (ok : ∀ k X, 0 < X.n0 → 0 < X.D0 → leaf k X = true → ¬ In X n y D g B) :
    ∀ (m c : ℕ) (s : List Box), run leaf m c s = true → ∀ X ∈ s, ¬ In X n y D g B := by
  intro m
  induction m with
  | zero =>
    intro c s e X hX
    have : s = [] := by simpa [run] using e
    rw [this] at hX
    cases hX
  | succ m ih =>
    intro c s e X hX b
    match s with
    | [] => cases hX
    | Y :: s =>
      unfold run at e
      dsimp only at e
      rcases e1 : Nat.blt (Nat.mod c 128) 16 with _ | _ <;> rw [e1] at e
      · rw [Bool.cond_false] at e
        have i := ih _ _ e
        rcases List.mem_cons.1 hX with rfl | hX
        · rcases cut_ok b (Nat.div (Nat.mod c 128) 16) (Nat.mod (Nat.mod c 128) 16) with k | k
          · exact i _ (by simp) k
          · exact i _ (by simp) k
        · exact i X (by simp [hX]) b
      · rw [Bool.cond_true] at e
        obtain ⟨e2, e⟩ := both_true e
        obtain ⟨e3, e⟩ := both_true e
        obtain ⟨e4, e5⟩ := both_true e2
        rcases List.mem_cons.1 hX with rfl | hX
        · exact ok _ _ (Nat.le_of_ble_eq_true e4) (Nat.le_of_ble_eq_true e5) e3 b
        · exact ih _ _ e X hX b

/-! ## Instances of the hypotheses -/

/-- The hypotheses of `rowI_big` and of `rowI` (with `s = t = θ = 0`). -/
example : ∃ n D g x B t A ρ s : ℝ, 0 < n ∧ 0 < D ∧ 0 < g ∧ x = n - D * g ∧ 0 < B ∧ 0 ≤ A ∧ A * D * (1 + g) = x * (1 + n + D) ∧
    0 ≤ s ∧ s ≤ t ∧ ρ * D ≤ t ∧ t < 1 ∧ n + D ≤ A ∧ max 0 (n + D - A) * (n + t) * (1 / (1 - t)) ≤ n + B + D + s + A ∧
    t * (n + B + D + t + A) - (n + D - A) * (t * ((n + t) / (1 - t))) < (n + B) * n - A * D :=
  ⟨1, 1/10, 1, 9/10, 10, 0, 189/20, 0, 0, by norm_num⟩
/-- The hypotheses of `rowII` (with `s = σ = t = 0`). -/
example : ∃ n D g x B t A ρ s σ : ℝ, 0 < n ∧ 0 < D ∧ 0 < g ∧ 0 < x ∧ x = n - D * g ∧ 0 < B ∧ 0 ≤ A ∧
    A * D * (1 + g) = x * (1 + n + D) ∧ 0 ≤ s ∧ s ≤ σ ∧ σ ≤ t ∧ ρ * D ≤ σ ∧
    n + D ≤ A * ((n + D) * (1 + x) * x + x + 1) + x * (n + B + D + (s + s)) ∧
    A * (D + (n + D) * (x * n + (1 + x) * t - 1)) + t * (n + B + D + t + A) + (A - (n + D)) * (t / x) < (n + B) * n :=
  ⟨1, 1/10, 1, 9/10, 10, 0, 189/20, 0, 0, 0, by norm_num⟩
/-- The hypotheses of `costI` and of `costII` (with `z = 0`). -/
example : 0 < C1 1 (1/10) 1 (9/10) 10 (1/19) 0 ∧ (0 : ℝ) = 9/10 * 1 + (1 + 9/10) * (1/19) - 1 := by
  norm_num [C1]
/-- The hypotheses of `conv_neg` and of `kZ_mono`. -/
example : ∃ p q r u v w D : ℝ, 0 ≤ q ∧ 0 < u ∧ u ≤ v ∧ v ≤ w ∧ u * p + q / u + r < 0 ∧ w * p + q / w + r < 0 ∧ 0 < D ∧ u ≤ v + D :=
  ⟨1, 1, -4, 1, 1, 2, 1, by norm_num⟩
/-- The hypotheses of `rw_of_P12` (with `y = 1/10`). -/
example : 0 ≤ P12 (1/2) (1/10) (1/2) (9/20) (9/10) (1/10) :=
  (P12_first (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (Or.inl (by norm_num))
/-- The hypotheses of `rz_of_G12` (with `z = 0`). -/
example : (19/20 : ℝ) = 1 - 1/10 * (1/2) ∧ 0 ≤ G12 1 (1/10) (19/20) (1/100) (1 + 0) 0 := by
  refine ⟨by norm_num, ?_⟩
  unfold G12
  have e : min (1 + 1/10 + (1 + 0) : ℝ) ((1 + 0) * (1 + 1) / 1) = 2 := by norm_num
  rw [e]
  norm_num

end MinimalityExtra.PentagonalBipyramid.SmallY.Cover.Wall
