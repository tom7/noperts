module

public import MinimalityExtra.PentagonalBipyramid.ProductInequalityLetters
public import MinimalityExtra.PentagonalBipyramid.FourLetterInequality

/-!
# The second end of the product inequality

The inequality of the stopped wall at `y = x / H` gives `H z M > c`, `J z f > c s`, and either `La ≥ J f` or
`(9/16) c0 E ≥ 1`. The maximum on its left side is taken at `s1 (b - m)` or at `R y`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.ProductBound

/-! ### The height letter `β` from the wall inequality, on normalized letters -/

/-- The wall inequality at `R y`, in normalized letters, gives the lower bounds of `β`. Here `e = h / H`. -/
theorem beta_bounds {a s t n l h e z β : ℝ} (a0 : 0 < a) (s0 : 0 < s) (t0 : 0 < t) (h0 : 0 < h) (he : h < e) (hz : z = 1 - s)
    (z0 : 0 < z) (an : a < n) (l0 : 0 ≤ l) (et : e * (1 + t) = a) (hh : h * (1 + e) = e) (zn : z * n = a * (1 + s * β))
    (az : a * z < s) (ezn : e < z * n) (n1 : 1 < n * (1 + a + t))
    (wall : s * (1 + a) * (t * z * (n + l) - t / (1 + t) * h) * 1 ≤ z * (n - a) - e * s * (1 + n)) :
    0 < β ∧ (0 ≤ FourLetters.delta n l t → n + FourLetters.delta n l t ≤ β) ∧
      (FourLetters.delta n l t < 0 → n + FourLetters.delta n l t / (1 - t) ≤ β) ∧ a * (1 + a) + a ^ 2 * β ≤ n := by
  have n0 : 0 < n := a0.trans an
  have t1 : 0 < 1 + t := by linarith
  have e0 : 0 < e := h0.trans he
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (1 + t) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = t / (1 + t) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have v0 : 0 < v := by rw [hv]; positivity
  have uv : u + v = 1 := by rw [hu, hv]; field_simp
  have tu : t * u = v := by rw [hu, hv]; ring
  have eu : e = a * u := by rw [hu, ← et]; field_simp
  have h1 : h < 1 := by
    by_contra c
    have c' := not_lt.1 c
    have := mul_le_mul_of_nonneg_right c' (show 0 ≤ 1 + e by linarith)
    linarith
  rw [← hv] at wall
  have zf : z * n ≤ z * (n + l) := mul_le_mul_of_nonneg_left (by linarith) z0.le
  -- the coefficient of `β` is positive
  have q1 : s * (1 + a) * t < 1 := by
    by_contra c
    have c' := not_lt.1 c
    have tv : t * u = v := tu
    have uh : u * h ≤ h := by
      have := mul_nonneg h0.le v0.le
      have e1 : u * h = h - h * v := by linear_combination h * uv
      linarith
    have pos : 0 ≤ z * (n + l) - u * h := by linarith
    have e1 : s * (1 + a) * (t * z * (n + l) - v * h) * 1 = (s * (1 + a) * t) * (z * (n + l) - u * h) := by
      linear_combination s * (1 + a) * h * tu
    have h2 := mul_le_mul_of_nonneg_right c' pos
    have h3 : z * (n - a) - e * s * (1 + n) ≤ z * n - e := by
      have h4 := mul_nonneg (show 0 ≤ a - e by
        have := mul_pos e0 t0
        linarith) z0.le
      have h5 := mul_nonneg (mul_nonneg e0.le s0.le) n0.le
      have e2 : z * (n - a) - e * s * (1 + n) = z * n - e - (a - e) * z - e * s * n := by rw [hz]; ring
      linarith
    linarith
  -- the main inequality
  have A : z * (n - a) = s * a * (β + 1) := by
    rw [mul_sub, zn, hz]; ring
  have main : s * (1 + a) * t * β + (u * n + v * (t - u) + a * t - h * v ^ 2) + (1 + a) * t * z * l / a ≤ β := by
    have zf' : z * (n + l) = a * (1 + s * β) + z * l := by rw [← zn]; ring
    have w2 : (1 + a) * (t * (a * (1 + s * β) + z * l) - v * h) ≤ a * (β + 1) - e * (1 + n) := by
      refine le_of_mul_le_mul_left ?_ s0
      have e1 : s * ((1 + a) * (t * (a * (1 + s * β) + z * l) - v * h)) = s * (1 + a) * (t * z * (n + l) - v * h) * 1 := by
        rw [← zf']; ring
      have e2 : s * (a * (β + 1) - e * (1 + n)) = z * (n - a) - e * s * (1 + n) := by rw [A]; ring
      rw [e1, e2]; exact wall
    have hau : h * (1 + a * u) = a * u := by rw [← eu]; exact hh
    have e3 : a * (s * (1 + a) * t * β + (u * n + v * (t - u) + a * t - h * v ^ 2) + (1 + a) * t * z * l / a)
        = a * β - (a * (β + 1) - e * (1 + n)) + (1 + a) * (t * (a * (1 + s * β) + z * l) - v * h) := by
      have a0' := a0.ne'
      have e4 : a * ((1 + a) * t * z * l / a) = (1 + a) * t * z * l := mul_div_cancel₀ _ a0'
      have ev : v = 1 - u := by linarith
      have eh : h = a * u * (1 - h) := by linear_combination hau
      have et' : t * u = 1 - u := by linarith
      rw [mul_add, e4, eu, ev]
      linear_combination (-a) * et' + (1 - u) * eh
    refine le_of_mul_le_mul_left ?_ a0
    rw [e3]; linarith
  have zl : 0 ≤ (1 + a) * t * z * l / a :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) t0.le) z0.le) l0) a0.le
  have hv2 : h * v ^ 2 ≤ a * t := by
    have h2 : h ≤ a * u := by
      rw [← eu]; exact he.le
    have v1 : v ≤ 1 := by linarith
    have h3 : v ^ 2 ≤ v := by
      rw [sq]; exact mul_le_of_le_one_left v0.le v1
    have h4 := mul_le_mul h2 h3 (sq_nonneg v) (mul_nonneg a0.le u0.le)
    have e1 : a * u * v = a * t * u ^ 2 := by rw [← tu]; ring
    have u1 : u ^ 2 ≤ 1 := pow_le_one₀ u0.le (by linarith)
    have := mul_le_of_le_one_right (mul_nonneg a0.le t0.le) u1
    linarith
  have P0 : 0 < u * n + v * (t - u) + a * t - h * v ^ 2 := by
    have key : 0 < u * n + v * (t - u) := by
      rcases le_or_gt u t with c | c
      · exact add_pos_of_pos_of_nonneg (mul_pos u0 n0) (mul_nonneg v0.le (sub_nonneg.2 c))
      · have u6 : 6 / 10 < u := by
          by_contra d
          have d' := not_lt.1 d
          have := mul_le_mul_of_nonneg_left d' t0.le
          linarith
        have n4 : 4 / 10 < n := by
          by_contra d
          have d' := not_lt.1 d
          have h2 : u < n * (1 + a + t) * u := lt_mul_of_one_lt_left u0 n1
          have e1 : n * (1 + a + t) * u = n * (1 + a * u) := by
            have : (1 + t) * u = 1 := by rw [hu]; field_simp
            linear_combination n * this
          have au : a * u ≤ n := by
            have := mul_le_of_le_one_right a0.le (show u ≤ 1 by linarith)
            linarith
          have h3 := mul_le_mul d' (show 1 + a * u ≤ 14 / 10 by linarith) (by positivity) (by norm_num)
          linarith
        have h2 := mul_pos u0 (show 0 < n - v by linarith)
        have h3 := mul_nonneg v0.le t0.le
        linarith
    linarith
  have c0 : 0 ≤ s * (1 + a) * t := mul_nonneg (mul_nonneg s0.le (by linarith)) t0.le
  have β0 : 0 < β := by
    by_contra c
    have c' := not_lt.1 c
    have := mul_nonneg (show 0 ≤ 1 - s * (1 + a) * t by linarith) (neg_nonneg.2 c')
    linarith
  have az1 : z * (1 + a) < 1 := by
    have e1 : z * (1 + a) = z + a * z := by ring
    linarith
  have Bc : a * (1 + a) + a ^ 2 * β ≤ n := by
    refine le_of_mul_le_mul_left ?_ z0
    have h2 := mul_le_mul_of_nonneg_left az1.le a0.le
    have h3 := mul_le_mul_of_nonneg_left az.le (mul_nonneg a0.le β0.le)
    have e1 : z * (a * (1 + a) + a ^ 2 * β) = a * (z * (1 + a)) + a * β * (a * z) := by ring
    rw [e1, zn]; linarith
  -- the second bound
  have tl : t * l / n ≤ (1 + a) * t * z * l / a := by
    have h2 : a ≤ z * n := by
      rw [zn]; exact le_mul_of_one_le_right a0.le (by have := mul_pos s0 β0; linarith)
    rw [div_le_div_iff₀ n0 a0]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg t0.le l0)
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a0.le t0.le) z0.le) l0) n0.le
    linarith
  have P1 : n + FourLetters.delta n l t ≤ (u * n + v * (t - u) + a * t - h * v ^ 2) + t * (n - a) + t * l / n := by
    have e1 : (u * n + v * (t - u) + a * t - h * v ^ 2) + t * (n - a) = n + v * ((n + 1) * t - u - h * v) := by
      have et' : t * u = v := tu
      have eu' : u = 1 - v := by linarith
      rw [eu'] at et' ⊢
      linear_combination n * et'
    have h2 : u + h * v ≤ 1 := by
      have := mul_le_of_le_one_left v0.le h1.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left (show (n + 1) * t - 1 ≤ (n + 1) * t - u - h * v by linarith) v0.le
    unfold FourLetters.delta
    rw [← hv, e1]; linarith
  have size : t * (n - a) * min 1 (β / n) ≤ s * (1 + a) * t * β := by
    have h2 : (n - a) * min 1 (β / n) ≤ s * (1 + a) * β := by
      have na : n - a = s * (n + a * β) := by
        have h3 := zn
        rw [hz] at h3
        linear_combination h3
      rw [na]
      have h4 : (n + a * β) * min 1 (β / n) ≤ (1 + a) * β := by
        have m1 : min 1 (β / n) ≤ 1 := min_le_left _ _
        have m2 : min 1 (β / n) ≤ β / n := min_le_right _ _
        have h5 := mul_le_mul_of_nonneg_left m2 n0.le
        have h6 : n * (β / n) = β := mul_div_cancel₀ _ n0.ne'
        have h7 := mul_le_mul_of_nonneg_left m1 (mul_nonneg a0.le β0.le)
        linarith
      have := mul_le_mul_of_nonneg_left h4 s0.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 t0.le
    linarith
  have low : t * (n - a) * min 1 (β / n) + (u * n + v * (t - u) + a * t - h * v ^ 2) + t * l / n ≤ β := by linarith
  have big : n ≤ β → n + FourLetters.delta n l t ≤ β := by
    intro c
    have : min 1 (β / n) = 1 := min_eq_left ((one_le_div n0).2 c)
    rw [this] at low; linarith
  have small : β < n → t * (n - a) * (β / n) + (u * n + v * (t - u) + a * t - h * v ^ 2) + t * l / n ≤ β := by
    intro c
    have : min 1 (β / n) = β / n := min_eq_right ((div_le_one n0).2 c.le)
    rwa [this] at low
  refine ⟨β0, fun d => ?_, fun d => ?_, Bc⟩
  · rcases le_or_gt n β with c | c
    · exact big c
    exfalso
    have h2 := small c
    obtain ⟨k, hk⟩ : ∃ k, k = t * (n - a) / n := ⟨_, rfl⟩
    have e1 : t * (n - a) * (β / n) = k * β := by rw [hk]; ring
    have e2 : t * (n - a) = k * n := by
      rw [hk]; exact (div_mul_cancel₀ _ n0.ne').symm
    rcases lt_or_ge k 1 with k1 | k1
    · have h3 := mul_pos (sub_pos.2 k1) (sub_pos.2 c)
      linarith
    · have h3 := mul_le_mul_of_nonneg_right k1 β0.le
      have tl0 : 0 ≤ t * l / n := div_nonneg (mul_nonneg t0.le l0) n0.le
      linarith
  · have t11 : t < 1 := by
      by_contra c
      have c' := not_lt.1 c
      have w : 0 ≤ (n + 1) * t - 1 := by
        have := mul_le_mul_of_nonneg_left c' (show 0 ≤ n + 1 by linarith)
        linarith
      have : 0 ≤ FourLetters.delta n l t := by
        unfold FourLetters.delta
        exact add_nonneg (mul_nonneg (div_nonneg t0.le t1.le) w) (div_nonneg (mul_nonneg t0.le l0) n0.le)
      linarith
    have t1' : 0 < 1 - t := by linarith
    have dd : FourLetters.delta n l t / (1 - t) ≤ FourLetters.delta n l t := by
      rw [div_le_iff₀ t1']
      have := mul_nonneg (neg_nonneg.2 d.le) t0.le
      linarith
    rcases le_or_gt n β with c | c
    · have := big c
      linarith
    have h2 := small c
    have h3 : FourLetters.delta n l t ≤ (β - n) * (1 - t) := by
      have h4 : t * (n - a) * (1 - β / n) ≤ t * (n - β) := by
        have h5 : (n - a) * (1 - β / n) ≤ n * (1 - β / n) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ((div_le_one n0).2 c.le))
        have h6 : n * (1 - β / n) = n - β := by
          have := n0.ne'
          field_simp
        have := mul_le_mul_of_nonneg_left (h5.trans_eq h6) t0.le
        linarith
      linarith
    have h7 : FourLetters.delta n l t / (1 - t) ≤ β - n := (div_le_iff₀ t1').2 h3
    linarith

/-! ### The wall inequality on the letters -/

namespace Letters

variable (v : Letters)

noncomputable def R : ℝ := (v.f - v.d * v.s1) / (1 - v.i)

/-- The inequality of the wall at the height `y`. -/
def Wall (y : ℝ) : Prop :=
  (1 - v.k) * v.s1 * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * y) ≤ v.E2 * max (v.R * y) (v.s1 * (v.b - v.m))

namespace Base

variable {v} (B : v.Base)
include B

/-- `(J - i) R = J - i + M (s - s1)`. -/
theorem R_eq : (v.J - v.i) * v.R = (v.J - v.i) + v.M * (v.s - v.s1) := by
  have i1 : (1 - v.i) ≠ 0 := (sub_pos.2 B.i1).ne'
  have e : v.D * v.s1 = (1 - v.J) * v.f - (1 - v.i) * v.k := mul_div_cancel₀ _ B.D0.ne'
  have e1 : (1 - v.i) * v.R = v.f - v.d * v.s1 := mul_div_cancel₀ _ i1
  refine mul_left_cancel₀ i1 ?_
  have key : (v.J - v.i) * (v.f - v.d * v.s1) = (1 - v.i) * ((v.J - v.i) + v.M * (v.s - v.s1)) := by
    unfold Letters.D Letters.f Letters.k at e
    unfold Letters.f Letters.M
    linear_combination v.i * e
  linear_combination (v.J - v.i) * e1 + key

/-- `G ≥ (1 + t0) z f - h`. -/
theorem G_ge (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) :
    (1 + v.t0) * (v.z * v.f) - v.h ≤ v.H * (1 + v.z * v.T) * (1 - v.i) + v.s * (v.d - v.f) := by
  have H0 := B.H0
  have e0 := B.e_pos
  have z0 := B.z0
  have t0 := B.t0_pos JK
  have e1 : v.H * (1 + v.z * v.T) * (1 - v.i) + v.s * (v.d - v.f) = v.z * v.f - v.h + (v.H - v.U) * v.z * v.T := by
    unfold Letters.z Letters.f Letters.h Letters.U; ring
  have ae : v.a - v.e = v.e * v.t0 := by
    have := B.t0_e
    linear_combination -this
  have e2 : v.H - v.U = v.H * (v.l + (v.a - v.e) * v.U) := by
    unfold Letters.l; rw [g_eq]
    linear_combination v.U * B.H_e
  have h1 : v.t0 * v.f ≤ (v.H - v.U) * v.T := by
    have h2 := (B.T_gt JK bs1).le
    have h3 := mul_le_mul_of_nonneg_left (B.f_lt_Y S H4).le (sub_nonneg.2 (B.e_lt_a JK).le)
    have h4 : v.t0 * v.f + (v.a - v.e) * v.f ≤ (v.l + (v.a - v.e) * v.U) * v.T := by
      have e3 : (v.l + (v.a - v.e) * v.U) * v.T = v.T * v.l + (v.a - v.e) * v.Y := by unfold Letters.Y; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 H0.le
    have e4 : v.H * (v.t0 * v.f + (v.a - v.e) * v.f) = v.t0 * v.f := by
      rw [ae]; linear_combination v.t0 * v.f * B.H_e
    have e5 : (v.H - v.U) * v.T = v.H * ((v.l + (v.a - v.e) * v.U) * v.T) := by rw [e2]; ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left h1 z0.le
  linarith

/-- `s1 / (s R) ≥ t0 / (1 + t0)`. -/
theorem R_le (JK : v.J + v.k < 1) : v.t0 * v.s * v.R ≤ (1 + v.t0) * v.s1 := by
  have J0 := B.J0
  have H0 := B.H0
  have e0 := B.e_pos
  have n0 := B.n_pos
  have t0 := B.t0_pos JK
  have Ji : 0 < v.J - v.i := sub_pos.2 B.iJ
  obtain ⟨q, hq⟩ : ∃ q, q = v.s - v.s1 := ⟨_, rfl⟩
  have Dq : v.D * q = (v.J - v.i) * v.h := by rw [hq]; exact B.identity_D.1
  have h4 : v.J * v.H * (v.a - v.e) < 1 - v.J := by
    have e : v.J * v.H * (v.a - v.e) = (1 - v.k) - v.J := by
      rw [B.K_eq]; linear_combination (-v.J) * B.H_e
    have := B.k0
    rw [e]; linarith
  have nJ : v.n * v.J = v.M * v.s := div_mul_cancel₀ _ J0.ne'
  have key : v.h * (v.t0 * v.s * v.M + (1 + v.t0) * (v.J - v.i)) ≤ v.s * v.D := by
    have ht : v.h * v.t0 = v.H * (v.a - v.e) := by
      have := B.t0_e
      rw [B.h_eq]; linear_combination v.H * this
    have ht1 : v.h * (1 + v.t0) = v.a * v.H := by
      have := B.t0_e
      rw [B.h_eq]; linear_combination v.H * this
    have e : v.h * (v.t0 * v.s * v.M + (1 + v.t0) * (v.J - v.i))
        = v.H * (v.a - v.e) * (v.n * v.J) + v.a * v.H * (v.J - v.i) := by
      rw [nJ]; linear_combination v.s * v.M * ht + (v.J - v.i) * ht1
    have h5 := mul_le_mul_of_nonneg_right h4.le n0.le
    rw [e, B.sF_eq]; linarith
  have h5 : v.t0 * v.s * v.M * q + (1 + v.t0) * q * (v.J - v.i) ≤ v.s * (v.J - v.i) := by
    refine le_of_mul_le_mul_left ?_ B.D0
    have h6 := mul_le_mul_of_nonneg_left key Ji.le
    have e1 : v.D * (v.t0 * v.s * v.M * q + (1 + v.t0) * q * (v.J - v.i))
        = (v.J - v.i) * (v.h * (v.t0 * v.s * v.M + (1 + v.t0) * (v.J - v.i))) := by
      linear_combination (v.t0 * v.s * v.M + (1 + v.t0) * (v.J - v.i)) * Dq
    have e2 : v.D * (v.s * (v.J - v.i)) = (v.J - v.i) * (v.s * v.D) := by ring
    rw [e1, e2]; exact h6
  refine le_of_mul_le_mul_left ?_ Ji
  have e : (v.J - v.i) * (v.t0 * v.s * v.R) = v.t0 * v.s * ((v.J - v.i) + v.M * q) := by
    rw [hq, ← B.R_eq]; ring
  have e' : v.s1 = v.s - q := by rw [hq]; ring
  rw [e, e']; linarith

theorem G_pos (JK : v.J + v.k < 1) (E : 0 < v.E2) : v.h < v.z * v.f := by
  have h1 := (B.e_lt_zn E JK).2
  have h2 : v.h < v.e := by
    rw [B.h_eq]; exact mul_lt_of_lt_one_right B.e_pos B.H1
  have h3 : v.z * v.n ≤ v.z * v.f :=
    mul_le_mul_of_nonneg_left (by rw [B.f_eq]; have := B.l_pos; linarith) B.z0.le
  linarith

omit B in
theorem e_E2 (B : v.Base) : v.J * v.H * (v.z * (v.n - v.a) - v.e * v.s * (1 + v.n)) = v.E2 * v.s := by
  have h := B.E2_eq
  have s0 := B.s0.ne'
  have JH : v.J * v.H ≠ 0 := (mul_pos B.J0 B.H0).ne'
  rw [div_eq_iff JH] at h
  rw [h]; field_simp

theorem bm : (v.b - v.m) * v.s = v.x * (1 + v.z * v.T) := by
  have e : v.x * v.T = v.m := by
    have := B.x0.ne'
    unfold Letters.T; field_simp
  unfold Letters.z
  linear_combination B.bs - (1 - v.s) * e

/-- The maximum at `s1 (b - m)`: then `La ≥ J f`. -/
theorem La_of_far_max (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E : 0 < v.E2) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m)
    (s1pos : 0 < v.s1) (W : (1 - v.k) * v.s1 * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H))
      ≤ v.E2 * (v.s1 * (v.b - v.m))) : v.J * v.f ≤ v.La := by
  have H0 := B.H0
  have J0 := B.J0
  have s0 := B.s0
  have x0 := B.x0
  have z0 := B.z0
  have T0 := B.T_pos
  have K0 := B.k1
  have c0 := B.c0
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + v.z * v.T := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; have := mul_pos z0 T0; linarith
  obtain ⟨G, hG⟩ : ∃ G, G = v.H * F * (1 - v.i) + v.s * (v.d - v.f) := ⟨_, rfl⟩
  have G1 : (1 + v.t0) * (v.z * v.f) - v.h ≤ G := by rw [hG, hF]; exact B.G_ge S H4 JK bs1
  have zf := B.G_pos JK E
  have t0 := B.t0_pos JK
  have zf0 : 0 < v.z * v.f := mul_pos z0 B.f0
  have G2 : v.z * v.f - v.h ≤ G := by
    have := mul_pos t0 zf0
    linarith
  -- `E2 H F ≥ K G`
  have h1 : (1 - v.k) * G ≤ v.E2 * (v.H * F) := by
    have h2 : (1 - v.k) * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H)) ≤ v.E2 * (v.b - v.m) := by
      refine le_of_mul_le_mul_left ?_ s1pos
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos s0 H0).le
    refine le_of_mul_le_mul_left ?_ x0
    have e1 : v.s * v.H * ((1 - v.k) * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H))) = v.x * ((1 - v.k) * G) := by
      have e : v.s * v.H * ((1 - v.k) * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H)))
          = (1 - v.k) * (v.H * ((v.b - v.m) * v.s) * (1 - v.i) + v.s * (v.d - v.f) * (v.x / v.H * v.H)) := by ring
      rw [e, div_mul_cancel₀ _ H0.ne', B.bm, hG, hF]; ring
    have e2 : v.s * v.H * (v.E2 * (v.b - v.m)) = v.x * (v.E2 * (v.H * F)) := by
      have e : v.s * v.H * (v.E2 * (v.b - v.m)) = v.E2 * v.H * ((v.b - v.m) * v.s) := by ring
      rw [e, B.bm, hF]; ring
    rw [e1, e2] at h3; exact h3
  have JH : 0 < v.J * v.H := mul_pos J0 H0
  -- the coefficient `JH H F - K s` is positive
  have co : (1 - v.k) * v.s < v.J * v.H * (v.H * F) := by
    by_contra c
    have c' := not_lt.1 c
    have G0 : 0 < G := lt_of_lt_of_le (sub_pos.2 zf) G2
    have h2 : v.J * v.H * G ≤ v.E2 * v.s := by
      refine le_of_mul_le_mul_right ?_ (mul_pos H0 F0)
      have h3 := mul_le_mul_of_nonneg_right c' G0.le
      have h4 := mul_le_mul_of_nonneg_right h1 s0.le
      linarith
    rw [← e_E2 B] at h2
    have h3 := le_of_mul_le_mul_left h2 JH
    have e0 := B.e_pos
    have n0 := B.n_pos
    have he : v.h < v.e := by
      rw [B.h_eq]; exact mul_lt_of_lt_one_right e0 B.H1
    have h4 := mul_nonneg (sub_nonneg.2 (B.e_lt_a JK).le) z0.le
    have h5 := mul_nonneg (mul_nonneg e0.le s0.le) n0.le
    have h6 : v.z * v.n ≤ v.z * v.f :=
      mul_le_mul_of_nonneg_left (by rw [B.f_eq]; have := B.l_pos; linarith) z0.le
    have e2 : v.z * (v.n - v.a) - v.e * v.s * (1 + v.n) = v.z * v.n - v.e - (v.a - v.e) * v.z - v.e * v.s * v.n := by
      unfold Letters.z; ring
    have := mul_pos t0 zf0
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = v.La - v.J * v.f := ⟨_, rfl⟩
  have eX : v.E2 = X + (1 - v.k) * (1 - v.i) := by
    have := (identity_E2 (v := v)).2
    linarith
  have C : v.J * v.H * (v.s * (v.d - v.f)) - v.s * X = v.s * v.h * (v.J * v.f) + v.c * v.s * (1 - v.i * v.H) := by
    rw [hX]
    unfold Letters.La Letters.M Letters.f Letters.h; ring
  have C0 : 0 < v.s * v.h * (v.J * v.f) + v.c * v.s * (1 - v.i * v.H) := by
    have iH : v.i * v.H < 1 := (mul_lt_of_lt_one_right B.i0 B.H1).trans B.i1
    exact add_pos (mul_pos (mul_pos s0 B.h0) (mul_pos J0 B.f0)) (mul_pos (mul_pos c0 s0) (sub_pos.2 iH))
  have fin : 0 ≤ X * (v.J * v.H * (v.H * F) - (1 - v.k) * v.s) := by
    have h2 := mul_le_mul_of_nonneg_right h1 JH.le
    have h3 := mul_pos K0 C0
    rw [← C] at h3
    have e1 : (1 - v.k) * G * (v.J * v.H)
        = (1 - v.k) * (v.J * v.H) * (v.H * F) * (1 - v.i)
          + (1 - v.k) * (v.J * v.H * (v.s * (v.d - v.f)) - v.s * X) + (1 - v.k) * v.s * X := by rw [hG]; ring
    have e2 : v.E2 * (v.H * F) * (v.J * v.H)
        = X * (v.J * v.H * (v.H * F)) + (1 - v.k) * (v.J * v.H) * (v.H * F) * (1 - v.i) := by rw [eX]; ring
    linarith
  have := nonneg_of_mul_nonneg_left fin (sub_pos.2 co)
  linarith

/-- The maximum at `R y`: the wall inequality in normalized letters. -/
theorem wall_norm (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E : 0 < v.E2) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m)
    (W : (1 - v.k) * v.s1 * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H))
      ≤ v.E2 * (v.R * (v.x / v.H))) :
    v.s * (1 + v.a) * (v.t0 * v.z * (v.n + v.l) - v.t0 / (1 + v.t0) * v.h) * 1
      ≤ v.z * (v.n - v.a) - v.e * v.s * (1 + v.n) := by
  have H0 := B.H0
  have J0 := B.J0
  have s0 := B.s0
  have x0 := B.x0
  have t0 := B.t0_pos JK
  have K0 := B.k1
  have t1 : 0 < 1 + v.t0 := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = v.H * (1 + v.z * v.T) * (1 - v.i) + v.s * (v.d - v.f) := ⟨_, rfl⟩
  have G1 : (1 + v.t0) * (v.z * v.f) - v.h ≤ G := by rw [hG]; exact B.G_ge S H4 JK bs1
  have zf := B.G_pos JK E
  have G0 : 0 ≤ G := by
    have := mul_pos t0 (mul_pos B.z0 B.f0)
    linarith
  have h1 : (1 - v.k) * v.s1 * G ≤ v.E2 * v.R * v.s := by
    have h3 := mul_le_mul_of_nonneg_left W (mul_pos s0 H0).le
    refine le_of_mul_le_mul_left ?_ x0
    have xH : v.x / v.H * v.H = v.x := div_mul_cancel₀ _ H0.ne'
    have e1 : v.s * v.H * ((1 - v.k) * v.s1 * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H)))
        = v.x * ((1 - v.k) * v.s1 * G) := by
      have e : v.s * v.H * ((1 - v.k) * v.s1 * ((v.b - v.m) * (1 - v.i) + (v.d - v.f) * (v.x / v.H)))
          = (1 - v.k) * v.s1 * (v.H * ((v.b - v.m) * v.s) * (1 - v.i) + v.s * (v.d - v.f) * (v.x / v.H * v.H)) := by ring
      rw [e, xH, B.bm, hG]; ring
    have e2 : v.s * v.H * (v.E2 * (v.R * (v.x / v.H))) = v.x * (v.E2 * v.R * v.s) := by
      have e : v.s * v.H * (v.E2 * (v.R * (v.x / v.H))) = v.E2 * v.R * v.s * (v.x / v.H * v.H) := by ring
      rw [e, xH]; ring
    rw [e1, e2] at h3; exact h3
  -- use `t0 s R ≤ (1 + t0) s1`
  have h2 : (1 - v.k) * v.t0 * v.s * G ≤ v.E2 * v.s * (1 + v.t0) := by
    have R0 : 0 < v.R := by
      have Ji : 0 < v.J - v.i := sub_pos.2 B.iJ
      refine pos_of_mul_pos_right (a := v.J - v.i) ?_ Ji.le
      rw [B.R_eq]
      exact add_pos Ji (mul_pos B.M0 (sub_pos.2 B.s1_lt))
    refine le_of_mul_le_mul_right ?_ R0
    have h3 := mul_le_mul_of_nonneg_right (B.R_le JK) (mul_nonneg K0.le G0)
    have h4 := mul_le_mul_of_nonneg_left h1 t1.le
    linarith
  have JH : 0 < v.J * v.H := mul_pos J0 H0
  have h3 : v.t0 * v.s * (1 + v.a) * G ≤ (v.z * (v.n - v.a) - v.e * v.s * (1 + v.n)) * (1 + v.t0) := by
    refine le_of_mul_le_mul_left ?_ JH
    have e := e_E2 B
    have e1 : v.J * v.H * (v.t0 * v.s * (1 + v.a) * G) = (1 - v.k) * v.t0 * v.s * G := by rw [B.K_eq]; ring
    have e2 : v.J * v.H * ((v.z * (v.n - v.a) - v.e * v.s * (1 + v.n)) * (1 + v.t0)) = v.E2 * v.s * (1 + v.t0) := by
      rw [← e]; ring
    rw [e1, e2]; exact h2
  have h4 := mul_le_mul_of_nonneg_left G1 (mul_nonneg (mul_pos t0 s0).le B.a1_pos.le)
  refine le_of_mul_le_mul_right ?_ t1
  have e : v.s * (1 + v.a) * (v.t0 * v.z * (v.n + v.l) - v.t0 / (1 + v.t0) * v.h) * 1 * (1 + v.t0)
      = v.t0 * v.s * (1 + v.a) * ((1 + v.t0) * (v.z * v.f) - v.h) := by
    have q : v.t0 / (1 + v.t0) * (1 + v.t0) = v.t0 := div_mul_cancel₀ _ t1.ne'
    rw [B.f_eq]
    linear_combination (-(v.s * (1 + v.a) * v.h)) * q
  rw [e]; exact h4.trans h3

/-- **The wall at `y = x / H`.** -/
theorem of_wall (S : v.x ≤ v.H) (H2 : v.c * v.z < v.J * v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m)
    (E : 0 < v.E2) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) (s1pos : 0 < v.s1)
    (H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h)) (W : v.Wall (v.x / v.H)) :
    v.c < v.H * v.z * v.M ∧ v.c * v.s < v.J * v.z * v.f ∧ (v.J * v.f ≤ v.La ∨ 1 ≤ 9 / 16 * v.c0 * v.E) := by
  have H0 := B.H0
  have J0 := B.J0
  have s0 := B.s0
  have z0 := B.z0
  have c0 := B.c0
  have h0 := B.h0
  unfold Letters.Wall at W
  rcases le_total (v.R * (v.x / v.H)) (v.s1 * (v.b - v.m)) with c | c
  · rw [max_eq_right c] at W
    have L := B.La_of_far_max S H4 E JK bs1 s1pos W
    obtain ⟨-, Jz, Hz⟩ := B.pos_of_start L
    exact ⟨Hz, Jz, Or.inl L⟩
  rw [max_eq_left c] at W
  have wall := B.wall_norm S H4 E JK bs1 W
  have a0 := B.a_pos
  have e0 := B.e_pos
  have n0 := B.n_pos
  have l0 := B.l_pos
  have t0 := B.t0_pos JK
  have an := B.a_lt_n E
  have WW := B.WW_lt S H3 H4 E JK bs1 H7
  have D0 := B.Δ_pos S H4
  have W1 := B.W_gt S H4
  have Y0 := B.Y_pos
  have U0 := B.U_pos
  have g0 := B.g_pos
  have eY : v.Y = v.f + v.Δ := by unfold Letters.Δ; ring
  have eW : v.W = 1 + v.Δ := rfl
  have eU : v.U = (1 - v.l) / (1 + v.a) := by
    rw [B.U_eq]; unfold Letters.p Letters.l; ring
  have gl : v.g = 1 - v.l := by unfold Letters.l; ring
  have WnY : v.Y < v.W + v.n := by
    have : v.l < 1 := by unfold Letters.l; linarith
    have := B.f_eq
    linarith
  have X : v.W * (v.W + v.n) / v.Y < (1 + v.a + v.t0) * (v.n - v.a * v.U) := by
    rw [div_lt_iff₀ Y0]; linarith
  have n1 : 1 < v.n * (1 + v.a + v.t0) := by
    have h1 : 1 < v.W * (v.W + v.n) / v.Y := by
      rw [lt_div_iff₀ Y0, one_mul]
      refine WnY.trans_le (le_mul_of_one_le_left ?_ W1.le)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (show v.n - v.a * v.U ≤ v.n by have := mul_pos a0 U0; linarith)
      (show 0 ≤ 1 + v.a + v.t0 by linarith)
    linarith
  have he : v.h < v.e := by rw [B.h_eq]; exact mul_lt_of_lt_one_right e0 B.H1
  have hh : v.h * (1 + v.e) = v.e := by
    rw [B.h_eq]; linear_combination v.e * B.H_e
  have et : v.e * (1 + v.t0) = v.a := B.t0_e
  obtain ⟨β0, Bp, Bn, Bc⟩ := beta_bounds a0 s0 t0 h0 he (show v.z = 1 - v.s from rfl) z0 an l0.le et hh B.lam_s
    (B.a_z H2) (B.e_lt_zn E JK).2 n1 wall
  have Hz : v.c < v.H * v.z * v.M := by
    have h1 := B.β_eq
    have h2 := β0
    rw [h1] at h2
    exact sub_pos.1 ((div_pos_iff_of_pos_right (mul_pos c0 s0)).1 h2)
  have Jz : v.c * v.s < v.J * v.z * v.f := by
    have cs : v.c * v.s = v.a * (v.J * v.H) := by
      have := J0.ne'
      have := H0.ne'
      unfold Letters.a; field_simp
    have h1 : v.a < v.z * v.n := by
      rw [B.lam_s]; exact lt_mul_of_one_lt_right a0 (by have := mul_pos s0 β0; linarith)
    have h2 : v.z * v.n ≤ v.z * v.f := mul_le_mul_of_nonneg_left (by rw [B.f_eq]; linarith) z0.le
    have h3 : v.a * v.H < v.a := mul_lt_of_lt_one_right a0 B.H1
    have h4 := mul_lt_mul_of_pos_left (h3.trans (h1.trans_le h2)) J0
    rw [cs]; linarith
  refine ⟨Hz, Jz, Or.inr ?_⟩
  -- the four-letter inequality
  have DM : v.Δ ≤ FourLetters.Dmax v.n v.a v.l v.t0 := by
    have h1 : 1 / max 1 v.f ≤ v.W / v.Y := by
      have m0 : 0 < max 1 v.f := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [div_le_div_iff₀ m0 Y0, one_mul, eY, eW]
      rcases le_total v.f 1 with c' | c'
      · rw [max_eq_left c']; linarith
      · rw [max_eq_right c']
        have := mul_nonneg (sub_nonneg.2 c') D0.le
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 g0.le
    have e1 : v.W * (v.W + v.n) / v.Y = v.W + v.g * (v.W / v.Y) := by
      have Y0' := Y0.ne'
      have e : v.W + v.n = v.Y + v.g := by
        rw [eW, eY, B.f_eq, gl]; ring
      rw [e]; field_simp
    have e2 : v.g * (1 / max 1 v.f) = (1 - v.l) / max 1 (v.n + v.l) := by
      rw [← B.f_eq, gl]; ring
    unfold FourLetters.Dmax
    rw [← eU]; linarith
  have adm : FourLetters.Adm v.n v.a v.l v.t0 v.β v.Δ :=
    ⟨a0.le, an, l0.le, by unfold Letters.l; linarith, t0.le, β0.le, Bp, Bn, Bc, D0, DM⟩
  have key := FourLetters.value_ge adm n1
  have eH : (1 + v.t0) / (1 + v.t0 + v.a) = v.H := by
    rw [div_eq_iff (by linarith)]
    have h1 := B.H_e
    have h2 : v.H * v.e * (1 + v.t0) = v.H * v.a := by rw [mul_assoc, et]
    linear_combination (-(1 + v.t0)) * h1 + h2
  have f0 := B.f0
  have N0 := B.N_pos
  have c0E : v.c0 * v.E = v.H * (1 - v.a / v.n) * ((v.β + v.Δ / v.N) * (v.Y * v.W) / (v.Δ * v.g * v.f)) := by
    rw [B.c0_eq, B.E_eq_norm D0]
    have := s0.ne'
    have := f0.ne'
    have := g0.ne'
    have := n0.ne'
    have := D0.ne'
    field_simp
  have split : v.β * ((1 + v.Δ) * (1 + (v.n + v.l) / v.Δ)) / ((1 - v.l) * (v.n + v.l))
      + 1 / ((1 - v.l) * (v.n + v.l + (1 - v.l) / (1 + v.a)))
      ≤ (v.β + v.Δ / v.N) * (v.Y * v.W) / (v.Δ * v.g * v.f) := by
    have e1 : (v.β + v.Δ / v.N) * (v.Y * v.W) / (v.Δ * v.g * v.f)
        = v.β * (v.Y * v.W) / (v.Δ * v.g * v.f) + v.Y * v.W / (v.N * v.g * v.f) := by
      have := D0.ne'
      have := g0.ne'
      have := f0.ne'
      have := N0.ne'
      field_simp
    have e2 : v.β * ((1 + v.Δ) * (1 + (v.n + v.l) / v.Δ)) / ((1 - v.l) * (v.n + v.l))
        = v.β * (v.Y * v.W) / (v.Δ * v.g * v.f) := by
      rw [← B.f_eq, ← gl]
      have := D0.ne'
      have := g0.ne'
      have := f0.ne'
      have e : (1 + v.Δ) * (1 + v.f / v.Δ) = v.Y * v.W / v.Δ := by
        rw [eY, eW]; field_simp; ring
      rw [e]; field_simp
    have e3 : 1 / ((1 - v.l) * (v.n + v.l + (1 - v.l) / (1 + v.a))) ≤ v.Y * v.W / (v.N * v.g * v.f) := by
      rw [← B.f_eq, ← gl, show v.g / (1 + v.a) = v.U by rw [eU, gl]]
      have fU : 0 < v.f + v.U := add_pos f0 U0
      rw [div_le_div_iff₀ (mul_pos g0 fU) (mul_pos (mul_pos N0 g0) f0), one_mul]
      have h1 : v.N * v.f ≤ v.Y * (v.f + v.U) := by
        have h2 := mul_le_mul_of_nonneg_right (B.f_lt_Y S H4).le U0.le
        unfold Letters.N; linarith
      have h3 : v.Y * (v.f + v.U) ≤ v.Y * v.W * (v.f + v.U) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right Y0.le W1.le) fU.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) g0.le
      linarith
    rw [e1, e2]; linarith
  have fin : FourLetters.value v.n v.a v.l v.t0 v.β v.Δ ≤ v.c0 * v.E := by
    rw [c0E]
    unfold FourLetters.value
    rw [eH]
    have h1 : 0 ≤ 1 - v.a / v.n := sub_nonneg.2 ((div_le_one n0).2 an.le)
    exact mul_le_mul_of_nonneg_left split (mul_nonneg H0.le h1)
  linarith

end Base

end Letters

end MinimalityExtra.PentagonalBipyramid.ProductBound
