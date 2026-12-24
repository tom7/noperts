module

public import Minimality.Type29.NeedleFacts
public import Minimality.Type29.NeedleCones

@[expose] public section

set_option autoImplicit false

/-!
# The corner at `A` for a needle

`NeedleBounds` implies the condition at the corner `A` of `hasInwardMotion_of_coneBounds`. Write `Z = (l + r)(M + 2 N)` and
`zA = k (L + 2 M) - q (M + 2 N)` for the depths of `Q` and `A`, `tau = 0.6 Z + 0.4 zA`, `e = k M - q N`, and `c = k - l - q`. With
the velocity `(U, V)` of the shadow of `A`, the third condition is `(q + 2 k - 3 h) V < T U`, where
`T = z - η - lam (k - h)`. The three factors are estimated separately, in a few ranges of `c`.
-/

namespace Minimality.H29.NeedleMotion

/-- Upper bound for the second coordinate `V` of the velocity at `A`, relative to the depth `Z` of `Q`. -/
theorem velA_snd_le {lam tau mu sig e zA η w r h N Z E κ Λ τ ω n : ℝ} (hw : 0 < w) (hr : 0 < r) (hlam : 0 < lam)
    (hlam2 : lam ^ 2 = 9 / 25 * w) (hΛ : lam ≤ Λ) (tau0 : 0 ≤ tau) (htau : tau ≤ τ * Z) (hω : w ≤ ω * r)
    (hsig : sig * r = tau * w) (hmu : mu * lam = sig + h * r * N / 10) (h0 : 0 ≤ h) (hN : 0 ≤ N)
    (hNZ : 2 * (r * N) ≤ Z) (hwZ : 28239 / 10000 * w ≤ Z) (hrZ : r * Z ≤ 321 / 100 * w) (he : e ≤ E * w) (hE : 0 ≤ E)
    (hzA : zA ≤ κ * w) (hκ : 0 ≤ κ) (hη : -n ≤ η) (hn : 0 ≤ n) (hτ : 0 ≤ τ) :
    (lam + tau) * e + mu * (zA - lam * η) + sig ≤
      ((Λ + 321 / 100 * τ * ω) * E * (3542 / 10000) + τ * ω * (1 + 25 / 9 * κ * Λ + n) +
        h / 20 * (25 / 9 * κ * Λ + n)) * Z := by
  have hω0 : 0 < ω := pos_of_mul_pos_left (lt_of_lt_of_le hw hω) hr.le
  have hΛ0 : 0 < Λ := hlam.trans_le hΛ
  have hZ : 0 < Z := by linarith
  have sig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg tau0 hw.le) hr
  have sig1 : sig ≤ τ * ω * Z := by
    refine le_of_mul_le_mul_right ?_ hr
    have h1 := mul_le_mul_of_nonneg_left hω tau0
    have h2 := mul_le_mul_of_nonneg_right htau (mul_pos hω0 hr).le
    linarith
  have hH0 : 0 ≤ h * r * N / 10 := by positivity
  have hH1 : h * r * N / 10 ≤ h / 20 * Z := by
    have := mul_le_mul_of_nonneg_left hNZ h0; linarith
  have mu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith) hlam
  have tau1 : tau ≤ 321 / 100 * τ * ω := by
    have h1 : r * Z ≤ r * (321 / 100 * ω) := by linarith
    have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hr) hτ
    linarith
  have a1 : (lam + tau) * e ≤ (Λ + 321 / 100 * τ * ω) * E * (3542 / 10000) * Z := by
    have h1 := mul_le_mul_of_nonneg_left he (add_nonneg hlam.le tau0)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add hΛ tau1) (mul_nonneg hE hw.le)
    have h3 : 0 ≤ (Λ + 321 / 100 * τ * ω) * E := by positivity
    have h4 := mul_le_mul_of_nonneg_left (show w ≤ 3542 / 10000 * Z by linarith) h3
    linarith
  have a2 : mu * zA ≤ 25 / 9 * κ * Λ * (sig + h * r * N / 10) := by
    have h1 := mul_le_mul_of_nonneg_left hzA mu0
    have h2 : mu * (κ * w) = 25 / 9 * κ * lam * (sig + h * r * N / 10) := by
      rw [← hmu]; linear_combination (-(25 / 9) * mu * κ) * hlam2
    have h3 : 25 / 9 * κ * lam ≤ 25 / 9 * κ * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (add_nonneg sig0 hH0)
    linarith
  have a3 : -(mu * (lam * η)) ≤ n * (sig + h * r * N / 10) := by
    have h1 := mul_le_mul_of_nonneg_left hη (add_nonneg sig0 hH0)
    have h2 : mu * (lam * η) = (sig + h * r * N / 10) * η := by rw [← hmu]; ring
    linarith
  have h5 : 0 ≤ 25 / 9 * κ * Λ + n := by positivity
  have a4 := mul_le_mul_of_nonneg_left (add_le_add sig1 hH1) h5
  linarith

/-- The quadratic estimate behind `zA ≤ 0.36 Z`. -/
private theorem depth_aux {p k l a X : ℝ} (hX : X = 72 / 100 * a - k * l) (hl : 0 < l) (hl1 : l ≤ 101 / 1000)
    (ha : l + 1 / 4 ≤ a) (ha1 : a ≤ 1 + l) (hk0 : 0 ≤ k) (hk : k ≤ 1038 / 1000) (hp : 0 ≤ p) :
    0 < X ∧ 6481 / 10000 * p * a * (2 * (k - p) + X) < X := by
  have ha0 : 0 < a := by linarith
  have hkl := mul_le_mul_of_nonneg_right hk hl.le
  have x1 : 1478 / 10000 ≤ X := by linarith
  have x2 : 72 / 100 * a - 10484 / 100000 ≤ X := by linarith
  have x3 : X ≤ 8 / 10 := by linarith [mul_nonneg hk0 hl.le]
  obtain ⟨b, hb⟩ : ∃ b, b = 6481 / 10000 * X + 13455 / 10000 := ⟨_, rfl⟩
  have disc : a * b ^ 2 < 51848 / 10000 * X := by
    have mono : ∀ X0 : ℝ, 0 ≤ X0 → X0 ≤ X →
        51848 / 10000 * X0 - a * (6481 / 10000 * X0 + 13455 / 10000) ^ 2 ≤ 51848 / 10000 * X - a * b ^ 2 := by
      intro X0 h0 h1
      have g1 : 6481 / 10000 * (a * (6481 / 10000 * (X + X0) + 2691 / 1000)) ≤ 51848 / 10000 := by
        have := mul_le_mul (show a ≤ 1101 / 1000 by linarith)
          (show 6481 / 10000 * (X + X0) + 2691 / 1000 ≤ 4 by linarith) (by linarith) (by norm_num)
        linarith
      have g2 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.2 h1)
      rw [hb]; linarith
    rcases le_total a (351 / 1000) with h | h
    · have := mono _ (by norm_num) x1
      norm_num at this ⊢
      linarith
    · have h1 := mono _ (by linarith) x2
      have h2 : 0 ≤ (a - 351 / 1000) * (1101 / 1000 - a) := mul_nonneg (by linarith) (by linarith)
      have h3 := mul_nonneg ha0.le h2
      nlinarith
  refine ⟨by linarith, ?_⟩
  have f : 0 < X - p * a * b + 12962 / 10000 * a * p ^ 2 := by
    have h1 : 0 < 4 * (12962 / 10000 * a) * (X - p * a * b + 12962 / 10000 * a * p ^ 2) := by
      have e : 4 * (12962 / 10000 * a) * (X - p * a * b + 12962 / 10000 * a * p ^ 2) =
          (2 * (12962 / 10000) * a * p - a * b) ^ 2 + a * (51848 / 10000 * X - a * b ^ 2) := by ring
      rw [e]
      have := mul_pos ha0 (sub_pos.2 disc)
      linarith [sq_nonneg (2 * (12962 / 10000) * a * p - a * b)]
    exact pos_of_mul_pos_right h1 (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hk (mul_nonneg hp ha0.le)
  rw [hb] at f
  linarith [mul_nonneg hp ha0.le]

namespace NeedleBounds
variable {N M L l r q h k w x ν η z y : ℝ}

theorem N_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < N := B.M_pos.trans_le B.M_le

theorem w_le_depth (B : NeedleBounds N M L l r q h k w x ν η z y) :
    28239 / 10000 * w ≤ (l + r) * (M + 2 * N) := by
  have := mul_le_mul_of_nonneg_left B.M_le (show 0 ≤ l + r by linarith [B.l_pos, B.r_ge])
  linarith [B.M_lb]

theorem r_mul_depth_le (B : NeedleBounds N M L l r q h k w x ν η z y) :
    r * ((l + r) * (M + 2 * N)) ≤ 321 / 100 * w := by
  have h1 := mul_le_mul_of_nonneg_left B.M_le
    (show 0 ≤ r * (l + r) from mul_nonneg (by linarith [B.r_ge]) (by linarith [B.l_pos, B.r_ge]))
  have h2 := mul_le_mul_of_nonneg_right B.one_sub_y_le B.w_pos.le
  linarith [B.rN_le]

theorem rN_le_depth (B : NeedleBounds N M L l r q h k w x ν η z y) : 2 * (r * N) ≤ (l + r) * (M + 2 * N) := by
  have h1 := mul_nonneg (show 0 ≤ l + r by linarith [B.l_pos, B.r_ge]) B.M_pos.le
  have h2 := mul_pos B.l_pos B.N_pos
  linarith

/-- `k - q ≤ 1.0624 (1 + n) (l + r)` if `-η ≤ n`. -/
theorem k_sub_q_le (B : NeedleBounds N M L l r q h k w x ν η z y) {n : ℝ} (hn : 0 ≤ n) (hη : -n ≤ η) :
    k - q ≤ 10624 / 10000 * (1 + n) * (l + r) := by
  have h1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
  have h2 := mul_le_mul_of_nonneg_right (show z - η ≤ 1 + n by linarith [B.z_le]) B.w_pos.le
  have h3 := mul_le_mul_of_nonneg_left B.M_lb (show 0 ≤ 1 + n by linarith)
  have h4 : 0 ≤ (1 + n) * ((l + r) * M) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith [B.l_pos, B.r_ge]) B.M_pos.le)
  have h5 : (k - q) * M ≤ 10624 / 10000 * (1 + n) * (l + r) * M := by linarith [B.OA]
  exact le_of_mul_le_mul_right h5 B.M_pos

theorem η_ge' (B : NeedleBounds N M L l r q h k w x ν η z y) : -(47 / 10000) ≤ η := by
  linarith [B.η_ge, B.w_le]

/-- The relation between `N - M` and `e = k M - q N`. -/
theorem q_mul_sub (N M q k : ℝ) : q * (N - M) = (k - q) * M - (k * M - q * N) := by ring

/-- The depth of `A` is at most `0.36` of the depth of `Q`. -/
theorem depth_A_le_depth_Q (B : NeedleBounds N M L l r q h k w x ν η z y) :
    k * (L + 2 * M) - q * (M + 2 * N) ≤ 36 / 100 * ((l + r) * (M + 2 * N)) := by
  have hl := B.l_pos
  have hr := B.r_ge
  have hM := B.M_pos
  have hn : 0 ≤ N - M := sub_nonneg.2 B.M_le
  have hk0 : 0 < k := by linarith [B.k_ge]
  have hq := B.q_nonneg
  have hp0 : 0 < k - q := by linarith [B.lq_le]
  obtain ⟨X, hX⟩ : ∃ X, X = 72 / 100 * (l + r) - k * l := ⟨_, rfl⟩
  obtain ⟨X0, key⟩ := depth_aux hX hl B.l_le (show l + 1 / 4 ≤ l + r by linarith) (by linarith [B.r_le]) hk0.le B.k_le hp0.le
  have hpa := mul_le_mul_of_nonneg_right (B.k_sub_q_le (by norm_num) B.η_ge') hM.le
  have hL := mul_le_mul_of_nonneg_left (show L - M ≤ l * (N - M) by linarith [B.L_le]) hk0.le
  have haM : 0 < (l + r) * M := mul_pos (by linarith) hM
  have main : 2 * (k * M - q * N) ≤ X * (N - M) := by
    rcases le_or_gt (k * M - q * N) 0 with he | he
    · have := mul_nonneg X0.le hn; linarith
    · have e1 : k * M - q * N ≤ 6481 / 10000 * (k - q) ^ 2 * ((l + r) * M) := by
        have h1 : (k - l - q) ^ 2 ≤ (k - q) ^ 2 := by
          refine pow_le_pow_left₀ (by linarith [B.lq_le]) (by linarith) 2
        have h2 := mul_le_mul_of_nonneg_right h1 B.w_pos.le
        have h3 := mul_le_mul_of_nonneg_left B.M_lb (sq_nonneg (k - q))
        have h4 := mul_nonneg (sq_nonneg (k - q)) haM.le
        linarith [B.kM_sub_le]
      have hqs := q_mul_sub N M q k
      have e2 : (k * M - q * N) * (2 * q + X) < X * ((k - q) * M) := by
        have h1 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 2 * q + X by linarith)
        have h2 := mul_lt_mul_of_pos_left key (mul_pos hp0 hM)
        rw [show k - (k - q) = q by ring] at h2
        linarith
      have q0 : 0 < q := by
        rcases hq.eq_or_lt with h | h
        · exfalso
          rw [← h] at e2 hqs
          have : k * M - 0 * N = (k - 0) * M := by ring
          rw [this] at e2
          linarith
        · exact h
      have e3 : q * (2 * (k * M - q * N)) ≤ q * (X * (N - M)) := by
        have := congrArg (fun t => X * t) hqs
        linarith
      exact le_of_mul_le_mul_left e3 q0
  rw [hX] at main
  linarith

/-- In the first case of `range` the bound of `l_mul_sub_le` improves. -/
theorem l_mul_sub_le' (B : NeedleBounds N M L l r q h k w x ν η z y) (hl1 : l ≤ 47 / 1000) (hr : 3 / 10 ≤ r) :
    l * (N - M) ≤ 1 / 5 * w := by
  have hl := B.l_pos
  have hw := B.w_pos
  have hn : 0 ≤ N - M := sub_nonneg.2 B.M_le
  have hN := B.N_pos
  have hy := mul_le_mul_of_nonneg_right B.one_sub_y_le hw.le
  have h0 := mul_le_mul_of_nonneg_right hl1 hn
  rcases le_total (48 / 100) r with hc | hc
  · have h1 := mul_le_mul_of_nonneg_left B.M_lb (show 0 ≤ r by linarith)
    have h2 := mul_le_mul_of_nonneg_right hc hw.le
    have h3 : 48 / 100 * (48 / 100) * (N - M) ≤ r * (l + r) * (N - M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc (by linarith) (by norm_num) (by linarith)) hn
    linarith [B.rN_le]
  · have hp := B.k_sub_q_le (by norm_num) B.η_ge'
    have hq : 32 / 100 ≤ q := by linarith [B.k_ge]
    have h1 := mul_le_mul_of_nonneg_right hq hn
    have h2 : (k - q) * M ≤ 10047 / 10000 * w := by
      have g1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
      have g2 := mul_le_mul_of_nonneg_right (show z - η ≤ 10047 / 10000 by linarith [B.z_le, B.η_ge']) hw.le
      linarith [B.OA]
    have h3 : 3 / 10 * (r * N) ≤ 107 / 100 * w := by
      have g1 := mul_le_mul_of_nonneg_right (show 3 / 10 ≤ l + r by linarith)
        (mul_pos (show 0 < r by linarith) hN).le
      linarith [B.rN_le]
    linarith [q_mul_sub N M q k, B.q_le]

/-- A smaller bound for the depth of `A` when `k - l - q ≤ 1/5`. -/
theorem depth_A_le_of_small (B : NeedleBounds N M L l r q h k w x ν η z y) (hl1 : l ≤ 47 / 1000) (hr : 3 / 10 ≤ r)
    (hc : k - l - q ≤ 1 / 5) :
    k * (L + 2 * M) - q * (M + 2 * N) ≤ 305 / 1000 * ((l + r) * (M + 2 * N)) := by
  have hl := B.l_pos
  have hM := B.M_pos
  have hw := B.w_pos
  have hc0 : 0 ≤ k - l - q := by linarith [B.lq_le]
  have hL := mul_le_mul_of_nonneg_left (show L - M ≤ l * (N - M) by linarith [B.L_le])
    (show 0 ≤ k by linarith [B.k_ge])
  have hS : 0 < M + 2 * N := by linarith [B.N_pos]
  have h1 : 3 * (M + l * N) ≤ (1 + l) * (M + 2 * N) := by
    have := mul_nonneg (show 0 ≤ 2 - l by linarith) (sub_nonneg.2 B.M_le); linarith
  have h2 : (k - q) * (1 + l) ≤ 247 / 1000 * (1047 / 1000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ k - q by linarith)
  have h4 := mul_le_mul_of_nonneg_right h2 hS.le
  have h5 := mul_le_mul_of_nonneg_right (show 3 / 10 ≤ l + r by linarith) hS.le
  have h6 : (2 - l) * (k * M - q * N) ≤ 488 / 10000 * w := by
    have g1 : (k - l - q) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have g2 := mul_le_mul_of_nonneg_right g1 hw.le
    have g3 := mul_le_mul_of_nonneg_left (show k * M - q * N ≤ 244 / 10000 * w by linarith [B.kM_sub_le])
      (show 0 ≤ 2 - l by linarith)
    have g4 := mul_pos hl hw
    linarith
  linarith [B.w_le_depth]

/-- The third condition at `A`, for `k - l - q` at most `c₂`; `hnum` is the comparison of the three bounds. -/
theorem third_A (B : NeedleBounds N M L l r q h k w x ν η z y) {lam mu sig u τ n dz wm Λ ω c₂ : ℝ}
    (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) (hu : 0 ≤ u) (hτ : τ = 3 / 5 + 2 / 5 * u)
    (hzA : k * (L + 2 * M) - q * (M + 2 * N) ≤ u * ((l + r) * (M + 2 * N))) (htau : 0 ≤ tauOf N M L l r q k)
    (hdz : l * (N - M) ≤ dz * w) (hdz0 : 0 ≤ dz) (hwm : w ≤ wm) (hΛ : lam ≤ Λ) (hω : w ≤ ω * r)
    (hc₂ : k - l - q ≤ c₂) (hη : -n ≤ η) (hn : 0 ≤ n)
    (hT0 : 0 ≤ 1 - dz * h - Λ * (k - h) - wm * c₂) (hU0 : 0 ≤ 3 / 5 - 3 / 5 * u - wm * c₂ * τ)
    (hnum : 0 ≤ q + 2 * k - 3 * h → (q + 2 * k - 3 * h) *
      ((Λ + 321 / 100 * τ * ω) * (61 / 100 * c₂ ^ 2) * (3542 / 10000) +
        τ * ω * (1 + 25 / 9 * (1 + n + dz + 122 / 100 * c₂ ^ 2) * Λ + n) +
        h / 20 * (25 / 9 * (1 + n + dz + 122 / 100 * c₂ ^ 2) * Λ + n)) <
      (1 - dz * h - Λ * (k - h) - wm * c₂) * (3 / 5 - 3 / 5 * u - wm * c₂ * τ)) (hb : 0 ≤ q + 2 * k - 3 * h) :
    (q + 2 * k - 3 * h) * velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η <
      (z - η - lam * (k - h)) * velA N M L (tauOf N M L l r q k) (-q) k η := by
  have hw := B.w_pos
  have hh : 0 ≤ h := by linarith [B.h_ge]
  have hr : 0 < r := by linarith [B.r_ge]
  have hc0 : 0 ≤ k - l - q := by linarith [B.lq_le]
  have hc2 : (k - l - q) ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ hc0 hc₂ 2
  have hc2w := mul_le_mul_of_nonneg_right hc2 hw.le
  have hLM := mul_le_mul_of_nonneg_left (show L - M ≤ dz * w by linarith [B.L_le]) hh
  have hZ : 0 < (l + r) * (M + 2 * N) := by linarith [B.w_le_depth]
  obtain ⟨tau, ht⟩ : ∃ tau, tau = tauOf N M L l r q k := ⟨_, rfl⟩
  rw [← ht] at hsig htau ⊢
  unfold tauOf at ht
  have ht1 : tau ≤ τ * ((l + r) * (M + 2 * N)) := by rw [hτ]; linarith
  have hκ : k * (L + 2 * M) - q * (M + 2 * N) ≤ (1 + n + dz + 122 / 100 * c₂ ^ 2) * w := by
    have h1 := mul_le_mul_of_nonneg_right (show z - η ≤ 1 + n by linarith [B.z_le]) hw.le
    have h2 := mul_le_mul_of_nonneg_right B.h_le_one (mul_nonneg hdz0 hw.le)
    linarith [B.depth_A_le]
  have hV := velA_snd_le (E := 61 / 100 * c₂ ^ 2) hw hr hlam hlam2 hΛ htau ht1 hω hsig hmu hh B.N_pos.le B.rN_le_depth
    B.w_le_depth B.r_mul_depth_le (show k * M - q * N ≤ _ by linarith [B.kM_sub_le]) (by positivity) hκ (by positivity)
    hη hn (by rw [hτ]; positivity)
  have hηc : η ≤ wm * c₂ := by
    have h1 := mul_le_mul hc₂ hwm hw.le (hc0.trans hc₂)
    linarith [B.η_le]
  have hT : 1 - dz * h - Λ * (k - h) - wm * c₂ ≤ z - η - lam * (k - h) := by
    have h1 := mul_le_mul_of_nonneg_right hΛ (sub_nonneg.2 B.h_le)
    have h2 : w * (1 - z) ≤ w * (h * dz) := by linarith [B.z_ge]
    linarith [le_of_mul_le_mul_left h2 hw]
  have hU : (3 / 5 - 3 / 5 * u - wm * c₂ * τ) * ((l + r) * (M + 2 * N)) ≤
      tau * (1 - η) - (-q * (M + 2 * N) + k * (L + 2 * M)) := by
    have h1 := mul_le_mul_of_nonneg_left hzA (show 0 ≤ 3 / 5 + 2 / 5 * η by linarith [B.η_ge'])
    have h2 := mul_le_mul_of_nonneg_right hηc (mul_nonneg (show 0 ≤ τ by rw [hτ]; positivity) hZ.le)
    rw [hτ] at h2 ⊢
    have e : tau * (1 - η) - (-q * (M + 2 * N) + k * (L + 2 * M)) =
        3 / 5 * (1 - η) * ((l + r) * (M + 2 * N)) -
          (3 / 5 + 2 / 5 * η) * (k * (L + 2 * M) - q * (M + 2 * N)) := by rw [ht]; ring
    rw [e]; linarith
  have h1 := mul_le_mul_of_nonneg_left hV hb
  have h2 := mul_lt_mul_of_pos_right (hnum hb) hZ
  have h3 := mul_le_mul hT hU (mul_nonneg hU0 hZ.le) (hT0.trans hT)
  simp only [velA, velB]
  linarith

/-- The depth `tau` is nonnegative. -/
theorem tauOf_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 ≤ tauOf N M L l r q k := by
  have h1 := mul_nonneg (show 0 ≤ k by linarith [B.k_ge]) (sub_nonneg.2 B.M_le_L)
  have h2 := mul_nonneg (show 0 ≤ k - q by linarith [B.lq_le, B.l_pos]) B.M_pos.le
  have h3 := mul_pos (show 0 < r by linarith [B.r_ge]) B.N_pos
  unfold tauOf
  linarith [B.q_le, B.rN_le_depth]

/-- The second condition at `A`. -/
theorem second_A (B : NeedleBounds N M L l r q h k w x ν η z y) {lam mu sig : ℝ} (hlam : 0 < lam)
    (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) :
    0 < (l + q + 2 * k) * velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η +
      (η - ν + lam * k) * velA N M L (tauOf N M L l r q k) (-q) k η := by
  have hw := B.w_pos
  have hr : 0 < r := by linarith [B.r_ge]
  have hk : 0 < k := by linarith [B.k_ge]
  have hN := B.N_pos
  have hrN : 0 < r * N := mul_pos hr hN
  have hZ : 0 < (l + r) * (M + 2 * N) := by linarith [B.w_le_depth]
  have htau := B.tauOf_nonneg
  obtain ⟨tau, ht⟩ : ∃ tau, tau = tauOf N M L l r q k := ⟨_, rfl⟩
  rw [← ht] at hsig htau ⊢
  unfold tauOf at ht
  have sig0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hsig ▸ mul_nonneg htau hw.le) hr
  have hlam1 : lam ≤ 1454 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hlam2]; linarith [B.w_le]
  have hwl : w ≤ 404 / 1000 * lam := by
    have := mul_le_mul_of_nonneg_left hlam1 hlam.le; linarith
  have hη1 : η ≤ 42 / 100 * lam := by
    have h1 := mul_le_mul_of_nonneg_right (show k - l - q ≤ 1038 / 1000 by linarith [B.k_le, B.l_pos, B.q_nonneg]) hw.le
    linarith [B.η_le]
  have hG : 96 / 100 * (lam * k) ≤ η - ν + lam * k := by
    have := mul_le_mul_of_nonneg_left B.k_ge hlam.le
    linarith [B.η_ge, B.ν_nonpos]
  have hH0 : 0 ≤ h * r * N / 10 := by have := B.h_ge; positivity
  have hH1 : h * r * N / 10 ≤ r * N / 10 := by
    have := mul_le_mul_of_nonneg_right B.h_le_one hrN.le; linarith
  have mu0 : 0 ≤ mu := nonneg_of_mul_nonneg_left (by rw [hmu]; linarith) hlam
  have hlN : 0 < lam * (r * N) := mul_pos hlam hrN
  have hslam : (sig + h * r * N / 10) * lam ≤ 1454 / 10000 * sig + lam * (r * N) / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hlam1 sig0
    have h2 := mul_le_mul_of_nonneg_right hH1 hlam.le
    linarith
  -- the term with `η`
  have a1 : -(7 / 100 * sig + 42 / 1000 * (lam * (r * N))) ≤ -(mu * (lam * η)) := by
    have e : mu * (lam * η) = (sig + h * r * N / 10) * η := by rw [← hmu]; ring
    have := mul_le_mul_of_nonneg_left hη1 (add_nonneg sig0 hH0)
    linarith
  -- the term with `e = k M - q N`
  have hsN : tau * (r * N) ≤ 107 / 100 * sig := by
    refine le_of_mul_le_mul_right ?_ hr
    have g1 : r * (r * N) ≤ 107 / 100 * w := by
      have := mul_le_mul_of_nonneg_right B.one_sub_y_le hw.le
      have := mul_pos B.l_pos hrN
      linarith [B.rN_le]
    have := mul_le_mul_of_nonneg_left g1 htau
    linarith
  have a2 : -(79 / 1000 * (lam * (r * N)) + 9 / 100 * sig) ≤ (lam + tau) * (k * M - q * N) := by
    have := mul_le_mul_of_nonneg_left (show -(79 / 1000 * (r * N)) ≤ k * M - q * N by linarith [B.q_le])
      (add_nonneg hlam.le htau)
    linarith
  have hkL := mul_nonneg hk.le (sub_nonneg.2 B.M_le_L)
  have hpM := mul_nonneg (show 0 ≤ k - q by linarith [B.lq_le, B.l_pos]) B.M_pos.le
  have hηU : η * tau ≤ 62 / 1000 * tau := by
    refine mul_le_mul_of_nonneg_right ?_ htau
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = velB N M L lam tau mu sig (-q) k η := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = velA N M L tau (-q) k η := ⟨_, rfl⟩
  have key : ∀ v uu : ℝ, 0 ≤ v → -(v * (lam * (r * N))) ≤ V → uu * (r * N) ≤ U → 0 ≤ uu → 3 * v < 96 / 100 * uu →
      0 < (l + q + 2 * k) * V + (η - ν + lam * k) * U := by
    intro v uu hv h1 h2 h3 h4
    have hD0 : 0 ≤ l + q + 2 * k := by linarith [B.l_pos, B.q_nonneg]
    have g1 := mul_le_mul_of_nonneg_left h1 hD0
    have g2 := mul_le_mul_of_nonneg_right (show l + q + 2 * k ≤ 3 * k by linarith [B.lq_le])
      (mul_nonneg hv hlN.le)
    have g3 := mul_le_mul hG h2 (mul_nonneg h3 hrN.le) (le_trans (by positivity) hG)
    have g4 := mul_lt_mul_of_pos_right h4 (mul_pos hk hlN)
    linarith
  rw [← hV, ← hU]
  simp only [velA] at hU
  simp only [velB] at hV
  rcases le_total 0 (k * (L + 2 * M) - q * (M + 2 * N)) with hz | hz
  · have hzA := B.depth_A_le_depth_Q
    have a3 := mul_nonneg mu0 hz
    exact key (13 / 100) (6 / 10) (by norm_num) (by linarith) (by linarith [B.rN_le_depth]) (by norm_num) (by norm_num)
  · have hz1 : -(158 / 1000 * (r * N)) ≤ k * (L + 2 * M) - q * (M + 2 * N) := by linarith [B.q_le]
    have hr3 : 3 / 10 ≤ r := by
      rcases B.range with ⟨-, -, h3⟩ | ⟨h2, -⟩
      · exact h3
      · exfalso
        have := mul_pos (show 0 < k - q by linarith [B.lq_le, B.l_pos]) B.M_pos
        linarith
    have g0 : r * N ≤ 992 / 100 * lam ^ 2 := by
      have g1 := mul_le_mul_of_nonneg_right (show 3 / 10 ≤ l + r by linarith [B.l_pos]) hrN.le
      have := mul_le_mul_of_nonneg_right B.one_sub_y_le hw.le
      rw [hlam2]; linarith [B.rN_le]
    have a3 : -(24 / 100 * sig + 16 / 100 * (lam * (r * N))) ≤ mu * (k * (L + 2 * M) - q * (M + 2 * N)) := by
      have g1 := mul_le_mul_of_nonneg_left hz1 mu0
      have g2 := mul_le_mul_of_nonneg_left g0 mu0
      have e : mu * (992 / 100 * lam ^ 2) = 992 / 100 * ((sig + h * r * N / 10) * lam) := by rw [← hmu]; ring
      linarith
    exact key (29 / 100) (1 : ℝ) (by norm_num) (by linarith) (by linarith [B.rN_le_depth]) (by norm_num) (by norm_num)

/-- The third condition at `A`, first case of `range`. -/
theorem third_A_first (B : NeedleBounds N M L l r q h k w x ν η z y) {lam mu sig : ℝ}
    (hw : w ≤ 45 / 1000) (hl : l ≤ 47 / 1000) (hr : 3 / 10 ≤ r)
    (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) (hb : 0 ≤ q + 2 * k - 3 * h) :
    (q + 2 * k - 3 * h) * velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η <
      (z - η - lam * (k - h)) * velA N M L (tauOf N M L l r q k) (-q) k η := by
  have hdz := B.l_mul_sub_le' hl hr
  have hp := B.k_sub_q_le (by norm_num) B.η_ge'
  have hΛ : lam ≤ 1273 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hlam2]; linarith
  have h1 := B.h_ge
  have h2 := B.h_le_one
  have hk := B.k_le
  have hc1 := B.lq_le
  have l0 := B.l_pos
  have hbh : (q + 2 * k - 3 * h) * h ≤ (3 * (k - h) - (k - l - q)) * h := by nlinarith
  have hbh' : (3 * (k - h) - (k - l - q)) * h ≤ 81 / 100 := by nlinarith [sq_nonneg (h - 519 / 1000)]
  rcases le_total (k - l - q) (1 / 5) with c | c
  · refine B.third_A (u := 305 / 1000) (c₂ := 1 / 5) (ω := 15 / 100) hlam hlam2 hsig hmu (by norm_num) rfl
      (B.depth_A_le_of_small hl hr c) B.tauOf_nonneg hdz (by norm_num) hw hΛ (by linarith) c B.η_ge' (by norm_num)
      (by linarith) (by norm_num) (fun _ => ?_) hb
    linarith
  · have go : ∀ ω c₂ : ℝ, w ≤ ω * r → k - l - q ≤ c₂ → _ → _ → _ → _ := fun ω c₂ hω hc =>
      B.third_A (u := 36 / 100) (c₂ := c₂) (ω := ω) hlam hlam2 hsig hmu (by norm_num) rfl
        B.depth_A_le_depth_Q B.tauOf_nonneg hdz (by norm_num) hw hΛ hω hc B.η_ge' (by norm_num)
    rcases le_total (k - l - q) (318 / 1000) with c' | c'
    · exact go (15 / 100) _ (by linarith) c' (by linarith) (by norm_num) (fun _ => by linarith) hb
    rcases le_total (k - l - q) (418 / 1000) with c'' | c''
    · exact go (15 / 100) _ (by linarith) c'' (by linarith) (by norm_num) (fun _ => by linarith) hb
    rcases le_total (k - l - q) (718 / 1000) with c₃ | c₃
    · exact go (1165 / 10000) _ (by linarith) c₃ (by linarith) (by norm_num) (fun _ => by linarith) hb
    · exact go (68 / 1000) (104 / 100) (by linarith) (by linarith [B.q_nonneg]) (by linarith) (by norm_num)
        (fun _ => by linarith) hb

/-- The third condition at `A`, second case of `range`. -/
theorem third_A_second (B : NeedleBounds N M L l r q h k w x ν η z y) {lam mu sig : ℝ}
    (he : q * N ≤ k * M) (hh : k * M ≤ h * N)
    (hlam : 0 < lam) (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) (hb : 0 ≤ q + 2 * k - 3 * h) :
    (q + 2 * k - 3 * h) * velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η <
      (z - η - lam * (k - h)) * velA N M L (tauOf N M L l r q k) (-q) k η := by
  have hη : -0 ≤ η := by
    have h1 : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]
    have h2 : 0 ≤ (1 - y) * η :=
      (mul_nonneg (by linarith [B.l_pos, B.r_ge]) (sub_nonneg.2 he)).trans B.AQ
    rw [neg_zero]; exact nonneg_of_mul_nonneg_right h2 h1
  have hqh : q ≤ h := le_of_mul_le_mul_right (he.trans hh) B.N_pos
  have hp := B.k_sub_q_le le_rfl hη
  have hw := B.w_le
  have hr := B.r_ge
  have hl := B.l_le
  have hΛ : lam ≤ 1454 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hlam2]; linarith
  have h1 := B.h_ge
  have h2 := B.h_le_one
  have hk := B.k_le
  have hc1 := B.lq_le
  have l0 := B.l_pos
  have hbh : (q + 2 * k - 3 * h) * h ≤ 2 * (k - h) * h := by nlinarith
  have hbh' : 2 * (k - h) * h ≤ 54 / 100 := by nlinarith [sq_nonneg (h - 519 / 1000)]
  have go : ∀ ω c₂ : ℝ, w ≤ ω * r → k - l - q ≤ c₂ → _ → _ → _ → _ := fun ω c₂ hω hc =>
    B.third_A (u := 36 / 100) (c₂ := c₂) (ω := ω) hlam hlam2 hsig hmu (by norm_num) rfl
      B.depth_A_le_depth_Q B.tauOf_nonneg B.l_mul_sub_le (by norm_num) hw hΛ hω hc hη le_rfl
  rcases le_total (k - l - q) (316 / 1000) with c | c
  · exact go (2348 / 10000) _ (by linarith) c (by linarith) (by norm_num) (fun _ => by linarith) hb
  rcases le_total (k - l - q) (368 / 1000) with c' | c'
  · exact go (2022 / 10000) _ (by linarith) c' (by linarith) (by norm_num) (fun _ => by linarith) hb
  clear c
  rcases le_total (k - l - q) (424 / 1000) with c | c
  · exact go (1737 / 10000) _ (by linarith) c (by linarith) (by norm_num) (fun _ => by linarith) hb
  clear c'
  rcases le_total (k - l - q) (478 / 1000) with c' | c'
  · exact go (1508 / 10000) _ (by linarith) c' (by linarith) (by norm_num) (fun _ => by linarith) hb
  clear c
  rcases le_total (k - l - q) (556 / 1000) with c | c
  · exact go (1337 / 10000) _ (by linarith) c (by linarith) (by norm_num) (fun _ => by linarith) hb
  clear c'
  rcases le_total (k - l - q) (676 / 1000) with c' | c'
  · exact go (115 / 1000) _ (by linarith) c' (by linarith) (by norm_num) (fun _ => by linarith) hb
  clear c
  rcases le_total (k - l - q) (866 / 1000) with c | c
  · exact go (946 / 10000) _ (by linarith) c (by linarith) (by norm_num) (fun _ => by linarith) hb
  · exact go (738 / 10000) (104 / 100) (by linarith) (by linarith [B.q_nonneg]) (by linarith) (by norm_num)
      (fun _ => by linarith) hb

/-- **The corner at `A`**: exactly the last hypothesis of `hasInwardMotion_of_coneBounds`. -/
theorem cone_A (B : NeedleBounds N M L l r q h k w x ν η z y) (lam mu sig : ℝ) (hlam : 0 < lam)
    (hlam2 : lam ^ 2 = 9 / 25 * w) (hsig : sig * r = tauOf N M L l r q k * w)
    (hmu : mu * lam = sig + h * r * N / 10) :
    Cone N M L lam (tauOf N M L l r q k) mu sig (-q) k η l 0 ν (-h) h z := by
  have hlam1 : lam ≤ 15 / 100 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hlam2]; linarith [B.w_le]
  have h2 := B.second_A hlam hlam2 hsig hmu
  refine ⟨B.corner_A hlam.le hlam1, by linarith, ?_⟩
  rcases le_or_gt 0 (q + 2 * k - 3 * h) with hb | hb
  · have h3 : (q + 2 * k - 3 * h) * velB N M L lam (tauOf N M L l r q k) mu sig (-q) k η <
        (z - η - lam * (k - h)) * velA N M L (tauOf N M L l r q k) (-q) k η := by
      rcases B.range with ⟨a, b, c⟩ | ⟨a, b⟩
      · exact B.third_A_first a b c hlam hlam2 hsig hmu hb
      · exact B.third_A_second a b hlam hlam2 hsig hmu hb
    linarith
  · -- here the third condition follows from the second one
    have hw := B.w_pos
    have hd := mul_le_mul_of_nonneg_right (show k - l - q ≤ 1038 / 1000 by linarith [B.k_le, B.l_pos, B.q_nonneg]) hw.le
    have hηw := B.η_sub_ν_le
    have hηw' := B.η_le
    have hk0 : 0 ≤ k := by linarith [B.k_ge]
    have hlk : lam * k ≤ 156 / 1000 := by
      have := mul_le_mul hlam1 B.k_le hk0 (by norm_num); linarith
    have hT : 1 / 2 ≤ z - η - lam * (k - h) := by
      have := mul_le_mul_of_nonneg_right hlam1 (sub_nonneg.2 B.h_le)
      linarith [B.z_lb, B.h_le_one, B.h_ge, B.k_le, B.w_le]
    have hU : 0 < velA N M L (tauOf N M L l r q k) (-q) k η := by
      have h3 := B.depth_A_le_depth_Q
      have h4 := mul_le_mul_of_nonneg_right (show η ≤ 7 / 100 by linarith [B.w_le]) B.tauOf_nonneg
      have h5 : 0 < (l + r) * (M + 2 * N) := by linarith [B.w_le_depth]
      unfold velA
      unfold tauOf at h4 ⊢
      linarith
    have hD : 17 / 10 ≤ l + q + 2 * k := by linarith [B.l_pos, B.q_nonneg, B.k_ge]
    have hb1 : -(q + 2 * k - 3 * h) ≤ 1 := by linarith [B.q_nonneg, B.h_le, B.h_le_one]
    have hG : -(q + 2 * k - 3 * h) * (η - ν + lam * k) ≤ 1 / 4 := by
      rcases le_total 0 (η - ν + lam * k) with hg | hg
      · have := mul_le_mul hb1 (show η - ν + lam * k ≤ 1 / 4 by linarith [B.w_le]) hg (by norm_num); linarith
      · have := mul_nonneg (show 0 ≤ -(q + 2 * k - 3 * h) by linarith) (neg_nonneg.2 hg); linarith
    have hDT := mul_le_mul hD hT (by norm_num) (by linarith)
    have g1 := mul_pos (neg_pos.2 hb) h2
    have g2 := mul_pos hU (show 0 < (l + q + 2 * k) * (z - η - lam * (k - h)) -
      -(q + 2 * k - 3 * h) * (η - ν + lam * k) by linarith)
    refine pos_of_mul_pos_right (a := l + q + 2 * k) ?_ (by linarith)
    linarith

end NeedleBounds
end Minimality.H29.NeedleMotion
