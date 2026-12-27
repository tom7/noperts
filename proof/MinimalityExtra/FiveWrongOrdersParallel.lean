module

public import MinimalityExtra.FiveWrongOrdersAlgebra
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Inequalities for a bipyramid over a pentagon with two parallel faces

The numbers are those of `FiveWrongOrdersAlgebra`. Two faces without a common vertex are parallel.

- `behind`: If `016` and `345` are parallel and the order of `3` and `4` at `1` is wrong, then `046` is visible in the view from `1` to `5`.
- `Flat`: The faces `125` and `046` are parallel, `236` is visible in the view from `1` to `5`, `345` is visible in the view from `0` to `6`, and the order of `4` and `0` at `2` is wrong.
- `Nums.flat`: These conditions in terms of the numbers. All faces have a simple formula in terms of `c`, `k`, `d`, `f`, `b`, `m` and one more number `g`.
- `Flat.one_of_two`: In the view from `0` to `5` the face `126` is visible, or in the view from `1` to `6` the face `045` is visible.
- `Hidden4`: There is a view in which the faces at `4` are hidden.
- `hidden2_low`, `hidden2_right`, `hidden4_right`, `hidden4_corner`: Views close to the direction from a point of the plane of `3`, `5`, `6` to `4`, or the opposite direction.
- `Flat.above`: The view from `2` to `4` does not hide the face `015`, in the last case.
- `Flat.one_lt_J`: The face `346` is visible in the view from `0` to `5`, if no view hides the faces at `2` or those at `4`.
-/

@[expose] public section

open Filter Topology

namespace MinimalityExtra.FiveWrongOrders

variable {J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ g : ℝ}

/-! ### The faces `016` and `345` are parallel -/

/-- If the face `046` is not visible in the view from `1` to `5`, then all four faces at `1` have the right order of `3` and `4`. -/
theorem behind (N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄) (hH : H = 0) (hs : s = 0) (h : b * J + c < b * i - d) (h1 : J * f < k * i)
    (h2 : (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c)) (hD : ¬ Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄) (w : 0 < r₁ ∨ 0 < u₁ ∨ s < 0 ∨ t < 0) : i * H₄ - d + f < H₄ := by
  by_contra! e2
  subst hH hs
  have k1 : k = 1 := by linarith [N.vA]
  have f1 : f = 1 := by linarith [N.vB]
  subst k1 f1
  have b0 := N.b0
  have cd := cd0 N
  have iJ : 0 < i - J := pos_of_mul_pos_right (a := b) (by linarith) b0.le
  rcases w with w | w | w | w
  · have e : H₁ * (b * i - d) = -(d * (a - m)) := by linear_combination b * N.vB₁ - d * N.vC₁
    have am : 0 < a - m := by linarith [N.vC]
    have H0 : H₁ < 0 := by
      by_contra! g
      linarith [mul_nonneg g (sub_pos.2 N.vB₂).le, mul_pos N.d0 am]
    linarith [N.vB₁, mul_pos N.i0 (neg_pos.2 H0), mul_pos N.d0 w]
  · obtain ⟨g0, h0, gh⟩ := no_view_between N h1 h2 hD
    have J0 := N.J0
    have e1 : J + c * u₁ + 1 * G₁ = (c + d) * u₁ - (i - J - 1) := by linear_combination N.uB₁
    have q1 := mul_pos cd w
    -- the product of the two bounds
    have p : 0 < i - J - 1 := by linarith
    have r1 : -(J * (i * H₄ - d + 1)) ≤ c := by linarith [mul_nonneg J0.le (sub_nonneg.2 e2), N.vA₄]
    have r2 : c * (i - 1) < J := by
      have := mul_nonneg J0.le (sub_nonneg.2 e2)
      linarith [mul_pos J0 N.d0, congrArg ((i - 1) * ·) N.vA₄]
    have r3 := mul_nonneg J0.le (sub_nonneg.2 gh)
    have r4 := mul_pos (mul_pos J0 (neg_pos.2 h0)) q1
    have r5 := mul_nonneg p.le (sub_nonneg.2 r1)
    have r6 := mul_pos N.c0 J0
    rw [e1] at r3
    linarith
  · exact lt_irrefl _ w
  · linarith [N.uA, N.uB, mul_pos cd (neg_pos.2 w)]

/-! ### The faces `125` and `046` are parallel -/

/-- The conditions for parallel faces `125` and `046`. The normal of `046` has the product `-1` with `1`, `2`, `5`, if it is scaled such that the product with `0`, `4`, `6` is `g`. -/
structure Flat (J c k i d f a b m g : ℝ) : Prop where
  g0 : 0 < g
  J_eq : J = g * (c + k - 1)
  i_eq : i = 1 + g * (f - d)
  a_eq : a = 1 + g * (b - m)
  e0 : d < g * b * (f - d)
  k1 : 1 < k
  kb : (1 - c) * m < k * b
  W : (1 - c) * (a * f - m) < k * (a * d - b)

section
variable (N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄)
include N

/-- `Flat` from the faces and from the wrong order of `4` and `0` at `2`. -/
theorem Nums.flat (g0 : 0 < g) (hu : u₁ = -g) (hG : G₁ = -g) (hH : g * H₄ = -1) (e0 : d < b * (i - 1)) (k1 : 1 < k) (uC₄ : 1 - b + m * G₄ < a) (t1 : t < 1)
    (w : b * J < 1 - c ∨ k * b < (1 - c) * m ∨ 0 < -J * H₁ + (1 - c) * r₁ - k ∨ 0 < -J + (1 - c) * u₁ - k * G₁) : Flat J c k i d f a b m g ∧ 0 < -J * H₁ + (1 - c) * r₁ - k := by
  have eJ : J = g * (c + k - 1) := by linear_combination J * hH - g * N.vA₄
  have ei : i = 1 + g * (f - d) := by linear_combination N.uB₁ + d * hu - f * hG
  have ea : a = 1 + g * (b - m) := by linear_combination -N.uC₁ - b * hu + m * hG
  have g1 : 0 < 1 + g := by linarith
  have b0 := N.b0
  have d0 := N.d0
  have e0' : d < g * b * (f - d) := by rw [ei] at e0; linarith
  have kb : (1 - c) * m < k * b := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := 1 + g) ?_ g1.le)
    have e : (1 + g) * (k * b - (1 - c) * m) = k * (a - (1 - b + m * G₄)) := by linear_combination -k * ea + m * N.uA₄ - m * eJ
    rw [e]; exact mul_pos N.k0 (sub_pos.2 uC₄)
  have I0 := sub_pos.2 N.vB₂
  have er : (b * i - d) * r₁ = 1 - f - i * (a - m) := by linear_combination N.vB₁ - i * N.vC₁
  have eH : (b * i - d) * H₁ = b * (1 - f) - d * (a - m) := by linear_combination b * N.vB₁ - d * N.vC₁
  have eW : (b * i - d) * (-J * H₁ + (1 - c) * r₁ - k) = (1 + g) * (k * (a * d - b) - (1 - c) * (a * f - m)) := by
    subst eJ ei ea
    linear_combination (-(g * (c + k - 1))) * eH + (1 - c) * er
  have W : 0 < -J * H₁ + (1 - c) * r₁ - k := by
    rcases w with w | w | w | w
    · exfalso
      rw [eJ] at w
      have S0 : 0 < g * (c + k - 1) := by rw [← eJ]; exact N.J0
      have c1 : 0 < 1 - c := (mul_pos b0 S0).trans w
      have q : 0 < k * d - (1 - c) * f := by
        refine pos_of_mul_pos_right (a := 1 + g) ?_ g1.le
        have e : (1 + g) * (k * d - (1 - c) * f) = (c * f + d * k) * (1 - t) := by
          have := eq_t N
          subst eJ ei
          linear_combination this
        rw [e]; exact mul_pos (add_pos (mul_pos N.c0 N.f0) (mul_pos d0 N.k0)) (sub_pos.2 t1)
      linarith [mul_pos c1 (sub_pos.2 e0'), mul_pos (mul_pos g0 b0) q, mul_pos d0 (sub_pos.2 w)]
    · exact absurd w kb.not_gt
    · exact w
    · exfalso
      rw [hu, hG, eJ] at w
      linarith
  refine ⟨⟨g0, eJ, ei, ea, e0', k1, kb, ?_⟩, W⟩
  have := mul_pos I0 W
  rw [eW] at this
  exact sub_pos.1 (pos_of_mul_pos_right this g1.le)

end

section
variable (N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄) (F : Flat J c k i d f a b m g)
include N F

theorem Flat.df : d < f := by
  have := N.d0.trans F.e0
  exact sub_pos.1 (pos_of_mul_pos_right this (mul_pos F.g0 N.b0).le)

theorem Flat.p1 : 0 < a * f - m := by
  refine pos_of_mul_pos_right (a := k * b - (1 - c) * m) ?_ (sub_pos.2 F.kb).le
  linarith [mul_pos N.k0 (mul_pos N.a0 (sub_pos.2 N.uB₂)), mul_pos N.m0 (sub_pos.2 F.W)]

/-- `126` is visible in the view from `0` to `5`, or `045` is visible in the view from `1` to `6`. -/
theorem Flat.one_of_two : 0 < H₁ - J * H₁ - c * r₁ - k ∨ 0 < -i + d + (1 - f) * G₄ := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have g1 : 0 < 1 + g := by linarith [F.g0]
  have a0 := N.a0
  have k0 := N.k0
  have er : (b * i - d) * r₁ = 1 - f - i * (a - m) := by linear_combination N.vB₁ - i * N.vC₁
  have eH : (b * i - d) * H₁ = b * (1 - f) - d * (a - m) := by linear_combination b * N.vB₁ - d * N.vC₁
  obtain ⟨q, hq⟩ : ∃ q, q = a * d - b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a * f - m := ⟨_, rfl⟩
  have p0 := F.p1 N
  have W := F.W
  have e1 : (b * i - d) * (H₁ - J * H₁ - c * r₁ - k) = (1 + g) * (q * (k - 1) + p * c - (b * f - m * d)) := by
    rw [hq, hp]
    have := F.J_eq; have := F.i_eq; have := F.a_eq
    subst J i a
    linear_combination (1 - g * (c + k - 1)) * eH - c * er
  have e2 : k * (-i + d + (1 - f) * G₄) = (1 + g) * (k * (d - 1) - (1 - c) * (f - 1)) := by
    linear_combination (1 - f) * N.uA₄ - k * F.i_eq - (1 - f) * F.J_eq
  have q1 : q * (k - 1) + p * c ≤ b * f - m * d := by
    by_contra! h
    linarith [mul_pos g1 (sub_pos.2 h), mul_nonneg (sub_pos.2 N.vB₂).le (neg_nonneg.2 h1)]
  have q2 : k * (d - 1) ≤ (1 - c) * (f - 1) := by
    by_contra! h
    linarith [mul_pos g1 (sub_pos.2 h), mul_nonneg k0.le (neg_nonneg.2 h2)]
  rw [← hq, ← hp] at W
  rw [← hp] at p0
  have T : 0 < (1 - c) * (m - a) - k * (b - a) := by
    have := mul_nonneg a0.le (sub_nonneg.2 q2)
    have e : a * ((1 - c) * (f - 1) - k * (d - 1)) = (1 - c) * (p + m - a) - k * (q + b - a) := by rw [hp, hq]; ring
    rw [e] at this
    linarith
  have r1 := mul_nonneg (mul_pos k0 a0).le (sub_nonneg.2 q1)
  have e : k * a * (b * f - m * d - (q * (k - 1) + p * c)) = k * (b * p - m * q) - k * a * (q * (k - 1) + p * c) := by rw [hp, hq]; ring
  rw [e] at r1
  linarith [mul_pos p0 T, mul_pos (show 0 < a * (k - 1) + m by linarith [mul_pos a0 (sub_pos.2 F.k1), N.m0]) (sub_pos.2 W)]

end

/-! ### Views from `4` to a point of the plane of `3`, `5`, `6` -/

/-- There is a view in which the faces at `4` are hidden, and those at the sides `01` and `23` are visible. -/
def Hidden4 (b m t G H s G₄ H₄ : ℝ) : Prop :=
  ∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧ b * α + β < 0 ∧ m * β + b * γ < 0 ∧ 0 < α + β * t + γ * G ∧ 0 < α * H + β * s + γ ∧ α + β + γ * G₄ < 0 ∧ α * H₄ + β + γ < 0

theorem hidden2_mk {h r : ℝ} (g0 : 0 < g) (hu : u₁ = -g) (hG : G₁ = -g) (h0 : 0 < h) (r0 : 0 < r) (hb : b * h < 1) (rb : b * r < m) (r1 : r < 1) (u0 : h + r * G < t) (v0 : h * H + r < s)
    (v1 : r₁ < h * H₁ + r) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ :=
  ⟨-h, 1, -r, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by rw [hu, hG]; linarith [mul_pos g0 (sub_pos.2 r1)], by linarith⟩

theorem hidden4_mk {h r : ℝ} (h0 : 0 < h) (r0 : 0 < r) (hb : b * h < 1) (rb : b * r < m) (u0 : t < h + r * G) (v0 : s < h * H + r) (u4 : h + r * G₄ < 1) (v4 : h * H₄ + r < 1) :
    Hidden4 b m t G H s G₄ H₄ :=
  ⟨h, -1, r, h0, r0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For small positive `y`. -/
theorem ev_lt {p : ℝ} (hp : 0 < p) (p' : ℝ) : ∀ᶠ y in 𝓝[>] (0 : ℝ), y * p' < p := by
  have h : Tendsto (fun y : ℝ => y * p') (𝓝[>] 0) (𝓝 (0 * p')) := ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul] at h
  exact h.eventually_lt_const hp

theorem ev_pos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := eventually_mem_nhdsWithin

/-- A view close to the direction from `4` to a point of the edge `36`. -/
theorem hidden2_low {ρ : ℝ} (g0 : 0 < g) (hu : u₁ = -g) (hG : G₁ = -g) (ρ0 : 0 ≤ ρ) (h1 : r₁ ≤ ρ) (h2 : b * ρ < m) (h3 : ρ * G < t) (h4 : ρ < s) (h5 : ρ < 1) :
    Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + |H₁| := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have K1 : 0 < K + H₁ := by rw [hK]; linarith [neg_abs_le H₁]
  obtain ⟨y, y0, y1, y2, y3, y4, y5⟩ := (ev_pos.and ((ev_lt one_pos b).and ((ev_lt (sub_pos.2 h2) (b * K)).and ((ev_lt (sub_pos.2 h3) (1 + K * G)).and
    ((ev_lt (sub_pos.2 h4) (H + K)).and (ev_lt (sub_pos.2 h5) K)))))).exists
  exact hidden2_mk g0 hu hG (h := y) (r := ρ + K * y) y0 (by linarith [mul_pos K0 y0]) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [mul_pos K1 y0])

/-- A view close to the direction from `4` to a point of the edge `35`. -/
theorem hidden2_right {h₀ : ℝ} (g0 : 0 < g) (hu : u₁ = -g) (hG : G₁ = -g) (m0 : 0 < m) (h0 : 0 ≤ h₀) (H0 : H < 0) (h1 : b * h₀ < 1) (h2 : h₀ < t) (h3 : h₀ * H = s) (h4 : r₁ < h₀ * H₁) :
    Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  obtain ⟨y, y0, y1, y2, y3, y4, y5⟩ := (ev_pos.and ((ev_lt (sub_pos.2 h1) b).and ((ev_lt m0 (b * (-H / 2))).and ((ev_lt (sub_pos.2 h2) (1 + -H / 2 * G)).and
    ((ev_lt (sub_pos.2 h4) (-(H₁ + -H / 2))).and (ev_lt one_pos (-H / 2))))))).exists
  have yH := mul_pos y0 (neg_pos.2 H0)
  exact hidden2_mk g0 hu hG (h := h₀ + y) (r := y * (-H / 2)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- A view close to the direction from `4` to the point of the edge `35` in the plane of `0`, `1`, `5`. -/
theorem hidden4_right (m0 : 0 < m) (gh : G * H < 1) (t0 : 0 < t) (t1 : t < 1) (H0 : H₄ < 0) (h1 : b * t < 1) (h2 : s ≤ t * H) : Hidden4 b m t G H s G₄ H₄ := by
  obtain ⟨ε, ε0, hε⟩ := (ev_pos.and (ev_lt (sub_pos.2 gh) (-H))).exists
  obtain ⟨z, hz⟩ : ∃ z, z = -G + ε := ⟨_, rfl⟩
  have z1 : 0 < 1 + z * H := by rw [hz]; linarith
  have z2 : 0 < z + G := by rw [hz]; linarith
  have h3 : 0 < 1 - t * H₄ := by linarith [mul_pos t0 (neg_pos.2 H0)]
  obtain ⟨y, y0, y1, y2, y3, y4, y5⟩ := (ev_pos.and ((ev_lt t0 (-z)).and ((ev_lt (sub_pos.2 h1) (b * z)).and ((ev_lt m0 b).and ((ev_lt (sub_pos.2 t1) (z + G₄)).and (ev_lt h3 (z * H₄ + 1))))))).exists
  exact hidden4_mk (h := t + y * z) (r := y) (by linarith) y0 (by linarith) (by linarith) (by linarith [mul_pos y0 z2]) (by linarith [mul_pos y0 z1]) (by linarith) (by linarith)

/-- A view close to the direction from `4` to a point of the line from `2`. -/
theorem hidden4_corner {ρ : ℝ} (ρ0 : 0 < ρ) (ρm : ρ ≤ m) (b1 : 1 < b) (u0 : b * t < 1 + ρ * G) (v0 : b * s < H + ρ) (u4 : 1 + ρ * G₄ ≤ b) (v4 : H₄ + ρ < b) (b0 : 0 < b) : Hidden4 b m t G H s G₄ H₄ := by
  obtain ⟨y, y0, y1, y2, y3, y4, y5, y6⟩ := (ev_pos.and ((ev_lt one_pos 1).and ((ev_lt ρ0 1).and ((ev_lt (sub_pos.2 u0) (1 + G)).and ((ev_lt (sub_pos.2 v0) (H + 1)).and
    ((ev_lt (sub_pos.2 v4) (-(H₄ + 1))).and (ev_lt (sub_pos.2 b1) (-(1 + G₄))))))))).exists
  have by0 := mul_pos b0 y0
  refine ⟨1 - y, -b, ρ - y, by linarith, by linarith, by linarith, by linarith [mul_nonneg b0.le (sub_nonneg.2 ρm)], by linarith, by linarith, ?_, by linarith⟩
  rcases le_or_gt G₄ 0 with h | h
  · linarith [mul_nonneg ρ0.le (neg_nonneg.2 h)]
  · linarith [mul_pos y0 h]

section
variable (N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄) (F : Flat J c k i d f a b m g)
include N F

/-- If `016` is not visible in the view from `4` to the point of `35` on the line through `5 - b 4`, then `015` is not hidden in the view from `4` to `2`. -/
theorem Flat.above (J1 : J ≤ 1) (h : b * s ≤ H) : b * t < 1 + m * G := by
  by_contra! hC
  have g0 := F.g0
  have g1 : 0 < 1 + g := by linarith
  have a0 := N.a0
  have b0 := N.b0
  have c0 := N.c0
  have k0 := N.k0
  have m0 := N.m0
  have k1 := sub_pos.2 F.k1
  have W := F.W
  have p0 := F.p1 N
  have hJ := F.J_eq
  have hi := F.i_eq
  have ha := F.a_eq
  obtain ⟨q, hq⟩ : ∃ q, q = a * d - b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a * f - m := ⟨_, rfl⟩
  have wb : b * p - m * q = a * (b * f - m * d) := by rw [hp, hq]; ring
  have ν0 : 0 < c * f + d * k := add_pos (mul_pos c0 N.f0) (mul_pos N.d0 k0)
  have μ0 : 0 < c * i + d * J := add_pos (mul_pos c0 N.i0) (mul_pos N.d0 N.J0)
  -- the two conditions
  have A1 : a * (c * (p + m) + k * (q + b)) ≤ (1 + g) * (b * p - m * q) := by
    have e1 : (c * f + d * k) * (b * t - (1 + m * G)) = (1 + g) * (b * f - m * d) - a * (c * f + d * k) := by
      have h1 := eq_t N
      have h2 : (c * f + d * k) * G = (c + d) - (c * i + d * J) := by linear_combination d * N.uA + c * N.uB
      rw [ha]
      linear_combination b * h1 - m * h2 + (-b * f + m * d) * hJ + (b * k + m * c) * hi
    have e2 := mul_nonneg a0.le (mul_nonneg ν0.le (sub_nonneg.2 hC))
    rw [e1] at e2
    rw [wb, hp, hq]
    linarith
  have A2 : (1 + g * b) * (q * (k - 1) + p * c) ≤ a * (c + g * b * (c + k - 1)) - a * m * c - g * m * (b * (k - 1) + m * c) := by
    have h1 := eq_s N
    have h2 : (c * i + d * J) * H = (c + d) - (c * f + d * k) := by linear_combination d * N.vA + c * N.vB
    have e : a * ((c * i + d * J) * (H - b * s)) = a * (c + g * b * (c + k - 1)) - a * m * c - g * m * (b * (k - 1) + m * c) - (1 + g * b) * (q * (k - 1) + p * c) := by
      rw [hp, hq]
      rw [mul_sub, h2, mul_left_comm, h1]
      subst J i a
      ring
    linarith [mul_nonneg a0.le (mul_nonneg μ0.le (sub_nonneg.2 h))]
  rw [← hq, ← hp] at W
  rw [← hp] at p0
  -- the two conditions together
  obtain ⟨S, hS⟩ : ∃ S, S = c + k - 1 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; linarith
  have gS : g * S ≤ 1 := by rw [hS, ← hJ]; exact J1
  obtain ⟨w, hw⟩ : ∃ w, w = g * b := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = g * m := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact mul_pos g0 b0
  have u0 : 0 < u := by rw [hu]; exact mul_pos g0 m0
  have ha' : a = 1 + w - u := by rw [ha, hw, hu]; ring
  obtain ⟨R, hR⟩ : ∃ R, R = k * (b - 1 + u) - (1 + g) * m * (1 - c) := ⟨_, rfl⟩
  have Z1 : a * k * (b * k + m * c) < p * R := by
    have h1 := mul_nonneg k0.le (sub_nonneg.2 A1)
    have h2 := mul_pos (show 0 < (1 + g) * m + a * k by positivity) (sub_pos.2 W)
    have e : p * R = p * (k * (1 + g) * b - a * k - (1 + g) * m * (1 - c)) := by rw [hR, ha, hu]; ring
    rw [e]
    linarith
  have R0 : 0 < R := pos_of_mul_pos_right ((show 0 < a * k * (b * k + m * c) by positivity).trans Z1) p0.le
  have Z2 : 0 < k * (q * (k - 1) + p * c) - p * S := by rw [hS]; linarith [mul_pos k1 (sub_pos.2 W)]
  obtain ⟨B, hB⟩ : ∃ B, B = a * m * c + u * (b * (k - 1) + m * c) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  rw [← hw, ← hu, ← hS] at A2
  have Z3 : 0 < g * R * (a * (c + w * S) - B) - (1 + w) * (S * a * (w * k + u * c)) := by
    refine pos_of_mul_pos_right (a := k) ?_ k0.le
    have h1 := mul_pos (show 0 < (1 + w) * S * g by positivity) (sub_pos.2 Z1)
    have h2 := mul_pos (show 0 < (1 + w) * (g * R) by positivity) Z2
    have h3 := mul_nonneg (show 0 ≤ g * R * k by positivity) (sub_nonneg.2 A2)
    have e : (1 + w) * S * g * (p * R - a * k * (b * k + m * c)) = (1 + w) * S * (p * (g * R)) - (1 + w) * S * a * k * (w * k + u * c) := by rw [hw, hu]; ring
    rw [e] at h1
    rw [hB]
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = w * (k - 1) + u * c + g * (c + w * S) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have e : S * a * (w * k + u * c) = g * R * (c + w * S) + (k - u * S) * M := by rw [hM, hR, hS, ha, hw, hu]; ring
  have key : 0 < -(u * (S * a * (w * k + u * c)) + a * ((k - u * S) * M) + g * R * B) := by
    have e' : g * R * (a * (c + w * S) - B) - (1 + w) * (S * a * (w * k + u * c)) = -(u * (S * a * (w * k + u * c)) + a * ((k - u * S) * M) + g * R * B) := by
      linear_combination (-a) * e + (S * a * (w * k + u * c)) * ha'
    rwa [e'] at Z3
  have r1 := mul_pos (mul_pos g0 R0) B0
  have wk := mul_pos w0 k0
  have uc := mul_pos u0 c0
  rcases le_or_gt (u * S) k with h' | h'
  · linarith [mul_pos u0 (mul_pos (mul_pos S0 a0) (add_pos wk uc)), mul_nonneg a0.le (mul_nonneg (sub_nonneg.2 h') M0.le)]
  · have E0 := sub_pos.2 h'
    have s1 := mul_nonneg (mul_pos (mul_pos a0 E0) w0).le (sub_nonneg.2 gS)
    have s2 := mul_pos a0 (mul_pos k0 wk)
    have s3 := mul_pos a0 (mul_pos k0 (mul_pos g0 c0))
    have s4 := mul_nonneg (mul_pos a0 uc).le (show 0 ≤ k - g * S by linarith)
    rw [hM] at key
    linarith

/-- The face `346` is visible in the view from `0` to `5`. -/
theorem Flat.one_lt_J (hu : u₁ = -g) (hG : G₁ = -g) (hH : g * H₄ = -1) (W : 0 < -J * H₁ + (1 - c) * r₁ - k) (t1 : t < 1) (r1 : r₁ < 1) (hC : ¬ Hidden2 b m t G H s u₁ G₁ H₁ r₁)
    (hE : ¬ Hidden4 b m t G H s G₄ H₄) : 1 < J := by
  by_contra! J1
  have g0 := F.g0
  have b0 := N.b0
  have c0 := N.c0
  have d0 := N.d0
  have k0 := N.k0
  have J0 := N.J0
  have fd := sub_pos.2 (F.df N)
  have ν0 : 0 < c * f + d * k := add_pos (mul_pos c0 N.f0) (mul_pos d0 k0)
  have H40 : H₄ < 0 := by
    by_contra! h
    linarith [mul_nonneg g0.le h]
  have et := eq_t N
  have t0 : 0 < t := by
    refine pos_of_mul_pos_right (a := c * f + d * k) ?_ ν0.le
    rw [et]
    linarith [mul_nonneg N.f0.le (sub_nonneg.2 J1), mul_pos k0 (mul_pos g0 fd), congrArg (k * ·) F.i_eq]
  rcases lt_or_ge 0 s with s0 | s0
  · rcases le_or_gt r₁ 0 with r0 | r0
    · exact hC (hidden2_low g0 hu hG le_rfl r0 (by linarith [N.m0]) (by linarith) s0 one_pos)
    · refine hC (hidden2_low g0 hu hG r0.le le_rfl ?_ ?_ ?_ r1)
      · have H0 : 0 < -H₁ := pos_of_mul_pos_right (a := J) (by linarith [mul_pos c0 r0, F.k1]) J0.le
        linarith [N.vC₁, N.a0]
      · refine sub_pos.1 (pos_of_mul_pos_right (a := c * f + d * k) ?_ ν0.le)
        have h2 : (c * f + d * k) * G = (c + d) - (c * i + d * J) := by linear_combination d * N.uA + c * N.uB
        have e : (c * f + d * k) * (t - r₁ * G) = ((f - d) + d * (1 - r₁)) * (1 - J) + g * (f - d) * (k + r₁ * c) := by
          linear_combination et - r₁ * h2 + (k + r₁ * c) * F.i_eq
        rw [e]
        have h3 := mul_nonneg (add_pos fd (mul_pos d0 (sub_pos.2 r1))).le (sub_nonneg.2 J1)
        have h4 := mul_pos (mul_pos g0 fd) (add_pos k0 (mul_pos r0 c0))
        linarith
      · by_contra! h
        have h1 : 0 < H - H₁ := pos_of_mul_pos_right (a := J) (by linarith [N.vA, mul_nonneg c0.le (sub_nonneg.2 h)]) J0.le
        linarith [N.vB, N.vB₁, mul_pos N.i0 h1, mul_nonneg d0.le (sub_nonneg.2 h)]
  have gh := GH1 N
  -- the views from `4` to the edge `35`
  have left : 1 ≤ b * t ∧ b * s ≤ H := by
    rcases le_or_gt s (t * H) with h | h
    · have bt : 1 ≤ b * t := by
        by_contra! bt
        exact hE (hidden4_right N.m0 gh t0 t1 H40 bt h)
      refine ⟨bt, ?_⟩
      rcases le_or_gt 0 H with H0 | H0
      · linarith [mul_nonneg b0.le (neg_nonneg.2 s0)]
      · linarith [mul_nonneg b0.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 bt) (neg_pos.2 H0).le]
    · have H0 : H < 0 := by
        by_contra! H0
        linarith [mul_nonneg t0.le H0]
      obtain ⟨h₀, hh⟩ : ∃ h₀, h₀ = s / H := ⟨_, rfl⟩
      have e : h₀ * H = s := by rw [hh, div_mul_cancel₀ _ H0.ne]
      have h0 : 0 ≤ h₀ := by rw [hh]; exact div_nonneg_of_nonpos s0 H0.le
      have ht : h₀ < t := by
        by_contra! h'
        linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 H0).le]
      have hb : 1 ≤ b * h₀ := by
        by_contra! hb
        refine hC (hidden2_right g0 hu hG N.m0 h0 H0 hb ht e ?_)
        refine sub_pos.1 (pos_of_mul_pos_right (a := d) ?_ d0.le)
        have e' : d * (h₀ * H₁ - r₁) = (i - d * h₀) * (H - H₁) := by linear_combination N.vB₁ - N.vB + d * e
        have h1 : 0 < i - d * h₀ := by
          refine pos_of_mul_pos_right (a := b) ?_ b0.le
          linarith [mul_nonneg d0.le (sub_pos.2 hb).le, N.vB₂]
        rw [e']; exact mul_pos h1 (sub_pos.2 (H₁H N))
      exact ⟨hb.trans (mul_le_mul_of_nonneg_left ht.le b0.le), by linarith [mul_nonneg (sub_nonneg.2 hb) (neg_pos.2 H0).le, congrArg (b * ·) e]⟩
  obtain ⟨bt, bs⟩ := left
  have Z := F.above N J1 bs
  have b1 : 1 < b := by linarith [mul_pos b0 (sub_pos.2 t1)]
  have v4 : ∀ ρ, ρ ≤ m → H₄ + ρ < b := fun ρ h => by
    refine sub_pos.1 (pos_of_mul_pos_right (a := g) ?_ g0.le)
    linarith [mul_nonneg g0.le (sub_nonneg.2 h), F.a_eq, N.a0]
  rcases le_or_gt (1 + m * G₄) b with h | h
  · exact hE (hidden4_corner N.m0 le_rfl b1 Z (by linarith [N.m0]) h (v4 m le_rfl) b0)
  · have G0 : 0 < G₄ := pos_of_mul_pos_right (a := m) (by linarith) N.m0.le
    have GG : 0 < G - G₄ := by
      refine pos_of_mul_pos_right (a := k) ?_ k0.le
      have e : k * (G - G₄) = c * (1 - t) := by linear_combination N.uA - N.uA₄
      rw [e]; exact mul_pos c0 (sub_pos.2 t1)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b - 1) / G₄ := ⟨_, rfl⟩
    have e : ρ * G₄ = b - 1 := by rw [hρ, div_mul_cancel₀ _ G0.ne']
    have ρ0 : 0 < ρ := by rw [hρ]; exact div_pos (sub_pos.2 b1) G0
    have ρm : ρ ≤ m := by
      by_contra! h'
      linarith [mul_pos (sub_pos.2 h') G0]
    exact hE (hidden4_corner ρ0 ρm b1 (by linarith [mul_pos ρ0 GG, mul_pos b0 (sub_pos.2 t1)]) (by linarith) (by linarith) (v4 ρ ρm) b0)

end

end MinimalityExtra.FiveWrongOrders
