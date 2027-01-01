module

public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# A tetrahedron with three caps: the view through the third cap, at the level of the second

The hub is `0`, the base is `123` with the edge vectors `l`, `m`, `w` from the hub, `M = x 6 - x 0`, `W = x 4 - x 0`.

* `level_at_M`: If `W` is above `3` and below `4` in the direction `M - 3` resp. `4 - 6`, that is `0 < W · (M - w)` and `0 < W · (W - M)`, then the solid is locally
  Rupert. The view is next to `W`; the outline is `6 1 4 2 5 3`, and the line at the level of `6` is used.
* `of_level_M`: If `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` fails, then `0 < W · (M - w)` is enough.
* `of_shortTest`: A comparison of two scalar products that gives `0 < W · (M - w)`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront
open Minimality.FourViews Minimality.OneCloseOuterFace Minimality.ViewsAlongAHubFace Minimality.NextToAHubEdge Minimality.CapNotBeyondTheMiddleCorner

namespace Minimality.CapLevelAtTheOtherCap

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

/-- The bounds that follow from a determinant which is not positive. Here `a = J / I` and `E` is the determinant. -/
theorem bounds {d β u lam τ a Z B Y A C : ℝ} (d1 : 1 ≤ d) (uβ : u < β) (β1 : β < 1) (lam0 : 0 < lam) (lamu : lam < u) (τ0 : 0 < τ) (τ1 : τ < 1) (Z0 : 0 < Z) (hBu : B ≤ u)
    (hLy : β * Y - A ≤ β - lam) (hLyz : β - lam - (1 - τ) * ((β - lam) * B - (β * A - C)) ≤ β * Y - A)
    (hpd : (β - B) ^ 2 < Z * (β * (β * Y - A) - (β * A - C)))
    (h7a : 0 ≤ (β - lam) * (Z - (1 - d * lam) - d * B) - (β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C)))
    (h7b : Z - (1 - d * lam) - d * B + (β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C)) ≤ 0)
    (E : Z * (a * (β * Y - A) + (β * A - C)) ≤ (β - B) * (a + B)) :
    d * (lam + a) ≤ 1 ∧ d * (a + B) ≤ Z ∧ Z ≤ (1 - d * lam) + d * B + (1 - d * (lam + a)) * (β - lam) := by
  obtain ⟨n, hn⟩ : ∃ n, n = β - lam := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = β - B := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = β * Y - A := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = β * A - C := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Z - (1 - d * lam) - d * B := ⟨_, rfl⟩
  have eB : B = β - p := by linarith only [hp]
  rw [← hn, ← hδ, ← hε] at hLyz
  rw [← hn, ← hδ] at hLy
  rw [← hδ, ← hε, ← hp] at hpd E
  rw [← hn, ← hδ, ← hε, ← hp, ← hX] at h7a
  rw [← hδ, ← hε, ← hp, ← hX] at h7b
  have n0 : 0 < n := by linarith only [hn, lamu, uβ]
  have p0 : 0 < p := by linarith only [hp, hBu, uβ]
  have d0 : 0 < d := zero_lt_one.trans_le d1
  -- `L · r ≤ 0`
  have η0 : 0 < 1 - τ := sub_pos.2 τ1
  have Lz : 0 ≤ n * B - ε := by
    have : 0 ≤ (1 - τ) * (n * B - ε) := by linarith only [hLy, hLyz]
    exact nonneg_of_mul_nonneg_right this η0
  have np : n * p ≤ β * δ - ε := by
    have β0 : 0 < β := by linarith only [n0, hn, lam0]
    have h1 : β * (n - δ) ≤ β * ((1 - τ) * (n * B - ε)) := mul_le_mul_of_nonneg_left (by linarith only [hLyz]) β0.le
    have h2 : β * (1 - τ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right β1.le η0.le
      linarith only [this, τ0]
    have h3 := mul_le_mul_of_nonneg_right h2 Lz
    rw [eB] at h1 h3
    linear_combination h1 + h3
  have pZ : p ≤ n * Z := by
    have e : n * X - (p - (1 - d * lam) * δ - d * ε) = n * Z - p + d * (n * p - (β * δ - ε)) - (1 + d * n) * (n - δ) := by
      rw [hX, eB, hn]; ring
    have h1 : d * (n * p - (β * δ - ε)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos d0.le (by linarith only [np])
    have h2 : 0 ≤ (1 + d * n) * (n - δ) := mul_nonneg (by linarith only [mul_pos d0 n0]) (sub_nonneg.2 hLy)
    linarith only [h7a, e, h1, h2]
  have pZ' : p < n * Z := by
    refine lt_of_le_of_ne pZ fun eq => ?_
    have e : n * X - (p - (1 - d * lam) * δ - d * ε) = n * Z - p + d * (n * p - (β * δ - ε)) - (1 + d * n) * (n - δ) := by
      rw [hX, eB, hn]; ring
    have h1 : d * (n * p - (β * δ - ε)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos d0.le (by linarith only [np])
    have h2 : 0 ≤ (1 + d * n) * (n - δ) := mul_nonneg (by linarith only [mul_pos d0 n0]) (sub_nonneg.2 hLy)
    have h3 : d * (n * p - (β * δ - ε)) = 0 := by linarith only [h7a, e, h1, h2, eq]
    have h4 : (1 + d * n) * (n - δ) = 0 := by linarith only [h7a, e, h1, h2, eq]
    have r : β * δ - ε = n * p := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h d0.ne'
      · linarith only [h]
    have k : p ^ 2 = Z * (n * p) := by rw [sq]; linear_combination p * eq
    rw [r] at hpd
    exact hpd.ne k
  obtain ⟨t, ht⟩ : ∃ t, t = p / Z := ⟨_, rfl⟩
  have htZ : t * Z = p := by rw [ht, div_mul_cancel₀ _ Z0.ne']
  have t0 : 0 < t := by rw [ht]; exact div_pos p0 Z0
  have tn : t < n := by rw [ht, div_lt_iff₀ Z0]; exact pZ'
  have G : p - (1 - d * lam) * δ - d * ε - t * X = d * (β * δ - ε - p * t) - (1 + d * n) * (δ - t) := by
    rw [hX, eB, hn]; linear_combination (-1 : ℝ) * htZ
  have G0 : p - (1 - d * lam) * δ - d * ε - t * X ≤ 0 := by
    rcases le_total X 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 tn.le) h
      linarith only [this, h7a]
    · have := mul_nonneg (add_nonneg zero_le_one t0.le) h
      linarith only [this, h7b]
  have rr : 0 < β * δ - ε - p * t := by
    have e : p * p = (p * t) * Z := by linear_combination (-p) * htZ
    have : (p * t) * Z < (β * δ - ε) * Z := by rw [← e]; linarith only [hpd, sq p]
    linarith only [lt_of_mul_lt_mul_right this Z0.le]
  have tδ : t < δ := by
    have h1 := mul_pos d0 rr
    have h2 : 0 < (1 + d * n) * (δ - t) := by linarith only [G, G0, h1]
    linarith only [pos_of_mul_pos_right h2 (by linarith only [mul_pos d0 n0])]
  have Et : 0 ≤ (a + B) * t - a * δ - ε := by
    have : (a * δ + ε) * Z ≤ ((a + B) * t) * Z := by
      have e : ((a + B) * t) * Z = p * (a + B) := by linear_combination (a + B) * htZ
      rw [e]; linarith only [E]
    linarith only [le_of_mul_le_mul_right this Z0]
  have G' : p - (1 - d * lam) * δ - d * ε - t * X = -(1 - d * (lam + a)) * (δ - t) + d * ((a + B) * t - a * δ - ε) := by
    rw [hX]; linear_combination (-1 : ℝ) * htZ
  have dE := mul_nonneg d0.le Et
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - d * (lam + a) := ⟨_, rfl⟩
  rw [← hΔ] at G'
  have Δ0 : 0 ≤ Δ := by
    have : 0 ≤ Δ * (δ - t) := by linarith only [G0, G', dE]
    exact nonneg_of_mul_nonneg_left this (sub_pos.2 tδ)
  have low : -Δ ≤ X := by
    have h1 : -(Δ * (n - t)) ≤ (n - t) * X := by
      have h2 := mul_le_mul_of_nonneg_left (show δ - t ≤ n - t by linarith only [hLy]) Δ0
      linarith only [h2, G', dE, h7a]
    have : (-Δ) * (n - t) ≤ X * (n - t) := by linarith only [h1]
    exact le_of_mul_le_mul_right this (sub_pos.2 tn)
  have high : X ≤ Δ * n := by
    have h1 : (1 + t) * X ≤ Δ * (δ - t) := by linarith only [G', dE, h7b]
    have h2 : Δ * (δ - t) ≤ Δ * (n * (1 + t)) := by
      refine mul_le_mul_of_nonneg_left ?_ Δ0
      linarith only [hLy, mul_pos n0 t0, t0]
    have : X * (1 + t) ≤ (Δ * n) * (1 + t) := by linarith only [h1, h2]
    exact le_of_mul_le_mul_right this (by linarith only [t0])
  refine ⟨by linarith only [hΔ, Δ0], ?_, ?_⟩
  · linarith only [low, hΔ, hX]
  · rw [← hn, ← hΔ]; linarith only [high, hX]

/-- `W · W > W · M`, for the scalar products. `N`, `P`, `T` are the products of the direction of `W` with `w`, `m - w`, `l - w`,
and `R` is any bound of `N` with `b < 1 + R` and two bounds of `σ R - τ`. -/
theorem above_M {b c I J u τ σ β N P T R : ℝ} (u0 : 0 < u) (uβ : u < β) (β1 : β < 1) (τ0 : 0 < τ) (τ1 : τ < 1) (hσ : σ = 1 - u * (1 - τ)) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hI : c < I) (hJ : c < J * τ) (N0 : 0 < N) (hTP : T ≤ P) (hPT : β * P ≤ T) (P0 : 0 < P) (xP : 1 < u * ((I + J - c) / c) * P)
    (hNR : N < R) (hbR : b < 1 + R) (h1 : σ * R - τ ≤ 1) (h2 : σ * R - τ ≤ u / τ) :
    0 < ((1 - c + I + J) - (1 - b + b / u + b * τ)) * N + ((1 - b + b / u + b * τ) * J + b * (1 - c + I + J)) * P +
      ((1 - b + b / u + b * τ) * I - b / u * (1 - c + I + J)) * T := by
  obtain ⟨DW, hDW⟩ : ∃ D, D = 1 - c + I + J := ⟨_, rfl⟩
  obtain ⟨DM, hDM⟩ : ∃ D, D = 1 - b + b / u + b * τ := ⟨_, rfl⟩
  rw [← hDW, ← hDM]
  by_contra hE
  rw [not_lt] at hE
  obtain ⟨X, hX⟩ : ∃ X, X = (I + J - c) / c := ⟨_, rfl⟩
  rw [← hX] at xP
  have c0 : 0 < c := zero_lt_one.trans_le hc
  have J0 : 0 < J := pos_of_mul_pos_left (c0.trans hJ) τ0.le
  have J1 : 1 < J := by
    have := mul_le_mul_of_nonneg_left τ1.le J0.le
    linarith only [this, hJ, hc]
  have eX : c * X = I + J - c := by rw [hX, mul_div_cancel₀ _ c0.ne']
  have Xτ : 1 < X * τ := by
    have h1 : c * 1 < c * (X * τ) := by
      have e : c * (X * τ) = J * τ + (I - c) * τ := by linear_combination τ * eX
      have := mul_pos (sub_pos.2 hI) τ0
      linarith only [e, this, hJ]
    exact lt_of_mul_lt_mul_left h1 c0.le
  have X0 : 0 < X := pos_of_mul_pos_left (zero_lt_one.trans Xτ) τ0.le
  have σ0 : 0 < σ := by linarith only [hσ, mul_pos u0 τ0, uβ, β1]
  have eW : DW = 1 + c * X := by rw [hDW, eX]; ring
  have eM : DM = 1 + b * σ / u := by rw [hDM, hσ]; field_simp; ring
  have DW0 : 0 < DW := by rw [eW]; linarith only [mul_pos c0 X0]
  have DM0 : 0 < DM := by
    rw [eM]; have := div_pos (mul_pos (zero_lt_one.trans_le hb) σ0) u0; linarith only [this]
  have sum : DM * J + b * DW + (DM * I - b / u * DW) = DW * (1 + b * τ) + DM * (c - 1) := by
    rw [hDW, hDM]; ring
  have Xc : 0 < DM * J + b * DW := add_pos (mul_pos DM0 J0) (mul_pos (zero_lt_one.trans_le hb) DW0)
  have S0 : DW * (1 + b * τ) ≤ DM * J + b * DW + (DM * I - b / u * DW) := by
    rw [sum]; linarith only [mul_nonneg DM0.le (sub_nonneg.2 hc)]
  have hbτ : 0 < 1 + b * τ := by linarith only [mul_pos (zero_lt_one.trans_le hb) τ0]
  have S00 : 0 < DW * (1 + b * τ) := mul_pos DW0 hbτ
  -- the two terms without `N`
  have neg : DM * I - b / u * DW < 0 → DW * (1 + b * τ) * P ≤ (DM * J + b * DW) * P + (DM * I - b / u * DW) * T := fun h => by
    have h1 := mul_le_mul_of_nonpos_left hTP h.le
    have h2 := mul_le_mul_of_nonneg_right S0 P0.le
    linarith only [h1, h2]
  have T0 : 0 ≤ T := le_trans (mul_nonneg (u0.trans uβ).le P0.le) hPT
  have pos : 0 < (DM * J + b * DW) * P + (DM * I - b / u * DW) * T := by
    rcases lt_or_ge (DM * I - b / u * DW) 0 with h | h
    · exact (mul_pos S00 P0).trans_le (neg h)
    · exact add_pos_of_pos_of_nonneg (mul_pos Xc P0) (mul_nonneg h T0)
  have MW : DW < DM := by
    have : 0 < (DM - DW) * N := by linarith only [pos, hE]
    linarith only [pos_of_mul_pos_left this N0.le]
  have low : DW * (1 + b * τ) * P ≤ (DM - DW) * N := by
    have : DW * (1 + b * τ) * P ≤ (DM * J + b * DW) * P + (DM * I - b / u * DW) * T := by
      rcases lt_or_ge (DM * I - b / u * DW) 0 with h | h
      · exact neg h
      · have h1 : DW * (1 + b * τ) ≤ DM * J + b * DW := by
          have k1 := mul_le_mul_of_nonneg_left J1.le DM0.le
          have k2 : b * τ ≤ b := by linarith only [mul_le_mul_of_nonneg_left τ1.le (zero_le_one.trans hb)]
          have k3 := mul_le_mul_of_nonneg_left k2 DW0.le
          linarith only [k1, k3, MW]
        have h2 := mul_le_mul_of_nonneg_right h1 P0.le
        linarith only [h2, mul_nonneg h T0]
    linarith only [this, hE]
  have eDD : DM - DW = b * σ / u - c * X := by rw [eM, eW]; ring
  rw [eDD] at low
  have k0 : 0 < b * σ / u - c * X := by rw [← eDD]; exact sub_pos.2 MW
  have k1 : DW * (1 + b * τ) * P < (b * σ / u - c * X) * R := low.trans_lt (mul_lt_mul_of_pos_left hNR k0)
  have R0 : 0 < R := N0.trans hNR
  have k2 : c * (1 + b * τ) / u < DW * (1 + b * τ) * P := by
    have h1 : c * X * P ≤ DW * P := mul_le_mul_of_nonneg_right (by rw [eW]; linarith only []) P0.le
    have h2 : c / u < c * X * P := by
      rw [div_lt_iff₀ u0]
      have := mul_lt_mul_of_pos_left xP c0
      linarith only [this]
    have h3 := mul_lt_mul_of_pos_right (h2.trans_le h1) hbτ
    have e : c * (1 + b * τ) / u = c / u * (1 + b * τ) := by ring
    rw [e]; linarith only [h3]
  have k3 : c * (1 + b * τ) < (b * σ - c * X * u) * R := by
    have := (div_lt_iff₀ u0).1 (k2.trans k1)
    have e : (b * σ / u - c * X) * R * u = (b * σ - c * X * u) * R := by field_simp
    rwa [e] at this
  have k4 : 1 + b * τ < (b * σ - u / τ) * R := by
    have h1 : u / τ ≤ c * X * u := by
      rw [div_le_iff₀ τ0]
      have h2 : 1 ≤ c * (X * τ) := one_le_mul_of_one_le_of_one_le hc Xτ.le
      have := mul_le_mul_of_nonneg_left h2 u0.le
      linarith only [this]
    have h3 := mul_le_mul_of_nonneg_right (show b * σ - c * X * u ≤ b * σ - u / τ by linarith only [h1]) R0.le
    have h4 := mul_le_mul_of_nonneg_right hc hbτ.le
    linarith only [h3, h4, k3]
  have k5 : 1 + R * u / τ < b * (σ * R - τ) := by
    have e : (b * σ - u / τ) * R = b * σ * R - R * u / τ := by ring
    rw [e] at k4
    linarith only [k4]
  have b0 : 0 < b := zero_lt_one.trans_le hb
  rcases le_or_gt (σ * R - τ) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos b0.le h
    have := div_pos (mul_pos R0 u0) τ0
    linarith only [k5, this, ‹b * (σ * R - τ) ≤ 0›]
  · have h3 := mul_lt_mul_of_pos_right hbR h
    have h4 := mul_le_mul_of_nonneg_left h2 R0.le
    have e : R * (u / τ) = R * u / τ := by ring
    linarith only [h3, h4, e, h1, k5]

/-- The two bounds of `σ R - τ` for `R = u + u / σ`. -/
theorem room_at_the_end {u τ σ : ℝ} (u0 : 0 < u) (u1 : u < 1) (τ0 : 0 < τ) (τ1 : τ < 1) (hσ : σ = 1 - u * (1 - τ)) :
    σ * (u + u / σ) - τ ≤ 1 ∧ σ * (u + u / σ) - τ ≤ u / τ := by
  have σ0 : 0 < σ := by linarith only [hσ, mul_pos u0 τ0, u1]
  have eR : σ * (u + u / σ) = u * σ + u := by field_simp
  have h1 : σ * (u + u / σ) - τ < 1 := by
    have e : σ * (u + u / σ) - τ = 1 - (1 - u) ^ 2 - τ * (1 - u ^ 2) := by rw [eR, hσ]; ring
    have := mul_pos τ0 (show 0 < 1 - u ^ 2 by nlinarith only [u0, u1])
    linarith only [e, this, sq_nonneg (1 - u)]
  refine ⟨h1.le, ?_⟩
  rcases le_or_gt τ u with h | h
  · exact h1.le.trans ((one_le_div τ0).2 h)
  · have h3 : σ < 1 := by linarith only [hσ, mul_pos u0 (sub_pos.2 τ1)]
    have h4 := mul_lt_mul_of_pos_left h3 u0
    have h5 : u ≤ u / τ := by rw [le_div_iff₀ τ0]; exact mul_le_of_le_one_right u0.le τ1.le
    linarith only [eR, h4, h, h5]

/-- What both theorems use: the common rows and the bounds from the determinant. -/
theorem shape_of_not (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2)
    (hc : 1 ≤ d 3) (d11 : 1 < d 1) {l m w : ℝ³} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) :
    ∃ r U : ℝ³, ∃ β u τ lam V Z B Y A C : ℝ, CommonRows x d b l m w r U β u τ lam V Z B Y A C ∧
      d 1 * (lam + b 3 2 / b 3 1) ≤ 1 ∧ d 1 * (b 3 2 / b 3 1 + B) ≤ Z ∧ Z ≤ (1 - d 1 * lam) + d 1 * B + (1 - d 1 * (lam + b 3 2 / b 3 1)) * (β - lam) ∧
      Z * (b 3 2 / b 3 1 * (β * Y - A) + (β * A - C)) ≤ (β - B) * (b 3 2 / b 3 1 + B) := by
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R⟩ := rows_of_not hS F hN h12 h13 h23 hb d11 hl hm hw
  have I0 := F.T.ck.b0
  -- the determinant
  have K : ¬ 0 < Z * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) - (β - B) * (b 3 2 + b 3 1 * B) := fun K => by
    refine hN (of_determinant hS F h12 h13 h23 hb hc d11 ?_)
    have ey : x 3 - x 2 = w - m := by rw [hw, hm]; abel
    have ez : x 3 - x 1 = w - l := by rw [hw, hl]; abel
    have wn : ⟪w, b 3 2 • (w - m) + b 3 1 • (w - l)⟫ = V * (b 3 2 + b 3 1 * B) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (w - m) w, real_inner_comm (w - l) w, R.yw, R.zw]; ring
    have rn : ⟪r, b 3 2 • (w - m) + b 3 1 • (w - l)⟫ = V * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (w - m) r, real_inner_comm (w - l) r, R.yr, R.zr]; ring
    rw [← hw, ey, ez, ← R.hβ, ← R.hr, R.wr, wn, R.pZ, rn]
    have := mul_pos (pow_pos R.V0 2) K
    linear_combination this
  have E : Z * (b 3 2 / b 3 1 * (β * Y - A) + (β * A - C)) ≤ (β - B) * (b 3 2 / b 3 1 + B) := by
    refine le_of_mul_le_mul_left ?_ I0
    have e : b 3 1 * (b 3 2 / b 3 1) = b 3 2 := mul_div_cancel₀ _ I0.ne'
    have e1 : b 3 1 * (Z * (b 3 2 / b 3 1 * (β * Y - A) + (β * A - C))) = Z * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) := by
      linear_combination Z * (β * Y - A) * e
    have e2 : b 3 1 * ((β - B) * (b 3 2 / b 3 1 + B)) = (β - B) * (b 3 2 + b 3 1 * B) := by linear_combination (β - B) * e
    rw [e1, e2]; linarith only [not_lt.1 K]
  obtain ⟨k1, k2, k3⟩ := bounds d11.le R.uβ R.β1 R.lam0 R.lamu R.τ0 R.τ1 R.Z0 R.hBu R.hLy R.hLyz R.hpd R.h7a R.h7b E
  exact ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R, k1, k2, k3, E⟩

/-- The direction of `W`, scaled so that the coefficient of `w - l` is `-1 / s`: Its products with `w`, `m - w`, `l - w`, and the facts about them. -/
theorem direction {l m w r U : ℝ³} {β u τ lam V Z B Y A C a κ s : ℝ} (R : CommonRows x d b l m w r U β u τ lam V Z B Y A C) (s0 : s ≠ 0) (es : s = 1 + a - κ) :
    ∀ v : ℝ³, v = (1 / s) • l + (a / s) • m + (-(κ / s)) • w →
      ⟪v, w⟫ = V * (Z - (a + B) / s) ∧ ⟪v, m - w⟫ = V * ((a * Y + A) / s - 1) ∧ ⟪v, l - w⟫ = V * ((a * A + C) / s - B) := by
  intro v hv
  have eκ : κ = 1 + a - s := by linarith only [es]
  have c1 : ⟪m, l⟫ = ⟪l, m⟫ := real_inner_comm _ _
  have c2 : ⟪w, l⟫ = ⟪l, w⟫ := real_inner_comm _ _
  have c3 : ⟪w, m⟫ = ⟪m, w⟫ := real_inner_comm _ _
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [hv, inner_add_left, inner_sub_right, real_inner_smul_left, c1, c2, c3, R.pZ, R.pmw, R.plw, R.pmm, R.pll, R.plm]
    rw [eκ]; field_simp; ring

/-- The facts at the view `W`: `v` is the direction of `W`, scaled, `a = J / I`, `κ = c / I`, `s = 1 + a - κ`. -/
structure AtW (x : Fin 7 → ℝ³) (w m l v : ℝ³) (β u V N P T a κ s : ℝ) : Prop where
  s1 : 1 < s
  κ0 : 0 < κ
  κa : κ < a
  κ1 : κ < 1
  vw : ⟪v, w⟫ = V * N
  vm : ⟪v, m - w⟫ = V * P
  vl : ⟪v, l - w⟫ = V * T
  N0 : 0 < N
  P0 : 0 < P
  TP : T ≤ P
  PT : β * P ≤ T
  xP : κ < u * s * P
  W : ∃ k : ℝ, 0 < k ∧ x 4 - x 0 = k • v

theorem at_W (F : Frame x d b e f g) (d11 : 1 < d 1) {l m w r U v : ℝ³} {β u τ lam V Z B Y A C a κ s : ℝ} (R : CommonRows x d b l m w r U β u τ lam V Z B Y A C)
    (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) (ha : a = b 3 2 / b 3 1) (hκ : κ = d 3 / b 3 1) (es : s = 1 + a - κ)
    (k2 : d 1 * (a + B) ≤ Z) (hv : v = dir x (1 / s) (a / s) (-(κ / s))) :
    AtW x w m l v β u V (Z - (a + B) / s) ((a * Y + A) / s - 1) ((a * A + C) / s - B) a κ s := by
  have d30 := F.T.ck.d0
  have I0 := F.T.ck.b0
  have J0 := F.T.ck.b1
  have D3 : 0 < D d b 3 1 2 := F.T.ck.D0
  have eJ : b 3 2 = a * b 3 1 := by rw [ha, div_mul_cancel₀ _ I0.ne']
  have ec : d 3 = κ * b 3 1 := by rw [hκ, div_mul_cancel₀ _ I0.ne']
  have a0 : 0 < a := by rw [ha]; exact div_pos J0 I0
  have κ0 : 0 < κ := by rw [hκ]; exact div_pos d30 I0
  have κτ : κ < τ * a := by
    refine lt_of_mul_lt_mul_right (a := b 3 1) ?_ I0.le
    have e : τ * a * b 3 1 = b 3 2 * τ := by rw [eJ]; ring
    rw [← ec, e]; exact R.hJτ
  have κa : κ < a := κτ.trans (by have := mul_lt_mul_of_pos_right R.τ1 a0; linarith only [this])
  have κ1 : κ < 1 := by linarith only [R.lamI, R.lam0, hκ]
  have s1 : 1 < s := by linarith only [es, κa]
  have s0 : 0 < s := zero_lt_one.trans s1
  obtain ⟨n1, n2, n3⟩ := direction (a := a) (κ := κ) R s0.ne' es v (by rw [hv, dir, hl, hm, hw])
  have N0 : 0 < Z - (a + B) / s := by
    have h1 : (a + B) / s < a + B := div_lt_self (add_pos a0 R.B0) s1
    have h2 := mul_le_mul_of_nonneg_right d11.le (add_pos a0 R.B0).le
    linarith only [h1, h2, k2]
  have W : ∃ k : ℝ, 0 < k ∧ x 4 - x 0 = k • v := by
    refine ⟨b 3 1 * s / D d b 3 1 2, div_pos (mul_pos I0 s0) D3, ?_⟩
    have eW : D d b 3 1 2 • (x 4 - x 0) = (b 3 1 * s) • v := by
      rw [F.T.ck.eq, hv, dir, ec, eJ]
      match_scalars <;> field_simp
      ring
    rw [div_eq_inv_mul, mul_smul, ← eW, inv_smul_smul₀ D3.ne']
  have Y1 : 1 < u * Y := R.A1.trans_le (by linarith only [R.hq])
  have u1 : u < 1 := R.uβ.trans R.β1
  have Y0 : 0 < Y := pos_of_mul_pos_right (zero_lt_one.trans Y1) R.u0.le
  have P0 : 0 < (a * Y + A) / s - 1 := by
    have h1 : a < a * (u * Y) := by
      have := mul_lt_mul_of_pos_left Y1 a0
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right u1.le Y0.le
    have h3 := mul_le_mul_of_nonneg_left h2 a0.le
    rw [sub_pos, one_lt_div s0]
    linarith only [h1, h3, R.A1, es, κ0]
  obtain ⟨k, k0, ek⟩ := W
  have nonneg : ∀ z : ℝ³, 0 ≤ ⟪x 4 - x 0, z⟫ → 0 ≤ ⟪v, z⟫ := fun z h => by
    rw [ek, real_inner_smul_left] at h
    exact nonneg_of_mul_nonneg_right h k0
  have PT : β * ((a * Y + A) / s - 1) ≤ (a * A + C) / s - B := by
    have h := nonneg _ R.Wr
    have er : r = (l - w) - β • (m - w) := by rw [R.hr]; module
    rw [er, inner_sub_right, real_inner_smul_right, n2, n3] at h
    have : 0 ≤ V * ((a * A + C) / s - B - β * ((a * Y + A) / s - 1)) := by linear_combination h
    linarith only [nonneg_of_mul_nonneg_right this R.V0]
  have TP : (a * A + C) / s - B ≤ (a * Y + A) / s - 1 := by
    have h := nonneg _ R.Wzy
    have e : x 2 - x 1 = (m - w) - (l - w) := by rw [hm, hl]; abel
    rw [e, inner_sub_right, n2, n3] at h
    have : 0 ≤ V * ((a * Y + A) / s - 1 - ((a * A + C) / s - B)) := by linear_combination h
    linarith only [nonneg_of_mul_nonneg_right this R.V0]
  have xP : κ < u * s * ((a * Y + A) / s - 1) := by
    have e : u * s * ((a * Y + A) / s - 1) = a * (u * Y) + u * A - u * s := by field_simp
    have h1 := mul_lt_mul_of_pos_left Y1 a0
    have h2 := mul_lt_mul_of_pos_left R.A1 R.u0
    have h3 := mul_le_mul_of_nonneg_right κa.le (sub_nonneg.2 u1.le)
    rw [e, es]; linarith only [h1, h2, h3]
  exact ⟨s1, κ0, κa, κ1, n1, n2, n3, N0, P0, TP, PT, xP, k, k0, ek⟩

/-- **The level of the second cap.** The view is `W`, tilted a little. -/
theorem level_at_M (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hWM : 0 < ⟪x 4 - x 0, x 4 - x 6⟫) (hMw : 0 < ⟪x 4 - x 0, x 6 - x 3⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R, k1, k2, -, -⟩ := shape_of_not hS F hN h12 h13 h23 hb hc d11 hl hm hw
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have d30 := F.T.ck.d0
  have B12 := F.T.ci.b0
  have B13 := F.T.ci.b1
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have I0 := F.T.ck.b0
  have J0 := F.T.ck.b1
  have D1 : 0 < D d b 1 2 3 := F.T.ci.D0
  have D2 : 0 < D d b 2 1 3 := F.T.cj.D0
  -- the numbers of the direction
  obtain ⟨a, ha⟩ : ∃ a, a = b 3 2 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = d 3 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = 1 + a - κ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = 1 - lam := ⟨_, rfl⟩
  rw [← ha] at k1 k2
  obtain ⟨v0, hv0⟩ : ∃ v, v = dir x (1 / s) (a / s) (-(κ / s)) := ⟨_, rfl⟩
  have H := at_W F d11 R hl hm hw ha hκ es k2 hv0
  obtain ⟨N, hNN⟩ : ∃ N, N = Z - (a + B) / s := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = (a * Y + A) / s - 1 := ⟨_, rfl⟩
  obtain ⟨T, hTT⟩ : ∃ T, T = (a * A + C) / s - B := ⟨_, rfl⟩
  rw [← hNN, ← hPP, ← hTT] at H
  have s1 := H.s1
  have s0 : 0 < s := zero_lt_one.trans s1
  have κ0 := H.κ0
  have κa := H.κa
  have a0 : 0 < a := κ0.trans κa
  have eJ : b 3 2 = a * b 3 1 := by rw [ha, div_mul_cancel₀ _ I0.ne']
  have ec : d 3 = κ * b 3 1 := by rw [hκ, div_mul_cancel₀ _ I0.ne']
  have α0 : α < 1 := by linarith only [hα, R.lam0]
  have κα : κ < α := by linarith only [hα, R.lamI, hκ]
  have e13 : b 1 3 = α * d 1 := by rw [hα]; exact R.eα
  have sdl : s * (d 1 * lam) < 1 - κ := by
    have h1 : d 1 * lam ≤ 1 - a := by
      have := mul_le_mul_of_nonneg_right d11.le a0.le
      linarith only [this, k1]
    have h2 := mul_le_mul_of_nonneg_left h1 s0.le
    have h3 := mul_pos a0 (sub_pos.2 κa)
    have e : s * (1 - a) = 1 - κ - a * (a - κ) := by rw [es]; ring
    linarith only [h2, h3, e]
  have ds0 : 0 < d 1 * s - 1 := sub_pos.2 (one_lt_mul_of_lt_of_le d11 s1.le)
  -- the screen function
  obtain ⟨h0, hh0⟩ : ∃ h, h = d 1 * (α - κ) / (d 1 * s - 1) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ z, z = (d 1 * s * α - κ) / (d 1 * s - 1) := ⟨_, rfl⟩
  have eh : h0 * (d 1 * s - 1) = d 1 * (α - κ) := by rw [hh0, div_mul_cancel₀ _ ds0.ne']
  have ez : ζ * (d 1 * s - 1) = d 1 * s * α - κ := by rw [hζ, div_mul_cancel₀ _ ds0.ne']
  have hz : h0 = d 1 * ζ - d 1 * α := by
    refine mul_right_cancel₀ ds0.ne' ?_
    linear_combination eh - d 1 * ez
  have h00 : 0 < h0 := by rw [hh0]; exact div_pos (mul_pos d10 (sub_pos.2 κα)) ds0
  have ζ1 : 1 < ζ := by
    rw [hζ, one_lt_div ds0]
    have e : d 1 * s * α = d 1 * s - s * (d 1 * lam) := by rw [hα]; ring
    linarith only [e, sdl]
  have gl0 : 0 < ζ - h0 := by
    have e : (ζ - h0) * (d 1 * s - 1) = d 1 * α * (a - κ) + (d 1 - 1) * κ := by
      rw [sub_mul, ez, eh, es]; ring
    have h1 : 0 < d 1 * α * (a - κ) := mul_pos (mul_pos d10 (κ0.trans κα)) (sub_pos.2 κa)
    have h2 := mul_pos (sub_pos.2 d11) κ0
    exact pos_of_mul_pos_left (by rw [e]; linarith only [h1, h2]) ds0.le
  obtain ⟨G, hG⟩ : ∃ G : ℝ³, G = (ζ - h0) • e + (-h0) • f + (1 - h0) • g := ⟨_, rfl⟩
  have Gd : ∀ p q t : ℝ, ⟪G, dir x p q t⟫ = p * (ζ - h0) + q * (-h0) + t * (1 - h0) := fun p q t => by
    obtain ⟨c1, c2, c3⟩ := dir_coords F p q t
    simp only [hG, inner_add_left, real_inner_smul_left, c1, c2, c3]; ring
  have Gl : ⟪G, x 1 - x 0⟫ = ζ - h0 := by
    have := Gd 1 0 0
    simpa [dir] using this
  have Gm : ⟪G, x 2 - x 0⟫ = -h0 := by
    have := Gd 0 1 0
    simpa [dir] using this
  have Gw : ⟪G, x 3 - x 0⟫ = 1 - h0 := by
    have := Gd 0 0 1
    simpa [dir] using this
  have gL : ⟪G, x 5 - x 0⟫ = -h0 := by
    refine mul_left_cancel₀ D1.ne' ?_
    rw [← real_inner_smul_right, F.T.ci.eq]
    simp only [inner_add_right, real_inner_smul_right, Gl, Gm, Gw]
    rw [show D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 from rfl, e13]
    linear_combination hz
  have eDM : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  have eb21 : b 2 1 = d 2 / u := by rw [R.eb, mul_div_cancel_left₀ _ R.u0.ne']
  have GM : D d b 2 1 3 * (⟪G, x 6 - x 0⟫ + h0) = (d 2 / u + d 1) * ζ - d 1 * α + d 2 * τ := by
    rw [mul_add, ← real_inner_smul_right, F.T.cj.eq]
    simp only [inner_add_right, real_inner_smul_right, Gl, Gm, Gw]
    rw [eDM, R.eτ, ← eb21]
    linear_combination hz
  have D2' : D d b 2 1 3 = 1 - d 2 + d 2 / u + d 2 * τ := by rw [eDM, eb21, R.eτ]; ring
  have d2u : 0 < d 2 / u := div_pos d20 R.u0
  have dl : 0 < d 1 * lam := mul_pos d10 R.lam0
  have eda : d 1 * α = d 1 - d 1 * lam := by rw [hα]; ring
  -- the two distances
  have far1 : ζ < ⟪G, x 6 - x 0⟫ + h0 := by
    refine lt_of_mul_lt_mul_left (a := D d b 2 1 3) ?_ D2.le
    rw [GM, D2']
    have h1 : 0 ≤ d 1 - 1 + d 2 * (1 - τ) := add_nonneg (sub_nonneg.2 d11.le) (mul_nonneg d20.le (sub_nonneg.2 R.τ1.le))
    have h2 := mul_le_mul_of_nonneg_left ζ1.le h1
    linarith only [h2, eda, dl, hb]
  have far2 : 1 < ⟪G, x 6 - x 0⟫ + h0 := by
    refine lt_of_mul_lt_mul_left (a := D d b 2 1 3) ?_ D2.le
    rw [GM, D2']
    have h1 : 0 ≤ d 2 / u + d 1 := add_nonneg d2u.le d10.le
    have h2 := mul_le_mul_of_nonneg_left ζ1.le h1
    linarith only [h2, eda, dl, hb]
  have gT : 0 < ⟪G, x 6 - x 2⟫ := by
    have e : x 6 - x 2 = (x 6 - x 0) - (x 2 - x 0) := by abel
    rw [e, inner_sub_right, Gm]; linarith only [far2]
  have g1 : ⟪G, x 1 - x 6⟫ ≤ 0 := by
    have e : x 1 - x 6 = (x 1 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, Gl]; linarith only [far1]
  have g2 : ⟪G, x 3 - x 6⟫ ≤ 0 := by
    have e : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, Gw]; linarith only [far2]
  have gd : ⟪G, x 5 - x 2⟫ = 0 := by
    have e : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
    rw [e, inner_sub_right, gL, Gm, sub_self]
  -- the heights at the view `W`
  obtain ⟨k, k0, ek⟩ := H.W
  have pos : ∀ z : ℝ³, 0 < ⟪x 4 - x 0, z⟫ → 0 < ⟪v0, z⟫ := fun z h => by
    rw [ek, real_inner_smul_left] at h
    exact pos_of_mul_pos_right h k0.le
  have hW := pos _ hWM
  have hM := pos _ hMw
  have T0 : 0 ≤ T := le_trans (mul_nonneg (R.u0.trans R.uβ).le H.P0.le) H.PT
  have h1 : 0 < ⟪v0, x 1 - x 6⟫ := by
    have key : D d b 2 1 3 * ⟪v0, x 1 - x 6⟫ = V * (N + T + d 2 * τ * T + d 2 * (P - T)) := by
      have e : x 1 - x 6 = (l - w) + w - (x 6 - x 0) := by rw [hl]; abel
      have c : D d b 2 1 3 * ⟪v0, x 6 - x 0⟫ = -(d 2) * ⟪v0, x 2 - x 0⟫ + b 2 1 * ⟪v0, x 1 - x 0⟫ + b 2 3 * ⟪v0, x 3 - x 0⟫ := by
        rw [← real_inner_smul_right, F.T.cj.eq]; simp only [inner_add_right, real_inner_smul_right]
      have em : x 2 - x 0 = (m - w) + w := by rw [hm]; abel
      have el : x 1 - x 0 = (l - w) + w := by rw [hl]; abel
      rw [em, el, ← hw] at c
      rw [e, inner_sub_right, mul_sub, c]
      simp only [inner_add_right _ (_ - _), H.vw, H.vm, H.vl]
      rw [eDM, R.eτ]; ring
    refine pos_of_mul_pos_right (a := D d b 2 1 3) ?_ D2.le
    rw [key]
    refine mul_pos R.V0 ?_
    have j1 := mul_nonneg (mul_nonneg d20.le R.τ0.le) T0
    have j2 := mul_nonneg d20.le (sub_nonneg.2 H.TP)
    linarith only [H.N0, T0, j1, j2]
  have h2 : 0 < ⟪v0, x 2 - x 6⟫ := by
    have e : x 2 - x 6 = (x 1 - x 6) + ((m - w) - (l - w)) := by rw [hl, hm]; abel
    rw [e, inner_add_right, inner_sub_right _ (m - w), H.vm, H.vl]
    have := mul_le_mul_of_nonneg_left H.TP R.V0.le
    linarith only [this, h1]
  have h5 : 0 < ⟪v0, x 6 - x 5⟫ := by
    have key : D d b 1 2 3 * ⟪v0, x 3 - x 5⟫ = V * (N + d 1 * (T - β * P)) := by
      have c : D d b 1 2 3 * ⟪v0, x 5 - x 0⟫ = -(d 1) * ⟪v0, x 1 - x 0⟫ + b 1 2 * ⟪v0, x 2 - x 0⟫ + b 1 3 * ⟪v0, x 3 - x 0⟫ := by
        rw [← real_inner_smul_right, F.T.ci.eq]; simp only [inner_add_right, real_inner_smul_right]
      have em : x 2 - x 0 = (m - w) + w := by rw [hm]; abel
      have el : x 1 - x 0 = (l - w) + w := by rw [hl]; abel
      have e : x 3 - x 5 = w - (x 5 - x 0) := by rw [hw]; abel
      rw [em, el, ← hw] at c
      rw [e, inner_sub_right, mul_sub, c]
      simp only [inner_add_right _ (_ - _), H.vw, H.vm, H.vl]
      rw [show D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 from rfl, R.eD]; ring
    have h3 : 0 < ⟪v0, x 3 - x 5⟫ := by
      refine pos_of_mul_pos_right (a := D d b 1 2 3) ?_ D1.le
      rw [key]
      refine mul_pos R.V0 ?_
      have := mul_nonneg d10.le (sub_nonneg.2 H.PT)
      linarith only [H.N0, this]
    have e : x 6 - x 5 = (x 6 - x 3) + (x 3 - x 5) := by abel
    rw [e, inner_add_right]; exact add_pos hM h3
  -- the view next to `W`
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ³, v = fun t => dir x (1 / s + t * h0) (a / s + t * (ζ - h0)) (-(κ / s)) := ⟨_, rfl⟩
  have vc : ∀ z : ℝ³, Continuous fun t => ⟪v t, z⟫ := fun z => by
    simp only [hv, dir, inner_add_left, real_inner_smul_left]; fun_prop
  have v00 : v 0 = v0 := by rw [hv0, hv]; simp only [zero_mul, add_zero]
  have at0 : ∀ z : ℝ³, 0 < ⟪v0, z⟫ → 0 < ⟪v 0, z⟫ := fun z h => by rw [v00]; exact h
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    have c : ∀ φ : ℝ → ℝ, Continuous φ → 0 < φ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := fun φ hφ h => ev0 hφ h
    have s025 : 0 < b 1 3 * (1 / s) - d 1 * (κ / s) := by
      have e : b 1 3 * (1 / s) - d 1 * (κ / s) = d 1 * (α - κ) / s := by rw [e13]; ring
      rw [e]; exact div_pos (mul_pos d10 (sub_pos.2 κα)) s0
    have s016 : 0 < b 2 3 * (a / s) - d 2 * (κ / s) := by
      have e : b 2 3 * (a / s) - d 2 * (κ / s) = d 2 * (τ * a - κ) / s := by rw [R.eτ]; ring
      have κτ : κ < τ * a := by
        refine lt_of_mul_lt_mul_right (a := b 3 1) ?_ I0.le
        have e : τ * a * b 3 1 = b 3 2 * τ := by rw [eJ]; ring
        rw [← ec, e]; exact R.hJτ
      rw [e]; exact div_pos (mul_pos d20 (sub_pos.2 κτ)) s0
    have s235 : 0 < d 1 - 1 / s := by
      have : 1 / s < 1 := (div_lt_one s0).2 s1
      linarith only [this, d11]
    have s136 : 0 < d 2 - a / s := by
      have : a / s < 1 := (div_lt_one s0).2 (by linarith only [es, H.κ1])
      linarith only [this, hb]
    have esum : 1 / s + a / s + -(κ / s) = 1 := by
      have : 1 / s + a / s + -(κ / s) = (1 + a - κ) / s := by ring
      rw [this, ← es, div_self s0.ne']
    filter_upwards [pos_right,
      c (fun t => b 1 3 * (1 / s + t * h0) - d 1 * (κ / s)) (by fun_prop) (by simpa using s025),
      c (fun t => b 2 3 * (a / s + t * (ζ - h0)) - d 2 * (κ / s)) (by fun_prop) (by simpa using s016),
      c (fun t => d 1 * (1 + t * ζ) - (1 / s + t * h0)) (by fun_prop) (by simp only [zero_mul, add_zero, mul_one]; exact s235),
      c (fun t => d 2 * (1 + t * ζ) - (a / s + t * (ζ - h0))) (by fun_prop) (by simp only [zero_mul, add_zero, mul_one]; exact s136),
      c (fun t => ⟪v t, x 1 - x 6⟫) (vc _) (at0 _ h1), c (fun t => ⟪v t, x 4 - x 6⟫) (vc _) (at0 _ hW), c (fun t => ⟪v t, x 2 - x 6⟫) (vc _) (at0 _ h2),
      c (fun t => ⟪v t, x 6 - x 5⟫) (vc _) (at0 _ h5), c (fun t => ⟪v t, x 6 - x 3⟫) (vc _) (at0 _ hM)]
      with t t0 f025 f016 f235 f136 u1 u4 u2 n5 n3
    have p0 : 0 < 1 / s + t * h0 := add_pos (div_pos one_pos s0) (mul_pos t0 h00)
    have q0 : 0 < a / s + t * (ζ - h0) := add_pos (div_pos a0 s0) (mul_pos t0 gl0)
    obtain ⟨⟨S123, S035, S025, S036, S016⟩, S024, S014, S235, S136, S124⟩ := signs hS F (1 / s + t * h0) (a / s + t * (ζ - h0)) (-(κ / s))
    have sum : 1 / s + t * h0 + (a / s + t * (ζ - h0)) + -(κ / s) = 1 + t * ζ := by linear_combination esum
    rw [sum] at S123 S235 S136 S124
    have p123 : 0 < 1 + t * ζ := add_pos one_pos (mul_pos t0 (one_pos.trans ζ1))
    have p124 : 0 < d 3 * (1 + t * ζ) - -(κ / s) := by
      have := mul_pos d30 p123
      have := div_pos κ0 s0
      linarith only [‹0 < d 3 * (1 + t * ζ)›, this]
    have n035 : -(b 1 2 * (1 / s + t * h0)) - d 1 * (a / s + t * (ζ - h0)) < 0 := by
      linarith only [mul_pos B12 p0, mul_pos d10 q0]
    have n025 : -(b 1 3 * (1 / s + t * h0)) - d 1 * -(κ / s) < 0 := by linarith only [f025]
    have n036 : -(d 2 * (1 / s + t * h0)) - b 2 1 * (a / s + t * (ζ - h0)) < 0 := by
      linarith only [mul_pos d20 p0, mul_pos B21 q0]
    have n016 : -(d 2 * -(κ / s)) - b 2 3 * (a / s + t * (ζ - h0)) < 0 := by linarith only [f016]
    have n024 : -(d 3 * (1 / s + t * h0)) - b 3 1 * -(κ / s) < 0 := by
      have e : -(d 3 * (1 / s + t * h0)) - b 3 1 * -(κ / s) = -(d 3 * (t * h0)) := by rw [ec]; ring
      rw [e]; exact neg_neg_of_pos (mul_pos d30 (mul_pos t0 h00))
    have n014 : -(d 3 * (a / s + t * (ζ - h0))) - b 3 2 * -(κ / s) < 0 := by
      have e : -(d 3 * (a / s + t * (ζ - h0))) - b 3 2 * -(κ / s) = -(d 3 * (t * (ζ - h0))) := by rw [ec, eJ]; ring
      rw [e]; exact neg_neg_of_pos (mul_pos d30 (mul_pos t0 gl0))
    have ev : v t = dir x (1 / s + t * h0) (a / s + t * (ζ - h0)) (-(κ / s)) := by rw [hv]
    have O : HasOutline x (dir x (1 / s + t * h0) (a / s + t * (ζ - h0)) (-(κ / s))) ![6, 1, 4, 2, 5, 3] := by
      refine ⟨dir_ne F p0.ne', fun i => ?_⟩
      fin_cases i
      exacts [side_of_signs S136 S016 f136 n016 6 1, side_of_signs S124 S014 p124 n014 1 4, side_of_signs S124 S024 p124 n024 4 2,
        side_of_signs S235 S025 f235 n025 2 5, side_of_signs S235 S035 f235 n035 5 3, side_of_signs S136 S036 f136 n036 3 6]
    rw [← ev] at O
    have gap : ∀ i j : Fin 7, 0 < ⟪v t, x i - x j⟫ → ⟪v t, x j⟫ < ⟪v t, x i⟫ := fun i j h => by
      rw [inner_sub_right] at h; exact sub_pos.1 h
    have g0 : ⟪G, v t⟫ = 0 := by
      have e : (ζ - h0) - a * h0 - κ * (1 - h0) = 0 := by
        have e1 : h0 * s = ζ - κ := by
          refine mul_right_cancel₀ ds0.ne' ?_
          linear_combination s * eh - ez
        linear_combination (-1 : ℝ) * e1 + h0 * es
      rw [ev, Gd]
      have : (1 / s + t * h0) * (ζ - h0) + (a / s + t * (ζ - h0)) * -h0 + -(κ / s) * (1 - h0) = ((ζ - h0) - a * h0 - κ * (1 - h0)) / s := by ring
      rw [this, e, zero_div]
    have inj : Function.Injective ![(6 : Fin 7), 1, 4, 2, 5, 3] := by decide
    refine hN (HubInFront.level (k := 5) (a := 3) (g := G) inj O (by norm_num) (by norm_num) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) g0 gd gT g1 g2)
    · interval_cases i
      exacts [gap 1 6 u1, gap 4 6 u4, gap 2 6 u2]
    · interval_cases i
      exacts [gap 6 5 n5, gap 6 3 n3]
  exact key.exists.elim fun _ h => h

/-- **At the end `b₂₁ > d₁ (b₂₁ - d₂ + b₂₃)` the level of the second cap is enough.** -/
theorem of_level_M (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hs : d 1 * (b 2 1 - d 2 + b 2 3) < b 2 1) (hMw : 0 < ⟪x 4 - x 0, x 6 - x 3⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R, k1, k2, k3, -⟩ := shape_of_not hS F hN h12 h13 h23 hb hc d11 hl hm hw
  have I0 := F.T.ck.b0
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have D2 : 0 < D d b 2 1 3 := F.T.cj.D0
  have D3 : 0 < D d b 3 1 2 := F.T.ck.D0
  obtain ⟨a, ha⟩ : ∃ a, a = b 3 2 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = d 3 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = 1 + a - κ := ⟨_, rfl⟩
  rw [← ha] at k1 k2 k3
  obtain ⟨v0, hv0⟩ : ∃ v, v = dir x (1 / s) (a / s) (-(κ / s)) := ⟨_, rfl⟩
  have H := at_W F d11 R hl hm hw ha hκ es k2 hv0
  obtain ⟨N, hNN⟩ : ∃ N, N = Z - (a + B) / s := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = (a * Y + A) / s - 1 := ⟨_, rfl⟩
  obtain ⟨T, hTT⟩ : ∃ T, T = (a * A + C) / s - B := ⟨_, rfl⟩
  rw [← hNN, ← hPP, ← hTT] at H
  have s1 := H.s1
  have s0 : 0 < s := zero_lt_one.trans s1
  have κa := H.κa
  have a0 : 0 < a := H.κ0.trans κa
  have eJ : b 3 2 = a * b 3 1 := by rw [ha, div_mul_cancel₀ _ I0.ne']
  have ec : d 3 = κ * b 3 1 := by rw [hκ, div_mul_cancel₀ _ I0.ne']
  -- the two bounds
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 - u * (1 - τ) := ⟨_, rfl⟩
  have u1 : u < 1 := R.uβ.trans R.β1
  have σ0 : 0 < σ := by linarith only [hσ, mul_pos R.u0 R.τ0, u1]
  have dσ : d 1 * σ < 1 := by
    have e1 : d 1 * (b 2 1 - d 2 + b 2 3) = (d 1 * σ) * b 2 1 := by rw [R.eτ, R.eb, hσ]; ring
    rw [e1] at hs
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) F.T.cj.b0.le
  have κu : 1 - κ ≤ u := by rw [hκ]; exact R.Iu
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - d 1 * (lam + a) := ⟨_, rfl⟩
  rw [← hΔ] at k3
  have Δ0 : 0 ≤ Δ := by linarith only [k1, hΔ]
  have Δu : Δ < u := by
    have := mul_le_mul_of_nonneg_right d11.le a0.le
    have := mul_pos d10 R.lam0
    linarith only [hΔ, ‹1 * a ≤ d 1 * a›, this, κu, κa]
  have Δn : Δ * (β - lam) < u := by
    have := mul_le_mul_of_nonneg_left (show β - lam ≤ 1 by linarith only [R.β1, R.lam0]) Δ0
    linarith only [this, Δu]
  have j1 : 1 - d 1 * lam ≤ 1 := by linarith only [mul_pos d10 R.lam0]
  have duσ : d 1 * u ≤ u / σ := by
    rw [le_div_iff₀ σ0]
    have := mul_le_mul_of_nonneg_left dσ.le R.u0.le
    linarith only [this]
  have NR : N < u + u / σ := by
    have h1 : (d 1 - 1 / s) * B ≤ (d 1 - 1 / s) * u := by
      have : 1 / s < 1 := (div_lt_one s0).2 s1
      exact mul_le_mul_of_nonneg_left R.hBu (by linarith only [this, d11])
    have h2 : 1 ≤ (a + u) / s := by rw [one_le_div s0]; linarith only [es, κu]
    have e : N = Z - (a / s + B / s) := by rw [hNN]; ring
    have e2 : (a + u) / s = a / s + u / s := by ring
    have e3 : (d 1 - 1 / s) * B = d 1 * B - B / s := by ring
    have e4 : (d 1 - 1 / s) * u = d 1 * u - u / s := by ring
    linarith only [e, e2, e3, e4, h1, h2, k3, j1, Δn, duσ]
  have bR : d 2 < 1 + (u + u / σ) := by
    have h1 : d 2 * σ ≤ σ * Z + (u - B) := by
      have j2 := mul_nonneg d20.le R.hq
      have j3 := mul_nonneg d10.le R.hMz
      have := R.h7c
      rw [← hσ] at this j3
      linarith only [this, j2, j3]
    have h2 : d 2 ≤ Z + u / σ - B / σ := by
      have e : Z + u / σ - B / σ = (σ * Z + (u - B)) / σ := by field_simp; ring
      rw [e, le_div_iff₀ σ0]; exact h1
    have h3 : d 1 * B ≤ B / σ := by
      rw [le_div_iff₀ σ0]
      have := mul_le_mul_of_nonneg_left dσ.le R.B0.le
      linarith only [this]
    linarith only [h2, h3, k3, j1, Δn]
  -- `W` is above the second cap
  have xc : (b 3 1 + b 3 2 - d 3) / d 3 = s / κ := by
    rw [ec, eJ, es]
    have := H.κ0.ne'
    have := I0.ne'
    field_simp
  have xP : 1 < u * ((b 3 1 + b 3 2 - d 3) / d 3) * P := by
    have e : u * (s / κ) * P = u * s * P / κ := by ring
    rw [xc, e, one_lt_div H.κ0]; exact H.xP
  have cI : d 3 < b 3 1 := by
    have : κ < 1 := H.κ1
    have := mul_lt_mul_of_pos_right this I0
    linarith only [this, ec]
  obtain ⟨r1, r2⟩ := room_at_the_end R.u0 u1 R.τ0 R.τ1 hσ
  have E := above_M (b := d 2) (c := d 3) (I := b 3 1) (J := b 3 2) (u := u) (τ := τ) (β := β) (N := N) (P := P) (T := T) R.u0 R.uβ R.β1 R.τ0 R.τ1
    hσ hb hc cI R.hJτ H.N0 H.TP H.PT H.P0 xP NR bR r1 r2
  have eb21 : b 2 1 = d 2 / u := by rw [R.eb, mul_div_cancel_left₀ _ R.u0.ne']
  have eDM : D d b 2 1 3 = 1 - d 2 + d 2 / u + d 2 * τ := by
    rw [show D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 from rfl, eb21, R.eτ]; ring
  have eDW : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have em : x 2 - x 0 = (m - w) + w := by rw [hm]; abel
  have el : x 1 - x 0 = (l - w) + w := by rw [hl]; abel
  have hM : D d b 2 1 3 * ⟪v0, x 6 - x 0⟫ = V * (d 2 / u * T - d 2 * P + (D d b 2 1 3 - 1) * N) := by
    rw [← real_inner_smul_right, F.T.cj.eq, em, el, ← hw]
    simp only [inner_add_right, real_inner_smul_right, H.vw, H.vm, H.vl]
    rw [eDM, eb21, R.eτ]; ring
  have hWW : D d b 3 1 2 * ⟪v0, x 4 - x 0⟫ = V * (b 3 1 * T + b 3 2 * P + (D d b 3 1 2 - 1) * N) := by
    rw [← real_inner_smul_right, F.T.ck.eq, em, el, ← hw]
    simp only [inner_add_right, real_inner_smul_right, H.vw, H.vm, H.vl]
    rw [eDW]; ring
  have above : 0 < ⟪v0, x 4 - x 6⟫ := by
    have key : D d b 3 1 2 * D d b 2 1 3 * ⟪v0, x 4 - x 6⟫ = V * ((D d b 3 1 2 - D d b 2 1 3) * N + (D d b 2 1 3 * b 3 2 + d 2 * D d b 3 1 2) * P +
        (D d b 2 1 3 * b 3 1 - d 2 / u * D d b 3 1 2) * T) := by
      have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
      rw [e, inner_sub_right]
      linear_combination D d b 2 1 3 * hWW - D d b 3 1 2 * hM
    refine pos_of_mul_pos_right (a := D d b 3 1 2 * D d b 2 1 3) ?_ (mul_pos D3 D2).le
    rw [key, eDM, eDW]
    exact mul_pos R.V0 E
  obtain ⟨k, k0, ek⟩ := H.W
  have hWM : 0 < ⟪x 4 - x 0, x 4 - x 6⟫ := by
    rw [ek, real_inner_smul_left]; exact mul_pos k0 above
  exact hN (level_at_M hS F h12 h13 h23 hb hc d11 hWM hMw)

/-- **A short test**, with `w = x 3 - x 0`, `r = β (x 3 - x 2) - (x 3 - x 1)`, `β = b₁₂ / d₁`, `u = d₂ / b₂₁`. -/
theorem of_shortTest (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hs : d 1 * (b 2 1 - d 2 + b 2 3) < b 2 1)
    (hT : d 2 / b 2 1 * (1 - b 1 2 / d 1) * ⟪x 3 - x 0, x 3 - x 0⟫ <
      d 2 * (1 - d 2 / b 2 1) * ⟪x 3 - x 0, (b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1)⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R, k1, k2, -, E⟩ := shape_of_not hS F hN h12 h13 h23 hb hc d11 hl hm hw
  have d20 := F.T.cj.d0
  have D2 : 0 < D d b 2 1 3 := F.T.cj.D0
  obtain ⟨a, ha⟩ : ∃ a, a = b 3 2 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = d 3 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = 1 + a - κ := ⟨_, rfl⟩
  rw [← ha] at k1 k2 E
  obtain ⟨v0, hv0⟩ : ∃ v, v = dir x (1 / s) (a / s) (-(κ / s)) := ⟨_, rfl⟩
  have H := at_W F d11 R hl hm hw ha hκ es k2 hv0
  obtain ⟨N, hNN⟩ : ∃ N, N = Z - (a + B) / s := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = (a * Y + A) / s - 1 := ⟨_, rfl⟩
  obtain ⟨T, hTT⟩ : ∃ T, T = (a * A + C) / s - B := ⟨_, rfl⟩
  rw [← hNN, ← hPP, ← hTT] at H
  have s0 : 0 < s := zero_lt_one.trans H.s1
  have u1 : u < 1 := R.uβ.trans R.β1
  have eu : d 2 / b 2 1 = u := by rw [R.eb, mul_div_cancel_right₀ _ F.T.cj.b0.ne']
  have test : u * (1 - β) * Z < d 2 * (1 - u) * (β - B) := by
    have ey : x 3 - x 2 = w - m := by rw [hw, hm]; abel
    have ez : x 3 - x 1 = w - l := by rw [hw, hl]; abel
    rw [eu, ← hw, ey, ez, ← R.hβ, ← R.hr, R.wr, R.pZ] at hT
    exact lt_of_mul_lt_mul_left (a := V) (by linarith only [hT]) R.V0.le
  -- `W · r` is at least the part of `W · w` that the determinant gives
  have low : (β - B) * N ≤ Z * (T - β * P) := by
    have e : Z * (T - β * P) - (β - B) * N = ((β - B) * (a + B) - Z * (a * (β * Y - A) + (β * A - C))) / s := by
      rw [hTT, hPP, hNN]; field_simp; ring
    have : 0 ≤ ((β - B) * (a + B) - Z * (a * (β * Y - A) + (β * A - C))) / s := div_nonneg (by linarith only [E]) s0.le
    linarith only [e, this]
  have low2 : (1 - u) * (T - β * P) ≤ (1 - β) * (T - u * P) := by
    have := mul_nonneg (sub_nonneg.2 R.uβ.le) (sub_nonneg.2 H.TP)
    linarith only [this]
  have key : u * N < d 2 * (T - u * P) := by
    have h1 := mul_le_mul_of_nonneg_left low (mul_nonneg d20.le (sub_nonneg.2 u1.le))
    have h2 := mul_le_mul_of_nonneg_left low2 (mul_nonneg d20.le R.Z0.le)
    have h3 := mul_lt_mul_of_pos_right test H.N0
    have h4 : (u * N) * (Z * (1 - β)) < (d 2 * (T - u * P)) * (Z * (1 - β)) := by linarith only [h1, h2, h3]
    exact lt_of_mul_lt_mul_right h4 (mul_nonneg R.Z0.le (sub_nonneg.2 R.β1.le))
  have eb21 : b 2 1 = d 2 / u := by rw [R.eb, mul_div_cancel_left₀ _ R.u0.ne']
  have key2 : N < d 2 / u * (T - u * P) := by
    have e : d 2 / u * (T - u * P) = d 2 * (T - u * P) / u := by ring
    rw [e, lt_div_iff₀ R.u0]; linarith only [key]
  have above : 0 < ⟪v0, x 6 - x 3⟫ := by
    have em : x 2 - x 0 = (m - w) + w := by rw [hm]; abel
    have el : x 1 - x 0 = (l - w) + w := by rw [hl]; abel
    have hM : D d b 2 1 3 * ⟪v0, x 6 - x 3⟫ = V * (d 2 / u * (T - u * P) - N) := by
      have e : x 6 - x 3 = (x 6 - x 0) - w := by rw [hw]; abel
      rw [e, inner_sub_right, mul_sub, ← real_inner_smul_right, F.T.cj.eq, em, el, ← hw]
      simp only [inner_add_right, real_inner_smul_right, H.vw, H.vm, H.vl]
      have u0 := R.u0.ne'
      rw [show D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 from rfl, eb21, R.eτ]; field_simp; ring
    refine pos_of_mul_pos_right (a := D d b 2 1 3) ?_ D2.le
    rw [hM]; exact mul_pos R.V0 (sub_pos.2 key2)
  obtain ⟨k, k0, ek⟩ := H.W
  have hMw : 0 < ⟪x 4 - x 0, x 6 - x 3⟫ := by
    rw [ek, real_inner_smul_left]; exact mul_pos k0 above
  exact hN (of_level_M hS F h12 h13 h23 hb hc d11 hs hMw)

/-! ### An example -/

/-- A solid of this shape to which `of_shortTest` applies and `of_determinant` does not. -/
noncomputable def exW : Fin 7 → ℝ³ :=
  ![0, !₂[7/12, -11/12, -3/4], !₂[1/3, -5/4, 0], !₂[1, 0, 0], !₂[2/15, -89/84, -3/7], !₂[1340/4209, -737/5612, 603/1403], !₂[2/3, 1/69, -12/23]]

theorem exW_solid : Solid exW := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exW j⟫ = ⟪!₂[a, c, e], exW i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], exW j⟫ < ⟪!₂[a, c, e], exW i⟫)) →
      ∃ m, IsOuterNormal exW t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-675) 252 (-833) ?_
  on_goal 2 => refine key _ (-15) 6 (-19) ?_
  on_goal 3 => refine key _ (-135) (-36) 47 ?_
  on_goal 4 => refine key _ (-135) (-36) 89 ?_
  on_goal 5 => refine key _ 0 36 11 ?_
  on_goal 6 => refine key _ 0 36 1 ?_
  on_goal 7 => refine key _ 135 (-72) 13 ?_
  on_goal 8 => refine key _ 0 (-9) (-4) ?_
  on_goal 9 => refine key _ 135 9 (-86) ?_
  on_goal 10 => refine key _ 9045 (-4824) 12871 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exW, inner3] <;> norm_num)

theorem exW_numbers : IsCapWithNumbers exW 1 2 3 5 (201/200) (737/800) (67/80) ∧ IsCapWithNumbers exW 2 1 3 6 (4/3) (16/9) (10/9) ∧ IsCapWithNumbers exW 3 1 2 4 (1) (5/3) (5/4) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exW]

theorem exW_isLocallyRupert : IsLocallyRupert (univ.image exW) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame exW_solid
  obtain ⟨n1, n2, n3⟩ := exW_numbers
  obtain ⟨e1, e2, e3⟩ := numbers F.T n1
  obtain ⟨e4, e5, e6⟩ := numbers F.T.rot.swap n2
  obtain ⟨e7, -, -⟩ := numbers F.T.rot n3
  refine of_shortTest exW_solid F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  all_goals try simp only [inner3]
  all_goals norm_num [exW]

/-- The determinant of `of_determinant` is not positive for the example. -/
theorem exW_determinant : ¬ ⟪exW 3 - exW 0, (11/12 : ℝ) • (exW 3 - exW 2) - (exW 3 - exW 1)⟫ * ⟪exW 3 - exW 0, (5/4 : ℝ) • (exW 3 - exW 2) + (5/3 : ℝ) • (exW 3 - exW 1)⟫ <
    ⟪exW 3 - exW 0, exW 3 - exW 0⟫ * ⟪(11/12 : ℝ) • (exW 3 - exW 2) - (exW 3 - exW 1), (5/4 : ℝ) • (exW 3 - exW 2) + (5/3 : ℝ) • (exW 3 - exW 1)⟫ := by
  simp only [inner3]; norm_num [exW]

end Minimality.CapLevelAtTheOtherCap
