module

public import MinimalityExtra.CapLevelAtTheOtherCap
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# A tetrahedron with three caps: the third cap is not beyond the middle corner

The hub is `0`, the base is `123` with the edge vectors `l`, `m`, `w` from the hub, `M = x 6 - x 0`, `W = x 4 - x 0`.
Here `b₁₂ < 1`, `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` and `M · (W - m) ≤ 0`. Then both conditions of `CapLevelAtTheOtherCap.level_at_M` hold, so the solid is locally Rupert.

* `room`, `above_second`: `0 < W · (W - M)`.
* `ten_pos`, `corner`, `above_corner`: `0 < W · (M - w)`.
* `of_not_beyond`: The theorem.
* `exC`: An example.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront
open Minimality.FourViews Minimality.OneCloseOuterFace Minimality.ViewsAlongAHubFace Minimality.NextToAHubEdge Minimality.CapNotBeyondTheMiddleCorner
open Minimality.CapLevelAtTheOtherCap

namespace Minimality.CapBelowTheMiddleCorner

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

/-- The bound of `σ R - τ` for `R = 1 + (1 - a) σ`, with `σ = 1 - u (1 - τ)`. -/
theorem room {u τ a σ : ℝ} (u1 : u < 1) (τ0 : 0 < τ) (τ1 : τ < 1) (h : 1 - u < τ * a) (u0 : 0 < u) (hσ : σ = 1 - u * (1 - τ)) :
    σ * (1 + (1 - a) * σ) - τ ≤ u := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - u := ⟨_, rfl⟩
  have eu : u = 1 - c := by linarith only [hc]
  have c0 : 0 < c := by linarith only [hc, u1]
  have eσ : σ = τ + c * (1 - τ) := by rw [hσ, eu]; ring
  have e : σ * (1 + (1 - a) * σ) - τ = c * (1 - τ) + (1 - a) * σ ^ 2 := by rw [eσ]; ring
  have σ0 : 0 < σ := by linarith only [eσ, τ0, mul_pos c0 (sub_pos.2 τ1)]
  have σ1 : σ ≤ 1 := by linarith only [hσ, mul_pos u0 (sub_pos.2 τ1)]
  rw [← hc] at h
  have k : τ * (1 - a) < τ - c := by linarith only [h]
  rw [e, eu]
  refine le_of_mul_le_mul_left ?_ τ0
  rcases le_or_gt c τ with hc1 | hc1
  · have k1 : τ * (1 - a) * σ ^ 2 ≤ τ - c := by
      rcases le_total a 1 with ha | ha
      · have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) σ0.le σ1) (mul_nonneg τ0.le (sub_nonneg.2 ha))
        linarith only [this, k]
      · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos τ0.le (sub_nonpos.2 ha)) (sq_nonneg σ)
        linarith only [this, hc1]
    have := mul_nonneg c0.le (sq_nonneg (1 - τ))
    linarith only [k1, this]
  · have cσ : c ≤ σ := by
      have := mul_nonneg τ0.le (show 0 ≤ 1 - c by linarith only [eu, u0])
      linarith only [eσ, this]
    have k1 : τ * (1 - a) * σ ^ 2 ≤ (τ - c) * σ ^ 2 := mul_le_mul_of_nonneg_right k.le (sq_nonneg σ)
    have k2 : (τ - c) * σ ^ 2 ≤ (τ - c) * c ^ 2 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ c0.le cσ 2) (by linarith only [hc1])
    have := mul_nonneg τ0.le (sq_nonneg (1 - c))
    have := mul_nonneg c0.le (sq_nonneg (τ - c))
    linarith only [k1, k2, ‹0 ≤ τ * (1 - c) ^ 2›, this]

/-- The first bound of `T₀ - (u + a)`, where `T₀ = d (u + a + x)`, `x = y (1 + β - lam)` and `d v = 1`. -/
theorem first_bound {u a β v lam y d : ℝ} (uv : u ≤ v) (av : a ≤ v) (βv : β ≤ v) (v1 : v ≤ 1) (v0 : 0 < v) (lam0 : 0 ≤ lam) (y0 : 0 ≤ y)
    (yH : y ≤ v - a - lam) (dv : d * v = 1) : d * ((u + a) + y * (1 + β - lam)) - (u + a) ≤ 2 * (1 - v + y) := by
  have key : (u + a) + y * (1 + β - lam) - v * (u + a) ≤ v * (2 * (1 - v + y)) := by
    have h1 := mul_le_mul_of_nonneg_right (show u + a ≤ v + v by linarith only [uv, av]) (sub_nonneg.2 v1)
    rcases le_total (1 + β - lam) (2 * v) with h | h
    · have := mul_le_mul_of_nonneg_left h y0
      linarith only [this, h1]
    · have h2 := mul_le_mul_of_nonneg_right (show y ≤ v - a by linarith only [yH, lam0]) (sub_nonneg.2 h)
      have h3 := mul_le_mul_of_nonneg_right (show v - a + (v - u) ≥ v - a by linarith only [uv]) (sub_nonneg.2 v1)
      have h4 := mul_nonneg (show 0 ≤ v - a by linarith only [av]) (show 0 ≤ v - β + lam by linarith only [βv, lam0])
      linarith only [h2, h3, h4]
  refine le_of_mul_le_mul_left ?_ v0
  have e : v * (d * ((u + a) + y * (1 + β - lam)) - (u + a)) = (u + a) + y * (1 + β - lam) - v * (u + a) := by
    linear_combination ((u + a) + y * (1 + β - lam)) * dv
  rw [e]; exact key

/-- The second bound of `T₀ - (u + a)`. -/
theorem second_bound {u a β v lam y d : ℝ} (u0 : 0 ≤ u) (a0 : 0 < a) (av : a ≤ v) (v1 : v ≤ 1) (v0 : 0 < v) (lam0 : 0 ≤ lam) (y0 : 0 ≤ y)
    (yH : y ≤ v - a - lam) (dv : d * v = 1) : d * ((u + a) + y * (1 + β - lam)) - (u + a) ≤ max (1 + β) ((u + a) / a) * (1 - v + y) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (1 + β) ((u + a) / a) := ⟨_, rfl⟩
  rw [← hM]
  have g0 : 0 ≤ 1 - v := sub_nonneg.2 v1
  have m1 : 1 + β ≤ M := hM ▸ le_max_left _ _
  have m2 : u + a ≤ M * a := (div_le_iff₀ a0).1 (hM ▸ le_max_right _ _)
  have M0 : 0 ≤ M := le_trans (div_nonneg (add_nonneg u0 a0.le) a0.le) (hM ▸ le_max_right _ _)
  have ya : y ≤ v - a := by linarith only [yH, lam0]
  have m3 : 0 ≤ M * v - (u + a) := by
    have := mul_le_mul_of_nonneg_left av M0
    linarith only [this, m2]
  have key : (u + a) + y * (1 + β - lam) - v * (u + a) ≤ v * (M * (1 - v + y)) := by
    suffices h : y * (1 + β - lam - M * v) ≤ (1 - v) * (M * v - (u + a)) by linarith only [h]
    rcases le_total (1 + β - lam - M * v) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos y0 h).trans (mul_nonneg g0 m3)
    have h1 := mul_le_mul_of_nonneg_right ya h
    refine h1.trans ?_
    rcases le_total ((u + a) / a) (1 + β) with hc | hc
    · have eM : M = 1 + β := hM.trans (max_eq_left hc)
      have k : u + a ≤ (1 + β) * a := (div_le_iff₀ a0).1 hc
      have k1 : (v - a) * ((1 + β) * (1 - v)) ≤ (1 - v) * ((1 + β) * v - (u + a)) := by
        have := mul_le_mul_of_nonneg_left k g0
        linarith only [this]
      have k2 := mul_nonneg (sub_nonneg.2 av) lam0
      rw [eM]; linarith only [k1, k2]
    · have eM : M = (u + a) / a := hM.trans (max_eq_right hc)
      have eMa : M * a = u + a := by rw [eM, div_mul_cancel₀ _ a0.ne']
      have k : 1 + β ≤ M := m1
      have k1 : 1 + β - lam - M * v ≤ M * (1 - v) := by linarith only [k, lam0]
      have k2 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 av)
      have e : (v - a) * (M * (1 - v)) = (1 - v) * (M * v - (u + a)) := by linear_combination (-(1 - v)) * eMa
      linarith only [k2, e]
  refine le_of_mul_le_mul_left ?_ v0
  have e : v * (d * ((u + a) + y * (1 + β - lam)) - (u + a)) = (u + a) + y * (1 + β - lam) - v * (u + a) := by
    linear_combination ((u + a) + y * (1 + β - lam)) * dv
  rw [e]; exact key

/-- `c₀ L ≤ 1 + a` for `a ≤ u`, with `c₀ = a + h u / P`. -/
theorem coefficient_low {u a β : ℝ} (u0 : 0 < u) (uβ : u < β) (β1 : β < 1) (au : a ≤ u) (ua : 1 < u + a) :
    (a + (1 - β) * u / (β + a)) * 2 ≤ 1 + a := by
  have V0 : 0 < u + a := zero_lt_one.trans ua
  have h1 : (1 - β) * u / (β + a) ≤ (1 - u) * u / (u + a) :=
    div_le_div₀ (mul_nonneg (by linarith only [uβ, β1]) u0.le) (mul_le_mul_of_nonneg_right (by linarith only [uβ]) u0.le) V0 (by linarith only [uβ])
  have h2 : (1 - u) * u / (u + a) ≤ (1 - a) / 2 := by
    rw [div_le_iff₀ V0]
    have := mul_nonneg (sub_nonneg.2 au) (show 0 ≤ 2 * u + a - 1 by linarith only [ua, u0])
    linarith only [this]
  linarith only [h1, h2]

/-- `c₀ L ≤ 1 + a` for `u ≤ a`. -/
theorem coefficient_high {u a β : ℝ} (u0 : 0 < u) (uβ : u < β) (β1 : β < 1) (au : u ≤ a) (a1 : a ≤ 1) :
    (a + (1 - β) * u / (β + a)) * max (1 + β) ((u + a) / a) ≤ 1 + a := by
  have a0 : 0 < a := u0.trans_le au
  have β0 : 0 < β := u0.trans uβ
  have P0 : 0 < β + a := add_pos β0 a0
  have V0 : 0 < u + a := add_pos u0 a0
  have c0 : 0 ≤ a + (1 - β) * u / (β + a) := add_nonneg a0.le (div_nonneg (mul_nonneg (sub_nonneg.2 β1.le) u0.le) P0.le)
  rw [mul_max_of_nonneg _ _ c0]
  refine max_le ?_ ?_
  · have e : (a + (1 - β) * u / (β + a)) * (1 + β) = (a * (β + a) + (1 - β) * u) * (1 + β) / (β + a) := by field_simp
    rw [e, div_le_iff₀ P0]
    have h1 := mul_nonneg (mul_nonneg β0.le (sub_nonneg.2 au)) (sub_nonneg.2 a1)
    have h2 := mul_nonneg (mul_nonneg β0.le (show 0 ≤ 1 - u ^ 2 by nlinarith only [u0, uβ, β1])) (sub_nonneg.2 a1)
    have h3 := mul_nonneg (show 0 ≤ 1 - β ^ 2 by nlinarith only [β0, β1]) (mul_nonneg (sub_nonneg.2 (uβ.trans β1).le) (sub_nonneg.2 au))
    have h4 : 0 ≤ (a + β) * (1 - a * β) - u * (1 - β ^ 2) := by
      have k1 : 0 ≤ (1 - β ^ 2) * (1 - u) := mul_nonneg (show 0 ≤ 1 - β ^ 2 by nlinarith only [β0, β1]) (sub_nonneg.2 (uβ.trans β1).le)
      have k2 : 0 ≤ β * (1 - u ^ 2) := mul_nonneg β0.le (show 0 ≤ 1 - u ^ 2 by nlinarith only [u0, uβ, β1])
      have k : 0 ≤ (1 - u) * ((a + β) * (1 - a * β) - u * (1 - β ^ 2)) := by
        have i1 := mul_nonneg (sub_nonneg.2 au) k1
        have i2 := mul_nonneg (sub_nonneg.2 a1) k2
        have i3 := mul_nonneg (mul_nonneg β0.le (sub_nonneg.2 au)) (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 (uβ.trans β1).le))
        linear_combination i1 + i2 + i3
      exact nonneg_of_mul_nonneg_right k (sub_pos.2 (uβ.trans β1))
    linear_combination h4
  · have h1 : (1 - β) * u / (β + a) ≤ (1 - u) * u / (u + a) :=
      div_le_div₀ (mul_nonneg (by linarith only [uβ, β1]) u0.le) (mul_le_mul_of_nonneg_right (by linarith only [uβ]) u0.le) V0 (by linarith only [uβ])
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg V0.le a0.le)
    have e : (1 - u) * u / (u + a) * ((u + a) / a) = (1 - u) * u / a := by field_simp
    have h3 : (1 - u) * u / a ≤ 1 - u := by
      rw [div_le_iff₀ a0]; exact mul_le_mul_of_nonneg_left au (sub_nonneg.2 (uβ.trans β1).le)
    have e2 : a * ((u + a) / a) = u + a := by rw [mul_div_cancel₀ _ a0.ne']
    rw [add_mul, e2]; linarith only [h2, e, h3]

/-- The bounds of `k = h u / (P σ)`. -/
theorem k_bounds {u a β η σ : ℝ} (u0 : 0 < u) (uβ : u < β) (β1 : β < 1) (η1 : η < 1) (a0 : 0 < a) (ha : 1 - u < (1 - η) * a) (hσ : σ = 1 - u * η) :
    0 ≤ (1 - β) * u / ((β + a) * σ) ∧ (1 - β) * u / ((β + a) * σ) ≤ u * a / (u + a) ^ 2 ∧ (1 - β) * u / ((β + a) * σ) * (u + a) ≤ (1 - u) * u / σ := by
  have σ0 : 0 < σ := by
    have := mul_lt_mul_of_pos_left η1 u0
    linarith only [hσ, this, uβ, β1]
  have β0 : 0 < β := u0.trans uβ
  have P0 : 0 < β + a := add_pos β0 a0
  have V0 : 0 < u + a := add_pos u0 a0
  have h0 : 0 ≤ 1 - β := sub_nonneg.2 β1.le
  have c0 : 0 ≤ 1 - u := by linarith only [uβ, β1]
  have sa : (1 - u) * (u + a) ≤ σ * a := by
    have := mul_le_mul_of_nonneg_left ha.le u0.le
    rw [hσ]; linarith only [this]
  have hP : (1 - β) * (u + a) ≤ (1 - u) * (β + a) := mul_le_mul (by linarith only [uβ]) (by linarith only [uβ]) V0.le c0
  refine ⟨div_nonneg (mul_nonneg h0 u0.le) (mul_pos P0 σ0).le, ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos P0 σ0) (pow_pos V0 2)]
    have h1 : (1 - β) * (u + a) ^ 2 ≤ a * ((β + a) * σ) := by
      have h2 := mul_le_mul_of_nonneg_right hP V0.le
      have h3 := mul_le_mul_of_nonneg_left sa P0.le
      linarith only [h2, h3]
    have := mul_le_mul_of_nonneg_left h1 u0.le
    linarith only [this]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos P0 σ0) σ0]
    have := mul_le_mul_of_nonneg_left hP (mul_nonneg u0.le σ0.le)
    linarith only [this]

/-- `c₁ - c₀ ≤ η a (u + a) / 2`, with `k = h u / (P σ)`. -/
theorem step_c {u a η k σ : ℝ} (u0 : 0 < u) (u1 : u < 1) (a0 : 0 < a) (a1 : a ≤ 1) (η0 : 0 ≤ η) (ua : 1 < u + a) (hσ : σ = 1 - u * η)
    (k1 : k ≤ u * a / (u + a) ^ 2) :
    (1 - η) * a * (1 + η * a) + k * (1 + η * a) ^ 2 - (a + k * σ) ≤ η * a * (u + a) / 2 := by
  have V0 : 0 < u + a := zero_lt_one.trans ua
  have k2 : k * (u + a) ^ 2 ≤ u * a := (le_div_iff₀ (pow_pos V0 2)).1 k1
  have e : (1 - η) * a * (1 + η * a) + k * (1 + η * a) ^ 2 - (a + k * σ) = η * (k * (2 * a + u + η * a ^ 2) - a * (1 - a + η * a)) := by
    rw [hσ]; ring
  have key : k * (2 * a + u + η * a ^ 2) - a * (1 - a + η * a) ≤ a * (u + a) / 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos V0 2)
    have h1 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ 2 * a + u + η * a ^ 2 by positivity)
    have h2 : u * a ≤ (u + a) ^ 2 := by nlinarith only [u0, a0]
    have h3 := mul_nonneg (mul_nonneg η0 (sq_nonneg a)) (sub_nonneg.2 h2)
    have h4 : 0 ≤ 2 * a ^ 2 + (u - a) * (u + a) ^ 2 := by
      have i1 : (a - u) * (u + a) ≤ a ^ 2 := by linarith only [sq_nonneg u]
      have i2 := mul_le_mul_of_nonneg_right i1 V0.le
      have i3 := mul_le_mul_of_nonneg_left (show u + a ≤ 2 by linarith only [u1, a1]) (sq_nonneg a)
      linarith only [i2, i3]
    have h5 := mul_nonneg a0.le h4
    linear_combination h1 + h3 + (1 / 2) * h5
  rw [e]
  have := mul_le_mul_of_nonneg_left key η0
  linarith only [this]

/-- The terms of `ten_pos` without the distance `r₀`. -/
theorem base_pos {u a η k σ : ℝ} (u0 : 0 < u) (u1 : u < 1) (a0 : 0 < a) (η0 : 0 < η) (ua : 1 < u + a) (ha : 1 - u < (1 - η) * a) (hσ : σ = 1 - u * η)
    (k2 : k * (u + a) ≤ (1 - u) * u / σ) :
    η * a * (1 - a) * (u + a) < a * (u + a) + η * a * (1 - u) + k * σ * 0 + k * (u + a) * (1 + η * a)
      - ((1 - η) * a * (1 + η * a) + k * (1 + η * a) ^ 2) * (u + a) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - u := ⟨_, rfl⟩
  have c0 : 0 < c := by linarith only [hc, u1]
  have V0 : 0 < u + a := zero_lt_one.trans ua
  have ca : c < a := by linarith only [hc, ua]
  -- the quadratic in `η`
  obtain ⟨η1, h1⟩ : ∃ η1, η1 = 1 - c / a := ⟨_, rfl⟩
  have e1 : η1 * a = a - c := by rw [h1, sub_mul, one_mul, div_mul_cancel₀ _ a0.ne']
  have ηη : η < η1 := by
    have : η * a < η1 * a := by linarith only [e1, ha, hc]
    exact lt_of_mul_lt_mul_right this a0.le
  have η10 : 0 < η1 := η0.trans ηη
  have quad : 0 < (u + a) * η * a * (1 - u * η) + c ^ 2 - c * u * η * (1 + a) := by
    have end1 : 0 < (u + a) * η1 * a * (1 - u * η1) + c ^ 2 - c * u * η1 * (1 + a) := by
      have es : (1 - u * η1) * a = c * (u + a) := by
        have eu : u = 1 - c := by linarith only [hc]
        rw [eu]; linear_combination (-(1 - c)) * e1
      have e : (u + a) * η1 * a * (1 - u * η1) + c ^ 2 - c * u * η1 * (1 + a) = c * (η1 * (u * (u + a - 1) + a ^ 2) + c) := by
        linear_combination (u + a) * η1 * es
      rw [e]
      refine mul_pos c0 (add_pos_of_nonneg_of_pos (mul_nonneg η10.le (add_nonneg (mul_nonneg u0.le (by linarith only [ua])) (sq_nonneg a))) c0)
    have h2 := mul_pos (sub_pos.2 ηη) (pow_pos c0 2)
    have h3 := mul_pos η0 end1
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg η0.le (sub_pos.2 ηη).le) η10.le) (mul_nonneg (mul_nonneg u0.le a0.le) V0.le)
    have : 0 < η1 * ((u + a) * η * a * (1 - u * η) + c ^ 2 - c * u * η * (1 + a)) := by linear_combination h2 + h3 + h4
    exact pos_of_mul_pos_right this η10.le
  have σ0 : 0 < σ := by
    have h2 : η1 ≤ 1 := by rw [h1]; linarith only [div_nonneg c0.le a0.le]
    have h3 := mul_lt_mul_of_pos_left (ηη.trans_le h2) u0
    linarith only [hσ, h3, u1]
  have k3 : k * (u + a) * (1 + η * a) < (u + a) * η * a + c := by
    have L0 : 0 ≤ 1 + η * a := by positivity
    refine (mul_le_mul_of_nonneg_right k2 L0).trans_lt ?_
    rw [← hc, div_mul_eq_mul_div, div_lt_iff₀ σ0, hσ]
    have ec : c * c = c - c * u := by rw [hc]; ring
    linarith only [quad, ec]
  have k4 := mul_lt_mul_of_pos_left k3 (mul_pos η0 a0)
  have e : a * (u + a) + η * a * (1 - u) + k * σ * 0 + k * (u + a) * (1 + η * a) - ((1 - η) * a * (1 + η * a) + k * (1 + η * a) ^ 2) * (u + a) =
      η * a * ((u + a) * (1 - a + η * a) + c - k * (u + a) * (1 + η * a)) := by rw [hc]; ring
  rw [e]; linear_combination k4

/-- The inequality that is left at the end of `corner`. Here `v = 1 / d` and `y` is the distance `x / (1 + β - lam)`. -/
theorem ten_pos {u a β η v lam y d σ : ℝ} (u0 : 0 < u) (uβ : u < β) (βv : β < v) (v1 : v ≤ 1) (η0 : 0 < η) (η1 : η < 1) (ha : 1 - u < (1 - η) * a)
    (av : a < v) (lam0 : 0 ≤ lam) (y0 : 0 ≤ y) (yH : y ≤ v - a - lam) (dv : d * v = 1) (hσ : σ = 1 - u * η) :
    0 < (1 + a) * (1 - v + y) + a * (u + a) + η * a * (1 - u) + (1 - β) * u / ((β + a) * σ) * (u + a) * (1 + η * a)
      - ((1 - η) * a * (1 + η * a) + (1 - β) * u / ((β + a) * σ) * (1 + η * a) ^ 2) * (d * ((u + a) + y * (1 + β - lam))) := by
  have β1 : β < 1 := βv.trans_le v1
  have u1 : u < 1 := uβ.trans β1
  have v0 : 0 < v := u0.trans (uβ.trans βv)
  have a0 : 0 < a := by
    have h : 0 < (1 - η) * a := by linarith only [ha, u1]
    exact pos_of_mul_pos_right h (sub_nonneg.2 η1.le)
  have ua : 1 < u + a := by
    have := mul_lt_mul_of_pos_right (show 1 - η < 1 by linarith only [η0]) a0
    linarith only [this, ha]
  have a1 : a ≤ 1 := av.le.trans v1
  have σ0 : 0 < σ := by
    have := mul_lt_mul_of_pos_left η1 u0
    linarith only [hσ, this, u1]
  have P0 : 0 < β + a := add_pos (u0.trans uβ) a0
  obtain ⟨k0, k1, k2⟩ := k_bounds u0 uβ β1 η1 a0 ha hσ
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - β) * u / ((β + a) * σ) := ⟨_, rfl⟩
  rw [← hk] at k0 k1 k2 ⊢
  have ekσ : k * σ = (1 - β) * u / (β + a) := by
    rw [hk, div_mul_eq_mul_div, mul_div_mul_right _ _ σ0.ne']
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - v + y := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by linarith only [hr, v1, y0]
  have ra : r ≤ 1 - a := by linarith only [hr, yH, lam0]
  obtain ⟨L, L0, L2, hT, hC⟩ : ∃ L : ℝ, 0 ≤ L ∧ L ≤ 2 ∧ d * ((u + a) + y * (1 + β - lam)) - (u + a) ≤ L * r ∧ (a + k * σ) * L ≤ 1 + a := by
    rw [ekσ, hr]
    rcases le_total a u with h | h
    · exact ⟨2, zero_le_two, le_rfl, first_bound (uβ.trans βv).le av.le βv.le v1 v0 lam0 y0 yH dv, coefficient_low u0 uβ β1 h ua⟩
    · refine ⟨max (1 + β) ((u + a) / a), le_max_of_le_left (by linarith only [u0, uβ]), max_le (by linarith only [β1]) ?_,
        second_bound u0.le a0 av.le v1 v0 lam0 y0 yH dv, coefficient_high u0 uβ β1 h a1⟩
      rw [div_le_iff₀ a0]; linarith only [h]
  have hD := step_c u0 u1 a0 a1 η0.le ua hσ k1
  have hB := base_pos u0 u1 a0 η0 ua ha hσ k2
  rw [← hr]
  obtain ⟨c1, hc1⟩ : ∃ c, c = (1 - η) * a * (1 + η * a) + k * (1 + η * a) ^ 2 := ⟨_, rfl⟩
  rw [← hc1] at hD hB ⊢
  obtain ⟨T, hTT⟩ : ∃ T, T = d * ((u + a) + y * (1 + β - lam)) := ⟨_, rfl⟩
  rw [← hTT] at hT ⊢
  have c10 : 0 ≤ c1 := by
    rw [hc1]
    exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 η1.le) a0.le) (by positivity)) (mul_nonneg k0 (sq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left hT c10
  have h2 := mul_le_mul_of_nonneg_right hC r0
  have h3 := mul_le_mul_of_nonneg_right hD (mul_nonneg L0 r0)
  have h4 : L * r ≤ 2 * (1 - a) := mul_le_mul L2 ra r0 zero_le_two
  have V0 : 0 ≤ u + a := by linarith only [ua]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ η * a * (u + a) / 2 from div_nonneg (mul_nonneg (mul_nonneg η0.le a0.le) V0) zero_le_two)
  linarith only [h1, h2, h3, h5, hB]

/-- `W · M > W · w`, for the scalar products. `hF` says that `M · (W - m) ≤ 0` and `hW` that `W · M ≤ W · w`; here `a = J / I`, `κ = c / I`, `i = 1 / I`. -/
theorem corner {d κ i a β u τ lam Z B Y A C b : ℝ} (d1 : 1 ≤ d) (dβ : d * β < 1) (u0 : 0 < u) (uβ : u < β) (τ0 : 0 < τ) (τ1 : τ < 1)
    (dσ : 1 ≤ d * (1 - u * (1 - τ))) (lam0 : 0 < lam) (lamu : lam < u) (Iu : 1 - κ ≤ u) (κτ : κ < τ * a) (iκ : i ≤ κ) (b1 : 1 ≤ b) (Z0 : 0 < Z) (hBu : B ≤ u)
    (hq : 0 ≤ u * Y - A) (hLy : β * Y - A ≤ β - lam) (hLyz : β - lam - (1 - τ) * ((β - lam) * B - (β * A - C)) ≤ β * Y - A)
    (hMz : 0 ≤ (1 - u * (1 - τ)) * B + (u * A - C))
    (h7b : Z - (1 - d * lam) - d * B + (β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C)) ≤ 0)
    (h7c : b * (1 - u * (1 - τ) + (u * Y - A)) + d * ((1 - u * (1 - τ)) * B + (u * A - C)) ≤ (1 - u * (1 - τ)) * Z + (u - B))
    (k1 : d * (lam + a) ≤ 1) (k2 : d * (a + B) ≤ Z) (E : Z * (a * (β * Y - A) + (β * A - C)) ≤ (β - B) * (a + B))
    (hF : (1 - u * (1 - τ)) * ((1 + a - κ) * Z - a - B) + (u * (β * Y - A) - (β * A - C)) + (1 + a - κ) * (u - B) - (β + a) * (u * Y - A) -
      (1 + a - κ + i) * ((1 - u * (1 - τ)) * Z + (u - B) - (1 - u * (1 - τ)) - (u * Y - A)) ≤ 0)
    (hW : b / u * ((1 + a - κ) * (u - B) + (u * (β * Y - A) - (β * A - C)) - (β + a) * (u * Y - A)) ≤ (1 + a - κ) * Z - a - B) : False := by
  have d0 : 0 < d := zero_lt_one.trans_le d1
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / d := ⟨_, rfl⟩
  have dv : d * v = 1 := by rw [hv, mul_one_div_cancel d0.ne']
  have v0 : 0 < v := by rw [hv]; exact div_pos one_pos d0
  have v1 : v ≤ 1 := by rw [hv, div_le_one d0]; exact d1
  have βv : β < v := by rw [hv, lt_div_iff₀ d0]; linarith only [dβ]
  have β1 : β < 1 := βv.trans_le v1
  have u1 : u < 1 := uβ.trans β1
  have β0 : 0 < β := u0.trans uβ
  have κ0 : 0 < κ := by linarith only [Iu, u1]
  have a0 : 0 < a := pos_of_mul_pos_right (κ0.trans κτ) τ0.le
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - τ := ⟨_, rfl⟩
  have η0 : 0 < η := by linarith only [hη, τ1]
  have η1 : η < 1 := by linarith only [hη, τ0]
  have eτ : τ = 1 - η := by linarith only [hη]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 - u * η := ⟨_, rfl⟩
  have eσ : 1 - u * (1 - τ) = σ := by rw [hσ, hη]
  rw [eσ] at dσ hMz h7c hF
  have σ0 : 0 < σ := pos_of_mul_pos_right (zero_lt_one.trans_le dσ) d0.le
  have σ1 : σ ≤ 1 := by linarith only [hσ, mul_pos u0 η0]
  have vσ : v ≤ σ := by rw [hv, div_le_iff₀ d0]; linarith only [dσ]
  have ha : 1 - u < (1 - η) * a := by rw [← eτ]; linarith only [Iu, κτ]
  have av : a < v := by
    have h1 := mul_pos d0 lam0
    rw [hv, lt_div_iff₀ d0]; linarith only [h1, k1]
  have ua : 1 < u + a := by
    have := mul_lt_mul_of_pos_right (show 1 - η < 1 by linarith only [η0]) a0
    linarith only [this, ha]
  obtain ⟨n, hn⟩ : ∃ n, n = β - lam := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = β - B := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ p, p = u - B := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = u * Y - A := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = u * (β * Y - A) - (β * A - C) := ⟨_, rfl⟩
  obtain ⟨Tz, hTz⟩ : ∃ T, T = σ * Z + p0 := ⟨_, rfl⟩
  have p00 : 0 ≤ p0 := by linarith only [hp0, hBu]
  have n0 : 0 < n := by linarith only [hn, lamu, uβ]
  rw [← hqq, ← hp0] at h7c
  rw [← hR, ← hqq, ← hp0, ← hTz] at hF
  rw [← hR, ← hqq, ← hp0] at hW
  rw [← hqq] at hq
  have N00 : 0 ≤ (1 + a - κ) * Z - a - B := by
    have h1 : a + B ≤ Z := by
      rcases le_total 0 (a + B) with h | h
      · exact (le_mul_of_one_le_left h d1).trans k2
      · exact h.trans Z0.le
    have κa : κ < a := κτ.trans (by have := mul_lt_mul_of_pos_right τ1 a0; linarith only [this])
    have := mul_nonneg (sub_nonneg.2 κa.le) Z0.le
    linarith only [this, h1]
  -- `(6)`
  have TzS : σ + q ≤ Tz := by
    have h1 := mul_le_mul_of_nonneg_right b1 (add_nonneg σ0.le hq)
    have h2 := mul_nonneg d0.le hMz
    linarith only [h1, h2, h7c, hTz]
  have six : σ * (1 - B) + R + (1 - β) * q ≤ κ * Tz := by
    have h1 := mul_le_mul_of_nonneg_left TzS (sub_nonneg.2 iκ)
    have e : i * Tz + (κ - i) * (σ + q) - (σ * (1 - B) + R + (1 - β) * q) =
        -(σ * ((1 + a - κ) * Z - a - B) + R + (1 + a - κ) * p0 - (β + a) * q - (1 + a - κ + i) * (Tz - σ - q)) := by rw [hTz]; ring
    linarith only [h1, e, hF]
  -- `(7)`
  have seven : R + (1 + a - κ) * p0 - u * ((1 + a - κ) * Z - a - B) ≤ (β + a) * q := by
    obtain ⟨X, hX⟩ : ∃ X, X = (1 + a - κ) * p0 + R - (β + a) * q := ⟨_, rfl⟩
    rw [← hX] at hW
    have key : X ≤ u * ((1 + a - κ) * Z - a - B) := by
      rcases le_total X 0 with h | h
      · exact h.trans (mul_nonneg u0.le N00)
      · have h1 : X / u ≤ b / u * X := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_left h b1) u0.le
        have := (div_le_iff₀ u0).1 (h1.trans hW)
        linarith only [this]
    linarith only [key, hX]
  -- `(8)`, moved to `κ = τ a`
  have h0 : 0 < 1 - β := sub_pos.2 β1
  have P0 : 0 < β + a := add_pos β0 a0
  have eight : (1 + a) * R + (β + a) * σ * (1 - B) + (1 - β) * (1 + a - κ) * p0 - (1 - β) * u * ((1 + a - κ) * Z - a - B) - (β + a) * κ * Tz ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left six P0.le
    have h2 := mul_le_mul_of_nonneg_left seven h0.le
    linarith only [h1, h2]
  obtain ⟨L0, hL⟩ : ∃ L, L = 1 + η * a := ⟨_, rfl⟩
  have PT : (1 - β) * (u * Z - p0) ≤ (β + a) * Tz := by
    have h1 : (1 - β) * u ≤ (β + a) * σ := by
      have i1 : 1 ≤ β + a := by linarith only [uβ, ua]
      have i2 : u ≤ σ := by linarith only [uβ, βv, vσ]
      have i3 : (1 - β) * u ≤ u := mul_le_of_le_one_left u0.le (by linarith only [β0])
      exact i3.trans (i2.trans (le_mul_of_one_le_left σ0.le i1))
    have h2 := mul_le_mul_of_nonneg_right h1 Z0.le
    have h3 := mul_nonneg h0.le p00
    have h4 := mul_nonneg P0.le p00
    rw [hTz]; linarith only [h2, h3, h4]
  have atτ : (1 + a) * R + (β + a) * σ * (1 - B) + (1 - β) * L0 * p0 - (1 - β) * u * (L0 * Z - a - B) - (β + a) * ((1 - η) * a) * Tz ≤ 0 := by
    have h1 := mul_nonneg (show 0 ≤ τ * a - κ by linarith only [κτ]) (sub_nonneg.2 PT)
    rw [← eτ, show L0 = 1 + a - τ * a by rw [hL, eτ]; ring]
    linarith only [h1, eight]
  -- `(9)`
  obtain ⟨X, hX⟩ : ∃ X, X = v * Z - a - B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = p / Z := ⟨_, rfl⟩
  have htZ : t * Z = p := by rw [ht, div_mul_cancel₀ _ Z0.ne']
  have p0' : 0 < p := by linarith only [hp, hBu, uβ]
  have t0 : 0 < t := by rw [ht]; exact div_pos p0' Z0
  have Et : 0 ≤ (a + B) * t - a * (β * Y - A) - (β * A - C) := by
    have : (a * (β * Y - A) + (β * A - C)) * Z ≤ ((a + B) * t) * Z := by
      have e : ((a + B) * t) * Z = p * (a + B) := by linear_combination (a + B) * htZ
      rw [e, hp]; linarith only [E]
    linarith only [le_of_mul_le_mul_right this Z0]
  have eat : (a + B) * t = v * p - X * t := by rw [hX]; linear_combination v * htZ
  have nine : σ * ((u + a) * n - v * p + X * t) ≤ L0 * R := by
    have h1 : 0 ≤ η * (u * n - (β * A - C)) - (n - (β * Y - A)) - η * (n * p0) := by
      rw [← hn, ← hη] at hLyz
      have e : η * (u * n - (β * A - C)) - (n - (β * Y - A)) - η * (n * p0) = η * (n * B - (β * A - C)) - (n - (β * Y - A)) := by rw [hp0]; ring
      linarith only [e, hLyz]
    have h2 := mul_nonneg (show 0 ≤ u + a by linarith only [ua]) (add_nonneg h1 (mul_nonneg η0.le (mul_nonneg n0.le p00)))
    have h3 := mul_nonneg σ0.le Et
    have e : L0 * R - σ * ((u + a) * n - v * p + X * t) = (u + a) * (η * (u * n - (β * A - C)) - (n - (β * Y - A)) - η * (n * p0) + η * (n * p0)) +
        σ * ((a + B) * t - a * (β * Y - A) - (β * A - C)) := by
      linear_combination L0 * hR - σ * eat + (u * (β * Y - A) - (β * A - C)) * hL + (a * (β * Y - A) + (β * A - C) - (u + a) * n) * hσ
    linarith only [e, h2, h3]
  -- the lower bound, and `p₀ = 0`
  have L00 : 1 ≤ L0 := by linarith only [hL, mul_pos η0 a0]
  have L0p : 0 < L0 := zero_lt_one.trans_le L00
  have eZ : Z = d * ((u + a) + X - p0) := by
    have : v * Z = (u + a) + X - p0 := by rw [hX, hp0]; ring
    linear_combination (-Z) * dv + d * this
  have ep : p = β - u + p0 := by rw [hp, hp0]; ring
  have eB : B = u - p0 := by linarith only [hp0]
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - β) * u / ((β + a) * σ) := ⟨_, rfl⟩
  have ek : k * ((β + a) * σ) = (1 - β) * u := by rw [hk, div_mul_cancel₀ _ (mul_pos P0 σ0).ne']
  have k0 : 0 ≤ k := by rw [hk]; exact div_nonneg (mul_nonneg h0.le u0.le) (mul_pos P0 σ0).le
  have low : (1 + a) * ((u + a) * n - v * (β - u) + X * t) + (β + a) * L0 * (1 - u) + (β + a) * k * L0 * (u + a)
      - ((β + a) * k * L0 ^ 2 + (β + a) * ((1 - η) * a) * L0) * (d * ((u + a) + X)) ≤ 0 := by
    obtain ⟨c, hc⟩ : ∃ c, c = (β + a) * k * L0 ^ 2 + (β + a) * ((1 - η) * a) * L0 := ⟨_, rfl⟩
    rw [← hc]
    have coef : 0 ≤ (β + a) * L0 - (1 + a) * v + (1 - β) * L0 ^ 2 / σ := by
      have h1 : β + a ≤ (β + a) * L0 := le_mul_of_one_le_right P0.le L00
      have h2 : 1 - β ≤ (1 - β) * L0 ^ 2 / σ := by
        rw [le_div_iff₀ σ0]
        exact mul_le_mul_of_nonneg_left (σ1.trans (one_le_pow₀ L00)) h0.le
      have h3 := mul_le_mul_of_nonneg_left v1 (show 0 ≤ 1 + a by linarith only [a0])
      linarith only [h1, h2, h3]
    have eh : (1 - β) * L0 ^ 2 / σ * σ = (1 - β) * L0 ^ 2 := div_mul_cancel₀ _ σ0.ne'
    have key : σ * ((1 + a) * ((u + a) * n - v * (β - u) + X * t) + (β + a) * L0 * (1 - u) + (β + a) * k * L0 * (u + a) - c * (d * ((u + a) + X))
          + p0 * ((β + a) * L0 - (1 + a) * v + (1 - β) * L0 ^ 2 / σ)) =
        L0 * ((1 + a) * R + (β + a) * σ * (1 - B) + (1 - β) * L0 * p0 - (1 - β) * u * (L0 * Z - a - B) - (β + a) * ((1 - η) * a) * Tz)
          - (1 + a) * (L0 * R - σ * ((u + a) * n - v * p + X * t))
          - c * ((d * σ - 1) * p0) - (β + a) * k * L0 * ((L0 - σ) * p0) := by
      rw [hc, hTz, eB, ep, eZ]
      linear_combination p0 * eh + (L0 * (u + a) - L0 ^ 2 * d * ((u + a) + X) + L0 ^ 2 * d * p0 - L0 * p0) * ek
    have h1 := mul_nonpos_of_nonneg_of_nonpos L0p.le atτ
    have h2 := mul_nonneg (show 0 ≤ 1 + a by linarith only [a0]) (sub_nonneg.2 nine)
    have h3 : 0 ≤ c * ((d * σ - 1) * p0) := mul_nonneg (by
      rw [hc]
      exact add_nonneg (mul_nonneg (mul_nonneg P0.le k0) (sq_nonneg _)) (mul_nonneg (mul_nonneg P0.le (mul_nonneg (sub_nonneg.2 η1.le) a0.le)) L0p.le))
      (mul_nonneg (sub_nonneg.2 dσ) p00)
    have h4 : 0 ≤ (β + a) * k * L0 * ((L0 - σ) * p0) := mul_nonneg (mul_nonneg (mul_nonneg P0.le k0) L0p.le) (mul_nonneg (by linarith only [L00, σ1]) p00)
    have h5 := nonpos_of_mul_nonpos_right (show σ * ((1 + a) * ((u + a) * n - v * (β - u) + X * t) + (β + a) * L0 * (1 - u) + (β + a) * k * L0 * (u + a)
        - c * (d * ((u + a) + X)) + p0 * ((β + a) * L0 - (1 + a) * v + (1 - β) * L0 ^ 2 / σ)) ≤ 0 by linarith only [key, h1, h2, h3, h4]) σ0
    have h6 := mul_nonneg p00 coef
    linarith only [h5, h6]
  -- the distance `y`
  have X0 : 0 ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left k2 v0.le
    have e : v * (d * (a + B)) = a + B := by linear_combination (a + B) * dv
    linarith only [h1, e, hX]
  obtain ⟨H, hH⟩ : ∃ H, H = v - lam - a := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by
    have h1 := mul_le_mul_of_nonneg_left k1 v0.le
    have e : v * (d * (lam + a)) = lam + a := by linear_combination (lam + a) * dv
    linarith only [h1, e, hH]
  have xH : X * (1 + t) ≤ H * (1 + n) := by
    have eX : Z - (1 - d * lam) - d * B = d * (X - H) := by rw [hX, hH]; linear_combination (1 - Z) * dv
    have G : β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C) = t * (d * (X - H)) - (d * H) * (β * Y - A - t) +
        d * ((a + B) * t - a * (β * Y - A) - (β * A - C)) := by
      rw [hX, hH]
      linear_combination (-1 : ℝ) * htZ - hp + (β * Y - A - t * Z) * dv
    rw [eX, G] at h7b
    have h1 := mul_nonneg d0.le Et
    have h2 := mul_le_mul_of_nonneg_left (show β * Y - A - t ≤ n - t by linarith only [hLy, hn]) (mul_nonneg d0.le H0)
    have h3 : d * ((X - H) * (1 + t)) ≤ d * (H * (n - t)) := by linarith only [h7b, h1, h2]
    have h4 := le_of_mul_le_mul_left h3 d0
    linarith only [h4]
  have n1 : 0 < 1 + n := by linarith only [n0]
  obtain ⟨y, hy⟩ : ∃ y, y = X / (1 + n) := ⟨_, rfl⟩
  have ey : y * (1 + n) = X := by rw [hy, div_mul_cancel₀ _ n1.ne']
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg X0 n1.le
  have yt : y * (1 + t) ≤ H := by
    refine le_of_mul_le_mul_right ?_ n1
    have e : y * (1 + t) * (1 + n) = X * (1 + t) := by linear_combination (1 + t) * ey
    rw [e]; exact xH
  have yH : y ≤ v - a - lam := by
    have := mul_nonneg y0 t0.le
    linarith only [this, yt, hH]
  have Vx : (u + a) + X ≤ v * ((u + a) + 1 + n) := by
    have h1 : X ≤ H * (1 + n) := (le_mul_of_one_le_right X0 (by linarith only [t0])).trans xH
    have h2 : (u + a) * (1 - v) ≤ (lam + a) * (1 + n) := by
      have g1 : 1 - v ≤ 1 - β := by linarith only [βv]
      have i1 : (u + a) * (1 - v) ≤ (u + a) * (1 - β) := mul_le_mul_of_nonneg_left g1 (by linarith only [ua])
      have end0 : u * (1 - β) ≤ 2 * a * β := by
        have j1 : 1 - β ≤ a := by
          have j2 := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 by linarith only [η0]) a0.le
          linarith only [j2, ha, uβ]
        have j3 := mul_le_mul_of_nonneg_left j1 u0.le
        have j4 := mul_le_mul_of_nonneg_right (show u ≤ 2 * β by linarith only [uβ, β0]) a0.le
        linarith only [j3, j4]
      have i2 : (u + a) * (1 - β) ≤ (lam + a) * (1 + n) := by
        have j1 := mul_nonneg (sub_nonneg.2 lamu.le) (sub_nonneg.2 end0)
        have j2 := mul_nonneg (mul_nonneg lam0.le (sub_nonneg.2 lamu.le)) u0.le
        have j3 := mul_nonneg lam0.le (mul_nonneg (show 0 ≤ u + a by linarith only [ua]) (show 0 ≤ 2 * β - u by linarith only [uβ, β0]))
        have : 0 ≤ u * ((lam + a) * (1 + n) - (u + a) * (1 - β)) := by
          rw [hn]; linear_combination j1 + j3 + j2
        linarith only [nonneg_of_mul_nonneg_right this u0]
      exact i1.trans i2
    have e : H * (1 + n) = v * (1 + n) - (lam + a) * (1 + n) := by rw [hH]; ring
    linarith only [h1, h2, e]
  have VH : (β + a) * y ≤ (u + a) * H + X * t := by
    have h1 : β - u ≤ t * ((u + a) + 1 + n) := by
      refine le_of_mul_le_mul_left ?_ v0
      have i1 : t * ((u + a) + X - p0) = v * p := by
        have : (u + a) + X - p0 = v * Z := by rw [hX, hp0]; ring
        rw [this]; linear_combination v * htZ
      have i2 := mul_le_mul_of_nonneg_left Vx t0.le
      have i3 := mul_nonneg t0.le p00
      have i4 := mul_le_mul_of_nonneg_left (show β - u ≤ p by linarith only [ep, p00]) v0.le
      linarith only [i1, i2, i3, i4]
    have h2 := mul_le_mul_of_nonneg_left h1 y0
    have h3 := mul_le_mul_of_nonneg_left yt (show 0 ≤ u + a by linarith only [ua])
    have e : X * t = y * (1 + n) * t := by rw [ey]
    linarith only [h2, h3, e]
  have T := ten_pos u0 uβ βv v1 η0 η1 ha av lam0.le y0 yH dv hσ
  rw [← hk, show y * (1 + β - lam) = X by rw [← ey, hn]; ring, ← hL] at T
  have h1 := mul_pos P0 T
  have h2 := mul_le_mul_of_nonneg_left VH (show 0 ≤ 1 + a by linarith only [a0])
  have e : (1 + a) * ((u + a) * n - v * (β - u) + X * t) = (β + a) * ((1 + a) * (1 - v) + a * (u + a) - L0 * (1 - u) + η * a * (1 - u))
      + (1 + a) * ((u + a) * H + X * t) := by
    rw [hn, hH, hL]; ring
  linarith only [h1, h2, e, low]

/-- **`W · W > W · M`**: the third cap is above the second one. -/
theorem above_second (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2)
    (hc : 1 ≤ d 3) (d11 : 1 < d 1) (hD : b 1 2 < 1) (hσ : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3)) : 0 < ⟪x 4 - x 0, x 4 - x 6⟫ := by
  have h12 : b 1 2 < d 1 := hD.trans d11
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
  have a0 : 0 < a := H.κ0.trans H.κa
  have eJ : b 3 2 = a * b 3 1 := by rw [ha, div_mul_cancel₀ _ I0.ne']
  have ec : d 3 = κ * b 3 1 := by rw [hκ, div_mul_cancel₀ _ I0.ne']
  obtain ⟨σ, hσσ⟩ : ∃ σ, σ = 1 - u * (1 - τ) := ⟨_, rfl⟩
  have u1 : u < 1 := R.uβ.trans R.β1
  have σ0 : 0 < σ := by linarith only [hσσ, mul_pos R.u0 R.τ0, u1]
  have dσ : 1 ≤ d 1 * σ := by
    have e1 : d 1 * (b 2 1 - d 2 + b 2 3) = (d 1 * σ) * b 2 1 := by rw [R.eτ, R.eb, hσσ]; ring
    rw [e1] at hσ
    exact le_of_mul_le_mul_right (by rwa [one_mul]) F.T.cj.b0
  have κu : 1 - κ ≤ u := by rw [hκ]; exact R.Iu
  have κτ : κ < τ * a := by
    refine lt_of_mul_lt_mul_right (a := b 3 1) ?_ I0.le
    have e : τ * a * b 3 1 = b 3 2 * τ := by rw [eJ]; ring
    rw [← ec, e]; exact R.hJτ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - d 1 * (lam + a) := ⟨_, rfl⟩
  rw [← hΔ] at k3
  have Δ0 : 0 ≤ Δ := by linarith only [k1, hΔ]
  have dβ : d 1 * β < 1 := by rw [mul_comm, ← R.eD]; exact hD
  have Δa : Δ ≤ 1 - a := by
    have := mul_le_mul_of_nonneg_right d11.le a0.le
    have := mul_pos d10 R.lam0
    linarith only [hΔ, ‹1 * a ≤ d 1 * a›, this]
  have nσ : β - lam ≤ σ := by
    have h1 : d 1 * β ≤ d 1 * σ := dβ.le.trans dσ
    linarith only [le_of_mul_le_mul_left h1 d10, R.lam0]
  have n0 : 0 ≤ β - lam := by linarith only [R.lamu, R.uβ]
  have Δn : Δ * (β - lam) ≤ (1 - a) * σ := mul_le_mul Δa nσ n0 (Δ0.trans Δa)
  have du : d 1 * u < 1 := (mul_lt_mul_of_pos_left R.uβ d10).trans dβ
  have j1 : 1 - d 1 * lam < 1 := by linarith only [mul_pos d10 R.lam0]
  have NR : N < 1 + (1 - a) * σ := by
    have h1 : (d 1 - 1 / s) * B ≤ (d 1 - 1 / s) * u := by
      have : 1 / s < 1 := (div_lt_one s0).2 s1
      exact mul_le_mul_of_nonneg_left R.hBu (by linarith only [this, d11])
    have h2 : 1 ≤ (a + u) / s := by rw [one_le_div s0]; linarith only [es, κu]
    have e : N = Z - (a / s + B / s) := by rw [hNN]; ring
    have e2 : (a + u) / s = a / s + u / s := by ring
    have e3 : (d 1 - 1 / s) * B = d 1 * B - B / s := by ring
    have e4 : (d 1 - 1 / s) * u = d 1 * u - u / s := by ring
    linarith only [e, e2, e3, e4, h1, h2, k3, j1, Δn, du]
  have bR : d 2 < 1 + (1 + (1 - a) * σ) := by
    have h1 : d 2 * σ ≤ σ * Z + (u - B) := by
      have j2 := mul_nonneg d20.le R.hq
      have j3 := mul_nonneg d10.le R.hMz
      have := R.h7c
      rw [← hσσ] at this j3
      linarith only [this, j2, j3]
    have h2 : d 2 ≤ Z + u / σ - B / σ := by
      have e : Z + u / σ - B / σ = (σ * Z + (u - B)) / σ := by field_simp; ring
      rw [e, le_div_iff₀ σ0]; exact h1
    have h3 : u / σ - B / σ ≤ d 1 * u - d 1 * B := by
      have i1 : (u - B) / σ ≤ d 1 * (u - B) := by
        rw [div_le_iff₀ σ0]
        have := mul_le_mul_of_nonneg_right dσ (sub_nonneg.2 R.hBu)
        linarith only [this]
      have e1 : (u - B) / σ = u / σ - B / σ := by ring
      linarith only [i1, e1]
    linarith only [h2, h3, k3, j1, Δn, du]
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
  have rm : σ * (1 + (1 - a) * σ) - τ ≤ u := room u1 R.τ0 R.τ1 (by linarith only [κu, κτ]) R.u0 hσσ
  have r2 : u ≤ u / τ := by rw [le_div_iff₀ R.τ0]; exact mul_le_of_le_one_right R.u0.le R.τ1.le
  have E := above_M (b := d 2) (c := d 3) (I := b 3 1) (J := b 3 2) (u := u) (τ := τ) (β := β) (N := N) (P := P) (T := T) R.u0 R.uβ R.β1 R.τ0 R.τ1
    hσσ hb hc cI R.hJτ H.N0 H.TP H.PT H.P0 xP NR bR (rm.trans u1.le) (rm.trans r2)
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
  rw [ek, real_inner_smul_left]; exact mul_pos k0 above

/-- **`W · M > W · w`**: the third cap is not higher than the second one over the base corner `3`. -/
theorem above_corner (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2)
    (hc : 1 ≤ d 3) (d11 : 1 < d 1) (hD : b 1 2 < 1) (hσ : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3)) (hM : ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0) :
    0 < ⟪x 4 - x 0, x 6 - x 3⟫ := by
  have h12 : b 1 2 < d 1 := hD.trans d11
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R, k1, k2, -, E⟩ := shape_of_not hS F hN h12 h13 h23 hb hc d11 hl hm hw
  have I0 := F.T.ck.b0
  have d10 := F.T.ci.d0
  have D2 : 0 < D d b 2 1 3 := F.T.cj.D0
  have D3 : 0 < D d b 3 1 2 := F.T.ck.D0
  obtain ⟨a, ha⟩ : ∃ a, a = b 3 2 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = d 3 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / b 3 1 := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = 1 + a - κ := ⟨_, rfl⟩
  rw [← ha] at k1 k2 E
  obtain ⟨v0, hv0⟩ : ∃ v, v = dir x (1 / s) (a / s) (-(κ / s)) := ⟨_, rfl⟩
  have H := at_W F d11 R hl hm hw ha hκ es k2 hv0
  have s1 := H.s1
  have s0 : 0 < s := zero_lt_one.trans s1
  have eJ : b 3 2 = a * b 3 1 := by rw [ha, div_mul_cancel₀ _ I0.ne']
  have ec : d 3 = κ * b 3 1 := by rw [hκ, div_mul_cancel₀ _ I0.ne']
  have ei : i * b 3 1 = 1 := by rw [hi, one_div_mul_cancel I0.ne']
  have κτ : κ < τ * a := by
    refine lt_of_mul_lt_mul_right (a := b 3 1) ?_ I0.le
    have e : τ * a * b 3 1 = b 3 2 * τ := by rw [eJ]; ring
    rw [← ec, e]; exact R.hJτ
  have iκ : i ≤ κ := by
    refine le_of_mul_le_mul_right ?_ I0
    rw [ei, ← ec]; exact hc
  have dβ : d 1 * β < 1 := by rw [mul_comm, ← R.eD]; exact hD
  have dσ : 1 ≤ d 1 * (1 - u * (1 - τ)) := by
    have e1 : d 1 * (b 2 1 - d 2 + b 2 3) = (d 1 * (1 - u * (1 - τ))) * b 2 1 := by rw [R.eτ, R.eb]; ring
    rw [e1] at hσ
    exact le_of_mul_le_mul_right (by rwa [one_mul]) F.T.cj.b0
  have Iu : 1 - κ ≤ u := by rw [hκ]; exact R.Iu
  -- the products with `σ w + U`
  obtain ⟨σ, hσσ⟩ : ∃ σ, σ = 1 - u * (1 - τ) := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = σ • w + U := ⟨_, rfl⟩
  have eM : D d b 2 1 3 • (x 6 - x 0) = b 2 1 • F0 := by
    rw [hF0, hσσ, F.T.cj.eq, ← hl, ← hm, ← hw, R.hU, R.eτ, R.eb]; module
  have eW : (s + i) • (x 4 - x 0) = s • v0 := by
    have e1 : D d b 3 1 2 • (x 4 - x 0) = (b 3 1 * s) • v0 := by
      rw [F.T.ck.eq, hv0, dir, ec, eJ]
      match_scalars <;> field_simp
      ring
    have e2 : D d b 3 1 2 = b 3 1 * (s + i) := by
      rw [show D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 from rfl, ec, eJ, es]; linear_combination (-1 : ℝ) * ei
    rw [e2, mul_smul, mul_smul] at e1
    exact smul_right_injective _ I0.ne' e1
  have c3 : ⟪w, m⟫ = ⟪m, w⟫ := real_inner_comm _ _
  have vU : ⟪v0, U⟫ = V * (((a * A + C) / s - B) - u * ((a * Y + A) / s - 1)) := by
    have e : U = (l - w) - u • (m - w) := by rw [R.hU]; module
    rw [e, inner_sub_right, real_inner_smul_right, H.vl, H.vm]; ring
  have vF : s * ⟪v0, F0⟫ = V * (σ * (s * Z - a - B) + (u * (β * Y - A) - (β * A - C)) + s * (u - B) - (β + a) * (u * Y - A)) := by
    rw [hF0, inner_add_right, real_inner_smul_right, H.vw, vU]; field_simp; ring
  have mF : ⟪F0, m⟫ = V * (σ * Z + (u - B) - σ - (u * Y - A)) := by
    have em : m = w - (w - m) := by abel
    have mU : ⟪U, m⟫ = V * ((u - B) - (u * Y - A)) := by
      rw [real_inner_comm, em, inner_sub_left, R.wU, R.yU]; ring
    rw [hF0, inner_add_left, real_inner_smul_left, c3, R.pmw, mU]; ring
  have hF : σ * (s * Z - a - B) + (u * (β * Y - A) - (β * A - C)) + s * (u - B) - (β + a) * (u * Y - A) -
      (s + i) * (σ * Z + (u - B) - σ - (u * Y - A)) ≤ 0 := by
    have h1 : ⟪F0, x 4 - x 0⟫ ≤ ⟪F0, m⟫ := by
      have e : x 4 - x 2 = (x 4 - x 0) - m := by rw [hm]; abel
      have h2 := mul_nonpos_of_nonneg_of_nonpos D2.le hM
      rw [← real_inner_smul_left, eM, real_inner_smul_left, e, inner_sub_right] at h2
      linarith only [nonpos_of_mul_nonpos_right h2 F.T.cj.b0]
    have i0 : 0 ≤ i := by rw [hi]; exact div_nonneg zero_le_one I0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg s0.le i0)
    rw [← real_inner_smul_right, eW, real_inner_smul_right, real_inner_comm, vF, mF] at h2
    have : V * (σ * (s * Z - a - B) + (u * (β * Y - A) - (β * A - C)) + s * (u - B) - (β + a) * (u * Y - A) -
        (s + i) * (σ * Z + (u - B) - σ - (u * Y - A))) ≤ 0 := by linear_combination h2
    exact nonpos_of_mul_nonpos_right this R.V0
  by_contra hW
  rw [not_lt] at hW
  have eb21 : b 2 1 = d 2 / u := by rw [R.eb, mul_div_cancel_left₀ _ R.u0.ne']
  have hW' : d 2 / u * ((s * (u - B) + (u * (β * Y - A) - (β * A - C)) - (β + a) * (u * Y - A))) ≤ s * Z - a - B := by
    have eD2 : D d b 2 1 3 = 1 + b 2 1 * σ := by
      rw [show D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 from rfl, hσσ, R.eτ, R.eb]; ring
    have e : x 6 - x 3 = (x 6 - x 0) - w := by rw [hw]; abel
    have h1 : ⟪v0, x 6 - x 3⟫ ≤ 0 := by
      obtain ⟨k, k0, ek⟩ := H.W
      rw [ek, real_inner_smul_left] at hW
      exact nonpos_of_mul_nonpos_right hW k0
    have h2 := mul_nonpos_of_nonneg_of_nonpos D2.le h1
    rw [e, inner_sub_right, mul_sub, ← real_inner_smul_right, eM, real_inner_smul_right, H.vw, eD2] at h2
    have h3 := mul_nonpos_of_nonneg_of_nonpos s0.le h2
    have e3 : s * (b 2 1 * ⟪v0, F0⟫ - (1 + b 2 1 * σ) * (V * (Z - (a + B) / s))) =
        V * (b 2 1 * ((s * (u - B) + (u * (β * Y - A) - (β * A - C)) - (β + a) * (u * Y - A))) - (s * Z - a - B)) := by
      have e4 : s * (V * (Z - (a + B) / s)) = V * (s * Z - a - B) := by field_simp; ring
      linear_combination b 2 1 * vF - (1 + b 2 1 * σ) * e4
    rw [e3] at h3
    rw [← eb21]
    linarith only [nonpos_of_mul_nonpos_right h3 R.V0]
  rw [es] at hF hW'
  rw [hσσ] at hF
  exact corner d11.le dβ R.u0 R.uβ R.τ0 R.τ1 dσ R.lam0 R.lamu Iu κτ iκ hb R.Z0 R.hBu R.hq R.hLy R.hLyz R.hMz R.h7b R.h7c k1 k2 E hF hW'

/-- **The third cap is not beyond the middle corner**: with `b₁₂ < 1` and `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` the solid is locally Rupert. -/
theorem of_not_beyond (hS : Solid x) (F : Frame x d b e f g) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hD : b 1 2 < 1) (hσ : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3)) (hM : ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact hN (level_at_M hS F (hD.trans d11) h13 h23 hb hc d11 (above_second hS F hN h13 h23 hb hc d11 hD hσ)
    (above_corner hS F hN h13 h23 hb hc d11 hD hσ hM))

/-! ### An example -/

/-- A solid of this shape to which `of_not_beyond` applies and `of_determinant` does not. -/
noncomputable def exC : Fin 7 → ℝ³ :=
  ![0, !₂[3/4, 9/8, 5/7], !₂[1/3, 17/8, 0], !₂[6/5, 0, 0], !₂[19/260, 165/104, 5/13], !₂[199/660, 1/22, -45/77], !₂[2179/2645, 3/1058, 260/529]]

theorem exC_solid : Solid exC := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exC j⟫ = ⟪!₂[a, c, e], exC i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], exC j⟫ < ⟪!₂[a, c, e], exC i⟫)) →
      ∃ m, IsOuterNormal exC t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-1275) (-430) 2016 ?_
  on_goal 2 => refine key _ (-40800) (-16280) 68481 ?_
  on_goal 3 => refine key _ (-5100) 800 (-2331) ?_
  on_goal 4 => refine key _ (-5100) 800 (-2569) ?_
  on_goal 5 => refine key _ 0 (-90) (-7) ?_
  on_goal 6 => refine key _ 0 (-520) 3 ?_
  on_goal 7 => refine key _ 5100 2080 (-63) ?_
  on_goal 8 => refine key _ 0 5 7 ?_
  on_goal 9 => refine key _ 2550 (-220) 1953 ?_
  on_goal 10 => refine key _ 5100 2080 (-7679) ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exC, inner3] <;> norm_num)

theorem exC_numbers : IsCapWithNumbers exC 1 2 3 5 (9/8) (5/8) (7/8) ∧ IsCapWithNumbers exC 2 1 3 6 (8/7) (13/6) (9/8) ∧ IsCapWithNumbers exC 3 1 2 4 (1) (4/3) (8/7) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exC]

theorem exC_isLocallyRupert : IsLocallyRupert (univ.image exC) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame exC_solid
  obtain ⟨n1, n2, n3⟩ := exC_numbers
  obtain ⟨e1, e2, e3⟩ := numbers F.T n1
  obtain ⟨e4, e5, e6⟩ := numbers F.T.rot.swap n2
  obtain ⟨e7, -, -⟩ := numbers F.T.rot n3
  refine of_not_beyond exC_solid F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  all_goals try simp only [inner3]
  all_goals norm_num [exC]

/-- The determinant of `of_determinant` is not positive for the example. -/
theorem exC_determinant : ¬ ⟪exC 3 - exC 0, (5/9 : ℝ) • (exC 3 - exC 2) - (exC 3 - exC 1)⟫ * ⟪exC 3 - exC 0, (8/7 : ℝ) • (exC 3 - exC 2) + (4/3 : ℝ) • (exC 3 - exC 1)⟫ <
    ⟪exC 3 - exC 0, exC 3 - exC 0⟫ * ⟪(5/9 : ℝ) • (exC 3 - exC 2) - (exC 3 - exC 1), (8/7 : ℝ) • (exC 3 - exC 2) + (4/3 : ℝ) • (exC 3 - exC 1)⟫ := by
  simp only [inner3]; norm_num [exC]

end Minimality.CapBelowTheMiddleCorner
