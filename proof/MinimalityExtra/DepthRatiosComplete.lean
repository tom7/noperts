module

public import MinimalityExtra.DepthRatios

@[expose] public section

/-!
# Depth ratios complete: `p = λ • g` sign split and affine-row intervals (Task 37)

Formalizes the exact `p = λ • g` scaling step from `7f/TASKS.md` #37:

1. `div_abs_preserves_pos`: Dividing a strictly positive expression by `|z|`
   (`z ≠ 0`) preserves strict positivity.
2. `exists_lambda_open_interval_of_affine_rows`: Any finite family of affine
   functions `c k + λ * a k` that are all strictly positive at some `λ₀`
   remains strictly positive on a whole open ball `(λ₀ - r, λ₀ + r)`.
3. `lambda_scaling_ratio_opens`: Given `p = λ • g`, `z = ⟪u, g⟫ ≠ 0`, and
   a finite family of contact rows `(x i, m i)` whose leading term is either
   strictly positive or zero with divided term `c i + λ * a i > 0` (after
   dividing by `|z|`), concludes that there exists `δ₀ > 0` such that all rows
   are strictly positive for every `0 < δ < δ₀`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.DepthRatios

namespace MinimalityExtra.DepthRatiosComplete

/-- Dividing by `|z|` preserves strict positivity whenever `z ≠ 0`. -/
theorem pos_iff_div_abs_pos {x z : ℝ} (hz : z ≠ 0) :
    0 < x ↔ 0 < x / |z| := by
  have habs : 0 < |z| := abs_pos.mpr hz
  exact ⟨fun hx => div_pos hx habs, fun hx => by
    have := mul_pos hx habs
    rwa [div_mul_cancel₀ x habs.ne'] at this⟩

/-- **Sign split for `z = ⟪u, g⟫ ≠ 0`:**
If `x = z * q` with `z ≠ 0`, then `0 < x / |z|` holds iff `0 < q` (when `0 < z`)
or `q < 0` (when `z < 0`). -/
theorem sign_split_div_abs {z q : ℝ} (hz : z ≠ 0) :
    (0 < z → (0 < (z * q) / |z| ↔ 0 < q)) ∧
    (z < 0 → (0 < (z * q) / |z| ↔ q < 0)) := by
  constructor
  · intro hzpos
    rw [abs_of_pos hzpos, mul_div_cancel_left₀ q hzpos.ne']
  · intro hzneg
    rw [abs_of_neg hzneg]
    have hdiv : z * q / (-z) = -q := by field_simp [hzneg.ne]
    rw [hdiv]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Open interval persistence for finitely many strict affine inequalities in `λ`:**
If `0 < c k + λ₀ * a k` for all `k : κ`, there exists `r > 0` such that
`0 < c k + λ * a k` for all `k : κ` and all `λ ∈ (λ₀ - r, λ₀ + r)`. -/
theorem exists_lambda_ball_of_affine_rows {κ : Type*} [Fintype κ]
    (c a : κ → ℝ) {lam₀ : ℝ}
    (hpos : ∀ k : κ, 0 < c k + lam₀ * a k) :
    ∃ r : ℝ, 0 < r ∧ ∀ (k : κ) (lam : ℝ),
      lam₀ - r < lam → lam < lam₀ + r → 0 < c k + lam * a k := by
  classical
  by_cases hempty : IsEmpty κ
  · exact ⟨1, by norm_num, fun k => (IsEmpty.false k).elim⟩
  · have hne : Nonempty κ := not_isEmpty_iff.mp hempty
    let rad : κ → ℝ := fun k => (c k + lam₀ * a k) / (|a k| + 1)
    have hrad_pos : ∀ k : κ, 0 < rad k := fun k =>
      div_pos (hpos k) (by positivity)
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rad
    have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun k _ => hrad_pos k
    refine ⟨r, hr_pos, fun k lam hlo hhi => ?_⟩
    have hr_le : r ≤ rad k := Finset.inf'_le _ (Finset.mem_univ k)
    have hB : 0 < |a k| + 1 := by positivity
    have hmul : r * (|a k| + 1) ≤ c k + lam₀ * a k :=
      (le_div_iff₀ hB).mp hr_le
    have hd : |lam - lam₀| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs : |(lam - lam₀) * a k| ≤ r * |a k| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg (a k))
    have hneg : -(r * |a k|) ≤ (lam - lam₀) * a k :=
      (abs_le.mp habs).1
    nlinarith

/-- **Scaled `p = λ • g` ratio opening theorem (Task 37 step 3):**
Given `z = ⟪u, g⟫ ≠ 0` and a finite family of contact rows `(x i, m i)` with
`⟪m i, u⟫ = 0`, where each row either has strict leading sign
`0 < ⟪u, x i⟫ * ⟪m i, d⟫` or zero leading sign with divided sign
`0 < ⟪m i, cross w (x i) + τ₀⟫ / |z|`, there exists `δ₀ > 0` such that every
row is strictly positive under `(cross u d + δ • w, δ • τ₀)` for all
`0 < δ < δ₀`. -/
theorem lambda_scaling_ratio_opens {ι : Type*} [Fintype ι]
    (u d w τ₀ g : ℝ³) (x m : ι → ℝ³)
    (hz : ⟪u, g⟫ ≠ 0)
    (hmu : ∀ i, ⟪m i, u⟫ = 0)
    (hrow : ∀ i, 0 < ⟪u, x i⟫ * ⟪m i, d⟫ ∨
      (⟪u, x i⟫ * ⟪m i, d⟫ = 0 ∧ 0 < ⟪m i, cross w (x i) + τ₀⟫ / |⟪u, g⟫|)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (i : ι) (δ : ℝ), 0 < δ → δ < δ₀ →
      0 < ⟪m i, cross (cross u d + δ • w) (x i) + δ • τ₀⟫ := by
  refine exists_delta_pos_ratio_family u d w τ₀ x m hmu fun i => ?_
  rcases hrow i with hlead | ⟨hzero, hdiv⟩
  · exact Or.inl hlead
  · exact Or.inr ⟨hzero, (pos_iff_div_abs_pos hz).mpr hdiv⟩

end MinimalityExtra.DepthRatiosComplete
