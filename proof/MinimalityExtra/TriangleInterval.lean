module

public import MinimalityExtra.SlidingSides
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# The interval test for balanced triangle arcs beside a closed crossing (Task 35)

Formalizes the exact projected-velocity criterion from `7f/review-ortho/REPORT.md`:

For a ray family `U(t) = u + t • b` entering an open arc from a crossing view `u`,
a side vector `d` of a pentagon `i` whose ends have opposite depths at `u`,
angular velocity `ω(t) = cross (U t) d + t • w`, and translation `τ(t) = t • τ`:

1. `projected_velocity_eq`:
   `cross (ω t) x + τ t = (⟪U t, x⟫) • d + t • (cross w x + τ) - ⟪d, x⟫ • U t`.
   Thus modulo multiples of the viewing direction `U(t)`, the velocity at `x` is
   represented by `V(t, x) = (⟪U t, x⟫) • d + t • (cross w x + τ)`.
2. `screen_normal_dot_velocity_eq`:
   For any edge vector `e`, `⟪cross (U t) e, cross (ω t) x + τ t⟫ = ⟪cross (U t) e, V(t, x)⟫`,
   because `⟪cross (U t) e, U t⟫ = 0`.
3. `quadratic_expand`:
   The contact slack `f(t) = ⟪cross (u + t • b) e, (⟪u + t • b, x⟫) • d + t • (cross w x + τ)⟫`
   expands identically as `f₀ + t * f₁ + t ^ 2 * f₂` with explicit coefficients:
   - `f₀ = ⟪u, x⟫ * ⟪cross u e, d⟫`
   - `f₁ = ⟪b, x⟫ * ⟪cross u e, d⟫ + ⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫`
   - `f₂ = ⟪b, x⟫ * ⟪cross b e, d⟫ + ⟪cross b e, cross w x + τ⟫`.
4. `f0_zero_of_depth_zero` and `f0_zero_of_parallel_side`:
   The two structural zero sources:
   - If `⟪u, x⟫ = 0`, then `f₀ = 0`.
   - If `⟪cross u e, d⟫ = 0` (every side `e` coalescing on pentagon `i` at `u`),
     then `f₀ = 0`, and `f₁` retains the term `⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫`.
5. `exists_pos_interval_of_f0_pos` and `exists_pos_interval_of_f0_zero_f1_pos`:
   If `f₀ > 0`, or if `f₀ = 0` and `f₁ > 0`, then `f(t) > 0` on some open interval
   `(0, δ)` with `δ > 0`.
6. `exists_common_interval_of_leading_pos`:
   For a finite family of contact rows, if every row has either `f₀ > 0` or
   (`f₀ = 0` and `f₁ > 0`), then there exists a single `δ > 0` such that
   **every** row is strictly positive throughout `(0, δ)`.
7. `exists_common_interval_persist`:
   Strict positivity of the leading coefficients (`f₀ > 0` on non-forced rows,
   `f₁ > 0` on forced-zero rows) persists on a neighborhood of the parameters.
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.TriangleInterval

/-- The representative projected velocity `V(t, x) = (⟪U, x⟫) • d + t • (cross w x + τ)`. -/
noncomputable def projVel (U d w τ x : ℝ³) (t : ℝ) : ℝ³ :=
  ⟪U, x⟫ • d + t • (cross w x + τ)

/-- **Vector triple product identity (Task 35, part 1):**
`cross (cross U d + t • w) x + t • τ = projVel U d w τ x t - ⟪d, x⟫ • U`. -/
theorem projected_velocity_eq (U d w τ x : ℝ³) (t : ℝ) :
    cross (cross U d + t • w) x + t • τ = projVel U d w τ x t - ⟪d, x⟫ • U := by
  ext i
  fin_cases i <;>
    simp [projVel, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The viewing-direction term `-⟪d, x⟫ • U` vanishes against every screen normal `cross U e`. -/
theorem screen_normal_dot_view (U e : ℝ³) : ⟪cross U e, U⟫ = 0 := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- **Projected velocity pairing identity:**
The exact rigid-motion slack against screen normal `cross U e` equals the
pairing with the representative velocity `projVel U d w τ x t`. -/
theorem screen_normal_dot_velocity_eq (U e d w τ x : ℝ³) (t : ℝ) :
    ⟪cross U e, cross (cross U d + t • w) x + t • τ⟫ =
      ⟪cross U e, projVel U d w τ x t⟫ := by
  rw [projected_velocity_eq, inner_sub_right, real_inner_smul_right,
      screen_normal_dot_view, mul_zero, sub_zero]

/-- Constant coefficient `f₀` of the quadratic contact slack. -/
noncomputable def coeff0 (u e d x : ℝ³) : ℝ :=
  ⟪u, x⟫ * ⟪cross u e, d⟫

/-- Linear coefficient `f₁` of the quadratic contact slack. -/
noncomputable def coeff1 (u b e d w τ x : ℝ³) : ℝ :=
  ⟪b, x⟫ * ⟪cross u e, d⟫ + ⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫

/-- Quadratic coefficient `f₂` of the quadratic contact slack. -/
noncomputable def coeff2 (b e d w τ x : ℝ³) : ℝ :=
  ⟪b, x⟫ * ⟪cross b e, d⟫ + ⟪cross b e, cross w x + τ⟫

/-- **Exact quadratic expansion (Task 35, part 1):**
Along `U(t) = u + t • b`, the rigid-motion contact slack equals
`f₀ + t * f₁ + t ^ 2 * f₂`. -/
theorem quadratic_expand (u b e d w τ x : ℝ³) (t : ℝ) :
    ⟪cross (u + t • b) e, cross (cross (u + t • b) d + t • w) x + t • τ⟫ =
      coeff0 u e d x + t * coeff1 u b e d w τ x + t ^ 2 * coeff2 b e d w τ x := by
  rw [screen_normal_dot_velocity_eq]
  simp [projVel, coeff0, coeff1, coeff2, cross,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Structural zero source 1: if a vertex has zero depth at `u`, then `f₀ = 0`. -/
theorem f0_zero_of_depth_zero {u e d x : ℝ³} (h : ⟪u, x⟫ = 0) :
    coeff0 u e d x = 0 := by
  simp [coeff0, h]

/-- Structural zero source 2: if a side `e` coalesces with `d` at `u`
(`⟪cross u e, d⟫ = 0`), then `f₀ = 0`. -/
theorem f0_zero_of_parallel_side {u e d x : ℝ³} (h : ⟪cross u e, d⟫ = 0) :
    coeff0 u e d x = 0 := by
  simp [coeff0, h]

/-- On a coalescing side (`⟪cross u e, d⟫ = 0`), `f₁` simplifies to
`⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫`, retaining the
derivative of the side normal along `b`. -/
theorem f1_of_parallel_side {u b e d w τ x : ℝ³} (h : ⟪cross u e, d⟫ = 0) :
    coeff1 u b e d w τ x = ⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫ := by
  simp [coeff1, h]

/-- **Quadratic sign criterion (case `f₀ > 0`):** -/
theorem exists_pos_interval_of_f0_pos {f₀ f₁ f₂ : ℝ} (h₀ : 0 < f₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → 0 < f₀ + t * f₁ + t ^ 2 * f₂ := by
  let B := |f₁| + |f₂| + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (f₀ / (2 * B)), lt_min one_pos (div_pos h₀ (by linarith)), ?_⟩
  intro t ht0 htδ
  have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
  have htB : t < f₀ / (2 * B) := lt_of_lt_of_le htδ (min_le_right _ _)
  have h1 : -(t * |f₁|) ≤ t * f₁ := by
    have := neg_abs_le f₁; nlinarith
  have h2 : -(t * |f₂|) ≤ t ^ 2 * f₂ := by
    have hsq : t ^ 2 ≤ t := by nlinarith
    have := neg_abs_le f₂
    nlinarith [abs_nonneg f₂]
  have htB' : t * (2 * B) < f₀ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp htB
  dsimp only [B] at htB'
  nlinarith

/-- **Quadratic sign criterion (case `f₀ = 0, f₁ > 0`):** -/
theorem exists_pos_interval_of_f0_zero_f1_pos {f₁ f₂ : ℝ} (h₁ : 0 < f₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → 0 < 0 + t * f₁ + t ^ 2 * f₂ := by
  let B := |f₂| + 1
  have hB : 0 < B := by positivity
  refine ⟨f₁ / (2 * B), div_pos h₁ (by linarith), ?_⟩
  intro t ht0 htδ
  have h2 : -(t * B) ≤ t * f₂ := by
    have := neg_abs_le f₂
    dsimp only [B]; nlinarith
  have htB : t * (2 * B) < f₁ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp htδ
  nlinarith

/-- **Common positive interval for a finite family of quadratic rows:**
If every row has either `f₀ > 0` or (`f₀ = 0` and `f₁ > 0`), then a single
`δ > 0` makes every row strictly positive on `(0, δ)`. -/
theorem exists_common_interval_of_leading_pos {ι : Type*} [Fintype ι]
    (f₀ f₁ f₂ : ι → ℝ)
    (h : ∀ i, 0 < f₀ i ∨ (f₀ i = 0 ∧ 0 < f₁ i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : ι) (t : ℝ), 0 < t → t < δ →
      0 < f₀ i + t * f₁ i + t ^ 2 * f₂ i := by
  classical
  have hex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      0 < f₀ i + t * f₁ i + t ^ 2 * f₂ i := by
    intro i
    rcases h i with h0 | ⟨hz, h1⟩
    · exact exists_pos_interval_of_f0_pos h0
    · rw [hz]; exact exists_pos_interval_of_f0_zero_f1_pos h1
  choose δ hδ_pos hδ using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image δ
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image δ
    refine ⟨s.min' hs_ne, ?_, ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
      rw [← hi]; exact hδ_pos i
    · intro i t ht0 ht
      exact hδ i t ht0 (lt_of_lt_of_le ht (Finset.min'_le s (δ i) (Finset.mem_image_of_mem δ (Finset.mem_univ i))))
  · refine ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- **Explicit lower-bound certificate on `(0, T]`:**
Directly matches `review-ortho/check.py`: if `f₀ > 0` and
`f₀ - T * |f₁| - T^2 * |f₂| > 0`, then `f₀ + t f₁ + t² f₂ > 0` for all `0 < t ≤ T`. -/
theorem pos_on_Ioc_of_f0_bound {f₀ f₁ f₂ T : ℝ}
    (hT : 0 < T) (hb : 0 < f₀ - T * |f₁| - T ^ 2 * |f₂|) :
    ∀ t : ℝ, 0 < t → t ≤ T → 0 < f₀ + t * f₁ + t ^ 2 * f₂ := by
  intro t ht0 htT
  have h1 : -(T * |f₁|) ≤ t * f₁ := by
    have ha := neg_abs_le f₁
    have hle : t * |f₁| ≤ T * |f₁| := mul_le_mul_of_nonneg_right htT (abs_nonneg f₁)
    nlinarith
  have h2 : -(T ^ 2 * |f₂|) ≤ t ^ 2 * f₂ := by
    have ha := neg_abs_le f₂
    have hsq : t ^ 2 ≤ T ^ 2 := by nlinarith
    have hle : t ^ 2 * |f₂| ≤ T ^ 2 * |f₂| := mul_le_mul_of_nonneg_right hsq (abs_nonneg f₂)
    nlinarith
  linarith

/-- **Explicit lower-bound certificate for forced-zero rows on `(0, T]`:**
If `f₀ = 0` and `f₁ - T * |f₂| > 0`, then `t * f₁ + t^2 * f₂ > 0` for all `0 < t ≤ T`. -/
theorem pos_on_Ioc_of_f1_bound {f₁ f₂ T : ℝ}
    (_hT : 0 < T) (hb : 0 < f₁ - T * |f₂|) :
    ∀ t : ℝ, 0 < t → t ≤ T → 0 < 0 + t * f₁ + t ^ 2 * f₂ := by
  intro t ht0 htT
  have h2 : -(T * |f₂|) ≤ t * f₂ := by
    have ha := neg_abs_le f₂
    have hle : t * |f₂| ≤ T * |f₂| := mul_le_mul_of_nonneg_right htT (abs_nonneg f₂)
    nlinarith
  nlinarith

/-- **Connection to `SlidingSides.freeAt_of_outline` (Task 35 step 1):**
Given a cyclic outline `r : ZMod k → ℝ³` along `U(t) = u + t • b` with fixed
sides on `(0, δ₀)` and a common nondegenerate side pair `(i, j)`, if the
leading coefficients `(f₀, f₁)` of every side-endpoint contact row satisfy
`f₀ > 0` or (`f₀ = 0` and `f₁ > 0`), then there exists `δ ∈ (0, δ₀]` such that
`FreeAt V (u + t • b)` holds for every `t ∈ (0, δ)`. -/
theorem freeAt_on_Ioo_of_outline_leading_pos
    {V : Finset ℝ³} {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} {u b d w τ : ℝ³} {i j : ZMod k} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hr : ∀ m, r m ∈ V)
    (hs : ∀ t, 0 < t → t < δ₀ → ∀ m, IsStrictSide V (r m) (r (m + 1)) (u + t • b))
    (hK : ∀ t, 0 < t → t < δ₀ → det3 (r (i + 1) - r i) (r (j + 1) - r j) (u + t • b) ≠ 0)
    (hlead : ∀ m (p : Bool),
      let x := if p then r (m + 1) else r m
      let e := r (m + 1) - r m
      let f₀ := ⟪u, x⟫ * ⟪cross u e, d⟫
      let f₁ := ⟪b, x⟫ * ⟪cross u e, d⟫ + ⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫
      0 < f₀ ∨ (f₀ = 0 ∧ 0 < f₁))
    (horient : ∀ (t : ℝ) (m : ZMod k) (v : ℝ³),
      det3 (r (m + 1) - r m) v (u + t • b) = ⟪cross (u + t • b) (r (m + 1) - r m), v⟫) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ t, 0 < t → t < δ → FreeAt V (u + t • b) := by
  let idx := ZMod k × Bool
  let f₀ : idx → ℝ := fun ⟨m, p⟩ =>
    let x := if p then r (m + 1) else r m
    ⟪u, x⟫ * ⟪cross u (r (m + 1) - r m), d⟫
  let f₁ : idx → ℝ := fun ⟨m, p⟩ =>
    let x := if p then r (m + 1) else r m
    let e := r (m + 1) - r m
    ⟪b, x⟫ * ⟪cross u e, d⟫ + ⟪u, x⟫ * ⟪cross b e, d⟫ + ⟪cross u e, cross w x + τ⟫
  let f₂ : idx → ℝ := fun ⟨m, p⟩ =>
    let x := if p then r (m + 1) else r m
    let e := r (m + 1) - r m
    ⟪b, x⟫ * ⟪cross b e, d⟫ + ⟪cross b e, cross w x + τ⟫
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_common_interval_of_leading_pos f₀ f₁ f₂
    (fun ⟨m, p⟩ => hlead m p)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, fun t ht0 ht => ?_⟩
  have ht0' : t < δ₀ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht1' : t < δ₁ := lt_of_lt_of_le ht (min_le_right _ _)
  refine SlidingSides.freeAt_of_outline hr (hs t ht0 ht0') (hK t ht0 ht0')
    (ω := cross (u + t • b) d + t • w) (τ := t • τ) fun m => ?_
  constructor
  · rw [horient t m, quadratic_expand]
    exact hpos (m, false) t ht0 ht1'
  · rw [horient t m, quadratic_expand]
    exact hpos (m, true) t ht0 ht1'

/-- **Neighborhood persistence of leading-positive interval tests (Task 35):**
Given a parameter space `P` with topology, a finite family of contact rows
whose quadratic coefficients `(f₀ i p, f₁ i p, f₂ i p)` depend continuously on
`p` at `p₀`, and a subset `forced : ι → Prop` on which `f₀ i p = 0` holds
identically near `p₀`: if every non-forced row satisfies `0 < f₀ i p₀` and every
forced row satisfies `0 < f₁ i p₀`, then there is a neighborhood `U ∈ nhds p₀`
such that for **every** `p ∈ U`, there exists `δ > 0` making all rows strictly
positive throughout `(0, δ)`. -/
theorem exists_common_interval_persist {P ι : Type*} [TopologicalSpace P] [Fintype ι]
    (forced : ι → Prop)
    (f₀ f₁ f₂ : ι → P → ℝ)
    (p₀ : P)
    (hf₀_zero : ∀ i, forced i → ∀ᶠ p in nhds p₀, f₀ i p = 0)
    (hf₀_cont : ∀ i, ¬ forced i → ContinuousAt (f₀ i) p₀)
    (hf₁_cont : ∀ i, forced i → ContinuousAt (f₁ i) p₀)
    (hf₀_pos : ∀ i, ¬ forced i → 0 < f₀ i p₀)
    (hf₁_pos : ∀ i, forced i → 0 < f₁ i p₀) :
    ∀ᶠ p in nhds p₀, ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : ι) (t : ℝ), 0 < t → t < δ →
        0 < f₀ i p + t * f₁ i p + t ^ 2 * f₂ i p := by
  have hev : ∀ᶠ p in nhds p₀, ∀ i : ι, 0 < f₀ i p ∨ (f₀ i p = 0 ∧ 0 < f₁ i p) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hf : forced i
    · filter_upwards [hf₀_zero i hf, (hf₁_cont i hf).eventually (lt_mem_nhds (hf₁_pos i hf))]
        with p hz h1
      exact Or.inr ⟨hz, h1⟩
    · filter_upwards [(hf₀_cont i hf).eventually (lt_mem_nhds (hf₀_pos i hf))] with p h0
      exact Or.inl h0
  filter_upwards [hev] with p hp
  exact exists_common_interval_of_leading_pos (fun i => f₀ i p) (fun i => f₁ i p)
    (fun i => f₂ i p) hp

end MinimalityExtra.TriangleInterval
