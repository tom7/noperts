module

public import MinimalityExtra.UniformMarginLimit

@[expose] public section

/-!
# Uniform margin limit theorem helpers (Task 16)

Completes the analytical limit steps from `7f/task5-limits/REPORT.md` on top
of `MinimalityExtra.UniformMarginLimit`:

1. `exists_subseq_limit_motion`: From uniformly bounded motions `u, ω, τ : ℕ → ℝ³`
   with `‖u j‖ = 1`, `‖ω j‖ ≤ M`, `‖τ j‖ ≤ M`, extract a strictly increasing
   subsequence along which `(u, ω, τ) → (u₀, ω₀, τ₀)` with `‖u₀‖ = 1`,
   `‖ω₀‖ ≤ M`, `‖τ₀‖ ≤ M`.
2. `margin_passes_to_limit`: Along convergent sequences `m j → m₀`, `x j → x₀`,
   `ω j → ω₀`, `τ j → τ₀`, the uniform inequality
   `⟪m j, cross (ω j) (x j) + τ j⟫ ≤ -δ` passes to the limit
   `⟪m₀, cross ω₀ x₀ + τ₀⟫ ≤ -δ`.
3. `limit_corner_has_single_lift`: For a corner fiber segment `[a, b]` with
   linearly independent unit side normals `m₁, m₂`, if every nonzero
   nonnegative combination `m = c₁ • m₁ + c₂ • m₂` has a point on `[a, b]`
   where `⟪m / ‖m‖, cross ω x + τ⟫ ≤ -δ` (`δ > 0`), then a **single** lift
   `x = (1 - t) • a + t • b` (`t ∈ [0, 1]`) satisfies both
   `⟪m₁, cross ω x + τ⟫ < 0` and `⟪m₂, cross ω x + τ⟫ < 0` simultaneously.
-/

open scoped RealInnerProductSpace Topology
open Filter Minimality MinimalityExtra.UniformMarginLimit

namespace MinimalityExtra.UniformMarginTheorem

/-- Continuity of `cross` on `ℝ³ × ℝ³`. -/
theorem continuous_cross : Continuous (fun p : ℝ³ × ℝ³ => cross p.1 p.2) := by
  have hpi : Continuous (fun p : ℝ³ × ℝ³ => fun i : Fin 3 => cross p.1 p.2 i) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [cross] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

/-- **Step 1 (Compactness of motions):** Any sequence of unit views `u` and
uniformly bounded velocities `ω, τ` has a convergent subsequence with unit
limit view and the same velocity bounds. -/
theorem exists_subseq_limit_motion (u ω τ : ℕ → ℝ³) (M : ℝ)
    (hu : ∀ j, ‖u j‖ = 1) (hω : ∀ j, ‖ω j‖ ≤ M) (hτ : ∀ j, ‖τ j‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ ω₀ τ₀ : ℝ³),
      StrictMono φ ∧
      ‖u₀‖ = 1 ∧ ‖ω₀‖ ≤ M ∧ ‖τ₀‖ ≤ M ∧
      Tendsto (u ∘ φ) atTop (𝓝 u₀) ∧
      Tendsto (ω ∘ φ) atTop (𝓝 ω₀) ∧
      Tendsto (τ ∘ φ) atTop (𝓝 τ₀) := by
  set K : Set (ℝ³ × ℝ³ × ℝ³) :=
    Metric.sphere (0 : ℝ³) 1 ×ˢ (Metric.closedBall (0 : ℝ³) M ×ˢ Metric.closedBall (0 : ℝ³) M)
  have hKc : IsCompact K :=
    (isCompact_sphere (0 : ℝ³) 1).prod
      ((isCompact_closedBall (0 : ℝ³) M).prod (isCompact_closedBall (0 : ℝ³) M))
  have hmem : ∀ j, (u j, ω j, τ j) ∈ K := fun j =>
    ⟨by simp [hu j],
     by simp [Metric.mem_closedBall, hω j],
     by simp [Metric.mem_closedBall, hτ j]⟩
  obtain ⟨⟨u₀, ω₀, τ₀⟩, ⟨hu₀, hω₀, hτ₀⟩, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  refine ⟨φ, u₀, ω₀, τ₀, hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Metric.mem_sphere] using hu₀
  · simpa [Metric.mem_closedBall] using hω₀
  · simpa [Metric.mem_closedBall] using hτ₀
  · exact (continuous_fst.tendsto _).comp hlim
  · exact (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  · exact (continuous_snd.comp continuous_snd |>.tendsto _).comp hlim

/-- **Step 2 (Limit of the uniform margin inequality):** If `m, x, ω, τ`
converge and `⟪m j, cross (ω j) (x j) + τ j⟫ ≤ -δ` for all `j`, then the
same inequality holds in the limit. -/
theorem margin_passes_to_limit {m x ω τ : ℕ → ℝ³} {m₀ x₀ ω₀ τ₀ : ℝ³} {δ : ℝ}
    (hm : Tendsto m atTop (𝓝 m₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hineq : ∀ j, ⟪m j, cross (ω j) (x j) + τ j⟫ ≤ -δ) :
    ⟪m₀, cross ω₀ x₀ + τ₀⟫ ≤ -δ := by
  have hcross : Tendsto (fun j => cross (ω j) (x j)) atTop (𝓝 (cross ω₀ x₀)) :=
    (continuous_cross.tendsto (ω₀, x₀)).comp (hω.prodMk_nhds hx)
  have hvel : Tendsto (fun j => cross (ω j) (x j) + τ j) atTop (𝓝 (cross ω₀ x₀ + τ₀)) :=
    hcross.add hτ
  have hdot : Tendsto (fun j => ⟪m j, cross (ω j) (x j) + τ j⟫) atTop
      (𝓝 ⟪m₀, cross ω₀ x₀ + τ₀⟫) :=
    hm.inner hvel
  exact le_of_tendsto hdot (Eventually.of_forall hineq)

/-- **Step 3 (Single lift on a limit corner fiber segment):**
For a corner fiber segment `[a, b]` and linearly independent unit side normals
`m₁, m₂` (`c₁ • m₁ + c₂ • m₂ ≠ 0` whenever `c₁, c₂ ≥ 0` are not both zero),
if every unit direction `m` in the nonnegative cone of `{m₁, m₂}` has a point
`x ∈ [a, b]` with `⟪m, cross ω x + τ⟫ ≤ -δ` (`δ > 0`), then there exists a
**single** lift `x = (1 - t) • a + t • b` (`t ∈ [0, 1]`) satisfying both
`⟪m₁, cross ω x + τ⟫ < 0` and `⟪m₂, cross ω x + τ⟫ < 0` simultaneously. -/
theorem limit_corner_has_single_lift {a b m₁ m₂ ω τ : ℝ³} {δ : ℝ}
    (hδ : 0 < δ)
    (hcone_ne : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ → c₁ • m₁ + c₂ • m₂ ≠ 0)
    (hcover : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ⟪‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂),
          cross ω ((1 - t) • a + t • b) + τ⟫ ≤ -δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ⟪m₁, cross ω ((1 - t) • a + t • b) + τ⟫ < 0 ∧
      ⟪m₂, cross ω ((1 - t) • a + t • b) + τ⟫ < 0 := by
  have hlin : ∀ (m : ℝ³) (t : ℝ),
      ⟪m, cross ω ((1 - t) • a + t • b) + τ⟫ =
        (1 - t) * ⟪m, cross ω a + τ⟫ + t * ⟪m, cross ω b + τ⟫ := by
    intro m t
    have hc : cross ω ((1 - t) • a + t • b) = (1 - t) • cross ω a + t • cross ω b := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    have ha : (1 - t) • cross ω a + t • cross ω b + τ =
        (1 - t) • (cross ω a + τ) + t • (cross ω b + τ) := by module
    rw [hc, ha, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hneg : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        c₁ * ((1 - t) * ⟪m₁, cross ω a + τ⟫ + t * ⟪m₁, cross ω b + τ⟫) +
        c₂ * ((1 - t) * ⟪m₂, cross ω a + τ⟫ + t * ⟪m₂, cross ω b + τ⟫) < 0 := by
    intro c₁ c₂ hc1 hc2 hcsum
    obtain ⟨t, ht0, ht1, ht⟩ := hcover c₁ c₂ hc1 hc2 hcsum
    refine ⟨t, ht0, ht1, ?_⟩
    have hnorm_pos : 0 < ‖c₁ • m₁ + c₂ • m₂‖ := norm_pos_iff.mpr (hcone_ne c₁ c₂ hc1 hc2 hcsum)
    rw [real_inner_smul_left] at ht
    have hcomb_neg : ⟪c₁ • m₁ + c₂ • m₂, cross ω ((1 - t) • a + t • b) + τ⟫ < 0 := by
      have : ⟪c₁ • m₁ + c₂ • m₂, cross ω ((1 - t) • a + t • b) + τ⟫ ≤
          ‖c₁ • m₁ + c₂ • m₂‖ * (-δ) := by
        have := mul_le_mul_of_nonneg_left ht hnorm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
      nlinarith
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hlin m₁ t, hlin m₂ t] at hcomb_neg
    exact hcomb_neg
  have hneg' : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        c₁ * (⟪m₁, cross ω a + τ⟫ + (⟪m₁, cross ω b + τ⟫ - ⟪m₁, cross ω a + τ⟫) * t) +
        c₂ * (⟪m₂, cross ω a + τ⟫ + (⟪m₂, cross ω b + τ⟫ - ⟪m₂, cross ω a + τ⟫) * t) < 0 := by
    intro c₁ c₂ hc1 hc2 hcsum
    obtain ⟨t, ht0, ht1, ht⟩ := hneg c₁ c₂ hc1 hc2 hcsum
    exact ⟨t, ht0, ht1, by linarith⟩
  obtain ⟨t, ht0, ht1, h1, h2⟩ := exists_simultaneous_neg_of_affine hneg'
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · rw [hlin m₁ t]; linarith
  · rw [hlin m₂ t]; linarith

/-- **Support-point maximization passes to the limit (Task 16):**
If `x j → x₀` and `m j → m₀`, and every `x j` maximizes `⟪m j, ·⟫` over a
sequence of points `y j` with `y j → y₀` (e.g. from Hausdorff convergence),
then `⟪m₀, y₀⟫ ≤ ⟪m₀, x₀⟫`. -/
theorem support_max_passes_to_limit {m x y : ℕ → ℝ³} {m₀ x₀ y₀ : ℝ³}
    (hm : Tendsto m atTop (𝓝 m₀))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hmax : ∀ j, ⟪m j, y j⟫ ≤ ⟪m j, x j⟫) :
    ⟪m₀, y₀⟫ ≤ ⟪m₀, x₀⟫ := by
  have hL : Tendsto (fun j => ⟪m j, y j⟫) atTop (𝓝 ⟪m₀, y₀⟫) := hm.inner hy
  have hR : Tendsto (fun j => ⟪m j, x j⟫) atTop (𝓝 ⟪m₀, x₀⟫) := hm.inner hx
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hmax)

/-- **Boundary normal approximation on a compact corner fiber (Task 16):**
If a sequence of interior unit cone directions `m j → m₀` admits points
`x j` in a compact set `F` (the same limiting corner fiber) satisfying
`⟪m j, cross ω (x j) + τ⟫ ≤ -δ`, then `F` contains a point `x₀ ∈ F`
satisfying `⟪m₀, cross ω x₀ + τ⟫ ≤ -δ`. -/
theorem boundary_normal_margin_on_compact {F : Set ℝ³} (hF : IsCompact F)
    {m : ℕ → ℝ³} {m₀ ω τ : ℝ³} {δ : ℝ}
    (hm : Tendsto m atTop (𝓝 m₀))
    (hpt : ∀ j, ∃ x ∈ F, ⟪m j, cross ω x + τ⟫ ≤ -δ) :
    ∃ x₀ ∈ F, ⟪m₀, cross ω x₀ + τ⟫ ≤ -δ := by
  choose x hxF hx using hpt
  obtain ⟨x₀, hx₀F, φ, hφ, hlim⟩ := hF.tendsto_subseq hxF
  refine ⟨x₀, hx₀F, ?_⟩
  exact margin_passes_to_limit (hm.comp hφ.tendsto_atTop) hlim
    tendsto_const_nhds tendsto_const_nhds (fun j => hx (φ j))

/-- **Extending uniform margin from interior cone normals to the closed cone (Task 16):**
If every **strictly interior** unit cone normal `(c₁ > 0, c₂ > 0)` admits a lift
on the fiber segment `[(1 - t) • a + t • b, t ∈ [0, 1]]` with margin `≤ -δ`,
then **every** nonzero nonnegative cone normal `(c₁ ≥ 0, c₂ ≥ 0, c₁ + c₂ > 0)`
admits such a lift — directly discharging the `hcover` hypothesis of
`limit_corner_has_single_lift`. -/
theorem hcover_of_interior_cone {m₁ m₂ a b ω τ : ℝ³} {δ : ℝ}
    (hcone_ne : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ → c₁ • m₁ + c₂ • m₂ ≠ 0)
    (hint : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ⟪‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂),
          cross ω ((1 - t) • a + t • b) + τ⟫ ≤ -δ) :
    ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ⟪‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂),
          cross ω ((1 - t) • a + t • b) + τ⟫ ≤ -δ := by
  intro c₁ c₂ hc1 hc2 hcsum
  let F : Set ℝ³ := (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc 0 1
  have hF : IsCompact F :=
    isCompact_Icc.image (by fun_prop)
  let seq : ℕ → ℝ³ := fun n =>
    let d₁ : ℝ := c₁ + 1 / (n + 1 : ℝ)
    let d₂ : ℝ := c₂ + 1 / (n + 1 : ℝ)
    ‖d₁ • m₁ + d₂ • m₂‖⁻¹ • (d₁ • m₁ + d₂ • m₂)
  let target : ℝ³ := ‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂)
  have hinv_t : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hvec : Tendsto (fun n : ℕ => (c₁ + 1 / (n + 1 : ℝ)) • m₁ + (c₂ + 1 / (n + 1 : ℝ)) • m₂)
      atTop (𝓝 (c₁ • m₁ + c₂ • m₂)) := by
    have h1 : Tendsto (fun n : ℕ => c₁ + 1 / (n + 1 : ℝ)) atTop (𝓝 c₁) := by
      simpa using tendsto_const_nhds.add hinv_t
    have h2 : Tendsto (fun n : ℕ => c₂ + 1 / (n + 1 : ℝ)) atTop (𝓝 c₂) := by
      simpa using tendsto_const_nhds.add hinv_t
    exact (h1.smul_const m₁).add (h2.smul_const m₂)
  have hne0 : ‖c₁ • m₁ + c₂ • m₂‖ ≠ 0 := norm_ne_zero_iff.mpr (hcone_ne c₁ c₂ hc1 hc2 hcsum)
  have hseq : Tendsto seq atTop (𝓝 target) :=
    (hvec.norm.inv₀ hne0).smul hvec
  have hpt : ∀ n : ℕ, ∃ x ∈ F, ⟪seq n, cross ω x + τ⟫ ≤ -δ := fun n => by
    have hd1 : 0 < c₁ + 1 / (n + 1 : ℝ) := by positivity
    have hd2 : 0 < c₂ + 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨t, ht0, ht1, ht⟩ := hint (c₁ + 1 / (n + 1 : ℝ)) (c₂ + 1 / (n + 1 : ℝ)) hd1 hd2
    exact ⟨(1 - t) • a + t • b, ⟨t, ⟨ht0, ht1⟩, rfl⟩, ht⟩
  obtain ⟨x₀, ⟨t, ⟨ht0, ht1⟩, rfl⟩, hx₀⟩ :=
    boundary_normal_margin_on_compact hF hseq hpt
  exact ⟨t, ht0, ht1, hx₀⟩

/-- **Hook-up (Task 16):** Combines `hcover_of_interior_cone` directly with
    `limit_corner_has_single_lift`. -/
theorem limit_corner_has_single_lift_of_interior_cone
    {m₁ m₂ a b ω τ : ℝ³} {δ : ℝ} (hδ : 0 < δ)
    (hcone_ne : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ → c₁ • m₁ + c₂ • m₂ ≠ 0)
    (hint : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ⟪‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂),
          cross ω ((1 - t) • a + t • b) + τ⟫ ≤ -δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ⟪m₁, cross ω ((1 - t) • a + t • b) + τ⟫ < 0 ∧
      ⟪m₂, cross ω ((1 - t) • a + t • b) + τ⟫ < 0 :=
  limit_corner_has_single_lift hδ hcone_ne
    (hcover_of_interior_cone hcone_ne hint)

/-- **Simultaneous single-lift selection over finitely many corners (Task 16):**
If every corner `k : κ` of the limiting shadow has a fiber segment `[a k, b k]`
satisfying the interior-cone uniform margin hypothesis `hint k` for the same
limiting motion `(ω, τ)` and margin `δ > 0`, then there exists a simultaneous
choice of single lifts `x : κ → ℝ³` with `x k ∈ [a k, b k]` making every
incident side normal strictly inward at every corner simultaneously. -/
theorem exists_simultaneous_lifts_of_interior_cones {κ : Type*}
    (m₁ m₂ a b : κ → ℝ³) (ω τ : ℝ³) {δ : ℝ} (hδ : 0 < δ)
    (hcone_ne : ∀ (k : κ) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      c₁ • m₁ k + c₂ • m₂ k ≠ 0)
    (hint : ∀ (k : κ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ⟪‖c₁ • m₁ k + c₂ • m₂ k‖⁻¹ • (c₁ • m₁ k + c₂ • m₂ k),
          cross ω ((1 - t) • a k + t • b k) + τ⟫ ≤ -δ) :
    ∃ x : κ → ℝ³,
      (∀ k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x k = (1 - t) • a k + t • b k) ∧
      (∀ k, ⟪m₁ k, cross ω (x k) + τ⟫ < 0 ∧ ⟪m₂ k, cross ω (x k) + τ⟫ < 0) := by
  have hex : ∀ k : κ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ⟪m₁ k, cross ω ((1 - t) • a k + t • b k) + τ⟫ < 0 ∧
      ⟪m₂ k, cross ω ((1 - t) • a k + t • b k) + τ⟫ < 0 := fun k =>
    limit_corner_has_single_lift_of_interior_cone hδ (hcone_ne k) (hint k)
  choose t ht0 ht1 hm1 hm2 using hex
  exact ⟨fun k => (1 - t k) • a k + t k • b k,
    fun k => ⟨t k, ht0 k, ht1 k, rfl⟩,
    fun k => ⟨hm1 k, hm2 k⟩⟩

end MinimalityExtra.UniformMarginTheorem
