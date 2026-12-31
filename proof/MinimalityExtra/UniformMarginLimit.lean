module

public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Uniform margin limit helpers

Reusable lemmas from the independent review of the uniform margin argument
for special positions (`7f/task5-limits/REPORT.md`):

1. `inner_le_neg_of_cone_combo`: a unit vector in the cone spanned by two
   unit vectors `m₁, m₂` inherits a uniform upper bound `≤ -δ`.
2. `exists_simultaneous_lift_on_segment`: if every nonzero nonnegative
   combination of two affine functions on `[0, 1]` takes a negative value
   at some point of `[0, 1]`, then some single point of `[0, 1]` makes
   both functions strictly negative simultaneously.
3. `convexHull_eq_of_subset_convexHull`: adjoining points already inside
   `convexHull ℝ s` leaves the convex hull (and hence the Rupert property)
   unchanged.
-/

open scoped RealInnerProductSpace

namespace MinimalityExtra.UniformMarginLimit

/-- A unit vector written as a nonnegative combination of two unit vectors
inherits any common nonpositive upper bound on the inner product. -/
theorem inner_le_neg_of_cone_combo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m₁ m₂ m v : E} {α₁ α₂ δ : ℝ}
    (hm₁ : ‖m₁‖ = 1) (hm₂ : ‖m₂‖ = 1) (hm : ‖m‖ = 1)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hcomb : m = α₁ • m₁ + α₂ • m₂)
    (hδ : 0 ≤ δ)
    (h₁ : ⟪m₁, v⟫ ≤ -δ) (h₂ : ⟪m₂, v⟫ ≤ -δ) :
    ⟪m, v⟫ ≤ -δ := by
  have hsum : 1 ≤ α₁ + α₂ := by
    calc 1 = ‖m‖ := hm.symm
      _ = ‖α₁ • m₁ + α₂ • m₂‖ := by rw [hcomb]
      _ ≤ ‖α₁ • m₁‖ + ‖α₂ • m₂‖ := norm_add_le _ _
      _ = α₁ * ‖m₁‖ + α₂ * ‖m₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα₁,
          Real.norm_of_nonneg hα₂]
      _ = α₁ + α₂ := by rw [hm₁, hm₂]; ring
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- If two affine functions on `[0, 1]` have no nonzero nonnegative
combination that is everywhere nonnegative on `[0, 1]`, then some single
point `s ∈ [0, 1]` makes both strictly negative simultaneously. -/
theorem exists_simultaneous_neg_of_affine {a₁ b₁ a₂ b₂ : ℝ}
    (h : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        c₁ * (a₁ + b₁ * s) + c₂ * (a₂ + b₂ * s) < 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ a₁ + b₁ * s < 0 ∧ a₂ + b₂ * s < 0 := by
  obtain ⟨s₁, hs₁0, hs₁1, h1s₁⟩ := h 1 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s₂, hs₂0, hs₂1, h2s₂⟩ := h 0 1 (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1s₁ h2s₂
  by_cases h21 : a₂ + b₂ * s₁ < 0
  · exact ⟨s₁, hs₁0, hs₁1, h1s₁, h21⟩
  by_cases h12 : a₁ + b₁ * s₂ < 0
  · exact ⟨s₂, hs₂0, hs₂1, h12, h2s₂⟩
  have h1s₂ : 0 ≤ a₁ + b₁ * s₂ := not_lt.1 h12
  have h2s₁ : 0 ≤ a₂ + b₂ * s₁ := not_lt.1 h21
  have hc₁ : 0 < (a₂ + b₂ * s₁) - (a₂ + b₂ * s₂) := by linarith
  have hc₂ : 0 < (a₁ + b₁ * s₂) - (a₁ + b₁ * s₁) := by linarith
  obtain ⟨s₀, -, -, hneg⟩ :=
    h ((a₂ + b₂ * s₁) - (a₂ + b₂ * s₂))
      ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁))
      hc₁.le hc₂.le (by linarith)
  -- The combination is affine and takes the same value at s₁ and s₂,
  -- hence is constant along the whole line.
  have hconst : ∀ s : ℝ,
      ((a₂ + b₂ * s₁) - (a₂ + b₂ * s₂)) * (a₁ + b₁ * s) +
      ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) * (a₂ + b₂ * s) =
      ((a₂ + b₂ * s₁) - (a₂ + b₂ * s₂)) * (a₁ + b₁ * s₁) +
      ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) * (a₂ + b₂ * s₁) := fun s => by ring
  have hneg_const :
      ((a₂ + b₂ * s₁) - (a₂ + b₂ * s₂)) * (a₁ + b₁ * s₁) +
      ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) * (a₂ + b₂ * s₁) < 0 := by
    rwa [← hconst s₀]
  have hd1 : b₁ * (s₂ - s₁) = (a₁ + b₁ * s₂) - (a₁ + b₁ * s₁) := by ring
  have hne : s₂ - s₁ ≠ 0 := by
    intro he
    rw [he, mul_zero] at hd1
    linarith
  have hb₁_ne : b₁ ≠ 0 := by
    intro hb
    rw [hb] at h1s₁ h1s₂
    linarith
  -- Find the root s_r of f₁(s) = 0, which lies in [0, 1] between s₁ and s₂.
  set s_r : ℝ := -a₁ / b₁
  have h1r : a₁ + b₁ * s_r = 0 := by
    simp only [s_r]; field_simp; ring
  have h2r : a₂ + b₂ * s_r < 0 := by
    have hc := hconst s_r
    rw [h1r, mul_zero, zero_add] at hc
    have : ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) * (a₂ + b₂ * s_r) < 0 := by
      linarith
    exact (mul_neg_iff.1 this).resolve_right (by intro ⟨h, _⟩; linarith) |>.2
  have hsr_mem : 0 ≤ s_r ∧ s_r ≤ 1 := by
    have hs_eq : s_r = s₁ + (-(a₁ + b₁ * s₁)) / ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) *
        (s₂ - s₁) := by
      have : b₁ * (s_r - s₁) = -(a₁ + b₁ * s₁) := by linarith
      rw [← hd1]
      field_simp [hb₁_ne, hne]
      linarith
    have hnum_pos : 0 < -(a₁ + b₁ * s₁) := by linarith
    have ht0 : 0 ≤ -(a₁ + b₁ * s₁) / ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) :=
      div_nonneg hnum_pos.le hc₂.le
    have ht1 : -(a₁ + b₁ * s₁) / ((a₁ + b₁ * s₂) - (a₁ + b₁ * s₁)) ≤ 1 :=
      (div_le_one hc₂).2 (by linarith)
    rw [hs_eq]
    constructor <;> nlinarith
  -- Step slightly from s_r toward s₁ so f₁ < 0 and f₂ stays < 0.
  have hgap : 0 < -(a₂ + b₂ * s_r) := by linarith
  have hden_pos : 0 < 1 + |b₂ * (s₁ - s_r)| := by positivity
  set t : ℝ := min (1 / 2) (-(a₂ + b₂ * s_r) / (2 * (1 + |b₂ * (s₁ - s_r)|)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  set s : ℝ := (1 - t) * s_r + t * s₁
  refine ⟨s, by nlinarith, by nlinarith, ?_, ?_⟩
  · have : a₁ + b₁ * s = (1 - t) * (a₁ + b₁ * s_r) + t * (a₁ + b₁ * s₁) := by
      simp only [s]; ring
    rw [this, h1r]
    nlinarith
  · have : a₂ + b₂ * s = (a₂ + b₂ * s_r) + t * (b₂ * (s₁ - s_r)) := by
      simp only [s]; ring
    rw [this]
    have hab : t * (b₂ * (s₁ - s_r)) ≤ t * |b₂ * (s₁ - s_r)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
    have ht_bd : t ≤ -(a₂ + b₂ * s_r) / (2 * (1 + |b₂ * (s₁ - s_r)|)) :=
      min_le_right _ _
    have hmul : t * (1 + |b₂ * (s₁ - s_r)|) ≤ -(a₂ + b₂ * s_r) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_bd hden_pos.le
      calc t * (1 + |b₂ * (s₁ - s_r)|)
          ≤ -(a₂ + b₂ * s_r) / (2 * (1 + |b₂ * (s₁ - s_r)|)) *
              (1 + |b₂ * (s₁ - s_r)|) := this
        _ = -(a₂ + b₂ * s_r) / 2 := by field_simp
    nlinarith

/-- Simultaneous lift lemma on a compact segment `[a, b]` in `ℝ³`. -/
theorem exists_simultaneous_lift_on_segment {a b m₁ m₂ ω τ : ℝ³}
    (h : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        ⟪c₁ • m₁ + c₂ • m₂,
          Minimality.cross ω ((1 - s) • a + s • b) + τ⟫ < 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ⟪m₁, Minimality.cross ω ((1 - s) • a + s • b) + τ⟫ < 0 ∧
      ⟪m₂, Minimality.cross ω ((1 - s) • a + s • b) + τ⟫ < 0 := by
  have hlin : ∀ m : ℝ³, ∀ s : ℝ,
      ⟪m, Minimality.cross ω ((1 - s) • a + s • b) + τ⟫ =
      ⟪m, Minimality.cross ω a + τ⟫ +
      ⟪m, Minimality.cross ω (b - a)⟫ * s := fun m s => by
    have heq : (1 - s) • a + s • b = a + s • (b - a) := by module
    rw [heq]
    have hcr : Minimality.cross ω (a + s • (b - a)) =
        Minimality.cross ω a + s • Minimality.cross ω (b - a) := by
      ext i
      fin_cases i <;> simp [Minimality.cross] <;> ring
    rw [hcr]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have h' : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        c₁ * (⟪m₁, Minimality.cross ω a + τ⟫ +
              ⟪m₁, Minimality.cross ω (b - a)⟫ * s) +
        c₂ * (⟪m₂, Minimality.cross ω a + τ⟫ +
              ⟪m₂, Minimality.cross ω (b - a)⟫ * s) < 0 := by
    intro c₁ c₂ hc₁ hc₂ hpos
    obtain ⟨s, hs0, hs1, hsneg⟩ := h c₁ c₂ hc₁ hc₂ hpos
    refine ⟨s, hs0, hs1, ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hlin m₁ s, hlin m₂ s] at hsneg
    exact hsneg
  obtain ⟨s, hs0, hs1, h1, h2⟩ := exists_simultaneous_neg_of_affine h'
  exact ⟨s, hs0, hs1, by rwa [hlin m₁ s], by rwa [hlin m₂ s]⟩

/-- Adjoining points already inside `convexHull ℝ s` leaves the convex hull
unchanged. -/
theorem convexHull_eq_of_subset_convexHull {E : Type*} [AddCommGroup E]
    [Module ℝ E] {s t : Set E} (hst : s ⊆ t) (ht : t ⊆ convexHull ℝ s) :
    convexHull ℝ t = convexHull ℝ s :=
  le_antisymm (convexHull_min ht (convex_convexHull ℝ s))
    (convexHull_mono hst)

end MinimalityExtra.UniformMarginLimit
