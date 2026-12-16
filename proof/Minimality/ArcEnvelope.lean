module

public import Mathlib

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Minimality.ArcEnvelope

variable {ι : Type*} [Fintype ι]

/-- (H1) or (H2) of Fable's Lemma H. -/
def H1 (a b : ι → ℝ) : Prop := ∃ i, 0 ≤ a i ∧ 0 ≤ b i
def H2 (a b : ι → ℝ) : Prop := ∃ i j, 0 ≤ a i ∧ 0 ≤ b j ∧ a j * b i ≤ a i * b j

theorem helly_of (a b : ι → ℝ) (h : H1 a b ∨ H2 a b) :
    ∀ θ ∈ Set.Icc (0:ℝ) 1, ∃ i, 0 ≤ (1 - θ) * a i + θ * b i := by
  intro θ ⟨h0, h1⟩
  rcases h with ⟨i, hai, hbi⟩ | ⟨i, j, hai, hbj, hab⟩
  · exact ⟨i, by nlinarith⟩
  · by_contra hn
    push Not at hn
    have hi := hn i
    have hj := hn j
    have hθ : 0 < θ := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · subst h; simp at hi; linarith
    have hθ1 : 0 < 1 - θ := by
      rcases h1.lt_or_eq with h | h
      · linarith
      · subst h; simp at hj; linarith
    have e1 : (1 - θ) * a i < -(θ * b i) := by linarith
    have e2 : θ * b j < -((1 - θ) * a j) := by linarith
    have x0 : 0 ≤ (1 - θ) * a i := by positivity
    have y0 : 0 ≤ θ * b j := by positivity
    have : ((1 - θ) * a i) * (θ * b j) < (-(θ * b i)) * (-((1 - θ) * a j)) := by
      have : ((1 - θ) * a i) * (θ * b j) ≤ ((1 - θ) * a i) * (-((1 - θ) * a j)) :=
        mul_le_mul_of_nonneg_left e2.le x0
      have h3 : ((1 - θ) * a i) * (-((1 - θ) * a j)) < (-(θ * b i)) * (-((1 - θ) * a j)) :=
        mul_lt_mul_of_pos_right e1 (by linarith)
      linarith
    have hp : 0 < θ * (1 - θ) := mul_pos hθ hθ1
    have : θ * (1 - θ) * (a i * b j) < θ * (1 - θ) * (a j * b i) := by nlinarith
    have := lt_of_mul_lt_mul_left this hp.le
    linarith

theorem helly_to (a b : ι → ℝ)
    (h : ∀ θ ∈ Set.Icc (0:ℝ) 1, ∃ i, 0 ≤ (1 - θ) * a i + θ * b i) : H1 a b ∨ H2 a b := by
  by_contra hc
  push Not at hc
  obtain ⟨hH1, hH2⟩ := hc
  have hA : ∀ i, 0 ≤ a i → b i < 0 := fun i hi => by
    by_contra hb; push Not at hb; exact hH1 ⟨i, hi, hb⟩
  have hB : ∀ j, 0 ≤ b j → a j < 0 := fun j hj => by
    by_contra ha; push Not at ha; exact hH1 ⟨j, ha, hj⟩
  have hAB : ∀ i j, 0 ≤ a i → 0 ≤ b j → a i * b j < a j * b i := fun i j hi hj => by
    by_contra hn; push Not at hn; exact hH2 ⟨i, j, hi, hj, hn⟩
  let A : Finset ι := univ.filter fun i => 0 ≤ a i
  let B : Finset ι := univ.filter fun i => 0 ≤ b i
  -- thresholds
  let α : ι → ℝ := fun i => a i / (a i - b i)
  let β : ι → ℝ := fun i => a i / (a i - b i)
  have key : ∀ θ, 0 ≤ θ → θ ≤ 1 → (∀ i, 0 ≤ a i → α i < θ) → (∀ j, 0 ≤ b j → θ < β j) → False := by
    intro θ h0 h1 hα hβ
    obtain ⟨i, hi⟩ := h θ ⟨h0, h1⟩
    by_cases hai : 0 ≤ a i
    · have hbi := hA i hai
      have := hα i hai
      have hd : 0 < a i - b i := by linarith
      have : a i < θ * (a i - b i) := (div_lt_iff₀ hd).1 this
      nlinarith
    · push Not at hai
      by_cases hbi : 0 ≤ b i
      · have := hβ i hbi
        have hd : a i - b i < 0 := by linarith
        have : a i < θ * (a i - b i) := (lt_div_iff_of_neg hd).1 this
        nlinarith
      · push Not at hbi
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hai.le), mul_nonneg h0 (neg_nonneg.2 hbi.le)]
  by_cases hAe : A = ∅
  · apply key 0 le_rfl zero_le_one
    · intro i hi; exfalso
      have : i ∈ A := by simp [A, hi]
      simp [hAe] at this
    · intro j hj
      have haj := hB j hj
      have hd : a j - b j < 0 := by linarith
      show 0 < a j / (a j - b j)
      exact div_pos_of_neg_of_neg haj hd
  by_cases hBe : B = ∅
  · apply key 1 zero_le_one le_rfl
    · intro i hi
      have hbi := hA i hi
      have hd : 0 < a i - b i := by linarith
      show a i / (a i - b i) < 1
      rw [div_lt_one hd]; linarith
    · intro j hj; exfalso
      have : j ∈ B := by simp [B, hj]
      simp [hBe] at this
  obtain ⟨i0, hi0, hmax⟩ := A.exists_max_image α (Finset.nonempty_iff_ne_empty.2 hAe)
  obtain ⟨j0, hj0, hmin⟩ := B.exists_min_image β (Finset.nonempty_iff_ne_empty.2 hBe)
  have hai0 : 0 ≤ a i0 := by simpa [A] using hi0
  have hbj0 : 0 ≤ b j0 := by simpa [B] using hj0
  have hbi0 := hA i0 hai0
  have haj0 := hB j0 hbj0
  have hlt : α i0 < β j0 := by
    have hd1 : 0 < a i0 - b i0 := by linarith
    have hd2 : a j0 - b j0 < 0 := by linarith
    show a i0 / (a i0 - b i0) < a j0 / (a j0 - b j0)
    have e : a j0 / (a j0 - b j0) = (-a j0) / (b j0 - a j0) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e, div_lt_div_iff₀ hd1 (by linarith)]
    have := hAB i0 j0 hai0 hbj0
    nlinarith
  have hα0 : 0 ≤ α i0 := div_nonneg hai0 (by linarith)
  have hβ1 : β j0 ≤ 1 := by
    show a j0 / (a j0 - b j0) ≤ 1
    have hd2 : a j0 - b j0 < 0 := by linarith
    rw [div_le_one_of_neg hd2]; linarith
  apply key ((α i0 + β j0) / 2) (by linarith) (by linarith)
  · intro i hi
    have : i ∈ A := by simp [A, hi]
    have := hmax i this
    linarith
  · intro j hj
    have : j ∈ B := by simp [B, hj]
    have := hmin j this
    linarith

/-- **Lemma H** (1-D Helly for affine rows on a closed arc). -/
theorem lemmaH (a b : ι → ℝ) :
    (∀ θ ∈ Set.Icc (0:ℝ) 1, ∃ i, 0 ≤ (1 - θ) * a i + θ * b i) ↔ H1 a b ∨ H2 a b :=
  ⟨helly_to a b, helly_of a b⟩

/-- The open-interval version is equivalent (closedness of a finite union of closed sets). -/
theorem lemmaH_Ioo (a b : ι → ℝ) :
    (∀ θ ∈ Set.Ioo (0:ℝ) 1, ∃ i, 0 ≤ (1 - θ) * a i + θ * b i) ↔ H1 a b ∨ H2 a b := by
  rw [← lemmaH]
  refine ⟨fun h θ hθ => ?_, fun h θ hθ => h θ (Set.Ioo_subset_Icc_self hθ)⟩
  have hS : IsClosed {θ : ℝ | ∃ i, 0 ≤ (1 - θ) * a i + θ * b i} := by
    have : {θ : ℝ | ∃ i, 0 ≤ (1 - θ) * a i + θ * b i} =
        ⋃ i, {θ : ℝ | 0 ≤ (1 - θ) * a i + θ * b i} := by ext; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (by fun_prop)
  have hc : closure (Set.Ioo (0:ℝ) 1) ⊆ {θ : ℝ | ∃ i, 0 ≤ (1 - θ) * a i + θ * b i} :=
    closure_minimal h hS
  rw [closure_Ioo zero_ne_one] at hc
  exact hc hθ

/-- sufficiency of the dual form directly. -/
theorem helly_of_dual (a b : ι → ℝ) (i j : ι) (κ : ℝ) (hκ : 0 ≤ κ) (h1 : 0 ≤ a i + κ * a j)
    (h2 : 0 ≤ b i + κ * b j) : ∀ θ ∈ Set.Icc (0:ℝ) 1, ∃ k, 0 ≤ (1 - θ) * a k + θ * b k := by
  intro θ ⟨h0, h1'⟩
  by_contra hn
  push Not at hn
  have hi := hn i
  have hj := hn j
  nlinarith [mul_nonneg (sub_nonneg.2 h1') h1, mul_nonneg h0 h2, mul_nonneg hκ (neg_nonneg.2 hj.le)]

/-- **Dual form.**  `H1 ∨ H2` iff one ratio `κ ≥ 0` and a pair `i j` make the combined row
`r_i + κ r_j` nonnegative at both ends. -/
theorem lemmaH_dual (a b : ι → ℝ) :
    H1 a b ∨ H2 a b ↔ ∃ i j, ∃ κ : ℝ, 0 ≤ κ ∧ 0 ≤ a i + κ * a j ∧ 0 ≤ b i + κ * b j := by
  constructor
  · rintro (⟨i, hi, hj⟩ | ⟨i, j, hai, hbj, hab⟩)
    · exact ⟨i, i, 0, le_rfl, by simpa using hi, by simpa using hj⟩
    · by_cases h1 : 0 ≤ b i
      · exact ⟨i, j, 0, le_rfl, by simpa using hai, by simpa using h1⟩
      · push Not at h1
        by_cases h2 : 0 ≤ a j
        · exact ⟨j, j, 0, le_rfl, by simpa using h2, by simpa using hbj⟩
        · push Not at h2
          have hbj' : 0 < b j := by
            rcases hbj.lt_or_eq with h | h
            · exact h
            · rw [← h] at hab; nlinarith
          have hne := hbj'.ne'
          refine ⟨i, j, -b i / b j, div_nonneg (by linarith) hbj'.le, ?_, ?_⟩
          · have : a i + (-b i / b j) * a j = (a i * b j - a j * b i) / b j := by
              field_simp; ring
            rw [this]; apply div_nonneg <;> linarith
          · have : b i + (-b i / b j) * b j = 0 := by field_simp; ring
            rw [this]
  · rintro ⟨i, j, κ, hκ, h1, h2⟩
    exact helly_to a b (helly_of_dual a b i j κ hκ h1 h2)

/-- The closes direction: not (H1 or H2) gives a view with all rows negative. -/
theorem lemmaH_closes (a b : ι → ℝ) (h : ¬ (H1 a b ∨ H2 a b)) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ i, (1 - θ) * a i + θ * b i < 0 := by
  by_contra hn
  push Not at hn
  exact h (helly_to a b fun θ hθ => by
    obtain ⟨i, hi⟩ := hn θ hθ
    exact ⟨i, hi⟩)

/-- Satisfiability witness: rows a = (1,-1), b = (-1,1) (H2 with i=1, j=2 equality). -/
example : H2 (ι := Fin 2) ![1, -1] ![-1, 1] := ⟨0, 1, by simp, by simp, by simp⟩
example : ¬ (H1 (ι := Fin 2) ![1, -1] ![-1, 1]) := by
  rintro ⟨i, h1, h2⟩; fin_cases i <;> simp at h1 h2 <;> linarith

/-! ### (B) circle(016) monotonicity -/

/-- Abstract form: `a, b` with nonpositive inner product, `u0 < 0 < u2`: the depths of `a` and `b`
along `u0 a + u2 b` are negative and positive. -/
theorem circle016_abstract {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : V)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ ≤ 0) {u0 u2 : ℝ} (h0 : u0 < 0) (h2 : 0 < u2) :
    ⟪a, u0 • a + u2 • b⟫_ℝ < 0 ∧ 0 < ⟪b, u0 • a + u2 • b⟫_ℝ := by
  have haa : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha
  have hbb : 0 < ⟪b, b⟫_ℝ := real_inner_self_pos.2 hb
  have hba : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  constructor
  · simp only [inner_add_right, inner_smul_right]
    nlinarith [mul_pos_of_neg_of_neg h0 (neg_neg_of_pos haa), mul_nonneg h2.le (neg_nonneg.2 hab)]
  · simp only [inner_add_right, inner_smul_right]
    rw [hba]
    nlinarith [mul_nonneg (neg_nonneg.2 h0.le) (neg_nonneg.2 hab), mul_pos h2 hbb]

/-- **circle(016) depths.**  With vertices `x 1` (origin of the frame), `x 0 = E0`, `x 6 = E2`
and `g02 = ⟪x0 - x1, x6 - x1⟫ ≤ 0` (the OB1 sign `h02 ≥ 0`), every view `W = u0 E0 + u2 E2`
with `u0 < 0 < u2` has depths `z0 < z1 < z6`. -/
theorem circle016_depths {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : Fin 7 → V) (h01 : x 0 ≠ x 1) (h61 : x 6 ≠ x 1)
    (hg : ⟪x 0 - x 1, x 6 - x 1⟫_ℝ ≤ 0) {u0 u2 : ℝ} (h0 : u0 < 0) (h2 : 0 < u2) :
    ⟪x 0, u0 • (x 0 - x 1) + u2 • (x 6 - x 1)⟫_ℝ < ⟪x 1, u0 • (x 0 - x 1) + u2 • (x 6 - x 1)⟫_ℝ ∧
    ⟪x 1, u0 • (x 0 - x 1) + u2 • (x 6 - x 1)⟫_ℝ < ⟪x 6, u0 • (x 0 - x 1) + u2 • (x 6 - x 1)⟫_ℝ := by
  obtain ⟨h1, h2'⟩ := circle016_abstract (x 0 - x 1) (x 6 - x 1) (sub_ne_zero.2 h01)
    (sub_ne_zero.2 h61) hg h0 h2
  rw [inner_sub_left] at h1 h2'
  constructor <;> linarith

end Minimality.ArcEnvelope
