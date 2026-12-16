module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.RowLimit


/-- Closed-row limit, branch-dependent row types. -/
theorem exists_branch_closed_dep {κ : Type*} [Fintype κ] (ι : κ → Type*)
    (A B : ∀ k, ι k → ℝ) (ε0 : ℝ) (hε0 : 0 < ε0)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε0 → ∃ k, ∀ i, 0 ≤ A k i + ε * B k i) :
    ∃ k, ∀ i, 0 ≤ A k i := by
  by_contra hcon
  push Not at hcon
  choose i hi using hcon
  set δ : κ → ℝ := fun k => -A k (i k) / (|B k (i k)| + 1) with hδ
  have hδpos : ∀ k, 0 < δ k := fun k => by
    have := hi k
    have : 0 < |B k (i k)| + 1 := by positivity
    exact div_pos (by linarith) this
  have hex : ∃ ε : ℝ, 0 < ε ∧ ε < ε0 ∧ ∀ k, ε < δ k := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨ε0 / 2, by positivity, by linarith, fun k => (IsEmpty.false k).elim⟩
    · obtain ⟨k0, hk0⟩ := Finite.exists_min δ
      have := hδpos k0
      refine ⟨min (ε0 / 2) (δ k0 / 2), lt_min (by positivity) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun k => ?_⟩
      have h1 := min_le_right (ε0 / 2) (δ k0 / 2)
      have := hk0 k
      linarith
  obtain ⟨ε, hε, hεlt, hεδ⟩ := hex
  obtain ⟨k, hk⟩ := h ε hε hεlt
  have h1 := hk (i k)
  have h2 := hεδ k
  have hpos : 0 < |B k (i k)| + 1 := by positivity
  have h3 : ε * (|B k (i k)| + 1) < -A k (i k) := by
    have := (lt_div_iff₀ hpos).1 h2
    exact this
  have h4 : B k (i k) ≤ |B k (i k)| := le_abs_self _
  nlinarith

/-- Closed-row limit, common row type. -/
theorem exists_branch_closed {κ ι : Type*} [Fintype κ] (A B : κ → ι → ℝ)
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε0 → ∃ k, ∀ i, 0 ≤ A k i + ε * B k i) :
    ∃ k, ∀ i, 0 ≤ A k i :=
  exists_branch_closed_dep (fun _ => ι) A B ε0 hε0 h

/-- Finite sum version. -/
theorem exists_pos_inner_of_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : Type*} (s : Finset J) (c : J → ℝ) (v : J → E) (w1 : E)
    (hc : ∀ j ∈ s, 0 ≤ c j) (h : w1 = ∑ j ∈ s, c j • v j) (hw1 : w1 ≠ 0) :
    ∃ j ∈ s, 0 < (inner ℝ (v j) w1) := by
  by_contra hcon
  push Not at hcon
  have hsum : (inner ℝ (w1) w1) = ∑ j ∈ s, c j * (inner ℝ (v j) w1) := by
    have e : (inner ℝ w1 w1) = inner ℝ (∑ j ∈ s, c j • v j) w1 :=
      congrArg (fun x => inner ℝ x w1) h
    simpa [inner_smul_left, sum_inner] using e
  have : ∑ j ∈ s, c j * (inner ℝ (v j) w1) ≤ 0 :=
    Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hc j hj) (hcon j hj)
  have h0 : (inner ℝ (w1) w1) ≤ 0 := hsum ▸ this
  exact hw1 (real_inner_self_nonpos.1 h0)

theorem not_both_nonpos_of_between {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w0 w1 w2 : E) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : w1 = α • w0 + β • w2)
    (hw1 : w1 ≠ 0) : ¬ ((inner ℝ (w0) w1) ≤ 0 ∧ (inner ℝ (w2) w1) ≤ 0) := by
  rintro ⟨h0, h2⟩
  have hs : (inner ℝ (w1) w1) = α * (inner ℝ (w0) w1) + β * (inner ℝ (w2) w1) := by
    have e : (inner ℝ w1 w1) = inner ℝ (α • w0 + β • w2) w1 :=
      congrArg (fun x => inner ℝ x w1) h
    simpa [inner_add_left, inner_smul_left] using e
  have : (inner ℝ (w1) w1) ≤ 0 := by
    rw [hs]; nlinarith [mul_nonneg hα (neg_nonneg.2 h0), mul_nonneg hβ (neg_nonneg.2 h2)]
  exact hw1 (real_inner_self_nonpos.1 this)

end Minimality.RowLimit

