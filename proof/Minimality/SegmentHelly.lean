module

public import Mathlib

/-!
# 1-D Helly on a segment: finitely many affine forms are simultaneously positive somewhere

For finitely many affine functions `f_i(λ) = (1 - λ) a_i + λ b_i` (values `a_i`, `b_i` at the two ends of a
segment), some interior `λ ∈ (0, 1)` has all `f_i(λ) > 0` iff

* (U) every `f_i` is positive at one of the two ends, and
* (B) for every pair `(i, j)` with `f_i` rising through `0` (`a_i ≤ 0 < b_i`) and `f_j` falling through `0`
  (`b_j ≤ 0 < a_j`) the crossing of `f_i` comes before the crossing of `f_j`, i.e. the determinant
  `a_i b_j - b_i a_j` is negative.

Proof: the strict solution set of one `f_i` is an open half-line `λ > r_i` (rising), `λ < r_j` (falling) or
everything; the rising roots lie in `[0, 1)`, the falling roots in `(0, 1]`.  Pairwise `r_i < r_j` gives a gap.

* `Minimality.exists_on_segment_iff`: the equivalence (pure real arithmetic, Mathlib only).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality

/-- Two finite families of reals with every lower element below every upper one are separated by a point. -/
private theorem exists_sep {ι : Type*} [Fintype ι] (l u : ι → ℝ) (p q : ι → Prop)
    (h : ∀ i j, p i → q j → l i < u j) (h0 : ∀ j, q j → 0 < u j) (h1 : ∀ i, p i → l i < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∀ i, p i → l i < t) ∧ (∀ j, q j → t < u j) := by
  classical
  -- lower end `m = max (0, l i)`, upper end `M = min (1, u j)`
  let A : Finset ℝ := insert 0 ((Finset.univ.filter p).image l)
  let B : Finset ℝ := insert 1 ((Finset.univ.filter q).image u)
  have hA : A.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hB : B.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hAB : A.max' hA < B.min' hB := by
    obtain ⟨a, ha, hmax⟩ : ∃ a ∈ A, A.max' hA = a := ⟨_, A.max'_mem hA, rfl⟩
    obtain ⟨b, hb, hmin⟩ : ∃ b ∈ B, B.min' hB = b := ⟨_, B.min'_mem hB, rfl⟩
    rw [hmax, hmin]
    simp only [A, B, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
    · exact zero_lt_one
    · exact h0 j hj
    · exact h1 i hi
    · exact h i j hi hj
  refine ⟨(A.max' hA + B.min' hB) / 2, ?_, ?_, ?_, ?_⟩
  · have := A.le_max' 0 (Finset.mem_insert_self _ _)
    have := B.min'_le 1 (Finset.mem_insert_self _ _)
    have hB0 : (0:ℝ) < B.min' hB := by
      obtain ⟨b, hb, hmin⟩ : ∃ b ∈ B, B.min' hB = b := ⟨_, B.min'_mem hB, rfl⟩
      rw [hmin]
      simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with rfl | ⟨j, hj, rfl⟩
      · exact zero_lt_one
      · exact h0 j hj
    linarith
  · have hA1 : A.max' hA < 1 := by
      obtain ⟨a, ha, hmax⟩ : ∃ a ∈ A, A.max' hA = a := ⟨_, A.max'_mem hA, rfl⟩
      rw [hmax]
      simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with rfl | ⟨i, hi, rfl⟩
      · exact zero_lt_one
      · exact h1 i hi
    have := B.min'_le 1 (Finset.mem_insert_self _ _)
    linarith
  · intro i hi
    have := A.le_max' (l i) (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩))
    linarith
  · intro j hj
    have := B.min'_le (u j) (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩))
    linarith

end Minimality
