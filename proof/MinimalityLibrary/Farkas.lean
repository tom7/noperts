module

public import MathlibSubset

/-!
# Farkas' lemma and Gordan's lemma for finitely many linear functionals

Each lemma says that one of two things exists: a vector `x` that satisfies some linear inequalities, or a combination of the functionals with
coefficients `c k ≥ 0` that shows that there is no such `x`.

**When to use it.** For a small motion, each contact gives a linear inequality for the velocities. By `gordan`, there is a motion that satisfies
all of them strictly, unless some forces at the contacts are in balance. So it is enough to show that no forces are in balance, and nobody has to
find the motion. `farkas` is for a fact of the form "if these inequalities hold, then this one holds, too": it gives the inequality as a sum of the
others, and so also a bound for how much it can fail if the others fail a little.

* `farkas`: a linear inequality that follows from others is a combination of them.
* `gordan`: some `x` makes all the functionals positive, or a combination of them is zero.

The vector space can be anything, for example a product of several copies of `ℝ³`. (Mathlib has Farkas' lemma for closed cones. Here the cone
is given by finitely many functionals, and nothing has to be closed.)
-/

@[expose] public section

namespace MinimalityLibrary.Farkas

/-- **Farkas' lemma** for finitely many linear functionals, by induction on their number (D. Bartl). -/
theorem farkas {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*} (s : Finset κ) (a : κ → E →ₗ[ℝ] ℝ) (b : E →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ k ∈ s, a k x ≤ 0) → b x ≤ 0) : ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ b = ∑ k ∈ s, c k • a k := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨0, fun _ => le_rfl, LinearMap.ext fun x => le_antisymm (by simpa using h x (by simp)) ?_⟩
    simpa using h (-x) (by simp)
  | insert m s hm ih =>
    -- it is enough to find the coefficients on `s`, and one more for `m`
    have key : ∀ (c : κ → ℝ) (r : ℝ), (∀ k, 0 ≤ c k) → 0 ≤ r → b = r • a m + ∑ k ∈ s, c k • a k →
        ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ b = ∑ k ∈ insert m s, c k • a k := fun c r c0 r0 hb => by
      refine ⟨Function.update c m r, fun k => ?_, ?_⟩
      · rcases eq_or_ne k m with rfl | hk
        · simpa using r0
        · simpa [hk] using c0 k
      · rw [Finset.sum_insert hm, Function.update_self, hb]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hm)]
    by_cases h1 : ∀ x, (∀ k ∈ s, a k x ≤ 0) → b x ≤ 0
    · obtain ⟨c, c0, hc⟩ := ih a b h1
      exact key c 0 c0 le_rfl (by rw [zero_smul, zero_add, hc])
    · push Not at h1
      obtain ⟨y, y1, y2⟩ := h1
      have y3 : 0 < a m y := by
        by_contra h2
        exact absurd (h y fun k hk => (Finset.mem_insert.1 hk).elim (fun e => e ▸ not_lt.1 h2) (y1 k)) y2.not_ge
      obtain ⟨c, c0, hc⟩ := ih (fun k => a k - (a k y / a m y) • a m) (b - (b y / a m y) • a m) fun x hx => by
        have h2 := h (x - (a m x / a m y) • y) fun k hk => by
          rcases Finset.mem_insert.1 hk with rfl | hk
          · simp [y3.ne']
          · have := hx k hk
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul] at this ⊢
            exact le_of_eq_of_le (by ring) this
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul] at h2 ⊢
        exact le_of_eq_of_le (by ring) h2
      refine key c (b y / a m y - ∑ k ∈ s, c k * (a k y / a m y)) c0 (sub_nonneg.2 ?_) ?_
      · exact (Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (c0 k)
          (div_nonpos_of_nonpos_of_nonneg (y1 k hk) y3.le)).trans (div_pos y2 y3).le
      · refine (eq_add_of_sub_eq hc).trans ?_
        simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
        rw [← Finset.sum_smul]
        module

/-- **Gordan's lemma**: some `x` makes finitely many linear functionals positive, unless they are in balance. -/
theorem gordan {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*} [Fintype κ] (a : κ → E →ₗ[ℝ] ℝ)
    (h : ∀ c : κ → ℝ, (∀ k, 0 ≤ c k) → ∑ k, c k • a k = 0 → ∀ k, c k = 0) : ∃ x, ∀ k, 0 < a k x := by
  by_contra! hx
  obtain ⟨c, c0, hc⟩ := farkas Finset.univ (fun k => LinearMap.snd ℝ E ℝ - (a k).comp (LinearMap.fst ℝ E ℝ)) (LinearMap.snd ℝ E ℝ)
    fun ⟨x, r⟩ hr => by
      obtain ⟨k, hk⟩ := hx x
      have := hr k (Finset.mem_univ k)
      simp only [LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.comp_apply, LinearMap.fst_apply] at this ⊢
      linarith
  have h1 := h c c0 (LinearMap.ext fun x => by
    have := LinearMap.congr_fun hc (x, 0)
    simpa [LinearMap.sum_apply] using this)
  have h2 := LinearMap.congr_fun hc (0, 1)
  simp [h1] at h2

end MinimalityLibrary.Farkas
