module

public import MinimalityExtra.PentagonCycle

@[expose] public section

/-!
# Strict interior ray extension to `m` pairwise independent views (Task 44.2)

Formalizes the perturbation step that extends a single strict interior ray
`u₀ ∈ nF⊥` (satisfying finitely many strict linear inequalities `0 < ⟪u₀, gⱼ⟫`)
to `m` pairwise linearly independent views `u : Fin m → ℝ³` in `nF⊥` (in
particular `m = 6` for pentagons and `m = 8` for hexagons) all satisfying the
same strict inequalities!

Also proves strict monotonicity of the two-ray ratio `(u(t) · d₁) / (u(t) · d₂)`
along `u(t) = (1 - t) • d₁ + t • d₂` using `PentagonCycle.ratio_deriv_numerator_neg`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.PentagonCycle

namespace MinimalityExtra.PentagonCycleEndpoint

/-- **Perturbing an interior ray `u₀ ∈ nF⊥` along a transverse vector `w ∈ nF⊥`
gives `m` pairwise linearly independent views preserving any finite set of
strict linear inequalities!**
For `u(k) = u₀ + ((k : ℝ) * ε) • w` with `ε > 0` small enough:
1. `⟪u k, nF⟫ = 0` for all `k : Fin m`;
2. `cross (u i) (u j) ≠ 0` for all `i ≠ j`;
3. `0 < ⟪u k, g j⟫` for all `k : Fin m` and all `j : Fin p`. -/
theorem m_views_of_strict_interior_ray {m p : ℕ}
    {nF u₀ w : ℝ³} {g : Fin p → ℝ³}
    (hun : ⟪u₀, nF⟫ = 0) (hwn : ⟪w, nF⟫ = 0)
    (hindep : cross u₀ w ≠ 0)
    (hpos : ∀ j : Fin p, 0 < ⟪u₀, g j⟫) :
    ∃ u : Fin m → ℝ³,
      (∀ k, ⟪u k, nF⟫ = 0) ∧
      (∀ i j : Fin m, i ≠ j → cross (u i) (u j) ≠ 0) ∧
      (∀ k : Fin m, ∀ j : Fin p, 0 < ⟪u k, g j⟫) := by
  classical
  -- Choose ε > 0 so small that for every j and k < m, |k * ε * ⟪w, g j⟫| < ⟪u₀, g j⟫.
  have hex : ∃ ε : ℝ, 0 < ε ∧
      ∀ k : Fin m, ∀ j : Fin p, ((k : ℕ) : ℝ) * ε * |⟪w, g j⟫| < ⟪u₀, g j⟫ := by
    by_cases hp : p = 0
    · refine ⟨1, zero_lt_one, fun _ j => (by have := j.isLt; omega : False).elim⟩
    · have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hp⟩, Finset.mem_univ _⟩
      let M : ℝ := (Finset.univ : Finset (Fin p)).sup' hne (fun j => |⟪w, g j⟫|) + 1
      let δ : ℝ := (Finset.univ : Finset (Fin p)).inf' hne (fun j => ⟪u₀, g j⟫)
      have hM_pos : 0 < M := by
        have h0 : 0 ≤ (Finset.univ : Finset (Fin p)).sup' hne (fun j => |⟪w, g j⟫|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |⟪w, g j⟫|)
            (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hp⟩))
        linarith
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ => hpos j
      let ε := δ / (2 * ((m : ℝ) + 1) * M)
      refine ⟨ε, div_pos hδ_pos (by positivity), fun k j => ?_⟩
      have hle_M : |⟪w, g j⟫| ≤ M := by
        have h1 := Finset.le_sup' (fun j => |⟪w, g j⟫|) (Finset.mem_univ j)
        linarith
      have hle_δ : δ ≤ ⟪u₀, g j⟫ := Finset.inf'_le (fun j => ⟪u₀, g j⟫) (Finset.mem_univ j)
      have hk_le : ((k : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        have : (k : ℕ) < m := k.isLt
        exact_mod_cast (by omega : (k : ℕ) ≤ m + 1)
      have h1 : ((k : ℕ) : ℝ) * ε * |⟪w, g j⟫| ≤ ((m : ℝ) + 1) * ε * M := by
        have hεp : 0 ≤ ε := (div_pos hδ_pos (by positivity)).le
        have ha : ((k : ℕ) : ℝ) * ε ≤ ((m : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right hk_le hεp
        exact mul_le_mul ha hle_M (abs_nonneg _) (mul_nonneg (by positivity) hεp)
      have h2 : ((m : ℝ) + 1) * ε * M = δ / 2 := by
        dsimp [ε]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1, hM_pos.ne']
      linarith
  obtain ⟨ε, hε_pos, hε⟩ := hex
  let u : Fin m → ℝ³ := fun k => u₀ + (((k : ℕ) : ℝ) * ε) • w
  refine ⟨u, ?_, ?_, ?_⟩
  · intro k
    dsimp [u]
    rw [inner_add_left, real_inner_smul_left, hun, hwn, mul_zero, add_zero]
  · intro i j hij
    have hcr : cross (u i) (u j) =
        ((((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * ε) • cross u₀ w := by
      dsimp [u]
      ext c; fin_cases c <;> simp [cross] <;> ring
    rw [hcr]
    refine smul_ne_zero (mul_ne_zero ?_ hε_pos.ne') hindep
    intro hsub
    have heq_nat : (j : ℕ) = (i : ℕ) := by
      exact_mod_cast (sub_eq_zero.mp hsub)
    exact hij (Fin.ext heq_nat.symm)
  · intro k j
    dsimp [u]
    rw [inner_add_left, real_inner_smul_left]
    have hbnd := hε k j
    have hke_nn : 0 ≤ ((k : ℕ) : ℝ) * ε := by positivity
    have hneg : -(((k : ℕ) : ℝ) * ε * |⟪w, g j⟫|) ≤ (((k : ℕ) : ℝ) * ε) * ⟪w, g j⟫ := by
      have : -|⟪w, g j⟫| ≤ ⟪w, g j⟫ := neg_abs_le _
      nlinarith
    linarith

/-- **Finding a transverse vector `w ∈ nF⊥` from any nonzero `u₀ ∈ nF⊥`:**
If `nF ≠ 0` and `u₀ ≠ 0` with `⟪u₀, nF⟫ = 0`, then `w = cross nF u₀` lies in
`nF⊥` and satisfies `cross u₀ w ≠ 0`. -/
theorem exists_transverse_in_perp {nF u₀ : ℝ³}
    (hnF : nF ≠ 0) (hu₀ : u₀ ≠ 0) (horth : ⟪u₀, nF⟫ = 0) :
    ∃ w : ℝ³, ⟪w, nF⟫ = 0 ∧ cross u₀ w ≠ 0 := by
  refine ⟨cross nF u₀, ?_, ?_⟩
  · simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  · have hlag : cross u₀ (cross nF u₀) = ⟪u₀, u₀⟫ • nF - ⟪u₀, nF⟫ • u₀ := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
           EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
           star_trivial, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    rw [hlag, horth, zero_smul, sub_zero]
    exact smul_ne_zero (real_inner_self_pos.mpr hu₀).ne' hnF

/-- **Direct strict-ratio monotonicity along `u(t) = (1 - t) • d₁ + t • d₂`:**
Whenever `cross d₁ d₂ ≠ 0`, `s < t`, and both denominators `⟪u(s), d₂⟫ > 0`
and `⟪u(t), d₂⟫ > 0`, the ratio `⟪u(t), d₁⟫ / ⟪u(t), d₂⟫` is strictly smaller
than `⟪u(s), d₁⟫ / ⟪u(s), d₂⟫`. -/
theorem ratio_strict_anti_on_segment {d₁ d₂ : ℝ³} {s t : ℝ}
    (hindep : cross d₁ d₂ ≠ 0) (hst : s < t)
    (hs_pos : 0 < ⟪(1 - s) • d₁ + s • d₂, d₂⟫)
    (ht_pos : 0 < ⟪(1 - t) • d₁ + t • d₂, d₂⟫) :
    ⟪(1 - t) • d₁ + t • d₂, d₁⟫ / ⟪(1 - t) • d₁ + t • d₂, d₂⟫ <
    ⟪(1 - s) • d₁ + s • d₂, d₁⟫ / ⟪(1 - s) • d₁ + s • d₂, d₂⟫ := by
  have hnum_neg := ratio_deriv_numerator_neg hindep
  rw [div_lt_div_iff₀ ht_pos hs_pos]
  have hdiff :
      ⟪(1 - t) • d₁ + t • d₂, d₁⟫ * ⟪(1 - s) • d₁ + s • d₂, d₂⟫ -
      ⟪(1 - s) • d₁ + s • d₂, d₁⟫ * ⟪(1 - t) • d₁ + t • d₂, d₂⟫ =
      (t - s) * (⟪d₁, d₂⟫ ^ 2 - ⟪d₁, d₁⟫ * ⟪d₂, d₂⟫) := by
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm d₂ d₁]
    ring
  have hts : 0 < t - s := sub_pos.mpr hst
  nlinarith

end MinimalityExtra.PentagonCycleEndpoint
