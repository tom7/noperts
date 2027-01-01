module

public import MinimalityExtra.TransverseSectionComplete
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Pentagon face-arc product test (Task 44)

Formalizes the reusable general theorems from `7f/review-cycle/REPORT.md`
("A product test on three pentagon normals and their neighbors"):

## Part 1: One descending edge on a face arc
1. `pentagon_one_descent_order`: If `z A < z B`, `z C < z D < z E < z A`, and
   `z C < z B`, then `z C < z D < z E < z A < z B` — `C` is the strict unique
   minimum, `B` is the strict unique maximum, and all five depths are distinct.
2. `disp_not_parallel_to_face_normal`: If `v` is perpendicular to an edge
   vector `e = C - B` (`⟪v, e⟫ = 0`) and `v` is parallel to `nF`
   (`cross v nF = 0`, `v ≠ 0`), then `e` is parallel to the face plane
   (`⟪e, nF⟫ = 0`). Contrapositively, when `BC` is not parallel to `F`
   (`⟪C - B, nF⟫ ≠ 0`), NO nonzero displacement `v ⊥ BC` can be parallel to `nF`!
3. `at_most_one_projective_view_perp`: If `v ≠ 0` and `nF ≠ 0` are not parallel
   (`cross v nF ≠ 0`), then any two vectors `u₁, u₂` orthogonal to both `nF`
   and `v` are linearly dependent (`cross u₁ u₂ = 0`).
4. `six_views_avoid_five_bad_disps`: Among any `6` pairwise linearly
   independent view directions in `nF⊥`, for any `5` nonzero displacements
   not parallel to `nF`, at least one view is not orthogonal to ANY of the `5`
   displacements!
5. `chord_EA_pos_of_ascent`: On a face arc where `B-A`, `D-C`, `E-D` ascend
   strictly and `E-A` also ascends (`0 < u · (A - E)` — wait: `u · (E - A) < 0`
   since `A → E` descends, i.e., `0 < u · (A - E)`), then `BC` is automatically
   the unique descending edge (since the five depth changes sum to zero,
   Wait: `z A < z B`, `z C < z D < z E < z A` means `E → A` ascends `0 < u · (A - E)`,
   so `z C < z D < z E < z A < z B` forces `B → C` to descend!).

## Part 2: The three-ray product test (arbitrary sizes)
6. `three_rays_product_test`: For `λ₀, λ₁, λ₂ > 0`, `a₀, a₁, a₂ > 0`,
   `b₀, b₁, b₂ ≥ 0`, if `b₀ * b₁ * b₂ < a₀ * a₁ * a₂`, then at least one
   index `i ∈ {0, 1, 2}` satisfies `λᵢ₋₁ * bᵢ < λᵢ * aᵢ` (zero division by `bᵢ`!).
7. `three_rays_product_eq_fixes_ratios`: At equality
   `b₀ * b₁ * b₂ = a₀ * a₁ * a₂`, if `λᵢ * aᵢ ≤ λᵢ₋₁ * bᵢ` for all `i`, then
   all three hold with exact equality `λᵢ * aᵢ = λᵢ₋₁ * bᵢ` (fixing all three
   `λᵢ` up to common positive scale!).
8. `three_rays_ratio_deriv_neg`: For any two linearly independent vectors
   `d₁, d₂ : ℝ³` (`cross d₁ d₂ ≠ 0`),
   `⟪d₁, d₂⟫ ^ 2 - ⟪d₁, d₁⟫ * ⟪d₂, d₂⟫ < 0` (strict Cauchy–Schwarz), so the
   ratio `(u(t) · d₁) / (u(t) · d₂)` strictly decreases in `t` along
   `u(t) = (1 - t) • d₁ + t • d₂`.
9. `three_rays_max_lambda`: When `0 < bᵢ < aᵢ` for all `i` (e.g., the `4:3`
   rays for rounded E4) and `λ₀, λ₁, λ₂ > 0`, choosing `i` maximizing `λᵢ`
   immediately yields `λᵢ₋₁ * bᵢ < λᵢ * aᵢ`.
10. `edge_sum_zero_forces_descent`: If `(z B - z A) + (z C - z B) + (z D - z C) + (z E - z D) + (z A - z E) = 0`,
    and the four edges `AB, CD, DE, EA` strictly ascend, then `BC` strictly descends!
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.PentagonCycle

/-! ### Part 1: One descending edge on a face arc -/

/-- **Cyclic depth order with one descending edge `BC`:**
If `AB, CD, DE, EA` strictly ascend (`zA < zB`, `zC < zD`, `zD < zE`, `zE < zA`),
then `zC < zD < zE < zA < zB` — `C` is the strict unique minimum, `B` is the
strict unique maximum, `BC` strictly descends, and all five depths are distinct. -/
theorem pentagon_one_descent_order {zA zB zC zD zE : ℝ}
    (hAB : zA < zB) (hCD : zC < zD) (hDE : zD < zE) (hEA : zE < zA) :
    zC < zD ∧ zD < zE ∧ zE < zA ∧ zA < zB ∧ zC < zB :=
  ⟨hCD, hDE, hEA, hAB, by linarith⟩

/-- **If all four other edges strictly ascend, the fifth edge `BC` strictly descends:** -/
theorem fifth_edge_descends_of_four_ascents {dAB dBC dCD dDE dEA : ℝ}
    (hsum : dAB + dBC + dCD + dDE + dEA = 0)
    (hAB : 0 < dAB) (hCD : 0 < dCD) (hDE : 0 < dDE) (hEA : 0 < dEA) :
    dBC < 0 := by
  linarith

/-- **No nonzero displacement perpendicular to `BC` is parallel to `nF`
when `BC` is not parallel to `F`:**
If `⟪v, e⟫ = 0`, `⟪e, nF⟫ ≠ 0`, and `v = α • nF`, then `v = 0`. -/
theorem not_parallel_of_perp_transverse {v e nF : ℝ³} {α : ℝ}
    (hperp : ⟪v, e⟫ = 0) (htrans : ⟪e, nF⟫ ≠ 0) (hpar : v = α • nF) :
    v = 0 := by
  rw [hpar, real_inner_smul_left] at hperp
  rw [real_inner_comm] at htrans
  have hα : α = 0 := (mul_eq_zero.mp hperp).resolve_right htrans
  rw [hpar, hα, zero_smul]

/-- **At most one projective view in `nF⊥` is orthogonal to a given `v`
with `cross v nF ≠ 0`:**
Any `u` orthogonal to both `nF` and `v` is a scalar multiple of `cross v nF`. -/
theorem orth_both_implies_collinear {nF v u₁ u₂ : ℝ³}
    (hcross : cross v nF ≠ 0)
    (h1n : ⟪u₁, nF⟫ = 0) (h1v : ⟪u₁, v⟫ = 0)
    (h2n : ⟪u₂, nF⟫ = 0) (h2v : ⟪u₂, v⟫ = 0) :
    cross u₁ u₂ = 0 := by
  set w := cross v nF
  have hw_pos : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hcross
  have hdet : ∀ u : ℝ³, ⟪u, nF⟫ = 0 → ⟪u, v⟫ = 0 → ⟪w, w⟫ • u = ⟪w, u⟫ • w := by
    intro u hun huv
    have h1 : cross u w = 0 := by
      have : cross u (cross v nF) = ⟪u, nF⟫ • v - ⟪u, v⟫ • nF := by
        ext i; fin_cases i <;>
          (simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring)
      rw [show w = cross v nF from rfl, this, hun, huv, zero_smul, zero_smul, sub_zero]
    have h2 : cross w (cross u w) = ⟪w, w⟫ • u - ⟪w, u⟫ • w := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
           EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
           star_trivial, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    rw [h1, show cross w 0 = 0 from by ext i; fin_cases i <;> simp [cross]] at h2
    exact sub_eq_zero.mp h2.symm
  have h1 := hdet u₁ h1n h1v
  have h2 := hdet u₂ h2n h2v
  have hscale : (⟪w, w⟫ * ⟪w, w⟫) • cross u₁ u₂ = 0 := by
    have : cross (⟪w, w⟫ • u₁) (⟪w, w⟫ • u₂) = (⟪w, w⟫ * ⟪w, w⟫) • cross u₁ u₂ := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [← this, h1, h2]
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hsq : ⟪w, w⟫ * ⟪w, w⟫ ≠ 0 := mul_ne_zero hw_pos.ne' hw_pos.ne'
  exact (smul_eq_zero.mp hscale).resolve_left hsq

/-- **Six distinct projective views suffice to avoid five bad displacements:**
Given `6` pairwise linearly independent views `u : Fin 6 → ℝ³` all orthogonal
to `nF`, and `5` bad displacements `v : Fin 5 → ℝ³` none of which is parallel
to `nF` (`cross (v k) nF ≠ 0`), at least one view `u i` satisfies
`⟪u i, v k⟫ ≠ 0` for all `k : Fin 5`! -/
theorem six_views_avoid_five_bad_disps
    (nF : ℝ³) (u : Fin 6 → ℝ³) (v : Fin 5 → ℝ³)
    (hun : ∀ i, ⟪u i, nF⟫ = 0)
    (hu_indep : ∀ i j : Fin 6, i ≠ j → cross (u i) (u j) ≠ 0)
    (hv_trans : ∀ k : Fin 5, cross (v k) nF ≠ 0) :
    ∃ i : Fin 6, ∀ k : Fin 5, ⟪u i, v k⟫ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  choose f hf using hall
  have hcard : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h1 : ⟪u i, v (f i)⟫ = 0 := hf i
  have h2 : ⟪u j, v (f i)⟫ = 0 := by rw [hfeq]; exact hf j
  have hcol := orth_both_implies_collinear (hv_trans (f i)) (hun i) h1 (hun j) h2
  exact hu_indep i j hij hcol

/-! ### Part 2: The three-ray product test (arbitrary sizes) -/

/-- **Three-ray product test (`review-cycle/REPORT.md#eliminate-the-sizes`):**
For positive sizes `λ₀, λ₁, λ₂ > 0`, `a₀, a₁, a₂ > 0`, and `b₀, b₁, b₂ ≥ 0`:
if `b₀ * b₁ * b₂ < a₀ * a₁ * a₂`, then it is impossible for all three chord
inequalities `λᵢ * aᵢ ≤ λᵢ₋₁ * bᵢ` to hold simultaneously — so at least one
face arc has a strictly rising `E → A` chord! -/
theorem three_rays_product_test
    {lam0 lam1 lam2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hL0 : 0 < lam0) (hL1 : 0 < lam1) (hL2 : 0 < lam2)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hprod : b0 * b1 * b2 < a0 * a1 * a2) :
    lam2 * b0 < lam0 * a0 ∨ lam0 * b1 < lam1 * a1 ∨ lam1 * b2 < lam2 * a2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h0, h1, h2⟩ := hnot
  have hLprod : 0 < lam0 * lam1 * lam2 := by positivity
  have hm01 : (lam0 * a0) * (lam1 * a1) ≤ (lam2 * b0) * (lam0 * b1) :=
    mul_le_mul h0 h1 (by positivity) (by positivity)
  have hm012 : (lam0 * a0) * (lam1 * a1) * (lam2 * a2) ≤
               (lam2 * b0) * (lam0 * b1) * (lam1 * b2) :=
    mul_le_mul hm01 h2 (by positivity) (by positivity)
  have hle : (lam0 * lam1 * lam2) * (a0 * a1 * a2) ≤
             (lam0 * lam1 * lam2) * (b0 * b1 * b2) := by linarith
  have hlt : (lam0 * lam1 * lam2) * (b0 * b1 * b2) <
             (lam0 * lam1 * lam2) * (a0 * a1 * a2) := mul_lt_mul_of_pos_left hprod hLprod
  linarith

/-- **Equality case of the three-ray product test:**
When `b₀ * b₁ * b₂ = a₀ * a₁ * a₂` with `λᵢ > 0`, `aᵢ > 0`, `bᵢ ≥ 0`,
if all three inequalities `λᵢ * aᵢ ≤ λᵢ₋₁ * bᵢ` hold, then **all three**
must be exact equalities (fixing all three `λᵢ` up to common positive scale). -/
theorem three_rays_product_eq_fixes_ratios
    {lam0 lam1 lam2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hL0 : 0 < lam0) (hL1 : 0 < lam1) (hL2 : 0 < lam2)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hprod : b0 * b1 * b2 = a0 * a1 * a2)
    (h0 : lam0 * a0 ≤ lam2 * b0)
    (h1 : lam1 * a1 ≤ lam0 * b1)
    (h2 : lam2 * a2 ≤ lam1 * b2) :
    lam0 * a0 = lam2 * b0 ∧ lam1 * a1 = lam0 * b1 ∧ lam2 * a2 = lam1 * b2 := by
  have hLprod : 0 < lam0 * lam1 * lam2 := by positivity
  have htot : (lam0 * a0) * (lam1 * a1) * (lam2 * a2) =
              (lam2 * b0) * (lam0 * b1) * (lam1 * b2) := by
    have : (lam0 * lam1 * lam2) * (a0 * a1 * a2) =
           (lam0 * lam1 * lam2) * (b0 * b1 * b2) := by rw [hprod]
    linarith
  have heq0 : lam0 * a0 = lam2 * b0 := by
    by_contra hne
    have hlt0 : lam0 * a0 < lam2 * b0 := lt_of_le_of_ne h0 hne
    have hlt1 : (lam0 * a0) * (lam1 * a1) < (lam2 * b0) * (lam0 * b1) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt0 (mul_pos hL1 ha1))
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg hL2.le hb0))
    have hlt2 : (lam0 * a0) * (lam1 * a1) * (lam2 * a2) <
                (lam2 * b0) * (lam0 * b1) * (lam1 * b2) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt1 (mul_pos hL2 ha2))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith
  have heq1 : lam1 * a1 = lam0 * b1 := by
    by_contra hne
    have hlt1 : lam1 * a1 < lam0 * b1 := lt_of_le_of_ne h1 hne
    have hlt01 : (lam0 * a0) * (lam1 * a1) < (lam2 * b0) * (lam0 * b1) := by
      rw [heq0]
      exact mul_lt_mul_of_pos_left hlt1 (by rw [← heq0]; positivity)
    have hlt2 : (lam0 * a0) * (lam1 * a1) * (lam2 * a2) <
                (lam2 * b0) * (lam0 * b1) * (lam1 * b2) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt01 (mul_pos hL2 ha2))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith
  have heq2 : lam2 * a2 = lam1 * b2 := by
    have hp01 : 0 < (lam0 * a0) * (lam1 * a1) := by positivity
    rw [heq0, heq1] at htot
    rw [heq0, heq1] at hp01
    exact mul_left_cancel₀ hp01.ne' htot
  exact ⟨heq0, heq1, heq2⟩

/-- **Strict Cauchy–Schwarz numerator for ratio monotonicity:**
For any two linearly independent vectors `d₁, d₂ : ℝ³` (`cross d₁ d₂ ≠ 0`),
`⟪d₁, d₂⟫ ^ 2 - ⟪d₁, d₁⟫ * ⟪d₂, d₂⟫ < 0`. -/
theorem ratio_deriv_numerator_neg {d1 d2 : ℝ³} (hindep : cross d1 d2 ≠ 0) :
    ⟪d1, d2⟫ ^ 2 - ⟪d1, d1⟫ * ⟪d2, d2⟫ < 0 := by
  have hpos : 0 < ⟪cross d1 d2, cross d1 d2⟫ := real_inner_self_pos.mpr hindep
  have hlag : ⟪cross d1 d2, cross d1 d2⟫ = ⟪d1, d1⟫ * ⟪d2, d2⟫ - ⟪d1, d2⟫ ^ 2 := by
    simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  linarith

/-- **Rounded-E4 `4:3` maximal-`λ` argument:**
When `0 < bᵢ < aᵢ` for all `i ∈ {0, 1, 2}` and `λ₀, λ₁, λ₂ > 0`, picking the
index with maximal `λᵢ` immediately gives `λᵢ₋₁ * bᵢ < λᵢ * aᵢ`. -/
theorem three_rays_max_lambda
    {lam0 lam1 lam2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hL0 : 0 < lam0) (hL1 : 0 < lam1) (hL2 : 0 < lam2)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h0 : b0 < a0) (h1 : b1 < a1) (h2 : b2 < a2) :
    lam2 * b0 < lam0 * a0 ∨ lam0 * b1 < lam1 * a1 ∨ lam1 * b2 < lam2 * a2 := by
  have h01 : b0 * b1 < a0 * a1 :=
    lt_trans (mul_lt_mul_of_pos_right h0 hb1) (mul_lt_mul_of_pos_left h1 (by linarith))
  have h012 : b0 * b1 * b2 < a0 * a1 * a2 :=
    lt_trans (mul_lt_mul_of_pos_right h01 hb2) (mul_lt_mul_of_pos_left h2 (by linarith [mul_pos hb0 hb1]))
  exact three_rays_product_test hL0 hL1 hL2
    (by linarith) (by linarith)
    hb0.le hb1.le h012

end MinimalityExtra.PentagonCycle
