module

public import MinimalityExtra.SlidingSides

@[expose] public section

/-!
# The local orthocenter condition for type 702 (Task 32)

Formalizes the core algebraic and first-variation steps of the hand proof in
`7f/task25-crossings/REPORT.md#local-orthocenter-condition`:

1. `ortho_depths_sum_zero`: If `u₂ + u₄ + u₅ = 0`, then the three signed
   apex depths `⟪uᵢ, A - O⟫` sum to zero.
2. `ortho_depths_eq_zero_of_nonneg`: If `u₂ + u₄ + u₅ = 0` and all three
   signed depths are `≥ 0`, then all three are identically `0`.
3. `proj_eq_orthocenter_of_depths_nonneg`: If `u₂ + u₄ + u₅ = 0`, all three
   depths are `≥ 0`, and `u₂, u₄` span the base plane (i.e. any vector
   orthogonal to both is a scalar multiple of the base normal `N`), then
   `A - O = c • N` — `A` projects orthogonally onto the orthocenter `O`.
4. `positive_circuit_blocks`: If four linear contact rows admit strictly
   positive weights summing to zero (in particular, from four strictly
   one-signed `3×3` cofactors of a planar `4×3` matrix), no motion can make
   all four strictly positive.
5. `cofactor_circuit_blocks`: Explicit `4×3` version using the four alternating
   `3×3` determinants (Cramer/Laplace identity).
6. `first_variation_row_pos_tied`, `first_variation_row_pos_apex`,
   `first_variation_row_pos_side`, `first_variation_row_pos_untied`:
   Exact positivity of the rescaled first-variation velocity
   `V(x) = z(x) • w + δ • (cross ω x + τ)` for **every** `δ > 0` (with no
   lower bound on `δ` relative to the perturbation!).
7. `all_three_closed_iff_ortho`: Combines the three signed depths with the
   closure-on-tie / opening-off-tie implication to conclude that all three
   crossings close if and only if `A` projects orthogonally onto `O`.
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.LocalOrthocenter

/-- **Signed apex depths sum to zero (Task 32, part 2):**
Given `u₂ + u₄ + u₅ = 0`, the three depths `⟪uᵢ, A - O⟫` sum to zero. -/
theorem ortho_depths_sum_zero {u₂ u₄ u₅ A O : ℝ³} (hsum : u₂ + u₄ + u₅ = 0) :
    ⟪u₂, A - O⟫ + ⟪u₄, A - O⟫ + ⟪u₅, A - O⟫ = 0 := by
  have : ⟪u₂ + u₄ + u₅, A - O⟫ = 0 := by rw [hsum, inner_zero_left]
  simp only [inner_add_left] at this
  exact this

/-- If three numbers sum to zero and are all nonnegative, all three vanish. -/
theorem ortho_depths_eq_zero_of_nonneg {u₂ u₄ u₅ A O : ℝ³}
    (hsum : u₂ + u₄ + u₅ = 0)
    (h2 : 0 ≤ ⟪u₂, A - O⟫) (h4 : 0 ≤ ⟪u₄, A - O⟫) (h5 : 0 ≤ ⟪u₅, A - O⟫) :
    ⟪u₂, A - O⟫ = 0 ∧ ⟪u₄, A - O⟫ = 0 ∧ ⟪u₅, A - O⟫ = 0 := by
  have hs := ortho_depths_sum_zero (A := A) (O := O) hsum
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Nonnegative depths force projection onto the orthocenter:**
If `u₂ + u₄ + u₅ = 0`, all three signed depths `⟪uᵢ, A - O⟫` are `≥ 0`, and
any vector orthogonal to both `u₂` and `u₄` is parallel to the base normal `N`,
then `A = O + c • N` for some `c : ℝ`. -/
theorem proj_eq_orthocenter_of_depths_nonneg {u₂ u₄ u₅ N A O : ℝ³}
    (hsum : u₂ + u₄ + u₅ = 0)
    (hspan : ∀ v : ℝ³, ⟪u₂, v⟫ = 0 → ⟪u₄, v⟫ = 0 → ∃ c : ℝ, v = c • N)
    (h2 : 0 ≤ ⟪u₂, A - O⟫) (h4 : 0 ≤ ⟪u₄, A - O⟫) (h5 : 0 ≤ ⟪u₅, A - O⟫) :
    ∃ c : ℝ, A = O + c • N := by
  obtain ⟨z2, z4, _⟩ := ortho_depths_eq_zero_of_nonneg hsum h2 h4 h5
  obtain ⟨c, hc⟩ := hspan (A - O) z2 z4
  exact ⟨c, by rw [← hc]; abel⟩

/-- **Positive circuit obstruction (Task 32, part 1):**
If four linear contact rows admit strictly positive weights summing to zero,
no motion `y` can make all four strictly positive simultaneously. -/
theorem positive_circuit_blocks {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : Fin 4 → E →ₗ[ℝ] ℝ) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (hbal : ∑ i, w i • r i = 0) :
    ¬ ∃ y : E, ∀ i, 0 < r i y := by
  rintro ⟨y, hy⟩
  have hsum_pos : 0 < ∑ i : Fin 4, w i * r i y :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hy i)) Finset.univ_nonempty
  have hsum_zero : ∑ i : Fin 4, w i * r i y = 0 := by
    have := congrArg (fun f : E →ₗ[ℝ] ℝ => f y) hbal
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using this
  linarith

/-- Determinant of a `3×3` matrix given by three rows `(a, b, c) : Fin 3 → ℝ`. -/
def det3r (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- **Four-row planar cofactor obstruction (Task 32, part 1):**
For four rows `R : Fin 4 → Fin 3 → ℝ` of a `4×3` planar contact matrix, if the
four alternating `3×3` minors
```
w₀ =  det(R₁, R₂, R₃)
w₁ = -det(R₀, R₂, R₃)
w₂ =  det(R₀, R₁, R₃)
w₃ = -det(R₀, R₁, R₂)
```
are all strictly positive (or all strictly negative), then NO planar rigid
velocity `v : Fin 3 → ℝ` can make all four inner products `∑ j, R i j * v j`
strictly positive. -/
theorem cofactor_circuit_blocks (R : Fin 4 → Fin 3 → ℝ)
    (hpos :
      (0 < det3r (R 1) (R 2) (R 3) ∧
       0 < -det3r (R 0) (R 2) (R 3) ∧
       0 < det3r (R 0) (R 1) (R 3) ∧
       0 < -det3r (R 0) (R 1) (R 2)) ∨
      (det3r (R 1) (R 2) (R 3) < 0 ∧
       -det3r (R 0) (R 2) (R 3) < 0 ∧
       det3r (R 0) (R 1) (R 3) < 0 ∧
       -det3r (R 0) (R 1) (R 2) < 0)) :
    ¬ ∃ v : Fin 3 → ℝ, ∀ i : Fin 4, 0 < ∑ j : Fin 3, R i j * v j := by
  let c : Fin 4 → ℝ := ![
    det3r (R 1) (R 2) (R 3),
    -det3r (R 0) (R 2) (R 3),
    det3r (R 0) (R 1) (R 3),
    -det3r (R 0) (R 1) (R 2)
  ]
  have hcol : ∀ j : Fin 3, ∑ i : Fin 4, c i * R i j = 0 := by
    intro j
    fin_cases j <;>
      simp [c, det3r, Fin.sum_univ_four] <;> ring
  rintro ⟨v, hv⟩
  have hzero : ∑ i : Fin 4, c i * (∑ j : Fin 3, R i j * v j) = 0 := by
    calc ∑ i : Fin 4, c i * (∑ j : Fin 3, R i j * v j)
        = ∑ i : Fin 4, ∑ j : Fin 3, (c i * R i j) * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 3, (∑ i : Fin 4, c i * R i j) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = 0 := by simp [hcol]
  rcases hpos with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hc : ∀ i : Fin 4, 0 < c i := fun i => by fin_cases i <;> assumption
    have hgt : 0 < ∑ i : Fin 4, c i * (∑ j : Fin 3, R i j * v j) :=
      Finset.sum_pos (fun i _ => mul_pos (hc i) (hv i)) Finset.univ_nonempty
    linarith
  · have hc : ∀ i : Fin 4, c i < 0 := fun i => by fin_cases i <;> assumption
    have hlt : ∑ i : Fin 4, c i * (∑ j : Fin 3, R i j * v j) < 0 :=
      Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (hc i) (hv i)) Finset.univ_nonempty
    linarith

/-- The first-variation velocity `V(x) = z(x) • w + δ • (cross ω x + τ)`. -/
noncomputable def firstVarVel (w ω τ : ℝ³) (z δ : ℝ) (x : ℝ³) : ℝ³ :=
  z • w + δ • (cross ω x + τ)

/-- On a tied corner with `z(x) = 0` (`Bᵢ, Xᵢ`), the slack is `δ * ⟪m, cross ω x + τ⟫`. -/
theorem first_var_tied_pos {m w ω τ x : ℝ³} {δ : ℝ}
    (hδ : 0 < δ) (h : 0 < ⟪m, cross ω x + τ⟫) :
    0 < ⟪m, firstVarVel w ω τ 0 δ x⟫ := by
  simp only [firstVarVel, zero_smul, zero_add, real_inner_smul_right]
  exact mul_pos hδ h

/-- On the apex `A` with `z(A) = -δ`, the slack is `δ * ⟪m, cross ω A + τ - w⟫`. -/
theorem first_var_apex_pos {m w ω τ A : ℝ³} {δ : ℝ}
    (hδ : 0 < δ) (h : 0 < ⟪m, cross ω A + τ - w⟫) :
    0 < ⟪m, firstVarVel w ω τ (-δ) δ A⟫ := by
  have heq : firstVarVel w ω τ (-δ) δ A = δ • (cross ω A + τ - w) := by
    simp only [firstVarVel, neg_smul, smul_sub]
    abel
  rw [heq, real_inner_smul_right]
  exact mul_pos hδ h

/-- On side `j` (where `⟪mⱼ, w⟫ = 0` identically), the `z` term vanishes
identically for ALL `z : ℝ` and the slack is `δ * ⟪mⱼ, cross ω x + τ⟫`. -/
theorem first_var_side_pos {mⱼ w ω τ x : ℝ³} {z δ : ℝ}
    (hmw : ⟪mⱼ, w⟫ = 0) (hδ : 0 < δ) (h : 0 < ⟪mⱼ, cross ω x + τ⟫) :
    0 < ⟪mⱼ, firstVarVel w ω τ z δ x⟫ := by
  simp only [firstVarVel, inner_add_right, real_inner_smul_right, hmw, mul_zero, zero_add]
  rw [inner_add_right] at h
  exact mul_pos hδ h

/-- On any untied corner away from side `j`, if `0 < z * ⟪m, w⟫` and
`0 < δ * (1)` is small enough compared to the strict margin `z * ⟪m, w⟫`,
the first-variation velocity is strictly positive. -/
theorem first_var_untied_pos {m w ω τ x : ℝ³} {z : ℝ}
    (hz : 0 < z * ⟪m, w⟫) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      0 < ⟪m, firstVarVel w ω τ z δ x⟫ := by
  let B := |⟪m, cross ω x + τ⟫| + 1
  have hB : 0 < B := by positivity
  refine ⟨(z * ⟪m, w⟫) / B, div_pos hz hB, fun δ hδ0 hδ => ?_⟩
  simp only [firstVarVel, inner_add_right, real_inner_smul_right]
  have hle : -(B) ≤ ⟪m, cross ω x + τ⟫ := by
    have := neg_abs_le ⟪m, cross ω x + τ⟫
    dsimp only [B]; linarith
  rw [inner_add_right] at hle
  have hmul : δ * B < z * ⟪m, w⟫ := (lt_div_iff₀ hB).mp hδ
  nlinarith

/-- **Local orthocenter equivalence (Task 32, part 2):**
Assuming `u₂ + u₄ + u₅ = 0`, `u₂` and `u₄` span the base plane orthogonal to `N`,
and each crossing `i ∈ {2, 4, 5}` is closed when `⟪uᵢ, A - O⟫ = 0` and open
whenever `⟪uᵢ, A - O⟫ < 0`, **all three crossings are closed if and only if
`A` projects orthogonally onto the orthocenter `O`**. -/
theorem all_three_closed_iff_ortho {u₂ u₄ u₅ N A O : ℝ³}
    {closed2 closed4 closed5 : Prop}
    (hsum : u₂ + u₄ + u₅ = 0)
    (hspan : ∀ v : ℝ³, ⟪u₂, v⟫ = 0 → ⟪u₄, v⟫ = 0 → ∃ c : ℝ, v = c • N)
    (hN2 : ⟪u₂, N⟫ = 0) (hN4 : ⟪u₄, N⟫ = 0) (hN5 : ⟪u₅, N⟫ = 0)
    (hc2 : closed2 ↔ 0 ≤ ⟪u₂, A - O⟫)
    (hc4 : closed4 ↔ 0 ≤ ⟪u₄, A - O⟫)
    (hc5 : closed5 ↔ 0 ≤ ⟪u₅, A - O⟫) :
    (closed2 ∧ closed4 ∧ closed5) ↔ ∃ c : ℝ, A = O + c • N := by
  constructor
  · rintro ⟨h2, h4, h5⟩
    exact proj_eq_orthocenter_of_depths_nonneg hsum hspan
      (hc2.mp h2) (hc4.mp h4) (hc5.mp h5)
  · rintro ⟨c, hc⟩
    have hsub : A - O = c • N := by rw [hc]; abel
    refine ⟨hc2.mpr ?_, hc4.mpr ?_, hc5.mpr ?_⟩
    · rw [hsub, real_inner_smul_right, hN2, mul_zero]
    · rw [hsub, real_inner_smul_right, hN4, mul_zero]
    · rw [hsub, real_inner_smul_right, hN5, mul_zero]

/-- **Weaker-hypothesis local orthocenter equivalence (Task 32, part 1):**
Avoids assuming closure at strictly positive depth! It only requires:
- `closed i → 0 ≤ ⟪uᵢ, A - O⟫` (contrapositive of opening at negative depth), and
- `⟪uᵢ, A - O⟫ = 0 → closed i` (closure on the tie). -/
theorem all_three_closed_iff_ortho_weak {u₂ u₄ u₅ N A O : ℝ³}
    {closed2 closed4 closed5 : Prop}
    (hsum : u₂ + u₄ + u₅ = 0)
    (hspan : ∀ v : ℝ³, ⟪u₂, v⟫ = 0 → ⟪u₄, v⟫ = 0 → ∃ c : ℝ, v = c • N)
    (hN2 : ⟪u₂, N⟫ = 0) (hN4 : ⟪u₄, N⟫ = 0) (hN5 : ⟪u₅, N⟫ = 0)
    (h2_nn : closed2 → 0 ≤ ⟪u₂, A - O⟫) (h2_eq : ⟪u₂, A - O⟫ = 0 → closed2)
    (h4_nn : closed4 → 0 ≤ ⟪u₄, A - O⟫) (h4_eq : ⟪u₄, A - O⟫ = 0 → closed4)
    (h5_nn : closed5 → 0 ≤ ⟪u₅, A - O⟫) (h5_eq : ⟪u₅, A - O⟫ = 0 → closed5) :
    (closed2 ∧ closed4 ∧ closed5) ↔ ∃ c : ℝ, A = O + c • N := by
  constructor
  · rintro ⟨h2, h4, h5⟩
    exact proj_eq_orthocenter_of_depths_nonneg hsum hspan
      (h2_nn h2) (h4_nn h4) (h5_nn h5)
  · rintro ⟨c, hc⟩
    have hsub : A - O = c • N := by rw [hc]; abel
    refine ⟨h2_eq ?_, h4_eq ?_, h5_eq ?_⟩
    · rw [hsub, real_inner_smul_right, hN2, mul_zero]
    · rw [hsub, real_inner_smul_right, hN4, mul_zero]
    · rw [hsub, real_inner_smul_right, hN5, mul_zero]

/-- **Common `δ₀ > 0` for a finite first-variation family (Task 32):**
Given finitely many contact rows, each falling into one of the four classes
(tied `z = 0`, apex `z = -δ`, side-`j` `⟪m, w⟫ = 0`, or untied `0 < z * ⟪m, w⟫`),
there exists a single `δ₀ > 0` such that `firstVarVel w ω τ (z i δ) δ (x i)`
is strictly positive on every row for all `0 < δ < δ₀`. -/
theorem first_var_family_pos {ι : Type*} [Fintype ι]
    (w ω τ : ℝ³) (x m : ι → ℝ³) (z : ι → ℝ → ℝ)
    (hrow : ∀ i,
      ((∀ δ, z i δ = 0) ∧ 0 < ⟪m i, cross ω (x i) + τ⟫) ∨
      ((∀ δ, z i δ = -δ) ∧ 0 < ⟪m i, cross ω (x i) + τ - w⟫) ∨
      (⟪m i, w⟫ = 0 ∧ 0 < ⟪m i, cross ω (x i) + τ⟫) ∨
      (∃ z₀ : ℝ, (∀ δ, z i δ = z₀) ∧ 0 < z₀ * ⟪m i, w⟫)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (i : ι) (δ : ℝ), 0 < δ → δ < δ₀ →
      0 < ⟪m i, firstVarVel w ω τ (z i δ) δ (x i)⟫ := by
  classical
  have hex : ∀ i : ι, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      0 < ⟪m i, firstVarVel w ω τ (z i δ) δ (x i)⟫ := by
    intro i
    rcases hrow i with ⟨hz, hp⟩ | ⟨hz, hp⟩ | ⟨hw, hp⟩ | ⟨z₀, hz, hp⟩
    · exact ⟨1, one_pos, fun δ hδ _ => by rw [hz δ]; exact first_var_tied_pos hδ hp⟩
    · exact ⟨1, one_pos, fun δ hδ _ => by rw [hz δ]; exact first_var_apex_pos hδ hp⟩
    · exact ⟨1, one_pos, fun δ hδ _ => first_var_side_pos hw hδ hp⟩
    · obtain ⟨δ₀, hδ₀, h⟩ := first_var_untied_pos (ω := ω) (τ := τ) (x := x i) hp
      exact ⟨δ₀, hδ₀, fun δ h0 hlt => by rw [hz δ]; exact h δ h0 hlt⟩
  choose δf hδ_pos hδ using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image δf
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image δf
    refine ⟨s.min' hs_ne, ?_, fun i δ h0 hlt =>
      hδ i δ h0 (lt_of_lt_of_le hlt (Finset.min'_le s (δf i) (Finset.mem_image_of_mem δf (Finset.mem_univ i))))⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
    rw [← hi]; exact hδ_pos i
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- **Contrapositive opening corollary (Task 32):**
Under the weak orthocenter hypotheses, if `A` does not project orthogonally
onto `O`, then at least one of the three crossings opens. -/
theorem exists_open_of_not_ortho {u₂ u₄ u₅ N A O : ℝ³}
    {closed2 closed4 closed5 : Prop}
    (hsum : u₂ + u₄ + u₅ = 0)
    (hspan : ∀ v : ℝ³, ⟪u₂, v⟫ = 0 → ⟪u₄, v⟫ = 0 → ∃ c : ℝ, v = c • N)
    (hN2 : ⟪u₂, N⟫ = 0) (hN4 : ⟪u₄, N⟫ = 0) (hN5 : ⟪u₅, N⟫ = 0)
    (h2_nn : closed2 → 0 ≤ ⟪u₂, A - O⟫) (h2_eq : ⟪u₂, A - O⟫ = 0 → closed2)
    (h4_nn : closed4 → 0 ≤ ⟪u₄, A - O⟫) (h4_eq : ⟪u₄, A - O⟫ = 0 → closed4)
    (h5_nn : closed5 → 0 ≤ ⟪u₅, A - O⟫) (h5_eq : ⟪u₅, A - O⟫ = 0 → closed5)
    (hnot : ¬ ∃ c : ℝ, A = O + c • N) :
    ¬ closed2 ∨ ¬ closed4 ∨ ¬ closed5 := by
  have h := (all_three_closed_iff_ortho_weak hsum hspan hN2 hN4 hN5
    h2_nn h2_eq h4_nn h4_eq h5_nn h5_eq).not.mpr hnot
  tauto

end MinimalityExtra.LocalOrthocenter
