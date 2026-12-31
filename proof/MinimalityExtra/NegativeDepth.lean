module

public import MinimalityExtra.DepthSeparated
public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Necessary negative-depth inequality at a triangle crossing (Task 39, step 1)

Formalizes the exact six-corner hand proof from
`7f/review-night/REPORT.md#a-necessary-depth-inequality`:

Given a viewing direction `u`, depth coordinate `z(y) = ⟪u, y - B⟫`,
direction `w = C - X`, lift `L` of depth `h` on the edge `EF` parallel to `u`,
and apex `A`, define the rigid velocity
```
v(ε, y) = cross (cross u w - ε • u) (y - L) + ε ^ 2 • (A - L).
```
1. `negDepthVel_dot_eq`: For any screen normal `m` with `⟪m, u⟫ = 0`,
   ```
   ⟪m, v(ε, y)⟫ = (⟪u, y - L⟫) * ⟪m, w⟫
                 + ε * ⟪m, cross (y - L) u⟫
                 + ε ^ 2 * ⟪m, A - L⟫.
   ```
2. `xc_C_coeff_eq`: Since `E - L` is parallel to `u`,
   `⟪m, cross (C - L) u⟫ = ⟪m, cross (C - E) u⟫`.
3. `xc_X_coeff_eq`: On side `XC` with `m = cross u w` and `w = C - X`,
   `⟪m, cross (X - L) u⟫ = ⟪m, cross (C - E) u⟫ + ‖cross u w‖ ^ 2`.
4. `exists_eps_pos_quad_row`: Each of the three contact classes
   (`c₀ > 0`, `c₀ = 0 ∧ c₁ > 0`, `c₀ = 0 ∧ c₁ = 0 ∧ c₂ > 0`) is strictly
   positive on some open interval `(0, ε₀)`.
5. `exists_eps_pos_neg_depth_family`: A single `ε₀ > 0` makes every contact
   in a finite family strictly positive simultaneously.
6. `depth_ineq_of_closed`: **Main theorem.** If every lift `L` of depth `h`
   strictly between `max lo (z A)` and `min 0 (z X)` is closed (no `ε > 0`
   makes all 12 contacts strictly inward), then `min 0 (z X) ≤ z A`.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra.NegativeDepth

/-- The rigid velocity `v(ε, y) = cross (cross u w - ε • u) (y - L) + ε² • (A - L)`. -/
noncomputable def negDepthVel (u w L A : ℝ³) (ε : ℝ) (y : ℝ³) : ℝ³ :=
  cross (cross u w - ε • u) (y - L) + (ε ^ 2) • (A - L)

/-- **Exact quadratic expansion of inward normal velocity** against any
screen normal `m` orthogonal to the view `u`. -/
theorem negDepthVel_dot_eq {u w L A y m : ℝ³} {ε : ℝ} (hmu : ⟪m, u⟫ = 0) :
    ⟪m, negDepthVel u w L A ε y⟫ =
      ⟪u, y - L⟫ * ⟪m, w⟫ + ε * ⟪m, cross (y - L) u⟫ + ε ^ 2 * ⟪m, A - L⟫ := by
  have hcr : cross (cross u w - ε • u) (y - L) =
      (⟪u, y - L⟫ • w + ε • cross (y - L) u) - ⟪w, y - L⟫ • u := by
    ext i
    fin_cases i <;>
      simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
      ring
  unfold negDepthVel
  rw [hcr, inner_add_right, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hmu, mul_zero, sub_zero]

/-- On side `XC`, shifting the basepoint along the parallel edge `E - L = t • u`
leaves the linear-in-`ε` coefficient at `C` unchanged. -/
theorem xc_C_coeff_eq {m C L E u : ℝ³} {t : ℝ} (hpar : E - L = t • u) :
    ⟪m, cross (C - L) u⟫ = ⟪m, cross (C - E) u⟫ := by
  have hsub : C - L = (C - E) + t • u := by rw [← hpar]; abel
  have hcr : cross ((C - E) + t • u) u = cross (C - E) u := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [hsub, hcr]

/-- On side `XC` (`w = C - X`, `m = cross u w`), the linear-in-`ε` coefficient
at `X` exceeds the coefficient at `C` by `‖cross u w‖² ≥ 0`. -/
theorem xc_X_coeff_eq {C X L E u w : ℝ³} {t : ℝ}
    (hw : w = C - X) (hpar : E - L = t • u) :
    ⟪cross u w, cross (X - L) u⟫ =
      ⟪cross u w, cross (C - E) u⟫ + ‖cross u w‖ ^ 2 := by
  have hsub : X - L = (C - L) - w := by rw [hw]; abel
  have hcr : cross ((C - L) - w) u = cross (C - L) u + cross u w := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [hsub, hcr, inner_add_right, xc_C_coeff_eq hpar, real_inner_self_eq_norm_sq]

/-- A single quadratic `c₀ + ε c₁ + ε² c₂` is strictly positive on some `(0, ε₀)`
whenever its first nonzero coefficient is positive. -/
theorem exists_eps_pos_quad (c₀ c₁ c₂ : ℝ)
    (h : 0 < c₀ ∨ (c₀ = 0 ∧ 0 < c₁) ∨ (c₀ = 0 ∧ c₁ = 0 ∧ 0 < c₂)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < c₀ + ε * c₁ + ε ^ 2 * c₂ := by
  rcases h with h0 | ⟨rfl, h1⟩ | ⟨rfl, rfl, h2⟩
  · let B := |c₁| + |c₂| + 1
    have hB : 0 < B := by positivity
    refine ⟨min 1 (c₀ / (2 * B)), lt_min one_pos (div_pos h0 (by linarith)), fun ε hε0 hε => ?_⟩
    have hε1 : ε < 1 := lt_of_lt_of_le hε (min_le_left _ _)
    have hεB : ε < c₀ / (2 * B) := lt_of_lt_of_le hε (min_le_right _ _)
    have hk1 : -(ε * |c₁|) ≤ ε * c₁ := by have := neg_abs_le c₁; nlinarith
    have hk2 : -(ε * |c₂|) ≤ ε ^ 2 * c₂ := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have := neg_abs_le c₂
      nlinarith [abs_nonneg c₂]
    have hmul : ε * (2 * B) < c₀ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp hεB
    dsimp only [B] at hmul
    nlinarith
  · let B := |c₂| + 1
    have hB : 0 < B := by positivity
    refine ⟨c₁ / (2 * B), div_pos h1 (by linarith), fun ε hε0 hε => ?_⟩
    have hk2 : -(ε * B) ≤ ε * c₂ := by
      have := neg_abs_le c₂
      dsimp only [B]; nlinarith
    have hmul : ε * (2 * B) < c₁ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp hε
    nlinarith
  · refine ⟨1, one_pos, fun ε hε0 _ => ?_⟩
    nlinarith [pow_pos hε0 2]

/-- **Common positive `ε` interval for a finite family of contact rows.** -/
theorem exists_eps_pos_neg_depth_family {ι : Type*} [Fintype ι]
    (u w L A : ℝ³) (x m : ι → ℝ³)
    (hmu : ∀ i, ⟪m i, u⟫ = 0)
    (hrow : ∀ i,
      0 < ⟪u, x i - L⟫ * ⟪m i, w⟫ ∨
      (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ 0 < ⟪m i, cross (x i - L) u⟫) ∨
      (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ ⟪m i, cross (x i - L) u⟫ = 0 ∧ 0 < ⟪m i, A - L⟫)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (i : ι) (ε : ℝ), 0 < ε → ε < ε₀ →
      0 < ⟪m i, negDepthVel u w L A ε (x i)⟫ := by
  classical
  have hex : ∀ i : ι, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < ⟪m i, negDepthVel u w L A ε (x i)⟫ := by
    intro i
    obtain ⟨ε₀, hε₀, hpos⟩ := exists_eps_pos_quad
      (⟪u, x i - L⟫ * ⟪m i, w⟫) (⟪m i, cross (x i - L) u⟫) (⟪m i, A - L⟫) (hrow i)
    exact ⟨ε₀, hε₀, fun ε h0 hlt => by rw [negDepthVel_dot_eq (hmu i)]; exact hpos ε h0 hlt⟩
  choose εf hε_pos hε using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image εf
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image εf
    refine ⟨s.min' hs_ne, ?_, fun i ε h0 hlt =>
      hε i ε h0 (lt_of_lt_of_le hlt (Finset.min'_le s (εf i) (Finset.mem_image_of_mem εf (Finset.mem_univ i))))⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
    rw [← hi]; exact hε_pos i
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- **Necessary negative-depth inequality (Task 39, step 1):**
Suppose `lo < min 0 (z X)` and `z(y) = ⟪u, y - B⟫`.
If for every depth `h` strictly between `max lo (z A)` and `min 0 (z X)` the
chosen lift `L` admits no `ε > 0` making every contact strictly inward under
`negDepthVel u w L A ε`, then `min 0 (z X) ≤ z A`. -/
theorem depth_ineq_of_closed {ι : Type*} [Fintype ι]
    (u w B A X : ℝ³) (lo : ℝ)
    (hlo : lo < min 0 ⟪u, X - B⟫)
    (hclosed : ∀ h : ℝ, max lo ⟪u, A - B⟫ < h → h < min 0 ⟪u, X - B⟫ →
      ∃ (L : ℝ³) (x m : ι → ℝ³),
        (∀ i, ⟪m i, u⟫ = 0) ∧
        (∀ i,
          0 < ⟪u, x i - L⟫ * ⟪m i, w⟫ ∨
          (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ 0 < ⟪m i, cross (x i - L) u⟫) ∨
          (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ ⟪m i, cross (x i - L) u⟫ = 0 ∧ 0 < ⟪m i, A - L⟫)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ i : ι, ⟪m i, negDepthVel u w L A ε (x i)⟫ ≤ 0) :
    min 0 ⟪u, X - B⟫ ≤ ⟪u, A - B⟫ := by
  by_contra hlt
  push Not at hlt
  have hmax : max lo ⟪u, A - B⟫ < min 0 ⟪u, X - B⟫ := max_lt hlo hlt
  let h : ℝ := (max lo ⟪u, A - B⟫ + min 0 ⟪u, X - B⟫) / 2
  have hh1 : max lo ⟪u, A - B⟫ < h := by dsimp only [h]; linarith
  have hh2 : h < min 0 ⟪u, X - B⟫ := by dsimp only [h]; linarith
  obtain ⟨L, x, m, hmu, hrow, hfail⟩ := hclosed h hh1 hh2
  obtain ⟨ε₀, hε₀, hall⟩ := exists_eps_pos_neg_depth_family u w L A x m hmu hrow
  obtain ⟨i, hi⟩ := hfail (ε₀ / 2) (by linarith)
  linarith [hall i (ε₀ / 2) (by linarith) (by linarith)]

end MinimalityExtra.NegativeDepth
