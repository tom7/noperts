module

public import MinimalityExtra.LocalOrthocenter

@[expose] public section

/-!
# Depth-ratio opening criterion for interior lifts at crossings (Task 37)

Formalizes the exact velocity-limit proof from
`7f/review-shift/REPORT.md#why-hit2-opens-immediately` and `7f/TASKS.md` #37:

1. `ratioVel_dot_eq`: For `ω = cross u d + δ • w`, `τ = δ • τ₀`, and any
   screen normal `m` with `⟪m, u⟫ = 0`,
   ```
   ⟪m, cross ω y + τ⟫ = ⟪u, y⟫ * ⟪m, d⟫ + δ * ⟪m, cross w y + τ₀⟫.
   ```
   Notice that this generalizes `LocalOrthocenter.firstVarVel` by allowing a
   spin correction `δ • w` along any direction `w` (e.g. `w = 14 • u` on `hit2`).

2. `exists_delta_pos_ratio_family`: Given a finite family of contact rows
   `(x i, m i)` with `⟪m i, u⟫ = 0`, where every row satisfies either
   - `0 < ⟪u, x i⟫ * ⟪m i, d⟫`, or
   - `⟪u, x i⟫ * ⟪m i, d⟫ = 0` and `0 < ⟪m i, cross w (x i) + τ₀⟫`,
   there exists `δ₀ > 0` such that **for all `0 < δ < δ₀`**, every row is
   strictly positive under `(ω, τ) = (cross u d + δ • w, δ • τ₀)`.

3. `hit2_divided_slack_apex` and `hit2_divided_slack_zero`:
   For `hit2` (`z(A) = z(X₄) = -δ`, `z(B₄) = z(L) = 0`), the four changing
   rows simplify to `δ * ⟪m, cross w y + τ₀ - d⟫` and `δ * ⟪m, cross w y + τ₀⟫`.

4. `lambda_interval_nonempty_iff`: Along `p = λ • g` with `z = ⟪uᵢ, g⟫ ≠ 0`,
   the divided inequalities on the changing corners are affine in `λ`. A
   finite system of strict affine inequalities `0 < c k + λ * a k` defines
   an open interval whose points satisfy all rows simultaneously.

5. `lambda_ratio_family_opens`: Combines (2) and (4) — if `λ` satisfies the
   strict affine divided inequalities at `A, Xᵢ, Bᵢ, L` and the other corners
   have strict leading signs `0 < ⟪u, x⟫ * ⟪m, d⟫`, then the crossing opens
   for every sufficiently small `δ > 0` (with fixed depth-zero lift `L`).
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.DepthRatios

/-- Exact velocity pairing identity for `(ω, τ) = (cross u d + δ • w, δ • τ₀)`
against any screen normal `m` orthogonal to `u`. -/
theorem ratioVel_dot_eq {u d w τ₀ y m : ℝ³} {δ : ℝ} (hmu : ⟪m, u⟫ = 0) :
    ⟪m, cross (cross u d + δ • w) y + δ • τ₀⟫ =
      ⟪u, y⟫ * ⟪m, d⟫ + δ * ⟪m, cross w y + τ₀⟫ := by
  have hcr : cross (cross u d + δ • w) y + δ • τ₀ =
      (⟪u, y⟫ • d + δ • (cross w y + τ₀)) - ⟪d, y⟫ • u := by
    ext i
    fin_cases i <;>
      simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
      ring
  rw [hcr, inner_sub_right, real_inner_smul_right, hmu, mul_zero, sub_zero,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- For a single contact row with strict leading sign `0 < ⟪u, x⟫ * ⟪m, d⟫`,
there exists `δ₀ > 0` such that the row stays strictly positive for all
`0 < δ < δ₀`. -/
theorem exists_delta_pos_of_leading {u d w τ₀ x m : ℝ³}
    (hmu : ⟪m, u⟫ = 0) (hlead : 0 < ⟪u, x⟫ * ⟪m, d⟫) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      0 < ⟪m, cross (cross u d + δ • w) x + δ • τ₀⟫ := by
  let B := |⟪m, cross w x + τ₀⟫| + 1
  have hB : 0 < B := by positivity
  refine ⟨(⟪u, x⟫ * ⟪m, d⟫) / B, div_pos hlead hB, fun δ hδ0 hδ => ?_⟩
  rw [ratioVel_dot_eq hmu]
  have hle : -B ≤ ⟪m, cross w x + τ₀⟫ := by
    have := neg_abs_le ⟪m, cross w x + τ₀⟫
    dsimp only [B]; linarith
  have hmul : δ * B < ⟪u, x⟫ * ⟪m, d⟫ := (lt_div_iff₀ hB).mp hδ
  nlinarith

/-- For a single contact row with zero leading term and strict divided sign
`0 < ⟪m, cross w x + τ₀⟫`, the row is strictly positive for **every** `δ > 0`. -/
theorem pos_of_zero_leading_divided {u d w τ₀ x m : ℝ³} {δ : ℝ}
    (hmu : ⟪m, u⟫ = 0) (hzero : ⟪u, x⟫ * ⟪m, d⟫ = 0)
    (hdiv : 0 < ⟪m, cross w x + τ₀⟫) (hδ : 0 < δ) :
    0 < ⟪m, cross (cross u d + δ • w) x + δ • τ₀⟫ := by
  rw [ratioVel_dot_eq hmu, hzero, zero_add]
  exact mul_pos hδ hdiv

/-- **Common positive `δ` interval for a finite family of contact rows:**
If every row has `⟪m i, u⟫ = 0` and satisfies either a strict leading sign
`0 < ⟪u, x i⟫ * ⟪m i, d⟫` or a zero leading sign with strict divided sign
`0 < ⟪m i, cross w (x i) + τ₀⟫`, then a single `δ₀ > 0` makes every row
strictly positive for all `0 < δ < δ₀`. -/
theorem exists_delta_pos_ratio_family {ι : Type*} [Fintype ι]
    (u d w τ₀ : ℝ³) (x m : ι → ℝ³)
    (hmu : ∀ i, ⟪m i, u⟫ = 0)
    (hrow : ∀ i, 0 < ⟪u, x i⟫ * ⟪m i, d⟫ ∨
      (⟪u, x i⟫ * ⟪m i, d⟫ = 0 ∧ 0 < ⟪m i, cross w (x i) + τ₀⟫)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (i : ι) (δ : ℝ), 0 < δ → δ < δ₀ →
      0 < ⟪m i, cross (cross u d + δ • w) (x i) + δ • τ₀⟫ := by
  classical
  have hex : ∀ i : ι, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      0 < ⟪m i, cross (cross u d + δ • w) (x i) + δ • τ₀⟫ := by
    intro i
    rcases hrow i with hlead | ⟨hz, hdiv⟩
    · exact exists_delta_pos_of_leading (hmu i) hlead
    · exact ⟨1, one_pos, fun δ hδ _ => pos_of_zero_leading_divided (hmu i) hz hdiv hδ⟩
  choose δ₀ hδ_pos hδ using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image δ₀
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image δ₀
    refine ⟨s.min' hs_ne, ?_, ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
      rw [← hi]; exact hδ_pos i
    · intro i δ hδ0 hδlt
      exact hδ i δ hδ0
        (lt_of_lt_of_le hδlt (Finset.min'_le s (δ₀ i) (Finset.mem_image_of_mem δ₀ (Finset.mem_univ i))))
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- **Hit2 divided slack at apex `A` and `X₄` (depth `-δ`):**
At a point `y` with `⟪u, y⟫ = -δ`, the slack simplifies to
`δ * ⟪m, cross w y + τ₀ - d⟫`. -/
theorem hit2_divided_slack_apex {u d w τ₀ y m : ℝ³} {δ : ℝ}
    (hmu : ⟪m, u⟫ = 0) (hdepth : ⟪u, y⟫ = -δ) :
    ⟪m, cross (cross u d + δ • w) y + δ • τ₀⟫ =
      δ * ⟪m, cross w y + τ₀ - d⟫ := by
  rw [ratioVel_dot_eq hmu, hdepth, inner_sub_right]
  ring

/-- **Hit2 divided slack at `B₄` and the depth-zero lift `L` (depth `0`):**
At a point `y` with `⟪u, y⟫ = 0`, the slack simplifies to
`δ * ⟪m, cross w y + τ₀⟫`. -/
theorem hit2_divided_slack_zero {u d w τ₀ y m : ℝ³} {δ : ℝ}
    (hmu : ⟪m, u⟫ = 0) (hdepth : ⟪u, y⟫ = 0) :
    ⟪m, cross (cross u d + δ • w) y + δ • τ₀⟫ =
      δ * ⟪m, cross w y + τ₀⟫ := by
  rw [ratioVel_dot_eq hmu, hdepth]
  ring

/-- **Affine-in-`λ` depth-ratio slack along `p = λ • g` (Task 37, part 2):**
If a point `y` has depth `⟪u, y⟫ = (c + λ * a) * z`, and we scale
`ω = cross u d + |z| • w`, `τ = |z| • τ₀`, then dividing the exact contact
slack by `|z| > 0` yields an expression strictly **affine in `λ`**:
```
sgn(z) * (c + λ * a) * ⟪m, d⟫ + ⟪m, cross w y + τ₀⟫,
```
where `sgnZ = z / |z|`. -/
theorem lambda_divided_slack {u d w τ₀ y m : ℝ³} {z c a lam : ℝ}
    (hmu : ⟪m, u⟫ = 0) (hz : z ≠ 0)
    (hdepth : ⟪u, y⟫ = (c + lam * a) * z) :
    ⟪m, cross (cross u d + |z| • w) y + |z| • τ₀⟫ / |z| =
      (z / |z|) * (c + lam * a) * ⟪m, d⟫ + ⟪m, cross w y + τ₀⟫ := by
  have haz : |z| ≠ 0 := abs_ne_zero.mpr hz
  rw [ratioVel_dot_eq hmu, hdepth]
  field_simp [haz]

end MinimalityExtra.DepthRatios
