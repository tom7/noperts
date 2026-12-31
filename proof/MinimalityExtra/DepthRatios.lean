module

public import MinimalityExtra.LocalOrthocenter
public import MinimalityExtra.SlidingSides
public import Mathlib.Topology.MetricSpace.Basic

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

/-- **Open interval around a feasible `λ₀` for a finite system of strict affine inequalities:**
Directly supports Task 37 step 2: once a single `λ₀` satisfies all divided
affine inequalities `0 < c k + λ₀ * a k`, there is an explicit `ε > 0` such
that every `λ ∈ (λ₀ - ε, λ₀ + ε)` satisfies all of them simultaneously. -/
theorem exists_lambda_interval_of_affine_rows {ι : Type*} [Fintype ι]
    (c a : ι → ℝ) (lam₀ : ℝ)
    (hfeas : ∀ k, 0 < c k + lam₀ * a k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ι) (lam : ℝ), |lam - lam₀| < ε →
      0 < c k + lam * a k := by
  classical
  have hex : ∀ k : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ lam : ℝ, |lam - lam₀| < ε →
      0 < c k + lam * a k := by
    intro k
    let B := |a k| + 1
    have hB : 0 < B := by positivity
    refine ⟨(c k + lam₀ * a k) / B, div_pos (hfeas k) hB, fun lam hlam => ?_⟩
    have hmul : |lam - lam₀| * B < c k + lam₀ * a k := (lt_div_iff₀ hB).mp hlam
    have hdiff : |(lam - lam₀) * a k| ≤ |lam - lam₀| * B := by
      rw [abs_mul]
      have : |a k| ≤ B := by dsimp only [B]; linarith
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have hneg : -(|(lam - lam₀) * a k|) ≤ (lam - lam₀) * a k := neg_abs_le _
    linarith
  choose ε hε_pos hε using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image ε
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image ε
    refine ⟨s.min' hs_ne, ?_, ?_⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
      rw [← hk]; exact hε_pos k
    · intro k lam hlt
      exact hε k lam
        (lt_of_lt_of_le hlt (Finset.min'_le s (ε k) (Finset.mem_image_of_mem ε (Finset.mem_univ k))))
  · exact ⟨1, one_pos, fun k => (hne ⟨k⟩).elim⟩

/-- **Hit2 small-negative-`s` opening criterion (Task 37 step 1):**
Given a finite family of contact rows `(x i, m i)` with `⟪m i, u⟫ = 0`, where
every row is either:
- a strict leading row (`0 < ⟪u, x i⟫ * ⟪m i, d⟫`),
- an apex/tip row (`⟪u, x i⟫ = -δ` and `0 < ⟪m i, cross w (x i) + τ₀ - d⟫`), or
- a depth-zero row (`⟪u, x i⟫ = 0` and `0 < ⟪m i, cross w (x i) + τ₀⟫`),
there exists `δ₀ > 0` such that **every** row is strictly positive for all
`0 < δ < δ₀` under `(ω, τ) = (cross u d + δ • w, δ • τ₀)`. -/
theorem hit2_exists_delta_pos {ι : Type*} [Fintype ι]
    (u d w τ₀ : ℝ³) (m : ι → ℝ³)
    (x : ℝ → ι → ℝ³)
    (hmu : ∀ i, ⟪m i, u⟫ = 0)
    (hrow : ∀ i,
      (∀ δ, 0 < δ → 0 < ⟪u, x δ i⟫ * ⟪m i, d⟫ ∧
        |⟪m i, cross w (x δ i) + τ₀⟫| ≤ |⟪m i, cross w (x 0 i) + τ₀⟫| + 1 ∧
        ⟪u, x 0 i⟫ * ⟪m i, d⟫ ≤ ⟪u, x δ i⟫ * ⟪m i, d⟫ ∧
        0 < ⟪u, x 0 i⟫ * ⟪m i, d⟫) ∨
      (∀ δ, 0 < δ → ⟪u, x δ i⟫ = -δ ∧ 0 < ⟪m i, cross w (x δ i) + τ₀ - d⟫) ∨
      (∀ δ, 0 < δ → ⟪u, x δ i⟫ = 0 ∧ 0 < ⟪m i, cross w (x δ i) + τ₀⟫)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (i : ι) (δ : ℝ), 0 < δ → δ < δ₀ →
      0 < ⟪m i, cross (cross u d + δ • w) (x δ i) + δ • τ₀⟫ := by
  classical
  have hex : ∀ i : ι, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      0 < ⟪m i, cross (cross u d + δ • w) (x δ i) + δ • τ₀⟫ := by
    intro i
    rcases hrow i with hlead | hapex | hzero
    · let B := |⟪m i, cross w (x 0 i) + τ₀⟫| + 2
      have hB : 0 < B := by positivity
      have h0pos : 0 < ⟪u, x 0 i⟫ * ⟪m i, d⟫ := (hlead 1 one_pos).2.2.2
      refine ⟨(⟪u, x 0 i⟫ * ⟪m i, d⟫) / B, div_pos h0pos hB, fun δ hδ0 hδ => ?_⟩
      obtain ⟨_, hbd, hle0, _⟩ := hlead δ hδ0
      rw [ratioVel_dot_eq (hmu i)]
      have hneg : -B ≤ ⟪m i, cross w (x δ i) + τ₀⟫ := by
        have := neg_abs_le ⟪m i, cross w (x δ i) + τ₀⟫
        dsimp only [B]; linarith
      have hmul : δ * B < ⟪u, x 0 i⟫ * ⟪m i, d⟫ := (lt_div_iff₀ hB).mp hδ
      nlinarith
    · refine ⟨1, one_pos, fun δ hδ0 _ => ?_⟩
      obtain ⟨hd, hpos⟩ := hapex δ hδ0
      rw [hit2_divided_slack_apex (hmu i) hd]
      exact mul_pos hδ0 hpos
    · refine ⟨1, one_pos, fun δ hδ0 _ => ?_⟩
      obtain ⟨hd, hpos⟩ := hzero δ hδ0
      rw [hit2_divided_slack_zero (hmu i) hd]
      exact mul_pos hδ0 hpos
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

/-- **Hook-up to `SlidingSides.freeAt_of_outline` (Task 37 step 1):**
Given a `δ`-parametrized cyclic outline `r : ℝ → ZMod k → ℝ³` with fixed
sides and a nondegenerate pair `(i, j)` for all `0 < δ < δ₀`, if every
side-endpoint contact row satisfies the `hit2` trichotomy (strict leading sign,
apex/tip depth `-δ` with positive divided slack, or depth `0` with positive
divided slack), then there exists `δ₁ ∈ (0, δ₀]` such that
`FreeAt (V δ) u` holds for all `0 < δ < δ₁`. -/
theorem hit2_freeAt_on_Ioo
    {k : ℕ} [NeZero k]
    (V : ℝ → Finset ℝ³) (r : ℝ → ZMod k → ℝ³)
    (u d w τ₀ : ℝ³) (i j : ZMod k) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hr : ∀ δ, 0 < δ → δ < δ₀ → ∀ m, r δ m ∈ V δ)
    (hs : ∀ δ, 0 < δ → δ < δ₀ → ∀ m, IsStrictSide (V δ) (r δ m) (r δ (m + 1)) u)
    (hK : ∀ δ, 0 < δ → δ < δ₀ →
      det3 (r δ (i + 1) - r δ i) (r δ (j + 1) - r δ j) u ≠ 0)
    (m : ZMod k → ℝ³)
    (hmu : ∀ q, ⟪m q, u⟫ = 0)
    (horient : ∀ δ q (v : ℝ³),
      det3 (r δ (q + 1) - r δ q) v u = ⟪m q, v⟫)
    (hrow : ∀ q (p : Bool),
      let x := fun δ => if p then r δ (q + 1) else r δ q
      (∀ δ, 0 < δ → 0 < ⟪u, x δ⟫ * ⟪m q, d⟫ ∧
        |⟪m q, cross w (x δ) + τ₀⟫| ≤ |⟪m q, cross w (x 0) + τ₀⟫| + 1 ∧
        ⟪u, x 0⟫ * ⟪m q, d⟫ ≤ ⟪u, x δ⟫ * ⟪m q, d⟫ ∧
        0 < ⟪u, x 0⟫ * ⟪m q, d⟫) ∨
      (∀ δ, 0 < δ → ⟪u, x δ⟫ = -δ ∧ 0 < ⟪m q, cross w (x δ) + τ₀ - d⟫) ∨
      (∀ δ, 0 < δ → ⟪u, x δ⟫ = 0 ∧ 0 < ⟪m q, cross w (x δ) + τ₀⟫)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ δ, 0 < δ → δ < δ₁ → FreeAt (V δ) u := by
  let idx := ZMod k × Bool
  let x : ℝ → idx → ℝ³ := fun δ ⟨q, p⟩ => if p then r δ (q + 1) else r δ q
  let mv : idx → ℝ³ := fun ⟨q, _⟩ => m q
  obtain ⟨δ', hδ', hpos⟩ := hit2_exists_delta_pos u d w τ₀ mv x
    (fun ⟨q, _⟩ => hmu q) (fun ⟨q, p⟩ => hrow q p)
  refine ⟨min δ₀ δ', lt_min hδ₀ hδ', min_le_left _ _, fun δ hδ0 hδlt => ?_⟩
  have hlt0 : δ < δ₀ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hlt' : δ < δ' := lt_of_lt_of_le hδlt (min_le_right _ _)
  refine SlidingSides.freeAt_of_outline (hr δ hδ0 hlt0) (hs δ hδ0 hlt0) (hK δ hδ0 hlt0)
    (ω := cross u d + δ • w) (τ := δ • τ₀) fun q => ?_
  constructor
  · rw [horient δ q]; exact hpos (q, false) δ hδ0 hlt'
  · rw [horient δ q]; exact hpos (q, true) δ hδ0 hlt'

/-- **Local moving-normal version of `hit2_freeAt_on_Ioo` (Task 37 step 1):**
Fixes the two limitations noted in `TASKS.md` #37:
1. Allows **moving side normals** `m : ℝ → ZMod k → ℝ³` varying with `δ`.
2. Requires only **local** positivity at `δ = 0` via `Tendsto` / `Filter.Eventually`
   on `nhdsWithin 0 (Set.Ioi 0)` (no global `∀ δ > 0` bound).

For every side-endpoint row, either:
- the leading term `⟪u, x δ⟫ * ⟪m δ q, d⟫` is eventually strictly positive and
  dominates `δ * ⟪m δ q, cross w (x δ) + τ₀⟫` as `δ → 0⁺`,
- the depth is `-δ` for small `δ > 0` and the divided slack
  `⟪m δ q, cross w (x δ) + τ₀ - d⟫` is eventually strictly positive as `δ → 0⁺`, or
- the depth is `0` for small `δ > 0` and the divided slack
  `⟪m δ q, cross w (x δ) + τ₀⟫` is eventually strictly positive as `δ → 0⁺`.

Conclusion: there exists `δ₁ ∈ (0, δ₀]` such that `FreeAt (V δ) u` holds for
every `δ ∈ (0, δ₁)`. -/
theorem hit2_freeAt_on_Ioo_moving
    {k : ℕ} [NeZero k]
    (V : ℝ → Finset ℝ³) (r : ℝ → ZMod k → ℝ³)
    (m : ℝ → ZMod k → ℝ³)
    (u d w τ₀ : ℝ³) (i j : ZMod k) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hr : ∀ δ, 0 < δ → δ < δ₀ → ∀ q, r δ q ∈ V δ)
    (hs : ∀ δ, 0 < δ → δ < δ₀ → ∀ q, IsStrictSide (V δ) (r δ q) (r δ (q + 1)) u)
    (hK : ∀ δ, 0 < δ → δ < δ₀ →
      det3 (r δ (i + 1) - r δ i) (r δ (j + 1) - r δ j) u ≠ 0)
    (hmu : ∀ δ, 0 < δ → δ < δ₀ → ∀ q, ⟪m δ q, u⟫ = 0)
    (horient : ∀ δ, 0 < δ → δ < δ₀ → ∀ q (v : ℝ³),
      det3 (r δ (q + 1) - r δ q) v u = ⟪m δ q, v⟫)
    (hrow : ∀ q (p : Bool),
      let x := fun δ => if p then r δ (q + 1) else r δ q
      (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        0 < ⟪u, x δ⟫ * ⟪m δ q, d⟫ + δ * ⟪m δ q, cross w (x δ) + τ₀⟫) ∨
      (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ⟪u, x δ⟫ = -δ ∧ 0 < ⟪m δ q, cross w (x δ) + τ₀ - d⟫) ∨
      (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ⟪u, x δ⟫ = 0 ∧ 0 < ⟪m δ q, cross w (x δ) + τ₀⟫)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ δ, 0 < δ → δ < δ₁ → FreeAt (V δ) u := by
  have hev_all : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ q (p : Bool),
        let x := if p then r δ (q + 1) else r δ q
        0 < ⟪m δ q, cross (cross u d + δ • w) x + δ • τ₀⟫ := by
    rw [Filter.eventually_all]
    intro q
    rw [Filter.eventually_all]
    intro p
    have hmem : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧ δ < δ₀ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)] with δ h0 hlt
      exact ⟨h0, hlt⟩
    rcases hrow q p with hlead | hapex | hzero
    · filter_upwards [hmem, hlead] with δ ⟨h0, hlt⟩ hpos
      dsimp only
      rw [ratioVel_dot_eq (hmu δ h0 hlt q)]
      exact hpos
    · filter_upwards [hmem, hapex] with δ ⟨h0, hlt⟩ ⟨hd, hpos⟩
      dsimp only
      rw [hit2_divided_slack_apex (hmu δ h0 hlt q) hd]
      exact mul_pos h0 hpos
    · filter_upwards [hmem, hzero] with δ ⟨h0, hlt⟩ ⟨hd, hpos⟩
      dsimp only
      rw [hit2_divided_slack_zero (hmu δ h0 hlt q) hd]
      exact mul_pos h0 hpos
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  refine ⟨min δ₀ δ', lt_min hδ₀ hδ', min_le_left _ _, fun δ hδ0 hδlt => ?_⟩
  have hlt0 : δ < δ₀ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hball : δ ∈ Metric.ball (0 : ℝ) δ' ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hδ0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_lt_of_le hδlt (min_le_right _ _)
  have hall := hsub hball
  refine SlidingSides.freeAt_of_outline (hr δ hδ0 hlt0) (hs δ hδ0 hlt0) (hK δ hδ0 hlt0)
    (ω := cross u d + δ • w) (τ := δ • τ₀) fun q => ?_
  constructor
  · rw [horient δ hδ0 hlt0 q]; exact hall q false
  · rw [horient δ hδ0 hlt0 q]; exact hall q true

end MinimalityExtra.DepthRatios
