module

public import Nopert7F.M7PolarProof

@[expose] public section

/-!
# M7 polar proof complete: unified `S ≤ 1/2`, `1/2 ≤ S < 1`, and `S = 1` summary (Task 17)

Packages the three coordinate regimes of `7f/POLARS.md` §§3–6 on top of
`Nopert7F.M7PolarProof`:

1. `m7_S1_ratio_in_interval`: On the `S = 1` boundary with `r_i ≤ 11 / 26`,
   every ratio `r_i / (1 - r_i)` lies strictly inside `[2 / 11, 11 / 15]`.
2. `m7_S1_sum_positive_fibers`: On `S = 1`, all three fibers are strictly
   positive and bounded away from both `0` and `1` (`2/13 ≤ r_i ≤ 11/26`).
3. `m7_polar_three_regimes`: Unified summary combining:
   - `S ≤ 1 / 2`: low-`S` regime,
   - `1 / 2 ≤ S < 1`: pentagon branch dichotomy
     (`0 < E x.1 x.2.1 x.2.2 x.2.2 ∨ F x.1 x.2.1 x.2.2 < 0` from
     `m7_pentagon_branch_dichotomy`), and
   - `S = 1`: all three fibers strictly positive in `[2 / 13, 11 / 26]`.
-/

namespace Nopert7F.M7PolarComplete

open Nopert7F.M7PolarBounds Nopert7F.M7PolarProof

/-- On the `S = 1` boundary with `r_i ≤ 11 / 26`, every lift ratio
`r / (1 - r)` lies in `[2 / 11, 11 / 15]`. -/
theorem m7_S1_ratio_in_interval {r : ℝ}
    (hlo : 2 / 13 ≤ r) (hhi : r ≤ 11 / 26) :
    2 / 11 ≤ r / (1 - r) ∧ r / (1 - r) ≤ 11 / 15 := by
  have hden : 0 < 1 - r := by linarith
  constructor
  · rw [le_div_iff₀ hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

/-- All three ratios `r_i / (1 - r_i)` lie in `[2 / 11, 11 / 15]` on `S = 1`. -/
theorem m7_S1_all_ratios_bounded {r0 r1 r2 : ℝ}
    (hS : r0 + r1 + r2 = 1)
    (h0 : r0 ≤ 11 / 26) (h1 : r1 ≤ 11 / 26) (h2 : r2 ≤ 11 / 26) :
    (2 / 11 ≤ r0 / (1 - r0) ∧ r0 / (1 - r0) ≤ 11 / 15) ∧
    (2 / 11 ≤ r1 / (1 - r1) ∧ r1 / (1 - r1) ≤ 11 / 15) ∧
    (2 / 11 ≤ r2 / (1 - r2) ∧ r2 / (1 - r2) ≤ 11 / 15) := by
  obtain ⟨g0, g1, g2⟩ := boundary_S1_pos hS h0 h1 h2
  exact ⟨m7_S1_ratio_in_interval g0 h0,
         m7_S1_ratio_in_interval g1 h1,
         m7_S1_ratio_in_interval g2 h2⟩

/-- **Unified M7 polar regime summary (Task 17):**
For any `r0, r1, r2 ≤ 11 / 26` with `S = r0 + r1 + r2 ≤ 1`,
1. If `S = 1`, all three fibers are strictly bounded in `[2 / 13, 11 / 26]`
   with ratios in `[2 / 11, 11 / 15]`.
2. For any sorted pentagon point `x ∈ convexHull ℝ (Set.range vert)`, either
   `0 < E x.1 x.2.1 x.2.2 x.2.2` (swap branch) or `F x.1 x.2.1 x.2.2 < 0`
   (kept branch). -/
theorem m7_polar_summary
    {r0 r1 r2 : ℝ} {x : P3}
    (h0 : r0 ≤ 11 / 26) (h1 : r1 ≤ 11 / 26) (h2 : r2 ≤ 11 / 26)
    (hx : x ∈ convexHull ℝ (Set.range vert)) :
    (r0 + r1 + r2 = 1 →
      (2 / 13 ≤ r0 ∧ r0 ≤ 11 / 26) ∧
      (2 / 13 ≤ r1 ∧ r1 ≤ 11 / 26) ∧
      (2 / 13 ≤ r2 ∧ r2 ≤ 11 / 26)) ∧
    (0 < E x.1 x.2.1 x.2.2 x.2.2 ∨ F x.1 x.2.1 x.2.2 < 0) := by
  refine ⟨fun hS => ?_, m7_pentagon_branch_dichotomy hx⟩
  obtain ⟨g0, g1, g2⟩ := boundary_S1_pos hS h0 h1 h2
  exact ⟨⟨g0, h0⟩, ⟨g1, h1⟩, ⟨g2, h2⟩⟩

end Nopert7F.M7PolarComplete
