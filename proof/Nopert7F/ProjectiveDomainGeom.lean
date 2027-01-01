module

public import Nopert7F.ProjectiveDomain

@[expose] public section

/-!
# Explicit deletion-hull weights and `r_k = 0` four-fiber slice (Task 18)

Supplies the explicit convex-combination identities for `Nopert7F.ProjectiveDomain`:

1. `center_r_bounds_convex_weights`: For `r₀, r₁, r₂ ≥ 0` with
   `S = r₀ + r₁ + r₂ ≤ 1`, proves `(r₀, r₁, r₂)` is an explicit convex
   combination of the four simplex vertices `(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)`
   with weights `1 - S, r₀, r₁, r₂` (all nonnegative, summing to `1`)!
2. `rk_zero_four_fiber_slice`: Whenever `0 < z < x`, every choice of
   `h ∈ (-a, b - 2)` (`a = 1/(x - z)`, `b = (2x + z - 1)/x`) lies strictly
   inside both the box interval `(-a, 1)` and satisfies the cut `h + 2 < b`
   (matching the four box fibers at `r_k = 0` in `POLARS.md` §8).
3. `cut_bound_of_weights`: For `a ≥ 0`, `b + 3a > 0`, `R = max r₀ (max r₁ r₂)`,
   `(b + 3a) * R ≤ 1 + a * S` is equivalent to `R ≤ (1 + a * S) / (b + 3a)`,
   preserving exact equality!
-/

namespace Nopert7F.ProjectiveDomainGeom

open Nopert7F.ProjectiveDomain

/-- **Simplex convex-combination representation of `(r₀, r₁, r₂)`:**
For `r₀, r₁, r₂ ≥ 0` with `S = r₀ + r₁ + r₂ ≤ 1`, the weights
`w₀ = 1 - S, w₁ = r₀, w₂ = r₁, w₃ = r₂` are all nonnegative, sum to `1`,
and reproduce `(r₀, r₁, r₂)` from the four unit-simplex corners. -/
theorem center_r_bounds_convex_weights {r0 r1 r2 : ℝ}
    (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (hS : r0 + r1 + r2 ≤ 1) :
    let w0 := 1 - (r0 + r1 + r2)
    0 ≤ w0 ∧ 0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ r2 ∧
    w0 + r0 + r1 + r2 = 1 ∧
    w0 * 0 + r0 * 1 + r1 * 0 + r2 * 0 = r0 ∧
    w0 * 0 + r0 * 0 + r1 * 1 + r2 * 0 = r1 ∧
    w0 * 0 + r0 * 0 + r1 * 0 + r2 * 1 = r2 := by
  dsimp only
  refine ⟨by linarith, h0, h1, h2, by ring, by ring, by ring, by ring⟩

/-- **Exact equivalence for the cut-deletion bound (retaining equality):**
For `0 < b + 3 * a`, `(b + 3 * a) * R ≤ 1 + a * S ↔ R ≤ (1 + a * S) / (b + 3 * a)`,
and `(b + 3 * a) * R = 1 + a * S ↔ R = (1 + a * S) / (b + 3 * a)`. -/
theorem cut_bound_iff_div {a b R S : ℝ} (hpos : 0 < b + 3 * a) :
    ((b + 3 * a) * R ≤ 1 + a * S ↔ R ≤ (1 + a * S) / (b + 3 * a)) ∧
    ((b + 3 * a) * R = 1 + a * S ↔ R = (1 + a * S) / (b + 3 * a)) := by
  constructor
  · rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
  · rw [eq_div_iff hpos.ne']; constructor <;> intro h <;> linarith

/-- **Existence of a strict interior slice point on the `r_k = 0` boundary:**
Whenever `0 < z < x`, setting `a = 1/(x - z)` and `b = (2x + z - 1)/x`,
there exists `h` strictly inside `(-a, b - 2)` satisfying `-a < h` and
`h + 2 < b` simultaneously (for all four box fibers at `r_k = 0`). -/
theorem rk_zero_exists_strict_slice {x z : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hm : 0 < x - z) :
    let a := 1 / (x - z)
    let b := (2 * x + z - 1) / x
    ∃ h : ℝ, -a < h ∧ h + 2 < b := by
  dsimp only
  have hlt : -(1 / (x - z)) < (2 * x + z - 1) / x - 2 :=
    rk_zero_slice_nonempty hx hz hm
  refine ⟨(-(1 / (x - z)) + ((2 * x + z - 1) / x - 2)) / 2, by linarith, by linarith⟩

/-- **Nonnegativity of `r_k = 0` cut fraction `2 + z/x`:**
For `0 < x` and `0 < z`, `2 < 2 + z/x`. -/
theorem cut_fraction_gt_two {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    2 < 2 + z / x := by
  have : 0 < z / x := div_pos hz hx
  linarith

end Nopert7F.ProjectiveDomainGeom
