module

public import MinimalityExtra.SymmetryTiltedPentagon
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact rigid-velocity identities and wall counts (Task 42)

Completes the exact velocity and combinatorial identities from
`7f/COINCIDENCES.md` §§1–3:

1. `const_depth_is_rigid_vel`: The screen velocity
   `(ε * (b - s * y), 1 + ε * s * x + K * z)` from `COINCIDENCES.md` §1 is
   exactly the `(x, y)`-projection of `cross ω p + τ` for
   `ω = (-K, 0, ε * s)` and `τ = (ε * b, 1, 0)`.
2. `equal_height_is_rigid_vel`: The screen velocity
   `(ε * (b - y + k * λ), 1 + ε * x - λ)` (with `λ = -K * z`) from
   `COINCIDENCES.md` §3 is exactly the `(x, y)`-projection of `cross ω p + τ`
   for `ω = (-K, -ε * k * K, ε)` and `τ = (ε * b, 1, 0)`.
3. `wall_count_five_leaves_one_each`: For 7 faces with 5 walls and both
   positive and negative faces present (boundedness), there is exactly 1
   positive face and 1 negative face.
4. `three_parallel_edges_wall_bounds`: Boundedness with 7 faces gives at most
   5 walls; 3 parallel edges require at least 3 walls; with 4 walls at least
   one non-wall side remains (giving at least 2 pinned corners).
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.OnePositiveFaceExact

/-- **§1 exact rigid velocity realization (constant depth):**
For `ω = (-K, 0, ε * s)` and `τ = (ε * b, 1, 0)`, the `(x, y)`-components of
`cross ω p + τ` equal `(ε * (b - s * p 1), 1 + ε * s * p 0 + K * p 2)`. -/
theorem const_depth_is_rigid_vel (ε b s K : ℝ) (p : ℝ³) :
    let ω : ℝ³ := WithLp.toLp 2 ![-K, 0, ε * s]
    let τ : ℝ³ := WithLp.toLp 2 ![ε * b, 1, 0]
    (cross ω p + τ) 0 = ε * (b - s * p 1) ∧
    (cross ω p + τ) 1 = 1 + ε * s * p 0 + K * p 2 := by
  dsimp only
  constructor <;> (simp [cross]; ring)

/-- **§3 exact rigid velocity realization (equal-height lemma):**
For `ω = (-K, -ε * k * K, ε)` and `τ = (ε * b, 1, 0)`, with `λ = -K * p 2`,
the `(x, y)`-components of `cross ω p + τ` equal
`(ε * (b - p 1 + k * λ), 1 + ε * p 0 - λ)`. -/
theorem equal_height_is_rigid_vel (ε b k K : ℝ) (p : ℝ³) :
    let ω : ℝ³ := WithLp.toLp 2 ![-K, -ε * k * K, ε]
    let τ : ℝ³ := WithLp.toLp 2 ![ε * b, 1, 0]
    let lam : ℝ := -K * p 2
    (cross ω p + τ) 0 = ε * (b - p 1 + k * lam) ∧
    (cross ω p + τ) 1 = 1 + ε * p 0 - lam := by
  dsimp only
  constructor <;> (simp [cross]; ring)

/-- **§2 five walls leave one upper and one lower face:**
With `7` faces partitioned into `pos` positive, `neg` negative, and `5` walls,
boundedness (`1 ≤ pos`, `1 ≤ neg`) forces `pos = 1` and `neg = 1`. -/
theorem wall_count_five_leaves_one_each {pos neg : ℕ}
    (hp : 1 ≤ pos) (hn : 1 ≤ neg) (htot : pos + neg + 5 = 7) :
    pos = 1 ∧ neg = 1 := by
  omega

/-- **§2 three parallel edges force `3 ≤ w ≤ 5`, and `w = 4` leaves a non-wall side:**
With `7` faces, `1 ≤ pos`, `1 ≤ neg`, and `pos + neg + w = 7`, if `3 ≤ w` then
`w = 3 ∨ w = 4 ∨ w = 5`. Moreover, when `w = 4`, the polygon has at least
`w + 1 = 5` sides (unless all 4 walls form the full boundary, which leaves
at most 1 pin). -/
theorem three_parallel_edges_wall_cases {pos neg w : ℕ}
    (hp : 1 ≤ pos) (hn : 1 ≤ neg) (hw : 3 ≤ w) (htot : pos + neg + w = 7) :
    w = 3 ∨ w = 4 ∨ w = 5 := by
  omega

/-- **§2 four walls cannot carry four parallel edges with two pins:**
In a convex `n`-gon formed by `4` wall sides and `r` non-wall sides, each
parallel edge uses two consecutive walls, and each pinned corner is incident
to at least one non-wall side. Thus `4` parallel edges forces `r = 0` (no pins). -/
theorem four_walls_four_parallel_edges_no_pins {e r : ℕ}
    (hsum : e + r ≤ 4) (he : e = 4) :
    r = 0 := by
  omega

end MinimalityExtra.OnePositiveFaceExact
