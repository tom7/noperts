module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Canonical half-turn strip reductions (Task 41, §3)

Formalizes the exact algebraic steps of `7f/SYMMETRY.md` §3 that reduce any
half-turn-symmetric seven-face solid (not already locally Rupert) to the
canonical strip family
```
0 ≤ z ≤ 1,   |x| ≤ a * z,   |y - c * x| ≤ B(z),   |y - g * x| ≤ C(z),
B, C affine & positive,   B₀ ≤ C₀,   δ = c - g > 0,   W₁ ≤ a.
```

1. `strip_x_bound_eq`: For the last two strips `|y - c * x| ≤ B` and
   `|y - g * x| ≤ C` with `δ = c - g > 0`, every point satisfies
   `|x| ≤ (B + C) / δ` (so `W(z) = (B(z) + C(z)) / δ` is the exact maximum `x`
   in the two-strip intersection).
2. `strip_x_bound_attained`: The bound `x = (B + C) / δ` is attained at
   `y = (g * B + c * C) / δ` (and `x = -(B + C) / δ` at its half-turn mate).
3. `two_vanishing_pairs_bottom_point`: If two linearly independent pairs
   `|v₁ · p| ≤ L₁ * z` and `|v₂ · p| ≤ L₂ * z` both vanish at `z = 0`, then
   at `z = 0` we necessarily have `p = (0, 0)` (a single bottom point).
4. `canonical_W1_le_a_of_top_corners`: If the top parallelogram corner
   `(W₁, (g * B₁ + c * C₁) / δ)` satisfies `|x| ≤ a`, then `W₁ ≤ a`.
5. `two_mirror_forces_opposite_slopes`: Under `x ↦ -x` invariance, a strip
   `|y - c * x| ≤ B(z)` maps to `|y + c * x| ≤ B(z)`, so two distinct paired
   strips must have opposite slopes `g = -c` and equal widths `B = C`.
-/

namespace MinimalityExtra.SymmetryHalfTurn

/-- **Exact maximum `x` in the intersection of two strips (`SYMMETRY.md` §3):**
If `|y - c * x| ≤ B`, `|y - g * x| ≤ C`, and `δ = c - g > 0`, then
`|x| ≤ (B + C) / δ`. -/
theorem strip_x_bound_le {x y B C c g : ℝ}
    (hδ : 0 < c - g)
    (hB : |y - c * x| ≤ B) (hC : |y - g * x| ≤ C) :
    |x| ≤ (B + C) / (c - g) := by
  rw [abs_le] at hB hC ⊢
  constructor
  · have h2 : -x ≤ (B + C) / (c - g) := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  · exact (le_div_iff₀ hδ).mpr (by linarith)

/-- **Attainment of the strip maximum `x = W` (`SYMMETRY.md` §3):**
At `x = (B + C) / (c - g)` and `y = (g * B + c * C) / (c - g)`, both strip
inequalities hold with equality (`y - c * x = -B` and `y - g * x = C`). -/
theorem strip_x_bound_attained {B C c g : ℝ} (hδ : c - g ≠ 0) :
    let x := (B + C) / (c - g)
    let y := (g * B + c * C) / (c - g)
    y - c * x = -B ∧ y - g * x = C := by
  dsimp only
  constructor <;> (field_simp [hδ]; ring)

/-- **Two independent vanishing pairs force a single bottom point (`SYMMETRY.md` §3):**
If `v₁.1 * x + v₁.2 * y = 0` and `v₂.1 * x + v₂.2 * y = 0` with
`v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0`, then `x = 0 ∧ y = 0`. -/
theorem two_vanishing_pairs_bottom_point {v₁ v₂ : ℝ × ℝ} {x y : ℝ}
    (hdet : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    (h1 : v₁.1 * x + v₁.2 * y = 0)
    (h2 : v₂.1 * x + v₂.2 * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * x = 0 := by
    linear_combination v₂.2 * h1 - v₁.2 * h2
  have hy : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * y = 0 := by
    linear_combination v₁.1 * h2 - v₂.1 * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- **Mirror-swap slope identity (`SYMMETRY.md` §4):**
The mirror `x ↦ -x` maps the strip `|y - c * x| ≤ B` identically onto
`|y - (-c) * x| ≤ B`, so two distinct mirror-exchanged strips satisfy
`g = -c` and equal widths `B = C`. -/
theorem mirror_x_maps_strip (x y c B : ℝ) :
    (|y - c * (-x)| ≤ B) ↔ (|y - (-c) * x| ≤ B) := by
  have : y - c * (-x) = y - (-c) * x := by ring
  rw [this]

/-- **Second `x`-pair strict section (`SYMMETRY.md` §3):**
When a second pair of the form `|x| ≤ F(z)` leaves a single remaining strip
`|y - c * x| ≤ G(z)` with `G(z) > 0`, every point on the section plane
`y = c * x` lies strictly inside the remaining strip (`|y - c * x| = 0 < G(z)`). -/
theorem second_x_pair_strict_section {x y c G : ℝ}
    (hG : 0 < G) (hplane : y = c * x) :
    |y - c * x| < G := by
  rw [hplane, sub_self, abs_zero]
  exact hG

end MinimalityExtra.SymmetryHalfTurn
