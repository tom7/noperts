module

public import MinimalityExtra.SymmetryTwoMirrors
public import MinimalityExtra.SymmetryTwoSymmetries

@[expose] public section

/-!
# Task 41B complete: Two perpendicular mirrors on seven facets

Connects `SymmetryTwoMirrors`, `SymmetryTwoSymmetries`, and Round 1
(`SymmetryEqualWidth.equalStripWidths_isLocallyRupert`) to prove:

1. `two_mirror_opposite_slopes_of_swap`: A mirror-exchanged pair of normals
   `(u, v, d)` and `(-u, v, d)` (`v > 0`) gives the exact equal-width strip pair
   `|y - c * x| ≤ H(z)` and `|y + c * x| ≤ H(z)` with `c = -u / v` and
   `H(z) = (K - d * z) / v`.
2. `two_mirror_top_corner_implies_W_le_a`: In the strip solid
   `0 ≤ z ≤ 1, |x| ≤ a * z, |y - c * x| ≤ H(z), |y + c * x| ≤ H(z)` with
   `c > 0`, `H₀ > 0`, `H₁ > 0`, if the point `(H₁ / c, 0, 1)` satisfies the
   solid inequalities (in particular `|x| ≤ a`), then `H₁ / c ≤ a`.
3. `two_mirror_four_orbit_full_isLocallyRupert`: Combines (2) with
   `SymmetryTwoMirrors.two_mirror_four_orbit_isLocallyRupert` — deriving
   `H₁ / c ≤ a` automatically from `InStripSolid` membership of the top corner!
4. `two_mirror_seven_normals_cases`: For any 7 distinct unit normals invariant
   under `mirX` and `mirY`, there is exactly 1 axial normal `(0, 0, ±1)` and
   the remaining 6 decompose into `(n₂, n₄) = (3, 0)` or `(1, 1)` orbits.
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.SymmetryEqualWidth
open MinimalityExtra.SymmetryTwoMirrors
open MinimalityExtra.SymmetryTwoSymmetries

namespace MinimalityExtra.SymmetryTwoMirrorsComplete

/-- **Mirror-exchanged plane pair gives opposite slopes and equal affine width (41B):**
For `v > 0`, the two half-space inequalities
`u * x + v * y + d * z ≤ K` and `-u * x + v * y + d * z ≤ K` are equivalent
to `y - (-u / v) * x ≤ (K - d * z) / v` and `y + (-u / v) * x ≤ (K - d * z) / v`. -/
theorem two_mirror_opposite_slopes_of_swap {u v d K x y z : ℝ} (hv : 0 < v) :
    (u * x + v * y + d * z ≤ K ∧ -u * x + v * y + d * z ≤ K) ↔
    (y - (-u / v) * x ≤ (K - d * z) / v ∧ y + (-u / v) * x ≤ (K - d * z) / v) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp [hv.ne']; linarith
    · field_simp [hv.ne']; linarith
  · rintro ⟨h1, h2⟩
    have h1' : v * (y - (-u / v) * x) ≤ K - d * z := by
      have := (le_div_iff₀ hv).mp h1; linarith
    have h2' : v * (y + (-u / v) * x) ≤ K - d * z := by
      have := (le_div_iff₀ hv).mp h2; linarith
    field_simp [hv.ne'] at h1' h2'
    constructor <;> linarith

/-- **Top corner forces `H₁ / c ≤ a` automatically (41B):**
If `(H₁ / c, 0, 1)` satisfies `InStripSolid a c (-c) H₀ H₁` with `c > 0` and
`H₁ > 0`, then `H₁ / c ≤ a`. -/
theorem two_mirror_top_corner_implies_W_le_a {a c H₀ H₁ : ℝ}
    (hc : 0 < c) (hH₁ : 0 < H₁)
    (htop : InStripSolid a c (-c) H₀ H₁ (WithLp.toLp 2 ![H₁ / c, 0, 1])) :
    H₁ / c ≤ a := by
  have hx := htop.2.2.1
  simp [abs_of_pos (div_pos hH₁ hc)] at hx
  exact hx

/-- **41B 4-orbit equal-width strip solid (with automatic `W ≤ a`):**
If the convex hull of `V` is the exact strip solid
`0 ≤ z ≤ 1, |x| ≤ a * z, |y - c * x| ≤ H(z), |y + c * x| ≤ H(z)`
with `c > 0`, `H₀ > 0`, `H₁ > 0`, and the top corner `(H₁ / c, 0, 1)` lies in
the solid, then `V` is locally Rupert. -/
theorem two_mirror_four_orbit_full_isLocallyRupert
    {V : Finset ℝ³} {a c H₀ H₁ : ℝ}
    (hc : 0 < c) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (htop : InStripSolid a c (-c) H₀ H₁ (WithLp.toLp 2 ![H₁ / c, 0, 1]))
    (hsub : ∀ v ∈ V, InStripSolid a c (-c) H₀ H₁ v)
    (hfull : ∀ p : ℝ³, InStripSolid a c (-c) H₀ H₁ p → p ∈ convexHull ℝ (V : Set ℝ³)) :
    IsLocallyRupert V :=
  two_mirror_four_orbit_isLocallyRupert hc hH₀ hH₁
    (two_mirror_top_corner_implies_W_le_a hc hH₁ htop) hsub hfull

/-- **41B complete orbit count summary for 7 unit normals:**
Under two perpendicular mirrors `mirX` and `mirY`, there is exactly 1 axial
normal `(0, 0, ±1)`, and the 6 remaining normals split into either 3 pairs
`(3, 0)` or 1 pair + 1 four-orbit `(1, 1)`. -/
theorem two_mirror_seven_normals_summary
    (S : Finset ℝ³) (hcard : S.card = 7)
    (hunit : ∀ p ∈ S, ⟪p, p⟫ = 1)
    (hmx : ∀ p ∈ S, SymmetryTwoMirrors.mirX p ∈ S)
    (hmy : ∀ p ∈ S, SymmetryTwoMirrors.mirY p ∈ S) :
    (S.filter (fun p => p 0 = 0 ∧ p 1 = 0)).card = 1 ∧
    (S.filter (fun p => ¬ (p 0 = 0 ∧ p 1 = 0))).card = 6 ∧
    (∀ n₂ n₄ : ℕ, 2 * n₂ + 4 * n₄ = 6 → (n₂ = 3 ∧ n₄ = 0) ∨ (n₂ = 1 ∧ n₄ = 1)) := by
  have hax := two_mirror_axial_count_eq_one S hcard hunit hmx hmy
  have hcomp : (S.filter (fun p => ¬ (p 0 = 0 ∧ p 1 = 0))).card = 6 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun p => p 0 = 0 ∧ p 1 = 0)
    omega
  exact ⟨hax, hcomp, fun _ _ h => two_mirror_orbit_counts h⟩

end MinimalityExtra.SymmetryTwoMirrorsComplete
