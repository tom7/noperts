module

public import Minimality.Type24P126Cover

/-!
# Wall3Cover: the walls `C'.236`, `0536.046`, `C.016` carry a certificate unless their letter conditions hold

nopert229 notes/P126-MECHANISM.md (section 4: the triple `C'.236 + c0536.046 + C.016` covers the 81 sampled points left
by `A236E` and `P126E`).  Step 3 of the structural cover route: three more instances of the generic wall theorem
`wall_cert_or_E` of `Type24P126Cover` (any `Cell24`, any `CellWall`; no `OB1`, no `CbarIn`).

For each wall, the segment `[E0, E1]` is the unique arc of the circle of views with the wall facet edge-on whose
facet signs are compatible with the cell (between two edge directions of the wall facet); the facet forms that are not
automatic on the arc are listed in `fac` and the automatic ones are proved from `F.zero` / `F.neg`:

* `C'.236`: cell `cellC'` (rim `0.5.2.6`, facets `0345, 046, 235, 236, 346` in front), wall `236` edge-on,
  `E0 = x₃ - x₂`, `E1 = x₃ - x₆`, push `x₃ - x₁`, forms `-N 012, -N 016, -N 025, N 046`.
* `0536.046`: cell `cell0536` (rim `0.6.3.5`, facets `0345, 046, 346` in front), wall `046` edge-on,
  `E0 = x₄ - x₀`, `E1 = x₄ - x₆`, push `x₀ - x₁`, forms `-N 012, -N 025, -N 126, -N 235, -N 236`.
* `C.016`: cell `cellC` (rim `0.5.2.3.6`, facets `0345, 046, 235, 346` in front), wall `016` edge-on,
  `E0 = x₀ - x₁`, `E1 = x₆ - x₁`, push `x₂ - x₁`, forms `-N 025, N 0345, N 235, -N 236, N 346`.

The rim orientation `ρ` of the open cell is the sign of a scalar `s` read off a facet through three rim vertices
(`rho_of_perp`: `det3 a b w ⟪N, q⟫ = det3 a b q ⟪N, w⟫` for `a, b ⊥ N`): `sA x = det3(x₅ - x₀, x₂ - x₀, x₆ - x₀)` for
`C'` and `C` (facet `025` behind), `sB x = det3(x₀ - x₃, x₅ - x₃, x₆ - x₃)` for `0536` (facet `0345` in front).  The
`π_24` twin is the same statement for `x ∘ π_24`.  Then the narrowed open Prop `CellCoverEmptyE4` (`A236E`, `P126E` and
the three new letter conditions on `x` and on the twin) and its chain.

Deciding test (nopert229 tools/genleaves/runs/wall3/, a literal transcription of the pieces, CELL=Cp|c0536|C): see
notes/P126-MECHANISM.md, addendum.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Generic helpers -/

/-- A convex combination of two nonnegative numbers, one of them positive, is positive. -/
theorem comb_pos {l A B : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : 0 < A ∨ 0 < B) :
    0 < (1 - l) * A + l * B := by
  rcases h with h | h
  · nlinarith [mul_pos (sub_pos.2 hl1) h, mul_nonneg hl0.le hB]
  · nlinarith [mul_pos hl0 h, mul_nonneg (sub_pos.2 hl1).le hA]

/-- A convex combination of two nonpositive numbers, one of them negative, is negative. -/
theorem comb_neg {l A B : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hA : A ≤ 0) (hB : B ≤ 0) (h : A < 0 ∨ B < 0) :
    (1 - l) * A + l * B < 0 := by
  rcases h with h | h
  · nlinarith [mul_pos (sub_pos.2 hl1) (neg_pos.2 h), mul_nonneg hl0.le (neg_nonneg.2 hB)]
  · nlinarith [mul_pos hl0 (neg_pos.2 h), mul_nonneg (sub_pos.2 hl1).le (neg_nonneg.2 hA)]

/-! ## The rim scalars -/

/-- `det(x₅ - x₀, x₂ - x₀, x₆ - x₀)`: the rim orientation scalar of `C'` and `C`. -/
noncomputable def sA (x : Fin 7 → ℝ³) : ℝ := Split.det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0)

/-- `det(x₀ - x₃, x₅ - x₃, x₆ - x₃)`: the rim orientation scalar of `0536`. -/
noncomputable def sB (x : Fin 7 → ℝ³) : ℝ := Split.det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3)

/-! ## The three walls -/

/-! ## The letter conditions and the cert-or-E theorems -/

/-! ## The narrowed open Prop -/

end Minimality.T24.Cell
