module

public import Minimality.Type24RayQuad
public import Minimality.SplitLeaf
public import Minimality.EdgePlane
public import Minimality.GenericLeaves
public import Minimality.Type24HoleAtlas

/-!
# EU: Edge-Plane at the wall view `w0` of the hidden-cap cone

Merge Hydrogen Task EU.  Credit: Hydrogen Task EU (nopertz branch eu-work 05290fe3); spec nopert229 tools/genleaves/runs/epderive/SPEC.md
(EPDERIVE: fires on 650 of 1034 no-C points).  Uses `Minimality.Split.edgePlaneSpin` and `freeAt_of_edgePlane`.

Rim `0.4.6.2.5` (or its reverse `0.5.2.6.4` when negatively oriented at `w0`), edge `a = {6, 2}`
(index `2` in either orientation).  In the corner frame at vertex `1`:
`w0 := (1 + 2 ω5 + ω4 ω5) e_b + (1 + 2 ω4 + ω4 ω5) e_c`,
tilted to `w_eps := eps • (x 0 - x 1) + w0` for small `eps > 0`.

At `w0`, facet `126` is edge-on (`Split.det3 (x 2 - x 6) (x 1 - x 6) w0 = 0`), and `x 1` lies strictly on
the segment `[x 2, x 6]` in the projection along `w0` because both `e_b` and `e_c` coordinates of
`w0` are positive under `CbarIn x`.  Thus:
- `H0` (strict rim at `w0` for `m ≠ 1`, including `m = 3`) automatically implies strictness of
  vertex `1` on the four non-`a` edges at `w0`;
- `H1` (`0 < Split.det3 d (x 1 - X a) (x 0 - x 1)`) gives strictness of vertex `1` on edge `a` at `w_eps`
  for every `eps > 0`;
- `hidden_of_strictPentagon` gives `HiddenInTriangles` for both `x 1` and `x 3` at `w_eps`;
- `H2` and `H3` (vertex form of Edge-Plane with `(α, μ, s) = σ • (r₁ × r₂)`) persist to `w_eps` by
  continuity, yielding `FreeAt (univ.image x) (eps • (x 0 - x 1) + w0 x)` and `IsRupert (univ.image x)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.T24.SAT Minimality.Split

namespace Minimality.T24.EU

/-! ## Perturbing a vertex solution of the Edge-Plane rows into a strict one -/

/-! ## Pentagon `HiddenInTriangles` lemma (no diagonal non-degeneracy needed) -/

/-! ## Wall view `w0` and `EPWall` predicate -/

/-- The G-free wall view `w0 := (1 + 2 ω5 + ω4 ω5) e_b + (1 + 2 ω4 + ω4 ω5) e_c`. -/
noncomputable def w0 (x : Fin 7 → ℝ³) : ℝ³ :=
  T24.HC.capView x 0 (1 + 2 * omega5 x + omega4 x * omega5 x) (1 + 2 * omega4 x + omega4 x * omega5 x)

/-! ## Persistence to `w_eps` and main theorems -/

end Minimality.T24.EU
