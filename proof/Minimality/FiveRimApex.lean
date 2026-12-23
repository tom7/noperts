module

public import Minimality.FiveRim
public import Minimality.SameView
public import Minimality.LexCell
public import Minimality.Type24HiddenCone
public import Minimality.RimOrder

/-!
# ER: Lemma A5, the apex edge of a 5-rim

The k = 5 analogue of the Q4 two-end lemma.

Setting: `R : ZMod 5 → ℝ³`, a view `u`, a strictly convex screen rim with orientation sign `ρ`
(`StrictConvex5 R u ρ`, the hcyc form of `SplitApex.lean`), the five 4-subsets non-coplanar.

Shape-only data (constant on a cell): for each of the five quartets the diagonal that passes in
front along `u` (Lemma 20.26, `FrontDiag`, here in its det3 Cramer form `DiagFront`).  A labelling
`p k = a + k ε` of the rim (start `a`, direction `ε = ±1`) is an APEX LABELLING (`ApexPat R u a ε`)
when the five quartets have the front diagonals of Fable's bipyramid pattern, in 1-based labels
r1..r5 = p 0..p 4:
  omit 5: 13 over 24;  omit 4: 13 over 25;  omit 3: 14 over 25;  omit 2: 14 over 35;
  omit 1: 35 over 24.
Then: the non-edge of conv(R) is (r3, r5) = (p 2, p 4), the apex edge is (r1, r2) = (p 0, p 1),
the upper apex is `r1 = R a` and the lower apex `r2 = R (a + ε)`.

A5 (i): injective non-unimodal depths force `z r1 > z r2` (and one of five edge-sign vectors).
A5 (ii): `z r1 < z r2` (strict, other ties allowed) forces `RobUni z`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality Minimality.H21

namespace Minimality.A5

/-- The depth is the view pairing. -/
noncomputable def depth (R : ZMod 5 → ℝ³) (u : ℝ³) : ZMod 5 → ℝ := fun i => ⟪R i, u⟫

/-! ### Bridges to the tree -/

/-! ### Lemma A5 -/

/-! ### Cell corollary (the closed-cell leaf with one strict row) -/

end Minimality.A5
