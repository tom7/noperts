module

public import MathlibSubset
public import Minimality.Type24ViewGen

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part d (job SPINEA5D)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5D.  With `e4 = x 4 - x 0`, `e5 = x 5 - x 0`, `p = x 6 - x 0`,
`x 2 - x 6 = α e4 + β e5`, `g = ⟪e4,e4⟫`, `c = ⟪e4,e5⟫`, `q = ⟪e5,e5⟫`, `a = ⟪e4,p⟫`, `b = ⟪e5,p⟫`:
* `spa5_u_gt_one`, `spa5_U1`, `spa5_z43`: the pure real lemmas;
* `spa5_decomp`: `p = u e4 + v e5 + h N3` (inner product form) and the two crossing triple products;
* `spa5_mid_fwd`: the first-level letters of `Mid`;
* `spa5_U1_geom`: `⟪x 5 - x 4, x 6 - x 4⟫ < 0` on the locus, `spa5_z43_geom`: `z4 < z3` along `x 3 - x 6`;
* `lexAny_of_v1u/d/v1`: the V1 lex cell (level 1 along the edge `3 6`) with the rim `RobUni` as a hypothesis,
  `spa5_v1_geom`: the same from the locus premises.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Pure real lemmas -/

/-! ### (a) the decomposition `p = u e4 + v e5 + h N3` and (b) the crossing triple products -/

/-- Strict Cauchy-Schwarz for `e4, e5` from `det3 e4 e5 p ≠ 0`. -/
theorem spa5_gram_pos {e4 e5 p : ℝ³} (hD : det3 e4 e5 p ≠ 0) : ⟪e4, e5⟫ ^ 2 < ⟪e4, e4⟫ * ⟪e5, e5⟫ := by
  have hL : ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 = (e4 1 * e5 2 - e4 2 * e5 1) ^ 2 +
      (e4 2 * e5 0 - e4 0 * e5 2) ^ 2 + (e4 0 * e5 1 - e4 1 * e5 0) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  by_contra h
  push Not at h
  have h0 : (e4 1 * e5 2 - e4 2 * e5 1) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  have h1 : (e4 2 * e5 0 - e4 0 * e5 2) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  have h2 : (e4 0 * e5 1 - e4 1 * e5 0) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  apply hD
  rw [det3_expand, h0, h1, h2]; ring

/-! ### (c) the Mid letters, (d) the geometric theorems -/

/-! ### The V1 cell (level 1 along the edge `3 6`) -/

end Minimality.T24.OSpec
