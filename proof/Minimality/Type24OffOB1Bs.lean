module

public import MathlibSubset
public import Minimality.RimOrder
public import Minimality.Type24OffOB1Res

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19

/-!
# Type 24 off `OB1`: the Bs view (job OSPEC10, nopert229 notes/OPENSPECIAL-STRATEGY.md)

The 3-level lex view `(x 0 - x 4, x 5 - x 0, -N3)` is a lex cell with rim `0 5 2 6` (`235` down) or `0 5 3 2 6` (`235`
up) as soon as its rim is `RobUniLex` (`lexAny_of_bsView`).  It is the K0 view `(x 0 - x 4, x 0 - x 5, N3)` with the
second and third levels reversed, so the facets edge-on at level 1 (`0345`, `046`) fall the other way.  Facet signs:
`012 016 025` up and `346` down at level 1, `046` down at level 2 (`f4(x 5) < 0`), `0345` down at level 3, all automatic;
`126` up off the wall `a4 = 1` (level 1) and ON the double wall `a4 = a5 = 1` (level 3: there `126 ∥ 0345`, so
`⟪N5, N3⟫ < 0`, `bs_n53_neg`, a Gram identity); `235` down for `t < 1`, up for `t ≥ 1` (`k0_f6`; level 2 at `t = 1`);
`236` down at level 1 for `t ≤ 1`: `s (f7(x 4) - f7(x 0)) = (t - 1) f7(x 0) - t f7(x 5)` (`bs_f7`), and on the wall
`a4 = 1`.  Not derived: the rim's `RobUniLex` (`BsRU`), and `236` for `t > 1` off the wall.

It closes the small residue pieces of `Q45ResWF` with known views: the three `Bs1` points (`s = 1`; two on the
tie `TBs1`) and, with its mirror `(x 0 - x 5, x 4 - x 0, -N3)` (`π24`), the five double-wall points.  The cut
`Q45ResWB` / `OpenSpecialB` removes every point where either view's conditions hold (`q45_resB_local`), on every piece,
and applies the face-on J0 views `JFaceOK` and the K0 views `K0ViewOK` (OSPEC9) to every piece too: they close both
`B2T` points (pattern B), the three acute J0 double normals and the J0b point `S3_730`.  On the `64` tie the face
angle `0 4 3` splits the J0 points: obtuse -> face-on view (`faceOnCell_of_tie64`), acute -> K0 view, every
condition derived for `t ≤ 1` (`k0ViewOK_of_tie64`); no face-on pattern exists at an acute angle
(`not_j64ViewOK_of_acute`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section Bs
open Minimality.LexCell

/-! ### The facet signs from the branch hypotheses -/

/-! ### The residue after the Bs views -/

end Bs

/-! ### The face-on J0 view on the `64` tie

On the adjacent S2 tie `64` (`x 6 - x 4 ⊥ e4, e5`, i.e. `x 6 - x 4 ∥ N3`) the facets `046` and `346` through the
edge `4 6` are edge-on at level 1 of the face-on view `(N3, bB2, x 0 - x 4)` (`j64_perp`), so level 2 (`bB2`, in
the face plane perpendicular to edge `3 4`) decides them: `346` is always down (`n8_bB2_neg`), `046` is down iff the
face angle of `0345` at `4` is obtuse (`b2_dn4_of_obtuse`; up when acute, `n4_bB2_pos_of_acute`).  Hence on the tie
`0345 046 346` are derived for the four patterns of `J64ViewOK` when the angle `0 4 3` is obtuse
(`faceOnCell_of_tie64`), and NO pattern can hold when it is acute (`not_j64ViewOK_of_acute`): the two open `64` J0
points (and, in the mirror, the open `52` point) are exactly the acute ones of the J0 residue [SAMPLED]. -/

section J64Tie
open Minimality.LexCell

end J64Tie

/-! ### The K0 view on the acute `64` tie

At an ACUTE angle `0 4 3` on the `64` tie (where no face-on pattern exists, `not_j64ViewOK_of_acute`) the K0 view
`(x 0 - x 4, x 0 - x 5, N3)` (`K0ViewOK`, used so far on `kJ = 0` only) holds with every condition derived for `t ≤ 1`:
its rim `2 5 3 4 6` is lex-monotone `6 < 4 < 3 < 5` (`6 < 4` at level 3 by the tie, `4 < 3` at level 1 by the acute
angle, `3 < 5` at level 1 from the acute angle and `s + t > 1`, `k0_z35`), which is `RobUniLex` whatever the depth of
`2` (`robUniLex_five_k0`); for `t > 1` the rim `2 3 4 6` needs only `6 < 4 < 3` and `236` stays a hypothesis.  So on
the `64` tie: obtuse angle `0 4 3` -> the face-on J0 view (`faceOnCell_of_tie64`, six dihedral signs and the rim
assumed), acute -> the K0 view (`k0ViewOK_of_tie64`); the `52` ties by the mirror. -/

section K0Tie
open Minimality.LexCell

end K0Tie

/-! ### The K0 view on the double wall (job OSPEC11)

On the double wall `a4 = a5 = 1` every vertex lies on one of the parallel planes `126` (`a = 0`) and `0345`
(`a = 1`), so the K0 view `(x 0 - x 4, x 0 - x 5, N3)` has `126` DOWN (level 3, `bs_n53_neg`; `K0ViewOK` needs it up)
and the rim `1 2 5 3 4 6`: the chain `5 3 4` of `0345` facing `x 4 - x 0` and the chain `6 1 2` of `126` facing
`x 0 - x 4`.  Level 1 is convex on the first chain (`3` is never a peak, `k0_vee`, for `t ≤ 1`) and concave on the
second (`1` is never a valley, `k0_lam_wall`: `x 4 - x 0 = b4 (x 2 - x 1) + c4 (x 6 - x 1)`), so the 6-cycle is
`RobUniLex` as soon as the two junctions `4 6` and `2 5` are tame (`DwK0C`, `robUniLex_six_dw`).  The junction clauses
are exactly the rim condition on 20000 double-wall points [SAMPLED, ospec11]; they are explicit, not derived.
-/

section DwK0
open Minimality.GenRev Minimality.LexCell

/-- `LexLt3` as the order of `toLex` triples. -/
theorem lexLt3_toLex_dw {p q : ℝ × ℝ × ℝ} (h : LexLt3 p q) :
    toLex (p.1, toLex (p.2.1, p.2.2)) < toLex (q.1, toLex (q.2.1, q.2.2)) := by
  simp only [LexLt3, LexPos3] at h
  simp only [Prod.Lex.lt_iff, ofLex_toLex]
  rcases h with h | ⟨h1, h2 | ⟨h2', h3⟩⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-! ### The residue after the double-wall K0 views -/

end DwK0

end Minimality.T24.OSpec
