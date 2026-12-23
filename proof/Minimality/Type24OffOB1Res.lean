module

public import MathlibSubset
public import Minimality.Q45J0Tilt
public import Minimality.Type24HoleStatement
public import Minimality.Type24ROff

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19

/-!
# Type 24 off `OB1`: the branch-tagged Q45 residue (job OSPEC2, nopert229 notes/OPENSPECIAL-STRATEGY.md)

`OpenSpecialW` (Type24OffOB1.lean) asks for `¬ HoleFull` on the walls `a4 = 1`, `a5 = 1` and on all of `Q45Special'`
(a union of loci of ALL dispatcher branches).  Here the Q45 dispatcher (`q45_half_cell_local`) is rerun on the whole
corner `a4, a5 ≥ 1` (no `Q45HalfPred`: each branch's sign `⟪N5, ·⟫ < 0` either holds or puts the point on a wall), with
two observations:

* the corner cells are lex cells (`q45_B1_cell_lex` .. `q45_C2_cell_lex`, via `lexAny_of_closedCell_q4`), so a hole
  point (`¬ LexAny`) never takes a cell exit;
* in a corner branch (`h6hi` / `h2hi`) the failure of the cell condition `Hlex` FORCES the three-vertex tie of that
  branch (`tieB1_of_not_hlex` ..): there the residue is codimension 2 and the S3 / S4 / S2 loci are never reached.

The result `q45_res`: off-`OB1`-free, every point of the corner has `LexAny`, `AnyFaceChord` or lies in `Q45ResW`,
the disjunction of `ResWall` (the walls only in the branches whose sign fails: `K+, s ≤ 1, a5 = 1`; `K-, t ≤ 1,
a4 = 1`; `kJ = 0` on a wall; `a4 = a5 = 1`), four codim-2 corner ties (`ResB1T` ..), the codim-2 pieces `ResBs1`,
`ResCt1`, `ResK0`, and the four face-chord branches `ResJ0a` .. `ResJ0d` with the loci S3 / S4J0 / S2J0.
`OpenSpecialR` is `OpenSpecialW` with `Q45ResW` in place of walls ∨ `Q45Special'`; it is implied by `OpenSpecialW`
(`openSpecialR_of_openSpecialW`) and still closes the hole (`open24_of_split_R`; cell form `Cell.not_hole24_of_cellCoverEmpty_R`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `kJ · Ω`, the sign that splits the dispatcher into `K+` (`< 0`), `K0` and `K-` (`> 0`). -/
noncomputable def kOm (x : Fin 7 → ℝ³) : ℝ :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)

/-- The face-chord loci of the `J0` leaves (rim `6 4 5 2`) with the second test direction `e`. -/
def LociJ0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 : Prop) : Prop :=
  F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusJ0 F ∨ S2

/-- Corner `B2` (`K+`, `1 < s`, `h6hi`) without its cell: the tie `T-B2` (codim 2). -/
def ResB2T (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  kOm x < 0 ∧ 1 < s ∧ max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ ∧
    ¬ HlexB2 x ∧ Q45TieLocusB2 x
/-- `K+`, `1 < s`, not `h6hi` (codim 1). -/
def ResJ0b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  kOm x < 0 ∧ 1 < s ∧ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ∧
    LociJ0 F (Q45S2LocusJ0_e34 x)

/-! ### The corner ties are forced -/

theorem tieB2_of_not_hlex
    (h6hi : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫)
    (hl : ¬ HlexB2 x) : Q45TieLocusB2 x := by
  have h6 : 0 ≤ ⟪x 2 - x 6, x 3 - x 4⟫ := by
    by_contra h; exact hl ⟨2, by decide, 6, by decide, Or.inl (not_le.mp h)⟩
  have h5 : 0 ≤ ⟪x 2 - x 5, x 3 - x 4⟫ := by
    by_contra h; exact hl ⟨2, by decide, 5, by decide, Or.inl (not_le.mp h)⟩
  rw [inner_sub_left] at h6 h5
  have := le_max_right ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫
  have := min_le_left ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
  have := min_le_right ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
  exact ⟨by linarith, by linarith⟩

/-! ### The branch signs on the corner `a4, a5 ≥ 1` -/

/-! ### The dispatcher with the branch-tagged residue -/

/-! ### The residue lies in the old special set; the new open Prop -/

/-! ### OSPEC3: the J0 chords on the J0 pieces and on the walls, Rupert form

* J0 pieces.  The four codim-1 `J0` pieces fail their face chord only on `LociJ0` (S3: edge 26 parallel to 0345;
  S4J0: foot of the farther vertex on the chord; S2J0).  The far-pair chord `isRupert_of_j0Chord` (Q45J0Edge.lean)
  needs neither S3 nor S4J0 to fail: it closes every J0 point off the S2 locus whose far segment `[x 6, x 2]`,
  projected along `N3`, misses the chord `[x 4, x 5]` (`J0PairOff`).
* Walls.  On the wall `a5 = 1` of `K+, s ≤ 1` (resp. `a4 = 1` of `K-, t ≤ 1`) the branch sign `⟪N5, e5⟫` vanishes,
  but the J0 views `e5 + ε e4` keep `⟪N5, ·⟫ < 0` when `a4 > 1`: the J0 cores take the weak sign, and the wall is
  left only in the corner sub-branch (`h6hi` / `h2hi`), at `a4 = a5 = 1`, or where the J0 chord fails (`J0Fail`).
Both conclusions are `IsRupert` (the far-pair chord is not a `HoleLeaf` leaf), so the new open Prop `OpenSpecialE`
is in the Rupert form (`HoleFull → IsRupert`); it assembles to `Open24Rupert`, the form the main theorem uses
(`main_of_open24Rupert`). -/

/-! ### The J0 tilt (job OSPEC4): S4J0 and the opposite-pair S2 locus are lex cells

At a J0 core's view `u` the face `0345` can be tilted off its circle (`Q45J0Tilt.lean`): one middle pops onto the rim
and the tilted view is a lex cell whenever the chord `4 5` is not inside a monotone chain of the rim depths.  On S4J0
the farther vertex's depth lies between `z4` and `z5` (`lexAny_of_j0Chord_s4`); on the S2 locus with no ADJACENT S2
pair (only `4 2` or `6 5` orthogonal to the face plane) the opposite corners are tied at every view of the circle and
the weak cores (`q45_*_j0w`, adjacent rim depths distinct only) give strictly unimodal depths (`lexAny_of_j0_s2opp`).
Off S2 and S4J0 (the S3 crossing part, `¬ J0PairOff`) the weak cores read the lex order of the rim depths at their
base `(B, D)`; unless it is a monotone chain through the chord (`J0MidLex`) the tilt is a lex cell
(`lexAny_of_j0_lexNoMid`).  What is left of the J0 loci: an adjacent S2 pair (`64 52 62`, `Q45S2AdjJ0`), or the S3
crossing part off S2 and S4J0 with a lex monotone chain.  The conclusion `LexAny` is a hole leaf. -/

/-- An adjacent pair of the rim `6 4 5 2` orthogonal to `B` and `D` (the face plane): `64`, `52` or `62`. -/
def Q45S2AdjJ0 (x : Fin 7 → ℝ³) (B D : ℝ³) : Prop :=
  ∃ i : ZMod 4, ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ = 0 ∧
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ = 0

/-! ### The 3-level lex tilt on all J0 pieces (job OSPEC5)

The weak-weak cores `q45_*_j0ww` (no S2 hypothesis at all) give a view `u = B + ε D` with the J0 facet signs that
reads the `(B, D)` lex order; the tilt by `σ N3` is a lex cell whenever the popped rim is `RobUniLex` in the lex order
`(B, D, σ N3)` (`J0TiltOK`, `lexAny_of_j0TiltLex`).  So every J0 piece and every J0 wall chord keeps only the points
where BOTH tilts fail.  On the adjacent S2 ties (`64 52 62`) the tied pair is separated by `σ (h_i - h_j)`
(`h = ⟪x, N3⟫`), which is how the tilt reaches them; on the S3 lex monotone chain it fails (sampled). -/

/-! ### The B2 / C2 corner ties at the face-plane view (job OSPEC6)

On the corner ties `T-B2` / `T-C2` the corner cell fails (`z2 = z5 = z6` at `e34`, resp. `z2 = z4 = z6` at `e35`).
The view `bB2 F` in the face plane of `0345`, perpendicular to the edge `3 4` (Q45B2View.lean), with the lex tilt
`(+N3, -e4)` is a lex cell whenever `B2ViewOK F` (facet signs `0 1 4` and `5 7` (two cases), `RobUniLex` of the rim
`0 1 6 3 4` or `0 1 2 3 4`); the C2 tie is its mirror image under `π = (2 6)(4 5)` (`B2ViewOK (Sym.sym24 F)`,
`lexAny_of_b2View_sym`).  So `ResB2T` / `ResC2T` keep only the points where that view fails. -/

/-! ### The J0 chord with a depth-separated pair on the adjacent S2 ties (job OSPEC7)

On an adjacent S2 pair (`5 2` or `6 4` orthogonal to the face plane of `0345`) the tied rim depths break the
injectivity that `J0Chord` needs, and the lex tilt `J0TiltOK` fails on some of these points.  The slide's
depth-separated branch does not need injective depths: with a `DepthSepAt` pair of the rim `6 4 5 2` at the core's
views `B + ε D` (`J0DSEv`; sampled: the pair `[2, 6]` with corner `4` on the tie `5 2`, corner `5` on the tie `6 4`) and
the far feature off the chord (`J0FarOff`), the J0 chord closes the point (`isRupert_of_j0Tests_ds`; the cores
`q45_*_j0ww` give the rim tests `J0Tests` at a view that also satisfies the eventual `DepthSepAt`).  The conclusion
is `IsRupert`, not `LexAny`. -/

/-! ### The wall view on the walls `a4 = 1`, `a5 = 1` (job OSPEC7)

On the wall `a4 = 1` the corner cell `C1` loses the sign of `126`; the 3-level view `(x 0 - x 4, x 2 - x 6, x 0 - x 5)`
(Q45W4View.lean, rim `0 5 2 6`) decides `126` in its own plane and is a lex cell whenever `W4ViewOK F`; on `a5 = 1`
its mirror `W4ViewOK (Sym.sym24 F)`.  Mechanism of two of its four conditions (`w4_up5_of_wall`, `w4_dn6_of_t`):
`126` is up on the wall `a4 = 1` off the double wall (`a5 > 1`), `235` is down for `t < 1` (the corner
sub-branch `K-`, `t < 1`, `h2hi`).  The walls of `ResWallU` keep the points where both views fail. -/

/-! ### The wall view from branch hypotheses (job OSPEC8)

All four conditions of `W4ViewOK` hold in the corner sub-branch `K-, t < 1, h2hi` on `a4 = 1 < a5` off the tie
`T-C1` (`w4ViewOK_of_hi`; mirror `w4ViewOK_sym_of_hi`).  Mechanism: on the wall `x 4 - x 0 = b4 (x 2 - x 1) + c4 (x 6 -
x 1)` (oblique coordinates at `1`), so the facet `236` has `f7(x 4) - f7(x 0) = -(b4 + c4) f7(x 1) > 0`
(`w4_dn7_of_wall`); the facet `046` puts `x 5` below it, `M = b5 c4 - b4 c5 - b4 (a5 - 1) > 0` (`w4_M_pos`), which
forces `f3(x 2) < f3(x 1) < f3(x 6)` for `a5 > 1` (`w4_dn3_of_wall`: the S3 tie never meets the wall `a4 = 1` off the
double wall); and `e4` lies in the cone of `x 5 - x 0, x 6 - x 0, x 6 - x 2` (`w4_cone`, Farkas certificate with
coefficients `L = b4 + c4`, `L (a5 - 1)`, `M`), so with `⟪x 6 - x 2, e4⟫ ≤ 0` (`h2hi`) the vertex `x 0` is strictly
above `x 5` or `x 6` at level 1, while `x 2` is strictly below one of them off the tie (`w4_robUni_of_hi`).
`ResWallZ` / `Q45ResWZ` / `OpenSpecialZ` state the walls with the corner sub-branches cut to `s = 1` / `t = 1`, the
double wall or the corner tie; on the corner they equal `ResWallY` / `Q45ResWY` / `OpenSpecialY`. -/

/-! ### The K0 view (job OSPEC9)

On `kJ = 0` (`x 2, x 4, x 5, x 6` coplanar) the 3-level lex view `(x 0 - x 4, x 0 - x 5, N3)` is a lex cell with rim
`2 5 3 4 6` (`235` down) or `2 3 4 6` (`235` up) as soon as its rim is `RobUniLex` (`lexAny_of_k0View`).  Facet
signs: `012 016 025` up and `346` down at level 1, `046` up at level 2 (`-f4(x 5) > 0`), `0345` up at level 3
(`|N3|² > 0`), all automatic; `126` up off the wall `a4 = 1` (`k0_up5`); `235` has `s (f6(x 0) - f6(x 4)) = (1 - t)
f6(x 0)` (`k0_f6`): down for `t ≤ 1`, up for `t > 1`; `236` is down at level 1 when `a4 (t - 1) < t a5`
(`k0_dn7`): `kJ = 0` is `a5 (b4 + c4 - 1) = a4 (b5 + c5 - 1)` in oblique coordinates (`kJ_obl`), so `a5 f7(x 4) =
a4 f7(x 5)`, and `f7(x 3) = 0` gives `(f7(x 0) - f7(x 4)) (s a4 + t a5) = f7(x 0) (t a5 - a4 (t - 1))`.  The mirror
view `(x 0 - x 5, x 0 - x 4, N3)` needs `a5 (s - 1) < s a4`; one of the two always holds (`k0_h7_or`), and on
`kJ = 0 ∩ S3` both do (`k0_a45_of_s3`: `a4 = a5`).  Not derived: the rim's `RobUniLex` (`K0RU`; it fails on about
2.4 % of random `kJ = 0` points of the region, mostly where the angle `0 4 6` is obtuse, `z4 > z6`). -/

section K0
open Minimality.LexCell

/-! ### The facet signs from the K0 branch -/

end K0

/-! ### The face-on J0 view (job OSPEC9)

The J0 residue after OSPEC7 consists of persistent double normals along `N3`: the adjacent S2 ties `64` (`x 6 - x 4`
parallel to `N3`) and `52`.  The view `(N3, bB2, x 0 - x 4)` (face-on to `0345`, then in the face plane perpendicular
to the edge `3 4` into the face, then `-e4`; `bB2` from Q45B2View.lean) is a lex cell for each of four facet patterns
(`J64ViewOK`, `lexAny_of_j64View`); its mirror `(N3, ⟨N6,N3⟩ N3 - |N3|² N6, x 0 - x 5)` takes the `52` ties
(`lexAny_of_j64View_sym`).  On a `64` tie `046` and `346` are edge-on at level 1 (`N4, N8 ⊥ x 6 - x 4`); the other
facet signs at level 1 are dihedral-type signs `⟨N t, N3⟩` (not derived here). -/

section J64
open Minimality.LexCell

end J64

end Minimality.T24.OSpec
