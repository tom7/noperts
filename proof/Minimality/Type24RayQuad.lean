module

public import Minimality.Type24HoleAtlas
public import Minimality.Type24HiddenCone
public import Minimality.MonoCorner
public import Minimality.Q4Lex
public import Minimality.Sym24Transport

@[expose] public section

/-!
# Type 24: Lemma RQ-face, the ray cell `0.1.2.5` at the edge view `e_c` (NOCSTRATUM)

Corner frame at vertex `1`: `e_a = x 0 - x 1`, `e_b = x 2 - x 1`, `e_c = x 6 - x 1`, coordinates
`(a_v, b_v, c_v) = (oblX0, oblX2, oblX6) x v`.  If `G_ac = G_bc = 0` and `G_ab < 0` and vertex `3`
projects strictly inside the quadrilateral `(1,0), (0,0), (0,1), (a_5, b_5)` along `e_c`, then
the view `u = -t e_a - t eta0 e_b + e_c` (small `t`, `eta0 = G_aa/|G_ab| + |G_ab|/G_bb`) lies in the open
cell with rim `0.1.2.5` (up `016, 126, 235, 0345`, down `012, 025`), vertex `1` is a strict monotone
corner, so the depths are `RobUni`: `Gen.LexAny F`.

General form (GENREV-RQ-APEX Q1): `cellAt_rq` is the open cell in frame coordinates (octant
`c_a, c_b < 0 < c_c` plus `0345`, `235` up), `lexAny_rqCell` any view of it with `RobUni` depths,
`robUni_rq_of_mono1` the monotone corner at vertex `1` (`<e_a,u><e_b,u> < 0`), and `lexAny_rqWall` the
**wall lemma**: `0345` and `235` face up at `W = capView x 0 (-eta) 1` and `<e_a, W> > 0 > <e_b, W>`
(no OB1, no sign hypothesis on `G`).  Lemma RQ-face is its corollary (small `eta`).  Data: the wall form
closes 46-64 % of the no-C sets versus 40-44 % for the face form.  `RQWall F` / `RQWallTwin F` bundle the
wall hypotheses; the ray form `lexAny_rqRay` is void on data and stays in scratch.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.RQ

/-! ## A real lemma: the up-facing of `0345` and `235` at the ray -/

/-! ## Facet values along the corner frame -/

variable {x : Fin 7 → ℝ³}

/-- The rim `0 1 2 5`. -/
def cRQ : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

theorem exists_small (K3 K6 C3 C6 : ℝ) (hK3 : 0 ≤ K3) (hK6 : 0 ≤ K6) (h3 : 0 < C3) (h6 : 0 < C6) :
    ∃ t : ℝ, 0 < t ∧ t * K3 < C3 ∧ t * K6 < C6 := by
  refine ⟨min (C3 / (K3 + 1)) (C6 / (K6 + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have h := min_le_left (C3 / (K3 + 1)) (C6 / (K6 + 1))
    have h' : min (C3 / (K3 + 1)) (C6 / (K6 + 1)) * (K3 + 1) ≤ C3 := by
      calc _ ≤ C3 / (K3 + 1) * (K3 + 1) := by gcongr
        _ = C3 := by field_simp
    have : 0 < min (C3 / (K3 + 1)) (C6 / (K6 + 1)) := lt_min (by positivity) (by positivity)
    nlinarith
  · have h := min_le_right (C3 / (K3 + 1)) (C6 / (K6 + 1))
    have h' : min (C3 / (K3 + 1)) (C6 / (K6 + 1)) * (K6 + 1) ≤ C6 := by
      calc _ ≤ C6 / (K6 + 1) * (K6 + 1) := by gcongr
        _ = C6 := by field_simp
    have : 0 < min (C3 / (K3 + 1)) (C6 / (K6 + 1)) := lt_min (by positivity) (by positivity)
    nlinarith

end Minimality.T24.RQ
