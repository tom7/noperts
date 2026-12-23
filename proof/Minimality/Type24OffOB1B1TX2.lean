module

public import MathlibSubset
public import Minimality.Type24OffOB1DW9

/-!
# Type 24 off-`OB1`: the X2 side of B1T / C1T by one face-chord view (job B1TX2)

nopert229 notes/B1TX2-SPEC.md, sections 3-4.  View `B1TX2-FC7`: facet 236 at the slide
`u_mu = (x6 - x2) + mu (x3 - x6)`, `mu → 0+`, rim `6 3 5 0 1`, chord `6 → 3`, vertex 2 on the chord, vertex 4 hidden.
* derived letters `b1tx2_H3c`, `b1tx2_z35`, `b1tx2_z50`, `b1tx2_f50`, `b1tx2_mid`, `b1tx2_facets`;
* `B1TX2Let` (Z1 = vertex 1 not a local depth maximum along `x6 - x2`, still SAMPLED, and special-position letters);
* `b1tx2_faceChordView`, `B1TX2Cut`, `b1tx2Cut_of_hole` (both `F` and `Sym.sym24 F`).
-/

@[expose] public section

/-! B1TX2 (job B1TX2-LEAN): the X2 side of spine B1T by one face chord view on facet 236. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The tie gives `<e5, x6 - x2> = 0`. -/
theorem b1tx2_e5 (hT : Q45TieLocusB1 x) : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := by
  rw [real_inner_comm, inner_sub_left]; linarith [hT.1, hT.2]

/-- `z3 - z5` at `u0`. -/
theorem b1tx2_z35 {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hT : Q45TieLocusB1 x) :
    ⟪x 3 - x 5, x 6 - x 2⟫ = -s * ⟪x 2 - x 6, x 4 - x 0⟫ := by
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hd]; module
  have h26 : x 6 - x 2 = -(x 2 - x 6) := by abel
  rw [h35, inner_add_left, real_inner_smul_left, real_inner_smul_left, b1tx2_e5 hT, h26,
    inner_neg_right, real_inner_comm]
  ring

/-! ### Eventual signs -/

theorem b1tx2_ev_neg {A B : ℝ} (h : A < 0) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), A + μ * B < 0 := by
  filter_upwards [eventually_pos_affine (A := -A) (B := -B) (Or.inl (by linarith))] with μ hμ
  linarith

theorem b1tx2_ev_pos {A B : ℝ} (h : 0 < A) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < A + μ * B :=
  eventually_pos_affine (Or.inl h)

end Minimality.T24.OSpec
