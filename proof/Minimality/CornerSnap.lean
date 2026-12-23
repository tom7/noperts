module

public import MathlibSubset
public import Minimality.Type24WP

@[expose] public section

/-!
# The snap lemma at a degree-3 vertex, type-free (Fable Lemmas F1, F2)

For a polytope with a vertex `o` of degree 3 with neighbours at `o + e_a, o + e_b, o + e_c` (a
frame), every vertex has frame coordinates `X_a, X_b, X_c` (`x v − x w = Σ (X_i v − X_i w) e_i`),
and the depth difference at the oblique view `d` is exactly linear in the three axis inner
products `h_ij` (`CornerSnap.depth_sub`).  Nothing else of type 24 is used: a certified rim
(`RimTestR`, depths open) all of whose failure patterns are broken at the snap is Rupert on a
region of `h` (`isRupert_corner_snap`, the octant box of radius `δ`; `isRupert_corner_snap'`, the
whole fibre polytope `P`).

* `cosine_sum_ge`: **Lemma F1**, the three cosines of a Gram matrix sum to at least `−3/2`.
* `InFibre`: the 10-vertex polytope `P`; `radius_pos_fibre`: the sharp radius
  `max (b_1, b_2, b_3, b_i + b_j / 2)`.
* `Type24.isRupert_type24_snap'`: the type 24 statement as a corollary.
-/

namespace Minimality
open Finset
open scoped RealInnerProductSpace

namespace CornerSnap

/-! ### Lemma F1: cosine sums -/

/-! ### The fibre polytope `P` and the sharp radius -/

/-! ### The corner frame and the snap -/

/-- **A corner frame**: three axes `e_a, e_b, e_c` of a vertex and the frame coordinates of the
vertices of the solid (`x v − x w = Σ (X_i v − X_i w) e_i`, see `Corner.Rep`). -/
structure Corner (ι : Type*) where
  ea : ℝ³
  eb : ℝ³
  ec : ℝ³
  Xa : ι → ℝ
  Xb : ι → ℝ
  Xc : ι → ℝ

variable {ι : Type*}

/-- The space view of oblique view coordinates `d`. -/
noncomputable def Corner.view (C : Corner ι) (d : Fin 3 → ℝ) : ℝ³ :=
  d 0 • C.ea + d 1 • C.eb + d 2 • C.ec

/-! ### The type-free snap lemma -/

end CornerSnap

namespace Type24
open CornerSnap

end Type24

end Minimality
