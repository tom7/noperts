module

public import Minimality.Type24Snap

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

/-- The frame coordinates represent the points `x`. -/
def Corner.Rep (C : Corner ι) (x : ι → ℝ³) : Prop :=
  ∀ v w, x v - x w = (C.Xa v - C.Xa w) • C.ea + (C.Xb v - C.Xb w) • C.eb +
    (C.Xc v - C.Xc w) • C.ec

/-- The space view of oblique view coordinates `d`. -/
noncomputable def Corner.view (C : Corner ι) (d : Fin 3 → ℝ) : ℝ³ :=
  d 0 • C.ea + d 1 • C.eb + d 2 • C.ec

/-- **The snap depth** (depth at the exact corner, same oblique coordinates and axis lengths). -/
noncomputable def Corner.snapDepth (C : Corner ι) (d : Fin 3 → ℝ) (v : ι) : ℝ :=
  d 0 * ‖C.ea‖ ^ 2 * C.Xa v + d 1 * ‖C.eb‖ ^ 2 * C.Xb v + d 2 * ‖C.ec‖ ^ 2 * C.Xc v

/-- The coefficient of `h_ab = ⟪e_a, e_b⟫` in `z_v − z_w` at the view `d` (17.1). -/
noncomputable def Corner.cosCoefAB (C : Corner ι) (d : Fin 3 → ℝ) (v w : ι) : ℝ :=
  d 0 * (C.Xb v - C.Xb w) + d 1 * (C.Xa v - C.Xa w)

/-- The coefficient of `h_ac`. -/
noncomputable def Corner.cosCoefAC (C : Corner ι) (d : Fin 3 → ℝ) (v w : ι) : ℝ :=
  d 0 * (C.Xc v - C.Xc w) + d 2 * (C.Xa v - C.Xa w)

/-- The coefficient of `h_bc`. -/
noncomputable def Corner.cosCoefBC (C : Corner ι) (d : Fin 3 → ℝ) (v w : ι) : ℝ :=
  d 1 * (C.Xc v - C.Xc w) + d 2 * (C.Xb v - C.Xb w)

/-- **Lemma F2 (ii) / 17.1 at any oblique view**: `z_v − z_w` is the snap depth difference plus
a form linear in the three axis inner products. -/
theorem Corner.Rep.depth_sub {C : Corner ι} {x : ι → ℝ³} (hC : C.Rep x) (d : Fin 3 → ℝ) (v w : ι) :
    ⟪x v, C.view d⟫ - ⟪x w, C.view d⟫ =
      (C.snapDepth d v - C.snapDepth d w) + C.cosCoefAB d v w * ⟪C.ea, C.eb⟫ +
        C.cosCoefAC d v w * ⟪C.ea, C.ec⟫ + C.cosCoefBC d v w * ⟪C.eb, C.ec⟫ := by
  rw [← inner_sub_left, hC v w]
  simp only [Corner.view]
  rw [inner_frame_diff, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  simp only [Corner.snapDepth, Corner.cosCoefAB, Corner.cosCoefAC, Corner.cosCoefBC]
  ring

/-! ### The type-free snap lemma -/

end CornerSnap

namespace Type24
open CornerSnap

end Type24

end Minimality
