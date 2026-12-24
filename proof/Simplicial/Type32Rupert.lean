module

public import Simplicial.TriangularShadow
public import MainTheorem

@[expose] public section

/-!
# Type 32 (degrees 3344556): every solid is Rupert

The solid is a chain of the four tetrahedra `0123`, `1234`, `2345`, `3456`. Its three
inner triangles are `123`, `234`, `345`. If none of them were the shadow in some direction, the determinant of the normals would have one sign at all choices of a face at
each edge of a triangle (`OrientedFaces.nonneg_corners`), and neighboring triangles would have the same
sign (`OrientedFaces.exists_ne_zero`). But the vertices of degree 3 at the two ends of the chain give opposite
signs (`OrientedFaces.vertex_sign`). So every solid of this type has a triangular shadow. There is no
condition on its position.
-/

open Minimality Finset

namespace Simplicial

/-- **Every solid of type 32 has a triangular shadow.** -/
theorem hasTriangularShadow_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    HasTriangularShadow (univ.image x) := by
  by_contra hno
  have start : 0 < det3 (normal x (0, 1, 2)) (normal x (0, 2, 3)) (normal x (0, 3, 1)) := by
    have v := h.vertex_sign 0 1 2 3 (P := (0, 1, 2)) (Q := (0, 2, 3)) (R := (0, 3, 1)) (by decide)
      (by decide) (by decide)
    have o := h (0, 1, 2) (by decide) 3 (by decide) (by decide) (by decide)
    exact pos_of_mul_pos_left v o.le
  have finish : det3 (normal x (3, 6, 4)) (normal x (4, 6, 5)) (normal x (3, 5, 6)) < 0 := by
    have v := h.vertex_sign 6 3 4 5 (P := (3, 6, 4)) (Q := (4, 6, 5)) (R := (3, 5, 6)) (by decide)
      (by decide) (by decide)
    have o := h (4, 6, 5) (by decide) 3 (by decide) (by decide) (by decide)
    refine neg_of_mul_pos_left v (le_of_lt ?_)
    simp only [det4_eq_det3, det3_expand, PiLp.sub_apply] at o ⊢; linarith
  have t1 := h.nonneg_corners hno 1 2 3 (P := (fun i => bif i then (1, 4, 2) else (0, 1, 2)))
    (Q := (fun i => bif i then (2, 5, 3) else (0, 2, 3)))
    (R := (fun i => bif i then (1, 3, 4) else (0, 3, 1)))
    (by decide) (by decide) (by decide)
    (i := false) (j := false) (l := false) start
  obtain ⟨i1, n1⟩ := h.exists_ne_zero 1 2 3 4 (M := (1, 4, 2)) (N := (1, 3, 4))
    (K := (fun i => bif i then (2, 5, 3) else (0, 2, 3)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2 := h.nonneg_corners hno 2 3 4 (P := (fun i => bif i then (2, 5, 3) else (0, 2, 3)))
    (Q := (fun i => bif i then (3, 6, 4) else (1, 3, 4)))
    (R := (fun i => bif i then (2, 4, 5) else (1, 4, 2)))
    (by decide) (by decide) (by decide)
    (i := i1) (j := false) (l := false)
    (det3_cyclic _ _ _ ▸ lt_of_le_of_ne (t1 true i1 true) fun e => n1 (by
      simp only [det3_expand, Bool.cond_false] at e ⊢; linarith))
  obtain ⟨i2, n2⟩ := h.exists_ne_zero 2 3 4 5 (M := (2, 5, 3)) (N := (2, 4, 5))
    (K := (fun i => bif i then (3, 6, 4) else (1, 3, 4)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := h.nonneg_corners hno 3 4 5 (P := (fun i => bif i then (3, 6, 4) else (1, 3, 4)))
    (Q := (fun i => bif i then (4, 6, 5) else (2, 4, 5)))
    (R := (fun i => bif i then (3, 5, 6) else (2, 5, 3)))
    (by decide) (by decide) (by decide)
    (i := i2) (j := false) (l := false)
    (det3_cyclic _ _ _ ▸ lt_of_le_of_ne (t2 true i2 true) fun e => n2 (by
      simp only [det3_expand, Bool.cond_false] at e ⊢; linarith))
  exact (t3 true true true).not_gt finish

/-- Every solid of type 32 has a strictly inward first-order motion. -/
theorem hasInwardMotion_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    HasInwardMotion (univ.image x) :=
  (hasTriangularShadow_type32 h).hasInwardMotion

/-- **Every solid of type 32 is Rupert.** -/
theorem isRupert_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    IsRupert (Finset.univ.image x) :=
  (hasInwardMotion_type32 h).isRupert

end Simplicial

end
