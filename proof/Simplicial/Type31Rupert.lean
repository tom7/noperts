module

public import Simplicial.TriangularShadow
public import MainTheorem

@[expose] public section

/-!
# Type 31 (degrees 3344466): every solid is Rupert

The solid is an edge `01` joined to a path `2-3-4-5-6`: a chain of the four tetrahedra `0123`,
`0134`, `0145`, `0156`. Its three inner triangles are `013`, `014`, `015`. If none of them were
the shadow in some direction, the determinant of the normals would have one sign at all choices of a face at
each edge of a triangle (`OrientedFaces.nonneg_corners`), and neighboring triangles would have the same
sign (`OrientedFaces.exists_ne_zero`). But the vertices of degree 3 at the two ends of the chain give opposite
signs (`OrientedFaces.vertex_sign`). So every solid of this type has a triangular shadow. There is no
condition on its position.
-/

open Minimality Finset

namespace Simplicial

/-- **Every solid of type 31 has a triangular shadow.** -/
theorem hasTriangularShadow_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    HasTriangularShadow (univ.image x) := by
  by_contra hno
  have start : 0 < det3 (normal x (0, 1, 2)) (normal x (1, 3, 2)) (normal x (0, 2, 3)) := by
    have v := h.vertex_sign 2 0 1 3 (P := (0, 1, 2)) (Q := (1, 3, 2)) (R := (0, 2, 3)) (by decide)
      (by decide) (by decide)
    have o := h (0, 1, 2) (by decide) 3 (by decide) (by decide) (by decide)
    refine pos_of_mul_pos_left v (le_of_lt ?_)
    simp only [det4_eq_det3, det3_expand, PiLp.sub_apply] at o ⊢; linarith
  have finish : det3 (normal x (0, 6, 1)) (normal x (1, 6, 5)) (normal x (0, 5, 6)) < 0 := by
    have v := h.vertex_sign 6 0 1 5 (P := (0, 6, 1)) (Q := (1, 6, 5)) (R := (0, 5, 6)) (by decide)
      (by decide) (by decide)
    have o := h (0, 6, 1) (by decide) 5 (by decide) (by decide) (by decide)
    refine neg_of_mul_pos_left v (le_of_lt ?_)
    simp only [det4_eq_det3, det3_expand, PiLp.sub_apply] at o ⊢; linarith
  have t1 := h.nonneg_corners hno 0 1 3 (P := (fun i => bif i then (0, 6, 1) else (0, 1, 2)))
    (Q := (fun i => bif i then (1, 4, 3) else (1, 3, 2)))
    (R := (fun i => bif i then (0, 3, 4) else (0, 2, 3)))
    (by decide) (by decide) (by decide)
    (i := false) (j := false) (l := false) start
  obtain ⟨i1, n1⟩ := h.exists_ne_zero 3 0 1 4 (M := (0, 3, 4)) (N := (1, 4, 3))
    (K := (fun i => bif i then (0, 6, 1) else (0, 1, 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2 := h.nonneg_corners hno 0 1 4 (P := (fun i => bif i then (0, 6, 1) else (0, 1, 2)))
    (Q := (fun i => bif i then (1, 5, 4) else (1, 4, 3)))
    (R := (fun i => bif i then (0, 4, 5) else (0, 3, 4)))
    (by decide) (by decide) (by decide)
    (i := i1) (j := false) (l := false)
    (lt_of_le_of_ne (t1 i1 true true) fun e => n1 (by
      simp only [det3_expand, Bool.cond_false] at e ⊢; linarith))
  obtain ⟨i2, n2⟩ := h.exists_ne_zero 4 0 1 5 (M := (0, 4, 5)) (N := (1, 5, 4))
    (K := (fun i => bif i then (0, 6, 1) else (0, 1, 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := h.nonneg_corners hno 0 1 5 (P := (fun i => bif i then (0, 6, 1) else (0, 1, 2)))
    (Q := (fun i => bif i then (1, 6, 5) else (1, 5, 4)))
    (R := (fun i => bif i then (0, 5, 6) else (0, 4, 5)))
    (by decide) (by decide) (by decide)
    (i := i2) (j := false) (l := false)
    (lt_of_le_of_ne (t2 i2 true true) fun e => n2 (by
      simp only [det3_expand, Bool.cond_false] at e ⊢; linarith))
  exact (t3 true true true).not_gt finish

/-- Every solid of type 31 has a strictly inward first-order motion. -/
theorem hasInwardMotion_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    HasInwardMotion (univ.image x) :=
  (hasTriangularShadow_type31 h).hasInwardMotion

/-- **Every solid of type 31 is Rupert.** -/
theorem isRupert_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    IsRupert (Finset.univ.image x) :=
  (hasInwardMotion_type31 h).isRupert

end Simplicial

end
