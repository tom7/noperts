module

public import MinimalityExtra
public import MinimalityExtra.M7NearViews
public import Septopert.ArcLeaf

/-!
# The Septopert has no fit near the trivial poses, outside two cones of views

`near_or_cap`: Let a shadow of the Septopert fit into a shadow of the Septopert, even with contact. Suppose that the view lies in the chamber
`InC3vViewDomain`, and that the relative rotation has the Cayley vector `w` with `|w| ≤ 1 / 200`. Then `w = 0`, or the view lies in the region
`InArc` around the arc of dangerous views or in the region `InCapView` around the mirror normal.
-/

@[expose] public section

namespace MinimalityExtra.M7Near

open Noperts Septopert Noperts.Pipeline NearCover Matrix

/-- A fit of the solid is a fit of its vertices. -/
theorem shadowFits_of_fitsWithin {p : MatrixPose} (h : FitsWithin 0 p solid) :
    ShadowFits poly.v p.innerRot.val p.innerOffset p.outerRot.val := by
  have ho : outerShadow p solid = convexHull ℝ (Set.range fun j => proj_xy (p.outerRot.val.toEuclideanLin (poly.v j))) := by
    rw [solid, BalancedSupport.outerShadow_poly_hull_eq]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  rw [FitsWithin, Metric.cthickening_zero, ho, ((Set.finite_range _).isClosed_convexHull ℝ).closure_eq] at h
  intro i
  have hi : poly.v i ∈ solid := subset_convexHull ℝ _ ⟨i, rfl⟩
  have e : p.innerOffset + proj_xy (p.innerRot.val.toEuclideanLin (poly.v i)) = proj_xyL (PoseLike.inner p (poly.v i)) := by
    rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
  rw [e]
  exact h ⟨poly.v i, hi, rfl⟩

theorem scaled : Scaled poly.v 64 pts := by
  refine ⟨by norm_num, rfl, fun i => ?_⟩
  fin_cases i <;> simp [poly, vertexQ, toR3, pts] <;> norm_num

theorem inArc_of_half {v : Fin 3 → ℝ} (h : Cone (2, 2, -1) halfG (v 0, v 1, v 2)) : InArc v := by
  obtain ⟨h0, h⟩ := h
  simp only [halfG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot] at h h0
  push_cast at h h0
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [InArc, ArcCap.InPolygon, kval_E1, kval_E2, kval_X, KCap.rdot, Matrix.cons_val]
  refine ⟨by linarith, .inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩⟩

theorem inArc_of_wedge {v : Fin 3 → ℝ} (h : Cone (2, 2, -1) wedgeG (v 0, v 1, v 2)) : InArc v := by
  obtain ⟨h0, h⟩ := h
  simp only [wedgeG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot] at h h0
  push_cast at h h0
  obtain ⟨h1, h2, h3⟩ := h
  simp only [InArc, ArcCap.InPolygon, kval_E1, kval_E2, kval_X, KCap.rdot, Matrix.cons_val]
  exact ⟨by linarith, .inr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩⟩

theorem inCapView_of_mirror {v : Fin 3 → ℝ} (h : Cone (1, 0, -1) mirrorG (v 0, v 1, v 2)) : InCapView v := by
  obtain ⟨h0, h⟩ := h
  simp only [mirrorG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot] at h h0
  push_cast at h h0
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a : |v 1| ≤ (v 0 - v 2) / 32 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [InCapView, capMu0]
  push_cast
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **No fit near the trivial poses**, for the views of the chamber outside the two cones. The certificates use the rows of the vertices over
the middles of the three right-angled sides (`NearCover.middle_row`). -/
theorem near_or_cap {q : MatrixPose} (hfit : FitsWithin 0 q solid) (hdom : InC3vViewDomain q.view) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 200) ^ 2) :
    w = 0 ∨ InArc q.view ∨ InCapView q.view := by
  have hRo := q.outerRot.property
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRo.1
  have hu : (q.view 0, q.view 1, q.view 2) ≠ (0 : ℝ × ℝ × ℝ) := by
    intro h0
    simp only [Prod.mk_eq_zero, MatrixPose.view] at h0
    have := congrFun (congrFun hO 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, h0] at this
  obtain ⟨d1, d2, d3⟩ := hdom
  have hc := chamber _ hu (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩)
  rcases hc with h | h | h | h
  · left
    have hs := shadowFits_of_fitsWithin hfit
    have e : q.innerRot.val = q.outerRot.val * cayleyMatrix (w 0) (w 1) (w 2) := by
      rw [← hR, MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    rw [e] at hs
    obtain ⟨h0, h1, h2⟩ := cayley_eq_zero_of_noFit_mid scaled rows_ok hRo (w := q.view) (.inl rfl) h
      (by show ((200 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) hs
    ext i; fin_cases i; exacts [h0, h1, h2]
  · exact .inr (.inl (inArc_of_half h))
  · exact .inr (.inl (inArc_of_wedge h))
  · exact .inr (.inr (inCapView_of_mirror h))

end MinimalityExtra.M7Near
