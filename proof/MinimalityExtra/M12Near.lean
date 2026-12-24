module

public import MinimalityExtra.M12NearViews
public import MinimalityExtra.M7Near
public import MinimalityExtra.ThreefoldFits
public import SeptopertM12.ArcLeaf

/-!
# The SeptopertM12 has no fit near the trivial poses, outside two cones of views

The same as `M7Near` and `M7NearCone`, for the SeptopertM12. `near_or_cap`: Let a shadow of the SeptopertM12 fit into a shadow of the SeptopertM12, even
with contact. Suppose that the view lies in the chamber `InC3vViewDomain`, and that the relative rotation has the Cayley vector `w` with
`|w| ≤ 1 / 250`. Then `w = 0`, or the view lies in the region `InArc` around the arc of dangerous views or in the region `InCapView` around the
mirror normal. `eq_zero_of_cone`: For the views in the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0) the radius `1 / 46` is enough for `w = 0`.
-/

@[expose] public section

namespace MinimalityExtra.M12Near

open Noperts SeptopertM12 Noperts.Pipeline NearCover ThreefoldFits

theorem scaled : Scaled poly.v 16 pts := by
  refine ⟨by norm_num, rfl, fun i => ?_⟩
  fin_cases i <;> simp [poly, vertexQ, toR3, pts] <;> norm_num

/-- **No fit near the trivial poses**, for the views of the chamber outside the two cones. The certificates use the rows of the vertices over
the middles of the three right-angled sides (`NearCover.middle_row`). -/
theorem near_or_cap {q : MatrixPose} (hfit : FitsWithin 0 q solid) (hdom : InC3vViewDomain q.view) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 250) ^ 2) :
    w = 0 ∨ InArc q.view ∨ InCapView q.view := by
  obtain ⟨d1, d2, d3⟩ := hdom
  have hc := chamber _ (view_ne q) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩)
  rcases hc with h | h | h | h
  · exact .inl (eq_zero_of_noFit scaled rows_ok hfit h hR (by show ((250 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith))
  · exact .inr (.inl (M7Near.inArc_of_half h))
  · exact .inr (.inl (M7Near.inArc_of_wedge h))
  · exact .inr (.inr (M7Near.inCapView_of_mirror h))

/-- The rows of the SeptopertM12, for the radius `1 / 46`. -/
def dat46 : Dat := ⟨46, tab, []⟩

theorem rows46_ok : rowsMidOk 46 tab pts sides = true := by decide +kernel
theorem tab46_ok : tabOk dat46 = true := by decide +kernel

/-- The certificates for the cone (generated). -/
theorem cone1_good : Good dat46 [(0, 0, 1), (1, -1, 0), (-1, 2, -1)] := good_of_pchk tab46_ok (by simp [dat46])
  (.T 1 0 2 (2, 1, 0) (1, 1, 1) (1, 1, 0) (.L [14, 15, 22, 23, 26, 27, 42, 43, 63, 65]
  (.L 0 1909589187 7406787 488050427075)
  (.L 0 829718723 0x709111928123 0x703112b30523)
  (.L 0 0x7e028639012a0c6 0xfc070d23a0c6 0xfc2f0d0280c6)
  (.L 1 144459333827 140172788003 18767982919875)
  (.L 1 0x110465260ff404c5 0x2c2211c9f4a0c5 8956314649893)
  (.L 0 0x5010424f3a124 567555653924 431322224132388)
  (.L 1 0x804644f320e4 0x8cc845f3a0c4 8126669028)
  (.L 1 837943523 7471331 142035026147))) _ (by decide +kernel)

/-- **No fit near the trivial poses**, for the views of the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0), with the radius `1 / 46`. -/
theorem eq_zero_of_cone {q : MatrixPose} (hfit : FitsWithin 0 q solid)
    (hv : 0 ≤ q.view 2 ∧ q.view 1 ≤ q.view 0 ∧ q.view 0 + q.view 2 ≤ 2 * q.view 1) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 46) ^ 2) : w = 0 := by
  obtain ⟨d1, d2, d3⟩ := hv
  refine eq_zero_of_noFit scaled rows46_ok hfit (cone1_good _ (view_ne q) ?_) hR (by show ((46 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

end MinimalityExtra.M12Near
