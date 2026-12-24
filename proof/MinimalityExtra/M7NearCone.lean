module

public import MinimalityExtra.M7Near

/-!
# The near part for the Septopert, for a cone of views with a larger radius

`eq_zero_of_cone`: For the views in the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0) the trivial pose is the only fit with `|w| ≤ 1 / 46`, where `w` is the
Cayley vector of the relative rotation. For the other views `near_or_cap` has the radius 1 / 200. In this cone the far trees need the larger
radius, because the vertex over the middle of a right-angled side is only a little behind the line of this side. The certificates use the row of this vertex
(`NearCover.middle_row`). They are checked in the kernel.
-/

@[expose] public section

namespace MinimalityExtra.M7Near

open Noperts Septopert Noperts.Pipeline Matrix NearCover

/-- The rows of the Septopert, for the radius `1 / 46`. -/
def dat46 : Dat := ⟨46, tab, []⟩

theorem rows46_ok : rowsMidOk 46 tab pts sides = true := by decide +kernel
theorem tab46_ok : tabOk dat46 = true := by decide +kernel

/-- The certificates for the cone (generated). -/
theorem cone1_good : Good dat46 [(0, 0, 1), (1, -1, 0), (-1, 2, -1)] := good_of_pchk tab46_ok (by simp [dat46])
  (.T 1 0 2 (2, 1, 0) (1, 1, 1) (1, 1, 0) (.L [4, 5, 16, 17, 40, 41, 58, 59, 62, 65]
  (.L 0 1892750531 7345347 483738621123)
  (.L 0 812945603 35255540158755 52853637059875)
  (.L 0 0x1a124410ff220c6 79437854122182 0x5c15c7f94a410c6)
  (.L 1 71428051139 144467759395 17664427987139)
  (.L 1 17804566962371 17734774857923 143134037283)
  (.L 0 704260366115108 825757012260 563520780636452)
  (.L 1 0x84c424f320e4 0x850443f3a0c4 8089968868)
  (.L 1 821104867 7409891 137723220195))) _ (by decide +kernel)

/-- **No fit near the trivial poses**, for the views of the cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0), with the radius `1 / 46`. -/
theorem eq_zero_of_cone {q : MatrixPose} (hfit : FitsWithin 0 q solid)
    (hv : 0 ≤ q.view 2 ∧ q.view 1 ≤ q.view 0 ∧ q.view 0 + q.view 2 ≤ 2 * q.view 1) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 46) ^ 2) : w = 0 := by
  have hRo := q.outerRot.property
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRo.1
  have hu : (q.view 0, q.view 1, q.view 2) ≠ (0 : ℝ × ℝ × ℝ) := by
    intro h0
    simp only [Prod.mk_eq_zero, MatrixPose.view] at h0
    have := congrFun (congrFun hO 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, h0] at this
  obtain ⟨d1, d2, d3⟩ := hv
  have h := cone1_good _ hu (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩)
  have hs := shadowFits_of_fitsWithin hfit
  have e : q.innerRot.val = q.outerRot.val * cayleyMatrix (w 0) (w 1) (w 2) := by
    rw [← hR, MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  rw [e] at hs
  obtain ⟨h0, h1, h2⟩ := cayley_eq_zero_of_noFit_mid scaled rows46_ok hRo (w := q.view) (.inl rfl) h
    (by show ((46 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) hs
  ext i; fin_cases i; exacts [h0, h1, h2]

end MinimalityExtra.M7Near
