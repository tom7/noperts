module

public import Rupert.Equivalences.Util
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-! Collar lemma: the Rupert pair property is open in the inner set.

If a compact set `I` fits comfortably (closure of one shadow inside the interior of the
other) into the shadow of `O`, then so does every set `J` lying within a uniform distance
`ε` of `I`, with the SAME pair of rotations and offsets. No convexity, no polytope
structure and no dimension count is used. The convex-hull form covers a polytope
whose vertices are moved, or added, within `ε` of a compact convex `I`. -/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.GenericCollar

/-- **Collar lemma.** Compact `I` with `IsRupertPair I O` has a uniform neighbourhood:
every `J` inside the open `ε`-neighbourhood of `I` also has `IsRupertPair J O`.
The outer set `O` is arbitrary and unchanged; `I` need not be convex or contained in `O`. -/
theorem exists_collar_of_isRupertPair {I O : Set ℝ³} (hI : IsCompact I)
    (h : IsRupertPair I O) :
    ∃ ε > 0, ∀ J : Set ℝ³, (∀ y ∈ J, ∃ p ∈ I, dist y p < ε) → IsRupertPair J O := by
  obtain ⟨R, hR, off, Q, hQ, h⟩ := h
  let f := full_transform_affine off ⟨R, hR⟩
  let g := proj_xy_rotation_is_affine ⟨Q, hQ⟩
  let U := interior (g '' O)
  rw [proj_xy_eq_proj_xyL] at h
  change closure (f '' I) ⊆ U at h
  have hbase : I ⊆ f ⁻¹' U := fun p hp => h (subset_closure ⟨p, hp, rfl⟩)
  have hOpen : IsOpen (f ⁻¹' U) := isOpen_interior.preimage f.continuous_of_finiteDimensional
  obtain ⟨ε, hε, hthick⟩ := hI.exists_cthickening_subset_open hOpen hbase
  refine ⟨ε, hε, fun J hJ => ?_⟩
  have hsub : J ⊆ f ⁻¹' U := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := hJ y hy
    exact hthick (Metric.closedBall_subset_cthickening hp ε (Metric.mem_closedBall.mpr hyp.le))
  refine ⟨R, hR, off, Q, hQ, ?_⟩
  rw [proj_xy_eq_proj_xyL]
  change closure (f '' J) ⊆ U
  have hcl : closure (f '' J) ⊆ f '' Metric.cthickening ε I := by
    have hc : IsClosed (f '' Metric.cthickening ε I) :=
      (hI.cthickening.image f.continuous_of_finiteDimensional).isClosed
    refine closure_minimal (fun _ ⟨y, hy, hfy⟩ => ⟨y, ?_, hfy⟩) hc
    obtain ⟨p, hp, hyp⟩ := hJ y hy
    exact Metric.closedBall_subset_cthickening hp ε (Metric.mem_closedBall.mpr hyp.le)
  exact hcl.trans fun _ ⟨y, hy, hfy⟩ => hfy ▸ hthick hy

/-- Convex-hull form: compact convex `I` with `IsRupertPair I O`; every finite (or any) point
set `W` within `ε` of `I` has `IsRupertPair (convexHull W) O`. Vertices of a polytope may be
moved or added anywhere in the collar. -/
theorem exists_collar_convexHull {I O : Set ℝ³} (hI : IsCompact I) (hc : Convex ℝ I)
    (h : IsRupertPair I O) :
    ∃ ε > 0, ∀ W : Set ℝ³, (∀ y ∈ W, ∃ p ∈ I, dist y p < ε) →
      IsRupertPair (convexHull ℝ W) O := by
  obtain ⟨ε, hε, hcol⟩ := exists_collar_of_isRupertPair hI h
  refine ⟨ε, hε, fun W hW => hcol _ fun y hy => ?_⟩
  have hsub : W ⊆ Metric.thickening ε I := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := hW y hy
    exact Metric.mem_thickening_iff.mpr ⟨p, hp, hyp⟩
  obtain ⟨p, hp, hyp⟩ := Metric.mem_thickening_iff.mp
    (convexHull_min hsub (hc.thickening ε) hy)
  exact ⟨p, hp, hyp⟩

end Minimality.GenericCollar

end
