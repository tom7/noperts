module

public import Minimality.Type29ChamberFifthRay
public import Minimality.SixClass

@[expose] public section

/-! A uniform Rupert neighborhood of the collapsed Type 29 cap. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.NF29 Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The hull of the six vertices before the cap at 6 is added. -/
def fifthEdgeBaseHull (x : Fin 7 → ℝ³) : Set ℝ³ :=
  convexHull ℝ (x '' {i | i ≠ 6})

/-- The six-vertex base is a solid Rupert polytope. -/
theorem fifthEdgeBaseHull_rupert (N : NF29 x) : IsRupertSet (fifthEdgeBaseHull x) := by
  classical
  let S : Finset (Fin 7) := Finset.univ.erase 6
  let V := S.image x
  have hV : (↑V : Set ℝ³) = x '' {i | i ≠ 6} := by
    ext p
    simp [V, S]
  have hcard : V.card ≤ 6 := (Finset.card_image_le (s := S)).trans (by decide)
  have hdet : det3 (x 4 - x 1) (x 5 - x 1) (x 3 - x 1) ≠ 0 := by
    have h4 : x 4 - x 1 = N.E₁ := by nf29_vec N
    have h5 : x 5 - x 1 = N.E₂ := by nf29_vec N
    have h3 : x 3 - x 1 = -N.E₃ := by nf29_vec N
    rw [h4, h5, h3]
    have h : det3 N.E₁ N.E₂ (-N.E₃) = -(det3 N.E₁ N.E₂ N.E₃) := by
      simp only [det3_expand, PiLp.neg_apply]
      ring
    rw [h]
    exact neg_ne_zero.mpr N.hD
  have hind := affineIndependent_of_det3 hdet
  have hsub : ({x 1, x 4, x 5, x 3} : Set ℝ³) ⊆ (↑V : Set ℝ³) := by
    rw [hV]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨1, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
  have hint := (not_coplanar_iff_interior_convexHull_nonempty (↑V : Set ℝ³)).mp
    (fun hc => not_coplanar_of_affineIndependent hind (hc.subset hsub))
  rw [fifthEdgeBaseHull, ← hV]
  exact (rupert_iff_rupert_set V).1 (Minimality.isRupert_of_card_le_six V hcard hint)

/-- A single shadow of the six-vertex base accommodates every cap
vertex in a uniform neighborhood of the whole base hull. -/
theorem fifthEdge_base_cap_collar (N : NF29 x) :
    ∃ ε > 0, ∀ y : ℝ³, (∃ p ∈ fifthEdgeBaseHull x, dist y p < ε) →
      IsRupertPair (convexHull ℝ (Set.range (Function.update x 6 y))) (fifthEdgeBaseHull x) := by
  obtain ⟨R, hR, off, Q, hQ, h⟩ := fifthEdgeBaseHull_rupert N
  let f := full_transform_affine off ⟨R, hR⟩
  let g := proj_xy_rotation_is_affine ⟨Q, hQ⟩
  let U := interior (g '' fifthEdgeBaseHull x)
  rw [proj_xy_eq_proj_xyL] at h
  change closure (f '' fifthEdgeBaseHull x) ⊆ U at h
  have hbase : fifthEdgeBaseHull x ⊆ f ⁻¹' U := fun p hp => h (subset_closure ⟨p, hp, rfl⟩)
  have hcompact : IsCompact (fifthEdgeBaseHull x) :=
    ((Set.toFinite {i : Fin 7 | i ≠ 6}).image x).isCompact_convexHull (𝕜 := ℝ)
  have hOpen : IsOpen (f ⁻¹' U) := isOpen_interior.preimage f.continuous_of_finiteDimensional
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_cthickening_subset_open hOpen hbase
  refine ⟨ε, hε, fun y ⟨p, hp, hyp⟩ => ?_⟩
  have hy : y ∈ f ⁻¹' U :=
    hthick (Metric.closedBall_subset_cthickening hp ε (Metric.mem_closedBall.mpr hyp.le))
  let V := Set.range (Function.update x 6 y)
  have hconv : Convex ℝ (f ⁻¹' U) :=
    (((convex_convexHull ℝ _).affine_image g).interior).affine_preimage f
  have hsub : convexHull ℝ V ⊆ f ⁻¹' U := by
    apply convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 6
    · subst i
      rw [Function.update_self]
      exact hy
    · rw [Function.update_of_ne hi]
      exact hbase (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  refine ⟨R, hR, off, Q, hQ, ?_⟩
  rw [proj_xy_eq_proj_xyL]
  change closure (f '' convexHull ℝ V) ⊆ U
  have hclosed : IsClosed (f '' convexHull ℝ V) :=
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).image f.continuous_of_finiteDimensional |>.isClosed
  rw [hclosed.closure_eq]
  exact fun _ ⟨p, hp, hfp⟩ => hfp ▸ hsub hp

/-- The capped hull's inner shadow fits into a shadow of just the
six fixed vertices. -/
def FifthEdgeBaseCapFit (x : Fin 7 → ℝ³) : Prop :=
  IsRupertPair (convexHull ℝ (Set.range x)) (fifthEdgeBaseHull x)

theorem rupert_of_fifthEdge_base_cap_fit (h : FifthEdgeBaseCapFit x) :
    IsRupert (Finset.univ.image x) := by
  classical
  have hrange : (↑(Finset.univ.image x) : Set ℝ³) = Set.range x := by
    ext p
    simp
  apply (rupert_iff_rupert_set _).2
  rw [hrange]
  have hout : fifthEdgeBaseHull x ⊆ convexHull ℝ (Set.range x) :=
    convexHull_mono fun _ ⟨i, _, hp⟩ => ⟨i, hp⟩
  obtain ⟨R, hR, d, Q, hQ, hf⟩ := h
  refine ⟨R, hR, d, Q, hQ, ?_⟩
  exact hf.trans (interior_mono (Set.image_mono hout))

end Minimality.H29

end
