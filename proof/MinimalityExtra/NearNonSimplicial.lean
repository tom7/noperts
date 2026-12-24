module

public import Mathlib.Analysis.Convex.Independent
public import MinimalityExtra
public import Minimality.InwardOpen
public import Minimality

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

/-! # Solids close to a non-simplicial solid with seven vertices -/
namespace MinimalityExtra

/-- If one of seven points lies in the hull of the others, the solid has at most six vertices and an inward motion. -/
theorem hasInwardMotion_of_not_convexIndependent {v : Fin 7 → ℝ³}
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) (h : ¬ ConvexIndependent ℝ v) :
    HasInwardMotion (univ.image v) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at h
  push Not at h
  obtain ⟨i, s, hi⟩ := h
  have hr : ((univ.image v : Finset ℝ³) : Set ℝ³) = Set.range v := by simp
  have hs : v '' (s \ {i}) ⊆ (((univ.erase i).image v : Finset ℝ³) : Set ℝ³) := by
    rintro _ ⟨j, hj, rfl⟩
    exact mem_coe.2 (mem_image_of_mem _ (mem_erase.2 ⟨hj.2, mem_univ j⟩))
  have e : convexHull ℝ (((univ.erase i).image v : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ ((univ.image v : Finset ℝ³) : Set ℝ³) := by
    refine Set.Subset.antisymm (convexHull_mono (by exact_mod_cast image_subset_image (erase_subset _ _))) ?_
    refine convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    by_cases hj : j = i
    · rw [hj]; exact convexHull_mono hs hi
    · exact subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_erase.2 ⟨hj, mem_univ j⟩)))
  refine (hasInwardMotion_congr_hull e).1 (hasInwardMotion_of_card_le_six _ ?_ ?_)
  · exact card_image_le.trans (by simp)
  · rw [e, hr]; exact hv

theorem nearNonSimplicialLocallyRupert : NearNonSimplicialLocallyRupert := by
  intro v hv h
  have hr : ((univ.image v : Finset ℝ³) : Set ℝ³) = Set.range v := by simp
  have hI : HasInwardMotion (univ.image v) := by
    rcases h with h | ⟨face, hf, hne⟩
    · exact hasInwardMotion_of_not_convexIndependent hv h
    · exact hasInwardMotion_of_face_ne_three _ (card_image_le.trans (by simp)) (by rw [hr]; exact hv) face (by rw [hr]; exact hf) hne
  obtain ⟨ε, hε, hw⟩ := hI.exists_radius
  exact ⟨ε, hε, fun w h => (hw w h).isLocallyRupert⟩

end MinimalityExtra
