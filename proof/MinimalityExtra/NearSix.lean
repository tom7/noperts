module

public import MinimalityExtra.CloseVertices

/-!
# A seventh point near the convex hull of six

A solid with seven points, one of them close to the convex hull of the other six, is locally Rupert.
No symmetry and no combinatorial type is assumed. The radius is uniform on compact families of six
points that span solids (it is not explicit: compactness). For solids with a given diameter and width
it is one radius for all (`exists_dist_isLocallyRupert_near_six`). Two close vertices are a special case.

The six points have a strictly inward motion (`hasInwardMotion_of_card_le_six`), adding a point of
their hull does not change the hull, and strictly inward motions persist under small movements of
the points (`HasInwardMotion.eventually`).
-/

@[expose] public section

namespace MinimalityExtra.NearSix

open Finset Filter Topology Metric
open Minimality

/-- The seven points: six given ones and `T`. -/
noncomputable def seven (v : Fin 6 → ℝ³) (T : ℝ³) : Fin 7 → ℝ³ := Fin.cons T v

theorem image_seven (v : Fin 6 → ℝ³) (T : ℝ³) :
    univ.image (seven v T) = insert T (univ.image v) := by
  ext x
  simp [seven, Fin.exists_fin_succ, eq_comm]

/-- The six points together with a point of their convex hull have a strictly inward motion. -/
theorem hasInwardMotion_insert_mem (v : Fin 6 → ℝ³)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) {P : ℝ³}
    (hP : P ∈ convexHull ℝ (Set.range v)) : HasInwardMotion (univ.image (seven v P)) := by
  have hc : ((univ.image v : Finset ℝ³) : Set ℝ³) = Set.range v := by simp
  have h6 : HasInwardMotion (univ.image v) :=
    hasInwardMotion_of_card_le_six _ (card_image_le.trans (by simp)) (by rwa [hc])
  have hhull : convexHull ℝ ((univ.image v : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ ((univ.image (seven v P) : Finset ℝ³) : Set ℝ³) := by
    rw [image_seven, coe_insert, hc]
    exact Set.Subset.antisymm (convexHull_mono (Set.subset_insert _ _))
      (convexHull_min (Set.insert_subset hP (subset_convexHull ℝ _)) (convex_convexHull ℝ _))
  exact (hasInwardMotion_congr_hull hhull).mp h6

theorem continuous_seven : Continuous fun p : (Fin 6 → ℝ³) × ℝ³ => seven p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [seven] using (continuous_snd : Continuous fun p : (Fin 6 → ℝ³) × ℝ³ => p.2)
  · simp only [seven, Fin.cons_succ]
    exact (continuous_apply j).comp continuous_fst

/-- **A uniform radius.** For a compact family of six points spanning solids there is `r > 0` such
that every seventh point within `r` of their convex hull gives a solid with an inward motion. -/
theorem exists_radius_hasInwardMotion (K : Set (Fin 6 → ℝ³)) (hK : IsCompact K)
    (hsolid : ∀ v ∈ K, (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ r > 0, ∀ v ∈ K, ∀ T : ℝ³, ∀ P ∈ convexHull ℝ (Set.range v), dist T P < r →
      HasInwardMotion (insert T (univ.image v)) := by
  -- the pairs (six points, point of their hull), as an image of `K` times the simplex
  set S : Set ((Fin 6 → ℝ³) × ℝ³) :=
    (fun q : (Fin 6 → ℝ³) × Convexity.StdSimplex ℝ (Fin 6) => (q.1, ∑ i, q.2.weights i • q.1 i)) '' (K ×ˢ Set.univ)
    with hS
  have hScomp : IsCompact S := by
    refine (hK.prod isCompact_univ).image (continuous_fst.prodMk ?_)
    exact continuous_finsetSum _ fun i _ =>
      ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  set U : Set ((Fin 6 → ℝ³) × ℝ³) :=
    interior {p | HasInwardMotion (univ.image (seven p.1 p.2))} with hU
  have hSU : S ⊆ U := by
    rintro p ⟨⟨v, w⟩, ⟨hv, -⟩, rfl⟩
    have hw1 : ∑ i, w.weights i = 1 := by simp
    have hP : (∑ i, w.weights i • v i) ∈ convexHull ℝ (Set.range v) :=
      (convex_convexHull ℝ _).sum_mem (fun i _ => w.nonneg i) hw1
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    have h := HasInwardMotion.eventually (hasInwardMotion_insert_mem v (hsolid v hv) hP)
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_seven.tendsto (v, ∑ i, w.weights i • v i)).eventually h)
  obtain ⟨r, hr, hsub⟩ := hScomp.exists_thickening_subset_open isOpen_interior hSU
  refine ⟨r, hr, fun v hv T P hP hd => ?_⟩
  have hmem : (v, P) ∈ S := by
    rw [convexHull_range_eq_exists_affineCombination] at hP
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hP
    classical
    refine ⟨(v, ⟨Finsupp.equivFunOnFinite.symm fun i => if i ∈ s then w i else 0, ?_, ?_⟩), ⟨hv, trivial⟩, ?_⟩
    · intro i
      simp only [FunLike.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
      split
      · exact hw0 i ‹_›
      · exact le_rfl
    · simpa [Finsupp.sum_fintype, sum_ite_mem] using hw1
    · rw [s.affineCombination_eq_linear_combination v w hw1]
      simp [ite_smul, sum_ite_mem]
  have : (v, T) ∈ thickening r S := by
    refine mem_thickening_iff.mpr ⟨(v, P), hmem, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hr hd
  have h := interior_subset (hsub this)
  rw [← image_seven]
  exact h

open scoped RealInnerProductSpace Pointwise

/-- **One vertex close to the hull of the other six.** For each width `w > 0` there is a distance `c > 0`: every solid
with seven vertices, diameter at most 1 and width at least `w`, one of whose vertices is closer than `c` to the convex
hull of the other six, is locally Rupert. -/
theorem exists_dist_isLocallyRupert_near_six (w : ℝ) (hw : 0 < w) :
    ∃ c > 0, ∀ v : Fin 7 → ℝ³, (∀ i j, ‖v i - v j‖ ≤ 1) →
      (∀ n : ℝ³, ‖n‖ = 1 → ∃ i j, w ≤ ⟪n, v i - v j⟫) →
      ∀ i, ∀ P ∈ convexHull ℝ (Set.range fun k => v (i.succAbove k)), ‖v i - P‖ < c →
        IsLocallyRupert (univ.image v) := by
  classical
  let K : Set (Fin 6 → ℝ³) := Metric.closedBall 0 1 ∩
    ⋂ n ∈ Metric.sphere (0 : ℝ³) 1, ⋃ i, ⋃ j, {u | w / 2 ≤ ⟪n, u i - u j⟫}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_biInter fun n _ =>
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_le continuous_const (continuous_const.inner ((continuous_apply i).sub (continuous_apply j))))
  have hsolid : ∀ u ∈ K, (interior (convexHull ℝ (Set.range u))).Nonempty := by
    rintro u ⟨-, hu⟩
    have h := interior_nonempty_of_width (K := univ.image u) fun n hn => by
      have := Set.mem_iInter₂.1 hu n (by simpa using hn)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at this
      obtain ⟨a, b, hab⟩ := this
      exact ⟨u a, mem_image_of_mem _ (mem_univ _), u b, mem_image_of_mem _ (mem_univ _), by linarith⟩
    simpa using h
  obtain ⟨r, hr, H⟩ := exists_radius_hasInwardMotion K hK hsolid
  refine ⟨min r (w / 4), lt_min hr (by positivity), fun v hd hwid i P hP hclose => ?_⟩
  have hcr := hclose.trans_le (min_le_left _ _)
  have hcw := hclose.trans_le (min_le_right _ _)
  set o : ℝ³ := v i with ho
  set u : Fin 6 → ℝ³ := fun k => v (i.succAbove k) - o with hu
  -- in each direction, some of the six points is almost as far as `v a`
  have far : ∀ n : ℝ³, ‖n‖ = 1 → ∀ a, ∃ k, ⟪n, v a⟫ - w / 4 ≤ ⟪n, v (i.succAbove k)⟫ := by
    intro n hn a
    rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨k, rfl⟩
    · have hP' : P ∈ convexHull ℝ ((univ.image fun k => v (a.succAbove k) : Finset ℝ³) : Set ℝ³) := by simpa using hP
      obtain ⟨q, hq, hle⟩ := exists_inner_ge_of_mem_convexHull hP' n
      obtain ⟨k, -, rfl⟩ := mem_image.1 hq
      have h1 : ⟪n, v a - P⟫ ≤ w / 4 :=
        (real_inner_le_norm _ _).trans (by rw [hn, one_mul]; exact hcw.le)
      rw [inner_sub_right] at h1
      exact ⟨k, by linarith⟩
    · exact ⟨k, by linarith⟩
  have hmem : u ∈ K := by
    refine ⟨?_, Set.mem_iInter₂.2 fun n hn => ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun k => hd _ _
    · have hn1 : ‖n‖ = 1 := by simpa using hn
      obtain ⟨a, b, hab⟩ := hwid n hn1
      obtain ⟨k, hk⟩ := far n hn1 a
      obtain ⟨l, hl⟩ := far (-n) (by rwa [norm_neg]) b
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨k, l, ?_⟩
      simp only [hu, inner_neg_left, inner_sub_right] at hab hk hl ⊢
      linarith
  have hP0 : P - o ∈ convexHull ℝ (Set.range u) := by
    have h := Set.vadd_mem_vadd_set (a := -o) hP
    rw [← convexHull_vadd] at h
    have e : -o +ᵥ (Set.range fun k => v (i.succAbove k)) = Set.range u := by
      ext x
      simp [hu, Set.mem_vadd_set, sub_eq_neg_add]
    rwa [e, vadd_eq_add, ← sub_eq_neg_add] at h
  have h := H u hmem 0 (P - o) hP0 (by rwa [dist_eq_norm, zero_sub, norm_neg, norm_sub_rev])
  have himg : (insert (0 : ℝ³) (univ.image u)).image (fun x => o + x) = univ.image v := by
    ext x
    simp only [image_insert, image_image, mem_insert, mem_image, mem_univ, true_and, Function.comp_apply, hu,
      add_sub_cancel, add_zero]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨i, rfl⟩, ⟨_, rfl⟩]
    · rintro ⟨a, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨k, rfl⟩
      exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩]
  rw [← himg]
  exact (hasInwardMotion_image_add o _ h).isLocallyRupert

/-- **Seven vertices, two of them close.** For each width `w > 0` there is a distance `c > 0`: every solid with seven
vertices, diameter at most 1 and width at least `w`, two of whose vertices are closer than `c`, is locally Rupert. -/
theorem exists_dist_isLocallyRupert_seven (w : ℝ) (hw : 0 < w) :
    ∃ c > 0, ∀ v : Fin 7 → ℝ³, (∀ i j, ‖v i - v j‖ ≤ 1) →
      (∀ n : ℝ³, ‖n‖ = 1 → ∃ i j, w ≤ ⟪n, v i - v j⟫) →
      ∀ i j, i ≠ j → ‖v i - v j‖ < c → IsLocallyRupert (univ.image v) := by
  obtain ⟨c, hc, h⟩ := exists_dist_isLocallyRupert_near_six w hw
  refine ⟨c, hc, fun v hd hwid i j hij hclose => h v hd hwid i (v j) (subset_convexHull ℝ _ ?_) hclose⟩
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  exact ⟨k, by simp only [hk]⟩

end MinimalityExtra.NearSix
