module

public import MinimalityExtra.Simplicial.WrapCert
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

/-!
# Classification of the simplicial 7-vertex solids

`exists_simplicialType`: seven points in convex position whose hull is a solid without a facet of
four or more points can be labelled `x 0, …, x 6` so that `x` or its mirror image is in the
normal form of one of the five types of `MinimalityExtra/Simplicial/Types.lean`.

The solid has a facet (`exists_facet`: an extreme point of the polar body), here a triangle. It
gets the labels `0, 1, 2`, and gift wrapping from it finds the type (`Wrap.lean`, `WrapCert.lean`).
-/

namespace Simplicial

open Minimality Minimality.Classify
open scoped RealInnerProductSpace

/-- A solid does not lie in a plane. -/
theorem flat_false {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {N : ℝ³} (hN : N ≠ 0) {c : ℝ} (h : ∀ v ∈ V, ⟪N, v⟫ = c) : False := by
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ {z | ⟪N, z⟫ = c} :=
    convexHull_min (fun v hv => h v (Finset.mem_coe.mp hv))
      (convex_hyperplane (IsLinearMap.mk (fun a b => inner_add_right N a b)
        (fun a b => by rw [inner_smul_right, smul_eq_mul])) c)
  obtain ⟨q, hq⟩ := hsol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hNn : 0 < ‖N‖ := norm_pos_iff.mpr hN
  have hmem : q + (r / 2 / ‖N‖) • N ∈ Metric.ball q r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hNn.ne']
    linarith
  have h1 : ⟪N, q + (r / 2 / ‖N‖) • N⟫ = c := hsub (interior_subset (hball hmem))
  have h2 : ⟪N, q⟫ = c := hsub (interior_subset hq)
  rw [inner_add_right, inner_smul_right, h2] at h1
  have h3 : 0 < r / 2 / ‖N‖ * ⟪N, N⟫ := mul_pos (by positivity) (real_inner_self_pos.mpr hN)
  linarith

/-- Fewer than three vectors have a common orthogonal direction. -/
theorem exists_orthogonal (T : Finset ℝ³) (hT : T.card < 3) :
    ∃ d : ℝ³, d ≠ 0 ∧ ∀ v ∈ T, ⟪d, v⟫ = 0 := by
  have hK : Submodule.span ℝ (T : Set ℝ³) ≠ ⊤ := by
    intro hK
    have h1 := finrank_span_finset_le_card (R := ℝ) T
    unfold Set.finrank at h1
    rw [hK, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨d, hd, hd0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => hK (Submodule.orthogonal_eq_bot_iff.mp h0)
  exact ⟨d, hd0, fun v hv =>
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Finset.mem_coe.mpr hv)) hd⟩

/-- Finitely many bounds `a v ≤ 1` survive a small move in the directions `± b`, if `b` vanishes
where the bound is attained. -/
theorem exists_small_move {ι : Type*} (V : Finset ι) (a b : ι → ℝ) (ha : ∀ v ∈ V, a v ≤ 1)
    (hb : ∀ v ∈ V, a v = 1 → b v = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ v ∈ V, a v + e * b v ≤ 1 ∧ a v - e * b v ≤ 1 := by
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ v ∈ V,
      a v + e * b v ≤ 1 ∧ a v - e * b v ≤ 1 := by
    rw [Finset.eventually_all]
    intro v hv
    rcases (ha v hv).eq_or_lt with h | h
    · refine Filter.Eventually.of_forall fun e => ?_
      rw [hb v hv h, h]
      simp
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have l1 := (show Continuous fun e : ℝ => a v + e * b v by fun_prop).tendsto 0
      have l2 := (show Continuous fun e : ℝ => a v - e * b v by fun_prop).tendsto 0
      simp only [zero_mul, add_zero, sub_zero] at l1 l2
      exact ((l1.eventually_lt_const h).and (l2.eventually_lt_const h)).mono
        fun e he => ⟨he.1.le, he.2.le⟩
  obtain ⟨e, he, he0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨e, he0, he⟩

/-- **A solid has a facet** with at least three points: an extreme point of the polar body. -/
theorem exists_facet (V : Finset ℝ³) (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) :
    ∃ F : Finset ℝ³, F ⊂ V ∧ 3 ≤ F.card ∧ IsFacet V F := by
  classical
  have hsol' := hsol
  obtain ⟨p, hp⟩ := hsol'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  set P : Set ℝ³ := {n | ∀ v ∈ V, ⟪n, v - p⟫ ≤ 1} with hP
  have hclosed : IsClosed P := by
    have : P = ⋂ v ∈ V, {n : ℝ³ | ⟪n, v - p⟫ ≤ 1} := by ext n; simp [hP]
    rw [this]
    exact isClosed_biInter fun v _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hhull : ∀ n ∈ P, ∀ z ∈ convexHull ℝ (V : Set ℝ³), ⟪n, z⟫ ≤ 1 + ⟪n, p⟫ := by
    intro n hn z hz
    refine convexHull_min (t := {z | ⟪n, z⟫ ≤ 1 + ⟪n, p⟫}) (fun v hv => ?_)
      (convex_halfSpace_le (IsLinearMap.mk (fun a b => inner_add_right n a b)
        (fun a b => by rw [inner_smul_right, smul_eq_mul])) _) hz
    have := hn v (Finset.mem_coe.mp hv)
    rw [inner_sub_right] at this
    simp only [Set.mem_ofPred_eq]
    linarith
  have hbdd : Bornology.IsBounded P := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ³)) (r := 2 / r)).subset fun n hn => ?_
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne n 0 with rfl | h0
    · rw [norm_zero]; positivity
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr h0
    have hmem : p + (r / 2 / ‖n‖) • n ∈ Metric.ball p r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnn.ne']
      linarith
    have h1 := hhull n hn _ (interior_subset (hball hmem))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : r / 2 / ‖n‖ * ‖n‖ ^ 2 = r / 2 * ‖n‖ := by field_simp
    rw [h2] at h1
    rw [le_div_iff₀ hr]
    linarith
  have hne : P.Nonempty := ⟨0, fun v _ => by rw [inner_zero_left]; exact zero_le_one⟩
  obtain ⟨n, hn⟩ := IsCompact.extremePoints_nonempty (Metric.isCompact_of_isClosed_isBounded hclosed hbdd)
    hne
  have hnP : n ∈ P := hn.1
  set T := V.filter (fun v => ⟪n, v - p⟫ = 1) with hT
  have hTV : T ⊆ V := Finset.filter_subset _ _
  have hcard : 3 ≤ T.card := by
    by_contra hlt
    -- a direction orthogonal to the tight points
    obtain ⟨d, hd0, hd⟩ := exists_orthogonal (T.image fun v => v - p)
      (lt_of_le_of_lt Finset.card_image_le (not_le.mp hlt))
    have hdT : ∀ v ∈ T, ⟪d, v - p⟫ = 0 := fun v hv => hd _ (Finset.mem_image_of_mem _ hv)
    obtain ⟨e, he0, he⟩ := exists_small_move V (fun v => ⟪n, v - p⟫) (fun v => ⟪d, v - p⟫) hnP
      (fun v hv h => hdT v (Finset.mem_filter.mpr ⟨hv, h⟩))
    have hseg : n ∈ openSegment ℝ (n + e • d) (n - e • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h1 : n + e • d ∈ P := fun v hv => by
      rw [inner_add_left, real_inner_smul_left]; exact (he v hv).1
    have h2 : n - e • d ∈ P := fun v hv => by
      rw [inner_sub_left, real_inner_smul_left]; exact (he v hv).2
    have heq := hn.2 h1 h2 hseg
    have : e • d = 0 := by simpa using heq
    exact (smul_ne_zero he0.ne' hd0) this
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have := (Finset.mem_filter.mp hv).2
    rw [inner_zero_left] at this
    exact zero_ne_one this
  refine ⟨T, (Finset.ssubset_iff_subset_ne.mpr ⟨hTV, fun hE => ?_⟩), hcard, ?_⟩
  · refine flat_false hsol hn0 (c := 1 + ⟪n, p⟫) fun v hv => ?_
    have := (Finset.mem_filter.mp (hE.symm ▸ hv : v ∈ T)).2
    rw [inner_sub_right] at this
    linarith
  · have happ : ∀ z, (affOf 1 n p - AffineMap.const ℝ ℝ³ (1 : ℝ)) z = ⟪n, z - p⟫ - 1 := fun z => by
      change 1 * ⟪n, z - p⟫ - 1 = _
      rw [one_mul]
    refine ⟨affOf 1 n p - AffineMap.const ℝ ℝ³ (1 : ℝ), fun v hv => ?_, fun v hv hvT => ?_⟩
    · rw [happ, (Finset.mem_filter.mp hv).2, sub_self]
    · rw [happ]
      have := lt_of_le_of_ne (hnP v hv) fun h => hvT (Finset.mem_filter.mpr ⟨hv, h⟩)
      linarith

/-- **Classification of the simplicial 7-vertex solids.** Seven points in convex position whose
hull is a solid, and such that no facet contains more than three of them, can be labelled
`x 0, …, x 6` so that `x` or its mirror image is in the normal form of one of the five types. -/
theorem exists_simplicialType (V : Finset ℝ³) (hV : V.card = 7)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hvert : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset ℝ³) : Set ℝ³))
    (hsimp : ∀ F, F ⊂ V → IsFacet V F → F.card ≤ 3) :
    ∃ k : Fin 5, ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      HasType k x := by
  classical
  obtain ⟨F, hFV, hF3, hfacet⟩ := exists_facet V hsol
  obtain ⟨x, hx, hxV, hxF⟩ := exists_labelling V F hV hFV.subset
  rw [le_antisymm (hsimp F hFV hfacet) hF3] at hxF
  have hmem : ∀ i, x i ∈ V := fun i => hxV ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hncol : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → cross (x b - x a) (x c - x a) ≠ 0 := by
    intro a b c hab hac hbc h0
    have hba : x b - x a ≠ 0 := sub_ne_zero.mpr (hx.ne hab.symm)
    obtain ⟨p, hp, hph⟩ := exists_mem_convexHull_erase_of_collinear (hmem a) (hmem b) (hmem c)
      (hx.ne hab) (hx.ne hac) (hx.ne hbc) (eq_smul_of_cross_eq_zero hba h0)
    exact hvert p hp hph
  have hG : Geo x := by
    refine ⟨fun v a b c d ha hb hc hd hin => ?_, fun a b c hab hac hbc hs l hla hlb hlc h0 => ?_⟩
    · refine hvert (x v) (hmem v) (convexHull_mono ?_ hin)
      rintro p (rfl | rfl | rfl | rfl) <;>
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx.ne (Ne.symm ‹_›), hmem _⟩)
    · -- the points of the plane `abc` would be a facet with at least four points
      set Z := Finset.univ.filter fun i => D x a b c i = 0 with hZ
      have hD : ∀ i, D x a b c i = ⟪cross (x b - x a) (x c - x a), x i - x a⟫ := fun i => rfl
      have hsub : Z.image x ⊆ V := fun p hp => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact hmem i
      have hne : Z.image x ≠ V := by
        intro hE
        refine flat_false hsol (hncol a b c hab hac hbc)
          (c := ⟪cross (x b - x a) (x c - x a), x a⟫) fun v hv => ?_
        rw [← hE] at hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have := (Finset.mem_filter.mp hi).2
        rw [hD, inner_sub_right] at this
        linarith
      have happ : ∀ N p z : ℝ³, affOf (-1) N p z = -1 * ⟪N, z - p⟫ := fun _ _ _ => rfl
      have hfac : IsFacet V (Z.image x) := by
        refine ⟨affOf (-1) (cross (x b - x a) (x c - x a)) (x a), fun p hp => ?_,
          fun p hp hpZ => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
          rw [happ, ← hD, (Finset.mem_filter.mp hi).2, mul_zero]
        · rw [← hxV] at hp
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
          have hi0 : D x a b c i ≠ 0 := fun h =>
            hpZ (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          rw [happ, ← hD]
          have := lt_of_le_of_ne (hs i) hi0.symm
          linarith
      have hle := hsimp _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hfac
      rw [Finset.card_image_of_injective _ hx] at hle
      have h4 : ({a, b, c, l} : Finset (Fin 7)) ⊆ Z := by
        intro i hi
        rw [hZ, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp only [D, det4_eq]; ring
        · simp only [D, det4_eq]; ring
        · simp only [D, det4_eq]; ring
        · exact h0
      have h5 := Finset.card_le_card h4
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hla.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hlb.symm]),
        Finset.card_insert_of_notMem (by simp [hlc.symm]), Finset.card_singleton] at h5
      omega
  -- the facet `012` or `102` has the other points on its positive side
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 7), Facet (x ∘ e) (0, 1, 2) := by
    obtain ⟨φ, hφF, hφV⟩ := hfacet
    have h0 : ∀ i : Fin 7, i.val < 3 → φ (x i) = 0 := fun i hi => hφF _ ((hxF i).2 hi)
    obtain ⟨t, ht⟩ := exists_eq_mul_D φ (hncol 0 1 2 (by decide) (by decide) (by decide))
      (h0 0 (by decide)) (h0 1 (by decide)) (h0 2 (by decide))
    have h3 : ∀ l : Fin 7, 3 ≤ l.val → t * D x 0 1 2 l < 0 := fun l hl => by
      rw [← ht]
      exact hφV _ (hmem l) fun h => by have := (hxF l).1 h; omega
    have hbig : ∀ l : Fin 7, l ≠ 0 → l ≠ 1 → l ≠ 2 → 3 ≤ l.val := by decide
    rcases le_total t 0 with h | h
    · exact ⟨1, fun l h1 h2 h3' => pos_of_mul_neg_right (h3 l (hbig l h1 h2 h3')) h⟩
    · refine ⟨Equiv.swap 0 1, Facet.comp _ fun l h1 h2 h3' => ?_⟩
      have e2 : Equiv.swap (0 : Fin 7) 1 2 = 2 := by decide
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, e2] at h1 h2 h3' ⊢
      have h4 := neg_of_mul_neg_right (h3 l (hbig l h2 h1 h3')) h
      have h5 : D x 1 0 2 l = -D x 0 1 2 l := by simp only [D, det4_eq]; ring
      linarith
  obtain ⟨k, π, hπ, hk⟩ := check_sound cert cert_ok (hG.comp e) (by simpa using he)
  refine ⟨k, (x ∘ e) ∘ π, (hx.comp e.injective).comp hπ, ?_, hk⟩
  rw [← hxV, ← Finset.image_image, ← Finset.image_image,
    Finset.image_univ_of_surjective ((Finite.injective_iff_surjective).mp hπ),
    Finset.image_univ_of_surjective e.surjective]

end Simplicial

end
