module

public import MinimalityExtra
public import MinimalityExtra.FlatRupert
public import MinimalityExtra.NearNonSimplicial
public import MinimalityExtra.RupertStable
public import MinimalityExtra.LocallyRupert
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.Simplicial.Nopert
public import Nopert

/-!
# The noperts with `n` vertices form a compact family

A limit of noperts of the diameter `1` is a solid (`limitOfNopertsIsSolid`) and is not Rupert, because a passage has a
positive clearance and so survives small changes of the points (`isOpen_isRupert`). With seven points, each member of the
compact family is in convex position (`nearNonSimplicialLocallyRupert`). The distance of a point from the hull of the
others is bounded below near each member, and so on the whole family. In the same way, at most three points are close to
a supporting plane, because the faces are triangles.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology Pointwise
open Filter Finset

namespace MinimalityExtra

namespace CompactFamily

/-- Being Rupert is an open condition on the points. -/
theorem isOpen_isRupert (n : ℕ) : IsOpen {v : Fin n → ℝ³ | IsRupert (univ.image v)} := by
  rw [Metric.isOpen_iff]
  intro w hw
  obtain ⟨δ, hδ, hc⟩ := RupertStab.exists_clearance hw
  refine ⟨δ / 3, by positivity, fun v hv => RupertStab.clearanceStable (ε₁ := δ / 3) (ε₂ := δ / 3) hc ?_ ?_ (by linarith)⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact ⟨w i, subset_convexHull ℝ _ (by simp), (dist_le_pi_dist v w i).trans (le_of_lt hv)⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact ⟨v i, subset_convexHull ℝ _ (by simp),
      ((dist_comm _ _).trans_le (dist_le_pi_dist v w i)).trans (le_of_lt hv)⟩

/-- The diameter of finitely many points is a distance of two of them. -/
theorem exists_dist_eq_diam {n : ℕ} [NeZero n] (v : Fin n → ℝ³) :
    ∃ i j, dist (v i) (v j) = Metric.diam (Set.range v) := by
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin n × Fin n)) (fun p => dist (v p.1) (v p.2))
    ⟨(0, 0), mem_univ _⟩
  refine ⟨p.1, p.2, le_antisymm (Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩) ?_⟩
  refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact hp (i, j) (mem_univ _)

theorem dist_le_diam {n : ℕ} (v : Fin n → ℝ³) (i j : Fin n) : dist (v i) (v j) ≤ Metric.diam (Set.range v) :=
  Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The diameter `1` is preserved in a limit. -/
theorem diam_limit {n : ℕ} [NeZero n] {v : ℕ → Fin n → ℝ³} {w : Fin n → ℝ³}
    (hv : ∀ k, Metric.diam (Set.range (v k)) = 1) (hlim : Tendsto v atTop (𝓝 w)) :
    Metric.diam (Set.range w) = 1 := by
  have hd : ∀ i j, Tendsto (fun k => dist (v k i) (v k j)) atTop (𝓝 (dist (w i) (w j))) := fun i j =>
    ((tendsto_pi_nhds.1 hlim) i).dist ((tendsto_pi_nhds.1 hlim) j)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact le_of_tendsto' (hd i j) fun k => (dist_le_diam (v k) i j).trans_eq (hv k)
  · by_contra! h
    have h1 : ∀ᶠ k in atTop, ∀ i j, dist (v k i) (v k j) < 1 := by
      rw [eventually_all]; intro i
      rw [eventually_all]; intro j
      exact (hd i j).eventually_lt_const ((dist_le_diam w i j).trans_lt h)
    obtain ⟨k, hk⟩ := h1.exists
    obtain ⟨i, j, hij⟩ := exists_dist_eq_diam (v k)
    exact absurd (hij.trans (hv k)) (hk i j).ne

theorem isClosed_nopertsOfDiameterOne (n : ℕ) [NeZero n] : IsClosed (nopertsOfDiameterOne n) := by
  refine IsSeqClosed.isClosed fun v w hv hlim => ?_
  have hd := diam_limit (fun k => (hv k).2.1) hlim
  refine ⟨?_, hd, (isNopert_iff _).2 ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique ((tendsto_pi_nhds.1 hlim) 0) (by simp [fun k => (hv k).1])
  · rw [coe_image, coe_univ, Set.image_univ]
    obtain ⟨i, j, hij⟩ := exists_dist_eq_diam w
    refine limitOfNopertsIsSolid n v w (fun k => (hv k).2.2) hlim i j fun h => ?_
    rw [h, dist_self, hd] at hij
    exact zero_ne_one hij
  · exact (isOpen_isRupert n).isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun k => (hv k).2.2.2)

end CompactFamily

open CompactFamily in
theorem nopertsAreCompact : NopertsAreCompact := by
  intro n _
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_nopertsOfDiameterOne n)
    ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun v hv => ?_)
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  have := dist_le_diam v i 0
  rwa [hv.1, hv.2.1] at this

namespace CompactFamily

/-- A lower bound that holds near each point of a compact set holds on the whole set. -/
theorem exists_uniform {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {P : ℝ → X → Prop}
    (hP : ∀ d e x, d ≤ e → P e x → P d x) (h : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, P d y) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, P d x := by
  refine hK.induction_on (p := fun s => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, P d x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨d, hd, h⟩
    exact ⟨d, hd, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨d, hd, h⟩ ⟨e, he, h'⟩
    refine ⟨min d e, lt_min hd he, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact hP _ _ x (min_le_left _ _) (h x hx)
    · exact hP _ _ x (min_le_right _ _) (h' x hx)
  · intro x hx
    obtain ⟨d, hd, hn⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hn, d, hd, fun y hy => hy⟩

/-- Near points in convex position, the distance of a point from the hull of the others has a positive lower bound. -/
theorem exists_gap_near {n : ℕ} [NeZero n] {w : Fin n → ℝ³} (hw : ConvexIndependent ℝ w) :
    ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Metric.ball w d, ∀ i, ∀ p ∈ convexHull ℝ (v '' {i}ᶜ), d ≤ dist (v i) p := by
  have h1 : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ convexHull ℝ (w '' {i}ᶜ), c ≤ dist (w i) q := by
    intro i
    have hi : w i ∉ convexHull ℝ (w '' {i}ᶜ) := by
      have := convexIndependent_iff_notMem_convexHull_sdiff.1 hw i Set.univ
      rwa [← Set.compl_eq_univ_sdiff] at this
    obtain ⟨c, hc, h⟩ := Metric.isOpen_iff.1
      ((Set.toFinite (w '' {i}ᶜ)).isCompact_convexHull (𝕜 := ℝ)).isClosed.isOpen_compl _ hi
    exact ⟨c, hc, fun q hq => not_lt.1 fun hlt => h (Metric.mem_ball'.2 hlt) hq⟩
  choose c hc h using h1
  obtain ⟨m, -, hm⟩ := exists_min_image univ c ⟨0, mem_univ _⟩
  refine ⟨c m / 4, by linarith [hc m], fun v hv i p hp => ?_⟩
  have hvw : ∀ j, dist (v j) (w j) ≤ c m / 4 := fun j => (dist_le_pi_dist v w j).trans (le_of_lt hv)
  obtain ⟨q, hq, hpq⟩ := RupertStab.hull_close (convex_convexHull ℝ (w '' {i}ᶜ)) (ε := c m / 4) (V := v '' {i}ᶜ)
    (by rintro _ ⟨j, hj, rfl⟩; exact ⟨w j, subset_convexHull ℝ _ ⟨j, hj, rfl⟩, hvw j⟩) p hp
  have h2 := h i q hq
  have h3 := hm i (mem_univ _)
  have h4 := dist_triangle4 (w i) (v i) p q
  have h5 := hvw i
  rw [dist_comm] at h5
  linarith [hc m]

/-- Being Rupert is invariant under scaling. -/
theorem isRupert_image_smul {t : ℝ} (ht : t ≠ 0) {V : Finset ℝ³} (h : IsRupert V) :
    IsRupert (V.image fun x => t • x) := by
  obtain ⟨R, hR, o, O, hO, hs⟩ := h
  refine ⟨R, hR, t • o, O, hO, ?_⟩
  have hD : convexHull ℝ ((V.image fun x => t • x : Finset ℝ³) : Set ℝ³) = t • convexHull ℝ (V : Set ℝ³) := by
    rw [← convexHull_smul, coe_image]; rfl
  have hO' : {y | ∃ p ∈ t • convexHull ℝ (V : Set ℝ³), proj_xy (O.toEuclideanLin p) = y} =
      t • {y | ∃ p ∈ convexHull ℝ (V : Set ℝ³), proj_xy (O.toEuclideanLin p) = y} := by
    change RupertStab.gL O '' (t • convexHull ℝ (V : Set ℝ³)) = t • (RupertStab.gL O '' convexHull ℝ (V : Set ℝ³))
    exact Set.image_smul_comm _ _ _ (map_smul (RupertStab.gL O) t)
  simp only [hD]
  rw [hO', interior_smul₀ ht]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨_, hs ⟨p, hp, rfl⟩, ?_⟩
  change t • (o + RupertStab.gL R p) = t • o + RupertStab.gL R (t • p)
  rw [map_smul, smul_add]

/-- A nopert, moved and scaled to the first point `0` and the diameter `1`, is in the family. -/
theorem normalized_mem {n : ℕ} [NeZero n] {v : Fin n → ℝ³} (hs : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (hr : ¬ IsRupert (univ.image v)) (hD : 0 < Metric.diam (Set.range v)) :
    (fun i => (Metric.diam (Set.range v))⁻¹ • (-v 0 + v i)) ∈ nopertsOfDiameterOne n := by
  have hD' := inv_ne_zero hD.ne'
  have hrange : Set.range (fun i => (Metric.diam (Set.range v))⁻¹ • (-v 0 + v i)) =
      (Metric.diam (Set.range v))⁻¹ • (-v 0 +ᵥ Set.range v) := by
    ext x; simp [Set.mem_smul_set, Set.mem_vadd_set]
  refine ⟨by simp, ?_, (isNopert_iff _).2 ⟨?_, fun h => hr ?_⟩⟩
  · rw [hrange, diam_smul₀, diam_vadd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD), inv_mul_cancel₀ hD.ne']
  · rw [coe_image, coe_univ, Set.image_univ, hrange, convexHull_smul, convexHull_vadd, interior_smul₀ hD', interior_vadd]
    exact (hs.vadd_set).smul_set
  · refine Minimality.isRupert_of_isRupert_image_add (-v 0) _ ?_
    have h1 := isRupert_image_smul hD.ne' h
    rw [image_image] at h1 ⊢
    convert h1 using 2
    funext i
    simp [smul_smul, hD.ne']

/-- Seven points that span a nopert are in convex position. -/
theorem convexIndependent_of_nopert {v : Fin 7 → ℝ³} (hs : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (hr : ¬ IsRupert (univ.image v)) : ConvexIndependent ℝ v := by
  by_contra h
  obtain ⟨ε, hε, hw⟩ := nearNonSimplicialLocallyRupert v hs (Or.inl h)
  exact hr (hw v (by simpa using hε)).isRupert

/-- Four vertices of a nopert with seven vertices are not all in one supporting plane. -/
theorem exists_inner_pos {v : Fin 7 → ℝ³} (hs : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (hr : ¬ IsRupert (univ.image v)) {n : ℝ³} (hn : n ≠ 0) {A : Finset (Fin 7)} (hA : 4 ≤ A.card) :
    ∃ i ∈ A, ∃ j, 0 < ⟪n, v j - v i⟫ := by
  by_contra! h
  have hinj := (convexIndependent_of_nopert hs hr).injective
  have hs' : (interior (convexHull ℝ ((univ.image v : Finset ℝ³) : Set ℝ³))).Nonempty := by
    rwa [coe_image, coe_univ, Set.image_univ]
  have hl : ¬ IsLocallyRupert (univ.image v) := fun h => hr h.isRupert
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 (by omega)
  have hle : ∀ j, ⟪n, v j⟫ ≤ ⟪n, v a⟫ := fun j => by
    have := h a ha j
    rw [inner_sub_right] at this
    linarith
  have hsub : A.image v ⊆ (univ.image v).filter fun x => ⟪n, x⟫ = ⟪n, v a⟫ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), le_antisymm (hle i) ?_⟩
    have := h i hi a
    rw [inner_sub_right] at this
    linarith
  have h3 := Simplicial.facet_card_le_three (univ.image v) ((univ.image v).filter fun x => ⟪n, x⟫ = ⟪n, v a⟫)
    ⟨(not_coplanar_iff_interior_convexHull_nonempty _).2 hs', hl⟩
    (fun face hf => anySevenVertexNopertIsSimplicial _ (card_image_le.trans (by simp)) hs' hr face hf)
    (by rw [card_image_of_injective _ hinj]; simp)
    ((filter_subset _ _).ssubset_of_ne fun he => hn (Robust.eq_zero_of_inner_const hs (c := ⟪n, v a⟫) fun i => by
      have h1 : v i ∈ univ.image v := mem_image_of_mem _ (mem_univ _)
      rw [← he] at h1
      exact (mem_filter.1 h1).2))
    ⟨(innerₛₗ ℝ n).toAffineMap - AffineMap.const ℝ ℝ³ ⟪n, v a⟫,
      fun x hx => by simpa [sub_eq_zero] using (mem_filter.1 hx).2,
      fun x hx hxF => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hx
        have : ⟪n, v j⟫ ≠ ⟪n, v a⟫ := fun e => hxF (mem_filter.2 ⟨hx, e⟩)
        simpa using lt_of_le_of_ne (hle j) this⟩
  have h4 := card_le_card hsub
  rw [card_image_of_injective _ hinj] at h4
  omega

/-- For four given indices, `exists_inner_pos` holds with a common positive bound for all noperts of the diameter `1`. -/
theorem exists_face_gap {A : Finset (Fin 7)} (hA : 4 ≤ A.card) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ nopertsOfDiameterOne 7 ×ˢ Metric.sphere (0 : ℝ³) 1,
      ∃ i ∈ A, ∃ j, d ≤ ⟪x.2, x.1 j - x.1 i⟫ := by
  refine exists_uniform ((nopertsAreCompact 7).prod (isCompact_sphere 0 1))
    (P := fun d x => ∃ i ∈ A, ∃ j, d ≤ ⟪x.2, x.1 j - x.1 i⟫)
    (fun d e x hde ⟨i, hi, j, h⟩ => ⟨i, hi, j, hde.trans h⟩) ?_
  rintro ⟨v, n⟩ ⟨hv, hn⟩
  have hs := hv.2.2.interior_nonempty
  rw [coe_image, coe_univ, Set.image_univ] at hs
  obtain ⟨i, hi, j, h⟩ := exists_inner_pos hs hv.2.2.2 (Metric.ne_of_mem_sphere hn one_ne_zero) hA
  have hc : Continuous fun x : (Fin 7 → ℝ³) × ℝ³ => ⟪x.2, x.1 j - x.1 i⟫ := by fun_prop
  exact ⟨_, half_pos h, (hc.continuousAt.eventually (lt_mem_nhds (half_lt_self h))).mono
    fun x hx => ⟨i, hi, j, le_of_lt hx⟩⟩

end CompactFamily

open CompactFamily

theorem sevenVertexNopertVerticesStayApart : SevenVertexNopertVerticesStayApart := by
  have key : ∃ d : ℝ, 0 < d ∧ ∀ v ∈ nopertsOfDiameterOne 7, ∀ i, ∀ p ∈ convexHull ℝ (v '' {i}ᶜ), d ≤ dist (v i) p := by
    refine exists_uniform (nopertsAreCompact 7) (P := fun d v => ∀ i, ∀ p ∈ convexHull ℝ (v '' {i}ᶜ), d ≤ dist (v i) p)
      (fun d e v hde h i p hp => hde.trans (h i p hp)) fun w hw => ?_
    have hs := hw.2.2.interior_nonempty
    rw [coe_image, coe_univ, Set.image_univ] at hs
    obtain ⟨d, hd, h⟩ := exists_gap_near (convexIndependent_of_nopert hs hw.2.2.2)
    exact ⟨d, hd, eventually_of_mem (Metric.ball_mem_nhds w hd) h⟩
  obtain ⟨d, hd, h⟩ := key
  refine ⟨d, hd, fun v hN i p hp => ?_⟩
  have hs := hN.interior_nonempty
  rw [coe_image, coe_univ, Set.image_univ] at hs
  have hr := hN.2
  rcases (Metric.diam_nonneg (s := Set.range v)).eq_or_lt with h0 | hD
  · rw [← h0, mul_zero]; exact dist_nonneg
  have h1 := h _ (normalized_mem hs hr hD) i ((Metric.diam (Set.range v))⁻¹ • (-v 0 + p)) (by
    have e : (fun i => (Metric.diam (Set.range v))⁻¹ • (-v 0 + v i)) '' {i}ᶜ =
        (Metric.diam (Set.range v))⁻¹ • (-v 0 +ᵥ v '' {i}ᶜ) := by
      ext x; simp [Set.mem_smul_set, Set.mem_vadd_set]
    rw [e, convexHull_smul, convexHull_vadd]
    exact Set.smul_mem_smul_set (Set.vadd_mem_vadd_set hp))
  rw [dist_smul₀, dist_add_left, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD), ← div_eq_inv_mul, le_div_iff₀ hD] at h1
  exact h1

theorem sevenVertexNopertFacesStayApart : SevenVertexNopertFacesStayApart := by
  have hex : ∀ A : Finset (Fin 7), ∃ d : ℝ, 0 < d ∧ (4 ≤ A.card →
      ∀ x ∈ nopertsOfDiameterOne 7 ×ˢ Metric.sphere (0 : ℝ³) 1, ∃ i ∈ A, ∃ j, d ≤ ⟪x.2, x.1 j - x.1 i⟫) := by
    intro A
    by_cases hA : 4 ≤ A.card
    · obtain ⟨d, hd, h⟩ := exists_face_gap hA
      exact ⟨d, hd, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hA⟩
  choose d hd h using hex
  obtain ⟨B, -, hB⟩ := exists_min_image univ d ⟨∅, mem_univ _⟩
  refine ⟨d B, hd B, fun v hN n b hn hb => ?_⟩
  have hs := hN.interior_nonempty
  rw [coe_image, coe_univ, Set.image_univ] at hs
  have hr := hN.2
  by_contra! hc
  obtain ⟨p, -, q, -, hpq⟩ : ∃ p ∈ (univ : Finset (Fin 7)), ∃ q ∈ (univ : Finset (Fin 7)), p ≠ q :=
    ⟨0, mem_univ _, 1, mem_univ _, by decide⟩
  have hD : 0 < Metric.diam (Set.range v) :=
    (dist_pos.2 ((convexIndependent_of_nopert hs hr).injective.ne hpq)).trans_le (dist_le_diam v p q)
  obtain ⟨i, hi, j, hij⟩ := h _ hc ⟨_, n⟩ ⟨normalized_mem hs hr hD, by simpa using hn⟩
  have hmin := (hB (univ.filter fun i => b - d B * Metric.diam (Set.range v) < ⟪n, v i⟫) (mem_univ _)).trans hij
  simp only [← smul_sub, add_sub_add_left_eq_sub, real_inner_smul_right, inner_sub_right] at hmin
  rw [← div_eq_inv_mul, le_div_iff₀ hD] at hmin
  linarith [(mem_filter.1 hi).2, hb j]

end MinimalityExtra
