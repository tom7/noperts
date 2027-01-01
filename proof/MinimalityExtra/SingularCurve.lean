module

public import MinimalityExtra.SingularNoperts
public import MinimalityExtra.CurveSelection
public import Rupert.Similarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A nopert is isolated if and only if it cannot be deformed through noperts

`p` is isolated if every nopert close to it is similar to it. If `p` is not isolated, the noperts that are not similar
to `p` have `p` in their closure. They form a semialgebraic set, so by curve selection a continuous curve goes from `p`
into it. Conversely, let `γ` be a path of noperts that begins at an isolated nopert `p`. The noperts close to `p` have
only finitely many shapes (one for each order of the points). Near each time at which the shape is that of `p`, the
shape is continuous and has finitely many values, so it is constant. So the shape is that of `p` all the time.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Set

namespace MinimalityExtra

namespace SingularNoperts

variable {n : ℕ}

/-! ## The path -/

/-- The noperts that are not similar to `p`. -/
def Other (p q : Fin n → ℝ³) : Prop := SpansNopert q ∧ ∀ σ : Equiv.Perm (Fin n), ¬ Similar q (p ∘ σ)

theorem dfn_other {S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop} (hS : TameFamily S) (p : Fin n → ℝ³) : Dfn S (Other p) := by
  have h : PolyPts fun q : Fin n → ℝ³ => q := fun _ _ => .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact .and hS (dfn_isNopert hS h) (.all_fin hS fun σ => .not hS (dfn_similar hS h fun _ _ => .const _))

theorem mem_closure_other {p : Fin n → ℝ³} (hp : SpansNopert p) (h : ¬ IsIsolatedNopert p) :
    p ∈ closure {q | Other p q} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hc
  push Not at hc
  refine h ⟨hp, ε, hε, fun q hq hqp => ?_⟩
  by_contra hs
  push Not at hs
  exact absurd ((dist_pi_lt_iff hε).2 hqp) (not_lt.2 (dist_comm p q ▸ hc q ⟨hq, hs⟩))

theorem exists_path {p : Fin n → ℝ³} (hp : SpansNopert p) (h : ¬ IsIsolatedNopert p) :
    ∃ γ : ℝ → Fin n → ℝ³, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ ∀ t ∈ Ioc (0 : ℝ) 1, Other p (γ t) :=
  Dfn.exists_curve oMinimal_isSemialgebraic (dfn_other tameFamily_isSemialgebraic p) (mem_closure_other hp h)

/-! ## Similarities of the space -/

/-- If `u` spans the space and `v` has the same inner products, a linear isometry takes `u` to `v`. -/
theorem exists_linearIsometryEquiv {u v : Fin n → ℝ³} (hu : Submodule.span ℝ (range u) = ⊤)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) : ∃ L : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ i, L (u i) = v i := by
  let U := Fintype.linearCombination ℝ u
  let V := Fintype.linearCombination ℝ v
  have hn : ∀ c, ‖V c‖ = ‖U c‖ := by
    intro c
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [U, V, Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨R, hR⟩ := U.exists_rightInverse_of_surjective (by rw [Fintype.range_linearCombination, hu])
  have hR : ∀ x, U (R x) = x := fun x => LinearMap.congr_fun hR x
  let L : ℝ³ →ₗᵢ[ℝ] ℝ³ := ⟨V ∘ₗ R, fun x => by rw [LinearMap.comp_apply, hn, hR]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective L (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective),
    fun i => ?_⟩
  have h1 : ∀ c, V (R (U c)) = V c := fun c => by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hR, sub_self, norm_zero]
  have hU : U (Pi.single i 1) = u i := by simp [U, Fintype.linearCombination_apply_single]
  have hV : V (Pi.single i 1) = v i := by simp [V, Fintype.linearCombination_apply_single]
  change V (R (u i)) = v i
  rw [← hU, h1, hV]

/-- A similarity between spanning sets of points extends to the space. -/
theorem exists_extension {p q : Fin n → ℝ³} (hp : SpansNopert p) (h : Similar q p) :
    ∃ (a : ℝ³) (r : ℝ) (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³), 0 < r ∧ ∀ i, q i = a + r • L (p i) := by
  obtain ⟨r, hr, h⟩ := similar_iff_exists_pos_dist_eq.1 h
  have hne : (range p).Nonempty := convexHull_nonempty_iff.1 (hp.interior_nonempty.mono interior_subset)
  obtain ⟨_, ⟨o, rfl⟩⟩ := hne
  have hspan : Submodule.span ℝ (range fun i => p i - p o) = ⊤ := by
    have h1 := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℝ³ ℝ³ ⟨p o, mem_range_self o⟩).1
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hp.interior_nonempty)
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ p o] at h1
    exact h1
  have hd : ∀ i j, ‖r⁻¹ • (q i - q o) - r⁻¹ • (q j - q o)‖ = ‖(p i - p o) - (p j - p o)‖ := by
    intro i j
    rw [← smul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, norm_smul, ← dist_eq_norm, ← dist_eq_norm, h,
      norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne']
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv (v := fun i => r⁻¹ • (q i - q o)) hspan fun i j => by
    have h0 : ∀ i, ‖r⁻¹ • (q i - q o)‖ = ‖p i - p o‖ := fun i => by simpa using hd i o
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, hd, h0, h0]
  refine ⟨q o - r • L (p o), r, L, hr, fun i => ?_⟩
  have h1 : r • (L (p i) - L (p o)) = q i - q o := by rw [← map_sub, hL, smul_inv_smul₀ hr.ne']
  rw [smul_sub] at h1
  rw [sub_add_eq_add_sub, add_sub_assoc, h1, add_sub_cancel]

theorem exists_orthogonal_matrix (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    ∃ M ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ x, M.toEuclideanLin x = L x := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm L.toLinearEquiv.toLinearMap
  have hM : ∀ x, M.toEuclideanLin x = L x := fun x =>
    LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply L.toLinearEquiv.toLinearMap) x
  refine ⟨M, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, hM⟩
  have he : ∀ i k, L (EuclideanSpace.single i 1) k = M k i := fun i k => by
    rw [← hM]
    simp [Matrix.toLpLin_apply]
  ext i j
  have h := L.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply] at h
  have h1 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = if i = j then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  rw [h1] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he, he, Matrix.transpose_apply, mul_comm]
  rfl

theorem spansNopert_of_image {q : Fin n → ℝ³} (hq : SpansNopert q) {q' : Fin n → ℝ³} {a : ℝ³} {r : ℝ} (hr : 0 < r)
    {L : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (h : ∀ i, q i = a + r • L (q' i)) : SpansNopert q' := by
  rw [spansNopert_iff] at hq ⊢
  refine ⟨fun hc => hq.1 ?_, fun hR => hq.2 ?_⟩
  · rw [coplanar_iff_finrank_le_two] at hc ⊢
    have h1 : vectorSpan ℝ (range q) ≤ (vectorSpan ℝ (range q')).map (r • L.toLinearEquiv.toLinearMap) := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      refine ⟨q' i - q' j, vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self j), ?_⟩
      simp [h, smul_sub]
    exact ((Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)).trans hc
  · obtain ⟨M, hM, hML⟩ := exists_orthogonal_matrix L
    have hM := Noperts.isRupert_image_similarity a r hr M hM _ hR
    rw [Finset.image_image] at hM
    convert hM using 2
    funext i
    rw [h i, Function.comp_apply, hML]

/-! ## The shape along a path -/

theorem continuousAt_shape {p : Fin n → ℝ³} (hp : SpansNopert p) : ContinuousAt shape p := by
  have h : ∀ i j, Continuous fun p : Fin n → ℝ³ => sq p i j := fun i j => by unfold sq; fun_prop
  refine continuousAt_pi.2 fun a => (h _ _).continuousAt.div ?_ (total_pos hp).ne'
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h i j).continuousAt

/-- Near a nopert `q₀` similar to the isolated nopert `p`, the noperts have only finitely many shapes. -/
theorem eventually_shape_mem {p q₀ : Fin n → ℝ³} (hp : IsIsolatedNopert p) (h : Similar q₀ p) :
    ∀ᶠ q in 𝓝 q₀, SpansNopert q → shape q ∈ range fun σ : Equiv.Perm (Fin n) => shape (p ∘ σ) := by
  obtain ⟨hp, ε, hε, hi⟩ := hp
  obtain ⟨a, r, L, hr, hL⟩ := exists_extension hp h
  filter_upwards [Metric.ball_mem_nhds q₀ (mul_pos hr hε)] with q hq hqn
  let q' : Fin n → ℝ³ := fun i => L.symm (r⁻¹ • (q i - a))
  have h1 : ∀ i, q i = a + r • L (q' i) := fun i => by simp [q', smul_inv_smul₀ hr.ne']
  have h2 : ∀ x y : ℝ³, dist (a + r • L x) (a + r • L y) = r * dist x y := fun x y => by
    rw [dist_add_left, dist_smul₀, L.dist_map, Real.norm_of_nonneg hr.le]
  obtain ⟨σ, hσ⟩ := hi q' (spansNopert_of_image hqn hr h1) fun i => by
    have h3 := (dist_le_pi_dist q q₀ i).trans_lt hq
    rw [h1, hL, h2] at h3
    exact lt_of_mul_lt_mul_left h3 hr.le
  have h4 : Similar q q' := similar_iff_exists_pos_dist_eq.2 ⟨r, hr, fun i j => by rw [h1, h1 j, h2]⟩
  exact ⟨σ, (shape_eq_of_similar (h4.trans hσ)).symm⟩

theorem shape_const {p : Fin n → ℝ³} (hp : IsIsolatedNopert p) {γ : ℝ → Fin n → ℝ³} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 = p) (hn : ∀ t ∈ Icc (0 : ℝ) 1, SpansNopert (γ t)) : Icc (0 : ℝ) 1 ⊆ {t | shape (γ t) = shape p} := by
  have hc : ContinuousOn (fun t => shape (γ t)) (Icc 0 1) := fun t ht =>
    (continuousAt_shape (hn t ht)).comp_continuousWithinAt (hγ t ht)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp [h0]) ?_
  · rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := shape p))
  · rintro t ⟨ht, ht1⟩
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝[>] t :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT ht1.2) fun s hs => ⟨ht1.1.trans hs.1.le, hs.2⟩
    have hle : 𝓝[>] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_le_of_mem hI
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht1.1, ht1.2.le⟩
    have h1 := ((hγ t htI).mono_left hle).eventually (eventually_shape_mem hp
      (similar_of_shape_eq (total_pos (hn t htI)) (total_pos hp.1) ht))
    have hK : ((range fun σ : Equiv.Perm (Fin n) => shape (p ∘ σ)) \ {shape p})ᶜ ∈ 𝓝 (shape (γ t)) :=
      ((finite_range _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 ht
    filter_upwards [h1, ((hc t htI).mono_left hle).eventually hK, hI] with s hs hs' hsI
    by_contra hne
    exact hs' ⟨hs (hn s hsI), hne⟩

/-- A path of noperts that begins at an isolated nopert consists of noperts similar to it. -/
theorem similar_of_path {p : Fin n → ℝ³} (hp : IsIsolatedNopert p) {γ : ℝ → Fin n → ℝ³} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 = p) (hn : ∀ t ∈ Icc (0 : ℝ) 1, SpansNopert (γ t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Similar (γ t) p :=
  similar_of_shape_eq (total_pos (hn t ht)) (total_pos hp.1) (shape_const hp hγ h0 hn ht)

theorem spansNopert_path {p : Fin n → ℝ³} (hp : SpansNopert p) {γ : ℝ → Fin n → ℝ³} (h0 : γ 0 = p)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, Other p (γ t)) : ∀ t ∈ Icc (0 : ℝ) 1, SpansNopert (γ t) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h1
  · rwa [h0]
  · exact (h t ⟨h1, ht.2⟩).1

end SingularNoperts

open SingularNoperts

theorem nonIsolatedNopertsCanBeDeformed : NonIsolatedNopertsCanBeDeformed := fun n p hp => by
  refine ⟨exists_path hp, ?_⟩
  rintro ⟨γ, hγ, h0, h⟩ hi
  exact (h 1 ⟨one_pos, le_rfl⟩).2 1 (similar_of_path hi hγ h0 (spansNopert_path hp h0 h) ⟨zero_le_one, le_rfl⟩)

theorem isolatedIffNoDeformation : IsolatedIffNoDeformation := fun n p hp => by
  refine ⟨fun hi γ hγ h0 hn => similar_of_path hi hγ h0 hn ⟨zero_le_one, le_rfl⟩, fun h => ?_⟩
  by_contra hi
  obtain ⟨γ, hγ, h0, h1⟩ := exists_path hp hi
  exact (h1 1 ⟨one_pos, le_rfl⟩).2 1 (h γ hγ h0 (spansNopert_path hp h0 h1))

end MinimalityExtra
