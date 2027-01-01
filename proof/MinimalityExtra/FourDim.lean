module

public import MinimalityExtra
public import MinimalityExtra.SectionShadow
public import MinimalityExtra.RupertStable
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Rupert by way of a fourth dimension, and as a condition on distances

These theorems are about ordinary solids in three dimensions. The fourth dimension is only a tool: it holds one more number for each vertex. They are not about
solids in `ℝ⁴` ("Nyperts"); for those see `Nopert4D` and `NopertND`. Only the projection `NopertND.proj` is taken from there.

Proofs of `RupertIffSomeLiftMovesInside`, `RupertIffInteriorPointsMatchDistances` and `AffineMapWithTwoSquaresIsRupert`.

- `exists_isometry_of_dist_eq`: Two families with the same distances differ by an isometry.
- `not_isometry_into_interior`: No isometry moves a solid into its own interior.
- `isRupert_of_isometry_four`: The main direction, from an isometry of `ℝ⁴`.
- `exists_match_of_isRupert`: The interior points and the two numbers of a passage.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

open Minimality

namespace FourDim

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- Two families of points with the same distances differ by an isometry. -/
theorem exists_isometry_of_dist_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a b : ι → E) (h : ∀ i j, dist (a i) (a j) = dist (b i) (b j)) :
    ∃ g : E → E, Isometry g ∧ ∀ i, g (a i) = b i := by
  rcases isEmpty_or_nonempty ι with hi | ⟨⟨o⟩⟩
  · exact ⟨id, isometry_id, fun i => (hi.false i).elim⟩
  set a' : ι → E := fun i => a i - a o with ha'
  set b' : ι → E := fun i => b i - b o with hb'
  have hin : ∀ i j, ⟪a' i, a' j⟫ = ⟪b' i, b' j⟫ := by
    intro i j
    have e : ∀ x y : E, ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := fun x y => by
      rw [norm_sub_sq_real]; ring
    rw [e, e]
    simp only [ha', hb', sub_sub_sub_cancel_right, ← dist_eq_norm, h]
  set A := Finsupp.linearCombination ℝ a'
  set B := Finsupp.linearCombination ℝ b'
  have hAB : ∀ c, ‖B c‖ = ‖A c‖ := by
    intro c
    have : ⟪B c, B c⟫ = ⟪A c, A c⟫ := by
      simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hin]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hAB, hc, norm_zero]
  let L : LinearMap.range A →ₗ[ℝ] E :=
    (LinearMap.ker A).liftQ B hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ c, L ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    intro c
    have : A.quotKerEquivRange.symm ⟨A c, LinearMap.mem_range_self A c⟩ = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (A.quotKerEquivRange_apply_mk c).symm
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.liftQ_apply]
  let Li : LinearMap.range A →ₗᵢ[ℝ] E := ⟨L, by
    rintro ⟨_, c, rfl⟩
    rw [hL, hAB]
    rfl⟩
  set M := Li.extend
  refine ⟨fun v => M (v - a o) + b o, Isometry.of_dist_eq fun v w => ?_, fun i => ?_⟩
  · rw [dist_add_right, M.isometry.dist_eq, dist_sub_right]
  · have h1 : A (Finsupp.single i 1) = a' i := by simp [A]
    have h2 : B (Finsupp.single i 1) = b' i := by simp [B]
    have h3 := Li.extend_apply ⟨A (Finsupp.single i 1), LinearMap.mem_range_self A _⟩
    have h4 : M (a' i) = b' i := by
      rw [← h1, ← h2, ← hL]
      exact h3
    change M (a' i) + b o = b i
    rw [h4]
    exact sub_add_cancel _ _

/-- No isometry moves a solid into its own interior: the longest segment would have to fit inside. -/
theorem not_isometry_into_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (f : E → E) (hf : Isometry f)
    (h : ∀ x ∈ K, f x ∈ interior K) : False := by
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmax⟩ := (hK.prod hK).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn (s := K ×ˢ K))
  have hle : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ dist p q := fun x hx y hy =>
    hmax (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)
  have hfp := interior_subset (h p hp)
  have hfq := h q hq
  have hpq : p ≠ q := by
    rintro rfl
    have hsub : interior K ⊆ interior {f p} := by
      refine interior_mono fun z hz => ?_
      have := hle z hz _ hfp
      rw [dist_self] at this
      exact dist_le_zero.mp this
    rw [interior_singleton] at hsub
    exact hsub hfq
  have hd : f q - f p ≠ 0 := sub_ne_zero.mpr fun e => hpq (hf.injective e).symm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hfq
  have hn : 0 < ‖f q - f p‖ := norm_pos_iff.mpr hd
  set t : ℝ := r / 2 / ‖f q - f p‖ with ht
  have ht0 : 0 < t := div_pos (by linarith) hn
  have hz : f q + t • (f q - f p) ∈ K := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ht,
      div_mul_cancel₀ _ hn.ne']
    linarith
  have h1 := hle _ hfp _ hz
  have h2 : dist (f p) (f q + t • (f q - f p)) = (1 + t) * dist p q := by
    rw [← hf.dist_eq p q, dist_comm, dist_comm (f p), dist_eq_norm, dist_eq_norm,
      show f q + t • (f q - f p) - f p = (1 + t) • (f q - f p) by module, norm_smul,
      Real.norm_of_nonneg (by linarith)]
  rw [h2] at h1
  have : 0 < dist p q := dist_pos.mpr hpq
  nlinarith

/-- The point of `ℝ⁴` over `x` with the height `k`. -/
def lift (x : ℝ³) (k : ℝ) : ℝ⁴ := !₂[x 0, x 1, x 2, k]

/-- The first three coordinates. -/
def base (v : ℝ⁴) : ℝ³ := (NopertND.proj v : ℝ³)

/-- The fourth direction. -/
def up : ℝ⁴ := !₂[0, 0, 0, 1]

theorem base_apply0 (v : ℝ⁴) : base v 0 = v 0 := rfl
theorem base_apply1 (v : ℝ⁴) : base v 1 = v 1 := rfl
theorem base_apply2 (v : ℝ⁴) : base v 2 = v 2 := rfl

theorem base_add (v w : ℝ⁴) : base (v + w) = base v + base w := (NopertND.proj (n := 4)).map_add v w
theorem base_smul (c : ℝ) (v : ℝ⁴) : base (c • v) = c • base v := (NopertND.proj (n := 4)).map_smul c v

theorem inner_four (v w : ℝ⁴) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

theorem inner_three (v w : ℝ³) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem inner_lift_zero (x : ℝ³) (v : ℝ⁴) : ⟪lift x 0, v⟫ = ⟪x, base v⟫ := by
  rw [inner_four, inner_three, base_apply0, base_apply1, base_apply2]
  simp [lift]

theorem inner_up (v : ℝ⁴) : ⟪v, up⟫ = v 3 := by
  rw [inner_four]; simp [up]

theorem norm_sq_base (v : ℝ⁴) : ‖v‖ ^ 2 = ‖base v‖ ^ 2 + (v 3) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_four, inner_three,
    base_apply0, base_apply1, base_apply2]
  ring

theorem lift_eq (x : ℝ³) (k : ℝ) : lift x k = lift x 0 + k • up := by
  ext i; fin_cases i <;> simp [lift, up]

theorem lift_sub (x x' : ℝ³) (k k' : ℝ) : lift x k - lift x' k' = lift (x - x') (k - k') := by
  ext i; fin_cases i <;> simp [lift]

theorem base_lift (x : ℝ³) (k : ℝ) : base (lift x k) = x := by
  ext i; fin_cases i <;> rfl

theorem norm_sq_lift (x : ℝ³) (k : ℝ) : ‖lift x k‖ ^ 2 = ‖x‖ ^ 2 + k ^ 2 := by
  rw [norm_sq_base, base_lift]; rfl

theorem dist_sq_lift (x x' : ℝ³) (k k' : ℝ) : dist (lift x k) (lift x' k') ^ 2 = dist x x' ^ 2 + (k - k') ^ 2 := by
  rw [dist_eq_norm, lift_sub, norm_sq_lift, ← dist_eq_norm]

/-- **The main direction.** An isometry of `ℝ⁴` that moves the lifted vertices over inner points of the solid gives a passage.
The solid does not have to have an interior here. -/
theorem isRupert_of_isometry_four (V : Finset ℝ³) (k : ℝ³ → ℝ) (g : ℝ⁴ → ℝ⁴) (hg : Isometry g)
    (h : ∀ x ∈ V, base (g (lift x (k x))) ∈ interior (convexHull ℝ (V : Set ℝ³))) : IsRupert V := by
  rcases V.eq_empty_or_nonempty with hV | ⟨x₀, hx₀⟩
  · have he : Orthonormal ℝ (fun i : Fin 2 => (EuclideanSpace.basisFun (Fin 3) ℝ) i.castSucc) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.comp _ (Fin.castSucc_injective _)
    exact SectionShadow.isRupert_of_screens he he 0 fun x hx => by simp [hV] at hx
  have hint : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := ⟨_, h x₀ hx₀⟩
  set F := hg.affineIsometryOfStrictConvexSpace with hF
  set L : ℝ⁴ ≃ₗᵢ[ℝ] ℝ⁴ := F.linearIsometry.toLinearIsometryEquiv rfl with hLdef
  have hgL : ∀ v, g v = L v + g 0 := by
    intro v
    have := F.map_vadd 0 v
    simpa [hF, hLdef] using this
  set u := L.symm up with hu
  have hLu : L u = up := L.apply_symm_apply _
  have hup : ‖up‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_up]
    simp [up]
  have hup0 : up ≠ 0 := by
    intro e; rw [e, norm_zero] at hup; exact zero_ne_one hup
  have h3 : ∀ v, (L v) 3 = ⟪v, u⟫ := by
    intro v
    rw [← inner_up, ← hLu, L.inner_map_map]
  by_cases hdep : u ∈ Submodule.span ℝ {up}
  · -- the fourth direction is kept: an isometry of space moves the solid into its interior
    exfalso
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdep
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      rw [← hc, map_zero] at hLu
      exact hup0 hLu.symm
    have hLup : base (L up) = 0 := by
      have e0 : c • L up = up := by rw [← map_smul, hc, hLu]
      have e : L up = c⁻¹ • up := by
        calc L up = c⁻¹ • (c • L up) := (inv_smul_smul₀ hc0 _).symm
          _ = c⁻¹ • up := by rw [e0]
      rw [e, base_smul, show base up = 0 by ext i; fin_cases i <;> rfl, smul_zero]
    set A : ℝ³ → ℝ³ := fun x => base (L (lift x 0)) with hA
    have hf : ∀ x k', base (g (lift x k')) = A x + base (g 0) := by
      intro x k'
      rw [hgL, base_add, lift_eq, map_add, map_smul, base_add, base_smul, hLup, smul_zero, add_zero]
    have hA3 : ∀ x, (L (lift x 0)) 3 = 0 := by
      intro x
      rw [h3, ← hc, inner_smul_right, inner_up]
      simp [lift]
    have hAsub : ∀ x x', A x - A x' = base (L (lift (x - x') 0)) := by
      intro x x'
      have e : lift (x - x') 0 = lift x 0 - lift x' 0 := by rw [lift_sub, sub_zero]
      have := base_add (L (lift x 0) - L (lift x' 0)) (L (lift x' 0))
      rw [sub_add_cancel] at this
      rw [e, map_sub, hA]
      exact sub_eq_of_eq_add this
    have hiso : Isometry fun x => A x + base (g 0) := by
      refine Isometry.of_dist_eq fun x x' => ?_
      rw [dist_add_right, dist_eq_norm, dist_eq_norm, hAsub]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have := norm_sq_base (L (lift (x - x') 0))
      rw [L.norm_map, hA3, norm_sq_lift] at this
      linarith
    let G : ℝ³ →ᵃ[ℝ] ℝ³ := hiso.affineIsometryOfStrictConvexSpace.toAffineMap
    have hG : ∀ x, G x = A x + base (g 0) := fun x => rfl
    have hsub : convexHull ℝ (V : Set ℝ³) ⊆ G ⁻¹' interior (convexHull ℝ (V : Set ℝ³)) := by
      refine convexHull_min (fun x hx => ?_) ((convex_convexHull ℝ _).interior.affine_preimage G)
      rw [Set.mem_preimage, hG, ← hf x (k x)]
      exact h x hx
    exact not_isometry_into_interior (V.finite_toSet.isCompact_convexHull ℝ)
      (hint.mono interior_subset) _ hiso fun x hx => hsub hx
  · -- two screens, from the plane of directions perpendicular to `up` and `u`
    have hli : LinearIndependent ℝ ![u, up] := by
      rw [linearIndependent_fin2]
      refine ⟨by simpa using hup0, fun c hc => hdep ?_⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by simpa using hc⟩
    set W := Submodule.span ℝ (Set.range ![u, up]) with hW
    have hdim : Module.finrank ℝ Wᗮ = 2 := by
      have h1 := finrank_span_eq_card hli
      have h2 := W.finrank_add_finrank_orthogonal
      rw [← hW, Fintype.card_fin] at h1
      rw [h1, finrank_euclideanSpace_fin] at h2
      omega
    set b := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdim) with hb
    set w : Fin 2 → ℝ⁴ := fun i => (b i : ℝ⁴) with hw
    have hwo : Orthonormal ℝ w := b.orthonormal.comp_linearIsometry Wᗮ.subtypeₗᵢ
    have hwu : ∀ i, ⟪w i, u⟫ = 0 := fun i =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))) (b i).2
    have hwup : ∀ i, ⟪w i, up⟫ = 0 := fun i =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))) (b i).2
    have hflat : ∀ z : ℝ⁴, z 3 = 0 → lift (base z) 0 = z := by
      intro z hz
      ext i; fin_cases i <;> simp [lift, base_apply0, base_apply1, base_apply2, hz]
    set p : Fin 2 → ℝ³ := fun i => base (w i) with hp
    set r : Fin 2 → ℝ³ := fun i => base (L (w i)) with hr
    have hpw : ∀ i, lift (p i) 0 = w i := fun i => hflat _ (by rw [← inner_up]; exact hwup i)
    have hrw : ∀ i, lift (r i) 0 = L (w i) := fun i => hflat _ (by rw [h3]; exact hwu i)
    have horth : ∀ (q : Fin 2 → ℝ³), (∀ i j, ⟪lift (q i) 0, lift (q j) 0⟫ = ⟪w i, w j⟫) → Orthonormal ℝ q := by
      intro q hq
      rw [orthonormal_iff_ite]
      intro i j
      have := hq i j
      rw [inner_lift_zero, base_lift, orthonormal_iff_ite.mp hwo] at this
      exact this
    have hpo : Orthonormal ℝ p := horth p fun i j => by rw [hpw, hpw]
    have hro : Orthonormal ℝ r := horth r fun i j => by rw [hrw, hrw, L.inner_map_map]
    set c : ℝ² := !₂[⟪L (w 0), g 0⟫, ⟪L (w 1), g 0⟫]
    refine SectionShadow.isRupert_of_screens hpo hro c fun x hx => ?_
    have key : ∀ i, ⟪r i, base (g (lift x (k x)))⟫ = ⟪L (w i), g 0⟫ + ⟪p i, x⟫ := by
      intro i
      have e : ⟪w i, lift x (k x)⟫ = ⟪p i, x⟫ := by
        rw [← hpw, inner_lift_zero, base_lift]
      rw [← inner_lift_zero, hrw, hgL, inner_add_right, L.inner_map_map, e, add_comm]
    have e : c + SectionShadow.screen p x = SectionShadow.screen r (base (g (lift x (k x)))) := by
      ext i
      rw [PiLp.add_apply, SectionShadow.screen_apply, SectionShadow.screen_apply, key]
      fin_cases i <;> rfl
    rw [e]
    exact SectionShadow.screen_mem_interior hro (h x hx)

/-- A linear map onto the screen: each inner point of the shadow of a solid is the image of an inner point of the solid. -/
theorem interior_image_subset {K : Set ℝ³} (hK : Convex ℝ K) (hne : (interior K).Nonempty) (Q : ℝ³ →ₗ[ℝ] ℝ²)
    (hQ : Function.Surjective Q) : interior (Q '' K) ⊆ Q '' interior K := by
  have hopen : IsOpen (Q '' interior K) := Q.isOpenMap_of_finiteDimensional hQ _ isOpen_interior
  have h1 : Q '' K ⊆ closure (Q '' interior K) := by
    refine subset_trans (Set.image_mono ?_) (image_closure_subset_closure_image Q.continuous_of_finiteDimensional)
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  refine (interior_mono h1).trans ?_
  rw [(hK.interior.linear_image Q).interior_closure_eq_interior_of_nonempty_interior
    (by rw [hopen.interior_eq]; exact hne.image _), hopen.interior_eq]

/-- A passage gives inner points `y x` and two numbers for each vertex, with the distances as required. -/
theorem exists_match_of_isRupert (V : Finset ℝ³) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hR : IsRupert V) :
    ∃ (y : ℝ³ → ℝ³) (h k : ℝ³ → ℝ), (∀ x ∈ V, y x ∈ interior (convexHull ℝ (V : Set ℝ³))) ∧
      ∀ x ∈ V, ∀ x' ∈ V, dist x x' ^ 2 - dist (y x) (y x') ^ 2 = (h x - h x') ^ 2 - (k x - k x') ^ 2 := by
  rw [isRupert_iff_shadows] at hR
  obtain ⟨R, hR, t, S, hS, hsub⟩ := hR
  set K := convexHull ℝ (V : Set ℝ³)
  let P : ℝ³ →ₗ[ℝ] ℝ² :=
    { toFun := fun x => proj_xy (R.toEuclideanLin x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [proj_xy]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [proj_xy] }
  let Q : ℝ³ →ₗ[ℝ] ℝ² :=
    { toFun := fun x => proj_xy (S.toEuclideanLin x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [proj_xy]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [proj_xy] }
  have hsurj : Function.Surjective Q := by
    intro m
    have hmul : S * S.transpose = 1 := by
      have := (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hS).1
      simpa [Matrix.star_eq_conjTranspose] using this
    refine ⟨S.transpose.toEuclideanLin !₂[m 0, m 1, 0], ?_⟩
    have e : S.toEuclideanLin (S.transpose.toEuclideanLin !₂[m 0, m 1, 0]) = !₂[m 0, m 1, 0] := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]
    change proj_xy (S.toEuclideanLin (S.transpose.toEuclideanLin !₂[m 0, m 1, 0])) = m
    rw [e]
    ext i; fin_cases i <;> rfl
  have hO : outerShadow S K = Q '' K := rfl
  have hy : ∀ x, ∃ y, x ∈ V → y ∈ interior K ∧ Q y = t + P x := by
    intro x
    by_cases hx : x ∈ V
    · have : t + P x ∈ interior (Q '' K) := by
        rw [← hO]
        exact hsub ⟨x, subset_convexHull ℝ _ hx, rfl⟩
      obtain ⟨y, hy, e⟩ := interior_image_subset (convex_convexHull ℝ _) hV Q hsurj this
      exact ⟨y, fun _ => ⟨hy, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose y hy using hy
  have split : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → ∀ d : ℝ³,
      ‖d‖ ^ 2 = ‖proj_xy (M.toEuclideanLin d)‖ ^ 2 + (M.toEuclideanLin d 2) ^ 2 := by
    intro M hM d
    rw [← RupertStab.rot_norm hM d, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [proj_xy, sq_abs]
  refine ⟨y, fun x => R.toEuclideanLin x 2, fun x => S.toEuclideanLin (y x) 2, fun x hx => (hy x hx).1,
    fun x hx x' hx' => ?_⟩
  have e : Q (y x - y x') = P (x - x') := by
    rw [map_sub, map_sub, (hy x hx).2, (hy x' hx').2, add_sub_add_left_eq_sub]
  change proj_xy (S.toEuclideanLin (y x - y x')) = proj_xy (R.toEuclideanLin (x - x')) at e
  have h1 := split R hR (x - x')
  have h2 := split S hS (y x - y x')
  rw [e] at h2
  rw [dist_eq_norm, dist_eq_norm, h1, h2]
  simp only [map_sub, PiLp.sub_apply]
  ring

/-- Matching distances give a passage. -/
theorem isRupert_of_match (V : Finset ℝ³) (y : ℝ³ → ℝ³) (h k : ℝ³ → ℝ)
    (hy : ∀ x ∈ V, y x ∈ interior (convexHull ℝ (V : Set ℝ³)))
    (hd : ∀ x ∈ V, ∀ x' ∈ V, dist x x' ^ 2 - dist (y x) (y x') ^ 2 = (h x - h x') ^ 2 - (k x - k x') ^ 2) :
    IsRupert V := by
  obtain ⟨g, hg, hgab⟩ := exists_isometry_of_dist_eq (fun x : V => lift x (k x)) (fun x : V => lift (y x) (h x))
    (fun x x' => by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_sq_lift, dist_sq_lift]
      linarith [hd x x.2 x' x'.2])
  refine isRupert_of_isometry_four V k g hg fun x hx => ?_
  rw [hgab ⟨x, hx⟩, base_lift]
  exact hy x hx

end FourDim

open FourDim

theorem rupertIffInteriorPointsMatchDistances : RupertIffInteriorPointsMatchDistances := fun V hV =>
  ⟨exists_match_of_isRupert V hV, fun ⟨y, h, k, hy, hd⟩ => isRupert_of_match V y h k hy hd⟩

theorem rupertIffSomeLiftMovesInside : RupertIffSomeLiftMovesInside := by
  intro V hV
  refine ⟨fun hR => ?_, fun ⟨k, g, hg, h⟩ => isRupert_of_isometry_four V k g hg h⟩
  obtain ⟨y, h, k, hy, hd⟩ := exists_match_of_isRupert V hV hR
  obtain ⟨g, hg, hgab⟩ := exists_isometry_of_dist_eq (fun x : V => lift x (k x)) (fun x : V => lift (y x) (h x))
    (fun x x' => by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_sq_lift, dist_sq_lift]
      linarith [hd x x.2 x' x'.2])
  refine ⟨k, g, hg, fun x hx => ?_⟩
  change base (g (lift x (k x))) ∈ _
  rw [hgab ⟨x, hx⟩, base_lift]
  exact hy x hx

theorem affineMapWithTwoSquaresIsRupert : AffineMapWithTwoSquaresIsRupert := by
  intro V T a w hT hlen
  refine isRupert_of_match V T (fun x => ⟪w, x⟫) (fun x => ⟪a, x⟫) hT fun x _ x' _ => ?_
  have h1 := hlen (x - x')
  have h2 : T.linear (x - x') = T x - T x' := T.linear_apply_vsub x x'
  rw [h2, inner_sub_right, inner_sub_right] at h1
  rw [dist_eq_norm, dist_eq_norm]
  linarith

end MinimalityExtra
