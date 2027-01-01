module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import Nopert
import Minimality.BadViews

/-!
# Splitting the vertices of a robust Nopert

The hypotheses of `RigidNopertIsRobust` depend only on the set of points, so they also hold for a list
`v ∘ σ` in which vertices are repeated. The criterion then says that all lists close to `v ∘ σ` are
Noperts. It remains to find such a list whose points are all vertices (`exists_split`).

Let `y` be a direction in which the vertex `p` is the only extreme one, and `d ≠ 0` orthogonal to `y`. The
copies of `p` go to the points `p + (s k) d - (s k)² y` of a small parabola, with different numbers `k`. The
tangent of the parabola at the copy number `k` separates this copy from the other copies, since
`2 k l - l² < k²` for `l ≠ k`. For small `s` the tangent plane is almost orthogonal to `y`, so it also
separates the copy from the points near the other vertices.
-/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace VertexSplitting

variable {ι κ : Type*}

/-- Each point is the only extreme one in some direction. -/
def Exposed (v : ι → ℝ³) : Prop := ∀ i, ∃ y : ℝ³, ∀ j, j ≠ i → ⟪y, v j⟫ < ⟪y, v i⟫

theorem exposed_of_notMem [Finite ι] {v : ι → ℝ³} (h : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) :
    Exposed v := by
  intro i
  have hc : IsClosed (convexHull ℝ (v '' {j | j ≠ i})) :=
    ((Set.toFinite (v '' {j | j ≠ i})).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc (h i)
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm f, fun j hj => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact (h1 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)).trans h2

theorem Exposed.notMem {v : ι → ℝ³} (h : Exposed v) (i : ι) : v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  intro hi
  obtain ⟨y, hy⟩ := h i
  have : convexHull ℝ (v '' {j | j ≠ i}) ⊆ {x | ⟪y, x⟫ < ⟪y, v i⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ y).isLinear _)
    rintro _ ⟨j, hj, rfl⟩
    exact hy j hj
  have h1 : ⟪y, v i⟫ < ⟪y, v i⟫ := this hi
  exact h1.false

theorem Exposed.eventually [Finite ι] {v : ι → ℝ³} (h : Exposed v) : ∀ᶠ w in 𝓝 v, Exposed w := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨y, hy⟩ := h i
  have : ∀ᶠ w : ι → ℝ³ in 𝓝 v, ∀ j, j ≠ i → ⟪y, w j⟫ < ⟪y, w i⟫ := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    · have hc : ∀ k : ι, Continuous fun w : ι → ℝ³ => ⟪y, w k⟫ := fun k => by fun_prop
      filter_upwards [(hc j).continuousAt.eventually_lt (hc i).continuousAt (hy j hj)] with w hw _
      exact hw
  exact this.mono fun w hw => ⟨y, hw⟩

theorem exists_orthogonal (y : ℝ³) : ∃ d : ℝ³, d ≠ 0 ∧ ⟪y, d⟫ = 0 := by
  by_cases h : y 0 = 0
  · refine ⟨!₂[1, 0, 0], fun h1 => ?_, ?_⟩
    · simpa using congrArg (fun x : ℝ³ => x 0) h1
    · rw [Robust.inner3]; simp [h]
  · refine ⟨!₂[-y 1, y 0, 0], fun h1 => h ?_, ?_⟩
    · simpa using congrArg (fun x : ℝ³ => x 1) h1
    · rw [Robust.inner3]; simp; ring

/-- The direction can be chosen different from `0`, also if there is only one point. -/
theorem Exposed.exists_ne_zero {v : ι → ℝ³} (h : Exposed v) (i : ι) :
    ∃ y : ℝ³, y ≠ 0 ∧ ∀ j, j ≠ i → ⟪y, v j⟫ < ⟪y, v i⟫ := by
  obtain ⟨y, hy⟩ := h i
  by_cases h0 : y = 0
  · obtain ⟨d, hd, -⟩ := exists_orthogonal 0
    exact ⟨d, hd, fun j hj => by simpa [h0] using hy j hj⟩
  · exact ⟨y, h0, hy⟩

/-- **Splitting vertices.** The list `v ∘ σ` repeats vertices. Arbitrarily close to it there are lists in
which every point is a vertex of its own. -/
theorem exists_split [Finite κ] {v : ι → ℝ³} (h : Exposed v) (σ : κ → ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : κ → ℝ³, (∀ k, ‖w k - v (σ k)‖ < δ) ∧ Exposed w := by
  choose y hy0 hy using h.exists_ne_zero
  choose d hd0 hd using fun i => exists_orthogonal (y i)
  obtain ⟨c, hc⟩ : ∃ c : κ → ℝ, Function.Injective c := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    exact ⟨fun k => (e k : ℕ), fun a b hab => e.injective (Fin.ext (Nat.cast_injective hab))⟩
  let x : ℝ → κ → ℝ³ := fun s k => v (σ k) + (s * c k) • d (σ k) - (s * c k) ^ 2 • y (σ k)
  let F : ℝ → κ → ℝ³ := fun s k =>
    ‖d (σ k)‖ ^ 2 • y (σ k) + (2 * (s * c k) * ‖y (σ k)‖ ^ 2) • d (σ k)
  have hx : ∀ k, Continuous fun s => x s k := fun k => by fun_prop
  have hF : ∀ k, Continuous fun s => F s k := fun k => by fun_prop
  have x0 : ∀ k, x 0 k = v (σ k) := fun k => by simp [x]
  have F0 : ∀ k, F 0 k = ‖d (σ k)‖ ^ 2 • y (σ k) := fun k => by simp [F]
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, ‖x s k - v (σ k)‖ < δ := by
    refine eventually_all.2 fun k => nhdsWithin_le_nhds ?_
    refine ((hx k).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const ?_
    simpa [x0] using hδ
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k l, l ≠ k → ⟪F s k, x s l⟫ < ⟪F s k, x s k⟫ := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases hσ : σ l = σ k
    · filter_upwards [self_mem_nhdsWithin] with s hs hl
      have hs : 0 < s := hs
      have e : ⟪F s k, x s k⟫ - ⟪F s k, x s l⟫ =
          ‖d (σ k)‖ ^ 2 * ‖y (σ k)‖ ^ 2 * (s * (c k - c l)) ^ 2 := by
        have hd' : ⟪d (σ k), y (σ k)⟫ = 0 := by rw [real_inner_comm]; exact hd _
        simp only [F, x, hσ, inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hd, hd', real_inner_self_eq_norm_sq]
        ring
      have h3 : 0 < ‖d (σ k)‖ := norm_pos_iff.2 (hd0 _)
      have h4 : 0 < ‖y (σ k)‖ := norm_pos_iff.2 (hy0 _)
      have h5 : s * (c k - c l) ≠ 0 := mul_ne_zero hs.ne' (sub_ne_zero.2 fun h => hl (hc h).symm)
      have : 0 < ‖d (σ k)‖ ^ 2 * ‖y (σ k)‖ ^ 2 * (s * (c k - c l)) ^ 2 := by positivity
      linarith
    · refine nhdsWithin_le_nhds ?_
      have h3 : 0 < ‖d (σ k)‖ := norm_pos_iff.2 (hd0 _)
      have h4 : ⟪F 0 k, x 0 l⟫ < ⟪F 0 k, x 0 k⟫ := by
        rw [F0, x0, x0, real_inner_smul_left, real_inner_smul_left]
        exact mul_lt_mul_of_pos_left (hy _ _ hσ) (by positivity)
      exact (((hF k).inner (hx l)).continuousAt.eventually_lt ((hF k).inner (hx k)).continuousAt
        h4).mono fun s hs _ => hs
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  exact ⟨x s, hs1, fun k => ⟨F s k, fun l hl => hs2 k l hl⟩⟩

/-- If the hull of `v` has interior points, so do the hulls of all families close to `v`. -/
theorem exists_interior_nonempty [Finite ι] {v : ι → ℝ³}
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < r) →
      (interior (convexHull ℝ (Set.range w))).Nonempty := by
  obtain ⟨z, hz⟩ := hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine ⟨r / 2, half_pos hr, fun w hw => ⟨z, ?_⟩⟩
  refine mem_interior.2 ⟨Metric.ball z (r / 2), fun x hx => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr)⟩
  by_contra hxw
  have hc : IsClosed (convexHull ℝ (Set.range w)) :=
    ((Set.finite_range w).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hxw
  obtain ⟨y, hy⟩ : ∃ y : ℝ³, ∀ a, f a = ⟪y, a⟫ :=
    ⟨(InnerProductSpace.toDual ℝ ℝ³).symm f, fun a => (InnerProductSpace.toDual_symm_apply).symm⟩
  have hvle : ∀ a ∈ convexHull ℝ (Set.range v), ⟪y, a⟫ ≤ u + ‖y‖ * (r / 2) := by
    intro a ha
    refine convexHull_min (t := {a | ⟪y, a⟫ ≤ u + ‖y‖ * (r / 2)}) ?_
      (convex_halfSpace_le (innerₛₗ ℝ y).isLinear _) ha
    rintro _ ⟨i, rfl⟩
    have h3 := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h4 : ⟪y, v i - w i⟫ ≤ ‖y‖ * ‖v i - w i‖ := real_inner_le_norm _ _
    have h5 : ‖y‖ * ‖v i - w i‖ ≤ ‖y‖ * (r / 2) :=
      mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact (hw i).le) (norm_nonneg _)
    rw [hy] at h3
    rw [inner_sub_right] at h4
    change ⟪y, v i⟫ ≤ u + ‖y‖ * (r / 2)
    linarith
  rw [hy] at h2
  have hy0 : y ≠ 0 := by
    rintro rfl
    have := hvle z (interior_subset hz)
    obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
    have := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hy] at this
    simp only [inner_zero_left] at this h2
    linarith
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h6 : x + (r / 2 / ‖y‖) • y ∈ convexHull ℝ (Set.range v) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have h7 : ‖(r / 2 / ‖y‖) • y‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy1.ne']
    calc ‖x + (r / 2 / ‖y‖) • y - z‖ = ‖(x - z) + (r / 2 / ‖y‖) • y‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖(r / 2 / ‖y‖) • y‖ := norm_add_le _ _
      _ < r := by rw [h7]; linarith
  have h8 := hvle _ h6
  have h9 : r / 2 / ‖y‖ * ‖y‖ ^ 2 = ‖y‖ * (r / 2) := by field_simp
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h9] at h8
  linarith

end VertexSplitting

namespace MinimalityExtra

open VertexSplitting

/-- Points in a plane are not rigid to first order: Seen along the normal of the plane, a turn about an axis
in the plane moves them along the line of sight. -/
theorem interior_nonempty_of_rigid {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ³} (h : RigidToFirstOrder v) :
    (interior (convexHull ℝ (Set.range v))).Nonempty := by
  by_contra hv
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  have hne : (convexHull ℝ (Set.range v)).Nonempty := (Set.range_nonempty v).convexHull
  have h1 : affineSpan ℝ (convexHull ℝ (Set.range v)) ≠ ⊤ :=
    fun h1 => hv (hS.interior_nonempty_iff_affineSpan_eq_top.2 h1)
  have h2 : (affineSpan ℝ (convexHull ℝ (Set.range v))).direction ≠ ⊤ := fun h2 =>
    h1 ((AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ _))).1 h2)
  have h3 : (affineSpan ℝ (convexHull ℝ (Set.range v))).directionᗮ ≠ ⊥ :=
    fun h3 => h2 ((Submodule.orthogonal_eq_bot_iff).1 h3)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hin : ∀ i, v i ∈ affineSpan ℝ (convexHull ℝ (Set.range v)) :=
    fun i => mem_affineSpan ℝ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨ω, hω0, hω⟩ := exists_orthogonal u
  obtain ⟨m, hm, H⟩ := h u ω (-cross ω (v ⟨0, hn⟩)) hu0 hω0
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪m, v j⟫
  have h4 := H i hi
  have h5 : ⟪u, v i - v ⟨0, hn⟩⟫ = 0 := Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction (hin i) (hin ⟨0, hn⟩)) hu
  have e : cross ω (v i) + -cross ω (v ⟨0, hn⟩) = cross ω (v i - v ⟨0, hn⟩) := by
    ext k; fin_cases k <;> simp [cross] <;> ring
  have h6 : ⟪cross ω (v i - v ⟨0, hn⟩), m⟫ = 0 :=
    inner_cross_eq_zero_of_perp hu0 hω h5 (by rw [real_inner_comm]; exact hm)
  rw [e, real_inner_comm, h6] at h4
  exact h4.false

/-- Rigidity depends only on the set of points. -/
theorem RigidToFirstOrder.comp {n N : ℕ} {v : Fin n → ℝ³} (h : RigidToFirstOrder v) {σ : Fin N → Fin n}
    (hσ : Function.Surjective σ) : RigidToFirstOrder (v ∘ σ) := by
  intro u ω τ hu hω
  obtain ⟨m, hm, H⟩ := h u ω τ hu hω
  refine ⟨m, hm, fun k hk => H (σ k) fun j => ?_⟩
  obtain ⟨l, rfl⟩ := hσ j
  exact hk l

/-- Whether a shadow fits depends only on the set of points. -/
theorem ShadowFits.of_comp {n N : ℕ} {v : Fin n → ℝ³} {σ : Fin N → Fin n} (hσ : Function.Surjective σ)
    {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits (v ∘ σ) Ri o Ro) :
    ShadowFits v Ri o Ro := by
  intro i
  obtain ⟨k, rfl⟩ := hσ i
  have := h k
  rwa [show (Set.range fun l => proj_xy (Ro.toEuclideanLin ((v ∘ σ) l))) =
    Set.range fun j => proj_xy (Ro.toEuclideanLin (v j)) from
      hσ.range_comp fun j => proj_xy (Ro.toEuclideanLin (v j))] at this

theorem rigidNopertVerticesCanBeSplit : RigidNopertVerticesCanBeSplit := by
  intro n v h hfit hv N σ hσ δ hδ
  obtain ⟨i⟩ := Robust.nonempty_of_fit (v := v) fun Ri hRi Ro hRo o ho => Or.inl (hfit Ri hRi Ro hRo o ho)
  have hN : 0 < N := (hσ i).choose.pos
  have h' := h.comp hσ
  obtain ⟨ε, hε, K⟩ := rigidNopertIsRobust N (v ∘ σ) h' fun Ri hRi Ro hRo o ho =>
    hfit Ri hRi Ro hRo o (ho.of_comp hσ)
  obtain ⟨r, hr, L⟩ := exists_interior_nonempty (interior_nonempty_of_rigid hN h')
  have hρ : 0 < min ε r / 2 := half_pos (lt_min hε hr)
  obtain ⟨w, hw, hx⟩ := exists_split (exposed_of_notMem hv) σ (lt_min hδ hρ)
  obtain ⟨η, hη, M⟩ := Metric.eventually_nhds_iff.1 hx.eventually
  refine ⟨w, fun k => (hw k).trans_le (min_le_left _ _), min η (min ε r / 2), lt_min hη hρ, fun x hxw => ?_⟩
  have hnear : ∀ k, ‖x k - (v ∘ σ) k‖ < min ε r := by
    intro k
    have h1 := (hxw k).trans_le (min_le_right _ _)
    have h2 := (hw k).trans_le (min_le_right _ _)
    calc ‖x k - (v ∘ σ) k‖ ≤ ‖x k - w k‖ + ‖w k - v (σ k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < min ε r := by linarith
  refine ⟨(M ((dist_pi_lt_iff hη).2 fun k => ?_)).notMem,
    (isNopert_iff _).2 ⟨by simpa using L x fun k => (hnear k).trans_le (min_le_right _ _),
      K x fun k => (hnear k).trans_le (min_le_left _ _)⟩⟩
  rw [dist_eq_norm]
  exact (hxw k).trans_le (min_le_left _ _)

theorem rigidNopertGivesAllLargerNumbers : RigidNopertGivesAllLargerNumbers := by
  intro n v h hfit hv N hN
  obtain ⟨i⟩ := Robust.nonempty_of_fit (v := v) fun Ri hRi Ro hRo o ho => Or.inl (hfit Ri hRi Ro hRo o ho)
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨w, -, hw⟩ := rigidNopertVerticesCanBeSplit n v h hfit hv N _
    (Function.invFun_surjective (Fin.castLE_injective hN)) 1 one_pos
  exact ⟨w, hw⟩

end MinimalityExtra
