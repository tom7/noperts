module

public import MinimalityExtra.IsolatedStatements
public import MinimalityExtra.OddMove
public import MinimalityExtra.SingularCurve
public import MinimalityLibrary.Farkas

/-!
# Isolated noperts in which each vertex has an opposite one

Proofs of `IsolatedNopertHasOnlyVertices` and `IsolatedNopertWithOppositeVerticesIsCentral`.

- `exists_bound`: For small `t`, highest vertices stay highest if `t` times the opposite vertex is added to each vertex. This uses Farkas' lemma.
- `hull_shrunk`: The new solid `K` satisfies `K - t K = (1 - t²) V`.
- `isNopert_shrunk`: So it is a nopert.
- `dist_of_path`: A path of noperts from an isolated nopert ends at a similar one, so all distances change by the same factor. (The definition allows
  another order of the points, but on a path the order cannot change.)
-/

@[expose] public section

namespace MinimalityExtra.OppositeVertices

open scoped RealInnerProductSpace Pointwise
open Set MinimalityExtra.OddMove MinimalityLibrary.Farkas

variable {ι : Type} {v : ι → ℝ³} {o : ι → ι}

/-- For small `t`, adding `t` times the opposite vertex keeps highest vertices highest. -/
theorem exists_bound [Finite ι] (ho : ∀ i, IsOppositeVertex v i (o i)) : ∃ C : ℝ, 0 < C ∧ ∀ i j n,
    (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ⟪n, v (o j) - v (o i)⟫ ≤ C * ⟪n, v i - v j⟫ := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ i j, ∃ C : ℝ, ∀ n, (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ⟪n, v (o j) - v (o i)⟫ ≤ C * ⟪n, v i - v j⟫ := by
    intro i j
    let L : ℝ³ → ℝ³ →ₗ[ℝ] ℝ := fun x => (innerₗ ℝ³).flip x
    have hL : ∀ x n, L x n = ⟪n, x⟫ := fun x n => rfl
    obtain ⟨c, c0, hc⟩ := farkas Finset.univ (fun k : Option ι => k.elim (L (v i - v j)) fun k => L (v k - v i))
      (L (v (o j) - v (o i))) fun n hn => by
        have h2 : ∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫ := fun k => by
          have := hn (some k) (Finset.mem_univ _)
          simp only [Option.elim, hL, inner_sub_right] at this
          linarith
        have h3 := hn none (Finset.mem_univ _)
        simp only [Option.elim, hL, inner_sub_right] at h3 ⊢
        linarith [ho j n (fun k => (h2 k).trans (by linarith)) (o i)]
    refine ⟨c none, fun n hn => ?_⟩
    have h4 := LinearMap.congr_fun hc n
    rw [LinearMap.sum_apply, Fintype.sum_option] at h4
    simp only [LinearMap.smul_apply, smul_eq_mul, Option.elim, hL] at h4
    rw [h4]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (c0 _) ?_)
    rw [inner_sub_right]; linarith [hn k]
  choose C hC using h1
  obtain ⟨M, hM⟩ := (finite_range fun p : ι × ι => C p.1 p.2).bddAbove
  refine ⟨max M 1, by positivity, fun i j n hn => (hC i j n hn).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((hM ⟨(i, j), rfl⟩).trans (le_max_left _ _)) ?_
  rw [inner_sub_right]; linarith [hn j]

variable (hv : ConvexIndependent ℝ v) (ho : ∀ i, IsOppositeVertex v i (o i))

include hv ho

/-- The opposite vertex of the opposite vertex is the vertex itself. -/
theorem opposite_opposite [Finite ι] (i : ι) : o (o i) = i := by
  obtain ⟨n, hn⟩ := exists_expose hv i
  by_contra h
  have h1 := ho i n fun k => (eq_or_ne k i).elim (fun e => e ▸ le_rfl) fun e => (hn k e).le
  have h2 := ho (o i) (-n) (fun k => by simpa only [inner_neg_left, neg_le_neg_iff] using h1 k) i
  simp only [inner_neg_left, neg_le_neg_iff] at h2
  exact absurd (hn _ h) h2.not_gt

/-- If `v i` is the only highest vertex, then `v (o i)` is the only lowest one. -/
theorem eq_opposite [Finite ι] {i k : ι} {n : ℝ³} (hn : ∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫) (hk : ∀ j, ⟪n, v k⟫ ≤ ⟪n, v j⟫) :
    k = o i := by
  have h1 : o k = i := by
    by_contra h
    have h2 := ho k (-n) (fun j => by simpa only [inner_neg_left, neg_le_neg_iff] using hk j) i
    simp only [inner_neg_left, neg_le_neg_iff] at h2
    exact absurd (hn _ h) h2.not_gt
  rw [← h1, opposite_opposite hv ho]

omit hv ho in
/-- The solid shrunk by adding `t` times the opposite vertex. -/
def shrunk (v : ι → ℝ³) (o : ι → ι) (t : ℝ) (i : ι) : ℝ³ := v i + t • v (o i)

omit hv ho in
/-- For small `t`, highest vertices stay highest. -/
theorem top_shrunk {C t : ℝ} (hC : ∀ i j n, (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ⟪n, v (o j) - v (o i)⟫ ≤ C * ⟪n, v i - v j⟫)
    (t0 : 0 ≤ t) {i j : ι} {n : ℝ³} (hn : ∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) :
    (1 - t * C) * ⟪n, v i - v j⟫ ≤ ⟪n, shrunk v o t i - shrunk v o t j⟫ := by
  have h1 := mul_le_mul_of_nonneg_left (hC i j n hn) t0
  simp only [shrunk, inner_sub_right, inner_add_right, inner_smul_right] at h1 ⊢
  linarith

omit hv in
/-- The shrunken solid `K` has `K + t (-K) = (1 - t²) V`. -/
theorem hull_shrunk [Fintype ι] {t : ℝ} (t0 : 0 ≤ t) (hoo : ∀ i, o (o i) = i)
    (ht : ∀ i n, (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, shrunk v o t j⟫ ≤ ⟪n, shrunk v o t i⟫) :
    convexHull ℝ ((Finset.univ.image fun i => (1 - t ^ 2) • v i : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ ((Finset.univ.image (shrunk v o t) : Finset ℝ³) : Set ℝ³) +
        (-t) • convexHull ℝ ((Finset.univ.image (shrunk v o t) : Finset ℝ³) : Set ℝ³) := by
  rw [← convexHull_smul, ← convexHull_add]
  simp only [Finset.coe_image, Finset.coe_univ, image_univ]
  apply subset_antisymm
  · refine convexHull_mono ?_
    rintro _ ⟨i, rfl⟩
    refine mem_add.2 ⟨_, mem_range_self i, _, smul_mem_smul_set (mem_range_self (o i)), ?_⟩
    simp only [shrunk, hoo]
    module
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨_, ⟨l, rfl⟩, rfl⟩, rfl⟩
    refine mem_hull_of_support (finite_range _) fun n => ?_
    have : Nonempty ι := ⟨k⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪n, v i⟫
    refine ⟨_, mem_range_self i, ?_⟩
    have h3 := ht i n hi k
    have h4 := ht (o i) (-n) (fun m => by simpa only [inner_neg_left, neg_le_neg_iff] using ho i n hi m) l
    simp only [inner_neg_left, neg_le_neg_iff] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 t0
    simp only [shrunk, hoo, inner_add_right, inner_smul_right] at h3 h5 ⊢
    linarith

omit hv ho in
theorem isNopert_smul [Fintype ι] {r : ℝ} (hr : 0 < r) (h : IsNopert (Finset.univ.image v)) :
    IsNopert (Finset.univ.image fun i => r • v i) := by
  have e : ∀ (s : ℝ) (u : ι → ℝ³), (Finset.univ.image fun i => s • u i) =
      (Finset.univ.image u).image fun x => 0 + s • (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x := fun s u => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => by simp [Matrix.toLpLin_one]
  have e2 : Finset.univ.image v = Finset.univ.image fun i => r⁻¹ • r • v i := by simp [smul_smul, hr.ne']
  refine ⟨fun hc => h.1 ?_, fun hc => h.2 ?_⟩
  · rw [coplanar_iff_finrank_le_two] at hc ⊢
    refine (Submodule.finrank_mono ?_).trans hc
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ha, _, hb, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have h1 : r • v i -ᵥ r • v j ∈ vectorSpan ℝ ((Finset.univ.image fun i => r • v i : Finset ℝ³) : Set ℝ³) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h2 := Submodule.smul_mem _ r⁻¹ h1
    rwa [vsub_eq_sub, ← smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
  · rw [e2, e]
    exact Noperts.isRupert_image_similarity 0 _ (inv_pos.2 hr) 1 (one_mem _) _ hc

omit hv in
theorem isNopert_shrunk [Fintype ι] {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) (hoo : ∀ i, o (o i) = i)
    (ht : ∀ i n, (∀ k, ⟪n, v k⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, shrunk v o t j⟫ ≤ ⟪n, shrunk v o t i⟫)
    (h : IsNopert (Finset.univ.image v)) : IsNopert (Finset.univ.image (shrunk v o t)) := by
  have h1 := isNopert_smul (r := 1 - t ^ 2) (by nlinarith) h
  have h2 := hull_shrunk ho t0 hoo ht
  refine ⟨fun hc => h1.1 ?_, fun hc => h1.2 (isRupert_add_smul (-t) h2 hc)⟩
  rw [coplanar_iff_finrank_le_two] at hc ⊢
  refine (Submodule.finrank_mono ?_).trans hc
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨_, ha, _, hb, rfl⟩
  simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have h3 : ∀ i j, shrunk v o t i -ᵥ shrunk v o t j ∈
      vectorSpan ℝ ((Finset.univ.image (shrunk v o t) : Finset ℝ³) : Set ℝ³) := fun i j =>
    vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have h4 := Submodule.sub_mem _ (h3 i j) (Submodule.smul_mem _ t (h3 (o i) (o j)))
  have h5 : (1 - t ^ 2) • v i -ᵥ (1 - t ^ 2) • v j =
      (shrunk v o t i -ᵥ shrunk v o t j) - t • (shrunk v o t (o i) -ᵥ shrunk v o t (o j)) := by
    simp only [shrunk, hoo, vsub_eq_sub]
    module
  change (1 - t ^ 2) • v i -ᵥ (1 - t ^ 2) • v j ∈ _
  rwa [h5]

/-! ## Isolated noperts -/

omit hv ho

/-- The end of a path of noperts from an isolated one has the same distances, up to a factor. -/
theorem dist_of_path {n : ℕ} {v w : Fin n → ℝ³} (hv : IsIsolatedNopert v)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, SpansNopert fun i => v i + t • (w i - v i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, dist (w i) (w j) = r * dist (v i) (v j) := by
  have h1 := SingularNoperts.similar_of_path hv (γ := fun t i => v i + t • (w i - v i)) (by fun_prop) (by simp) h
    (right_mem_Icc.2 zero_le_one)
  obtain ⟨r, r0, hr⟩ := similar_iff_exists_pos_dist_eq.1 h1
  exact ⟨r, r0, fun i j => by simpa using hr i j⟩

theorem spansNopert_iff_isNopert {n : ℕ} {v : Fin n → ℝ³} : SpansNopert v ↔ IsNopert (Finset.univ.image v) := by
  exact Iff.rfl

theorem exists_ne {n : ℕ} {v : Fin n → ℝ³} (hv : SpansNopert v) (x : ℝ³) : ∃ i, v i ≠ x := by
  by_contra h
  push Not at h
  obtain ⟨y, hy⟩ := hv.interior_nonempty
  have h1 : range v ⊆ {x} := by rintro _ ⟨i, rfl⟩; exact h i
  have h2 := interior_mono (convexHull_min h1 (convex_singleton x)) hy
  simp at h2

theorem _root_.MinimalityExtra.isolatedNopertHasOnlyVertices : IsolatedNopertHasOnlyVertices := by
  intro n v hv
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s his
  have h1 : v i ∈ convexHull ℝ (v '' {i}ᶜ) := convexHull_mono (image_mono fun _ (h : _ ∈ s \ {i}) => h.2) his
  obtain ⟨a, ha⟩ := exists_ne hv.1 (v i)
  have hai : a ≠ i := fun e => ha (e ▸ rfl)
  -- move the point `v i` to the vertex `v a`
  obtain ⟨r, r0, hr⟩ := dist_of_path (w := Function.update v i (v a)) hv fun t ht => by
    set q : Fin n → ℝ³ := fun j => v j + t • (Function.update v i (v a) j - v j) with hq
    have h2 : ∀ j, j ≠ i → q j = v j := fun j hj => by simp [hq, hj]
    have h3 : q i ∈ convexHull ℝ (v '' {i}ᶜ) := by
      have := (convex_convexHull ℝ (v '' {i}ᶜ)).add_smul_sub_mem h1 (subset_convexHull ℝ _ ⟨a, hai, rfl⟩) ht
      simpa [hq] using this
    have h4 : ∀ u : Fin n → ℝ³, (∀ j, j ≠ i → u j = v j) → u i ∈ convexHull ℝ (v '' {i}ᶜ) →
        convexHull ℝ (range u) = convexHull ℝ (v '' {i}ᶜ) := fun u hu hui => by
      apply subset_antisymm
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨j, rfl⟩
        rcases eq_or_ne j i with rfl | hj
        exacts [hui, hu j hj ▸ subset_convexHull ℝ _ ⟨j, hj, rfl⟩]
      · refine convexHull_mono ?_
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hu j hj⟩
    have h5 : convexHull ℝ (range q) = convexHull ℝ (range v) := (h4 q h2 h3).trans (h4 v (fun _ _ => rfl) h1).symm
    refine (isNopert_iff _).2 ⟨?_, fun hR => hv.1.2 ?_⟩
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact h5 ▸ hv.1.interior_nonempty
    · simpa only [IsRupert, Finset.coe_image, Finset.coe_univ, image_univ, h5] using hR
  have h6 := hr i a
  rw [Function.update_self, Function.update_of_ne hai, dist_self, eq_comm] at h6
  exact ha (dist_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left r0.ne')).symm

/-- The distance of the midpoints of two pairs follows from the distances of the four points. -/
theorem norm_pairs (a b c d : ℝ³) : ‖(a + b) - (c + d)‖ ^ 2 =
    dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 - dist a b ^ 2 - dist c d ^ 2 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm]
  ring

theorem _root_.MinimalityExtra.isolatedNopertWithOppositeVerticesIsCentral :
    IsolatedNopertWithOppositeVerticesIsCentral := by
  intro n v hiso hopp
  have hv := isolatedNopertHasOnlyVertices n v hiso
  have hN := spansNopert_iff_isNopert.1 hiso.1
  choose o ho using hopp
  have hoo := opposite_opposite hv ho
  -- opposite vertices are different
  have hne : ∀ i, 0 < dist (v i) (v (o i)) := fun i => dist_pos.2 fun h => by
    obtain ⟨m, hm⟩ := exists_expose hv i
    obtain ⟨k, hk⟩ := exists_ne hiso.1 (v i)
    have h1 := ho i m (fun k => (eq_or_ne k i).elim (fun e => e ▸ le_rfl) fun e => (hm k e).le) k
    exact absurd (hm k fun e => hk (e ▸ rfl)) (h ▸ h1).not_gt
  obtain ⟨i₀, -⟩ := exists_ne hiso.1 0
  have center : ∀ i, v i + v (o i) = v i₀ + v (o i₀) := by
    obtain ⟨C, C0, hC⟩ := exists_bound ho
    obtain ⟨t, t0, ht⟩ := exists_between (show (0 : ℝ) < 1 / (C + 1) by positivity)
    rw [lt_div_iff₀ (by positivity)] at ht
    obtain ⟨r, r0, hr⟩ := dist_of_path (w := shrunk v o t) hiso fun s hs => by
      have e : (fun i => v i + s • (shrunk v o t i - v i)) = shrunk v o (s * t) := by
        ext1 i; simp only [shrunk]; module
      have s0 : 0 ≤ s * t := mul_nonneg hs.1 t0.le
      have s1 : s * t ≤ t := mul_le_of_le_one_left t0.le hs.2
      rw [e, spansNopert_iff_isNopert]
      refine isNopert_shrunk ho s0 (by nlinarith) hoo (fun i n hn j => ?_) hN
      have h1 := top_shrunk hC s0 (j := j) hn
      have h2 := mul_nonneg (show 0 ≤ 1 - s * t * C by nlinarith) (sub_nonneg.2 (hn j))
      rw [← inner_sub_right] at h2
      have h3 := h2.trans h1
      rwa [inner_sub_right, sub_nonneg] at h3
    have r1 : r = 1 - t := by
      refine mul_right_cancel₀ (hne i₀).ne' ((hr i₀ (o i₀)).symm.trans ?_)
      rw [dist_eq_norm, dist_eq_norm, ← Real.norm_of_nonneg (show 0 ≤ 1 - t by nlinarith), ← norm_smul]
      congr 1; simp only [shrunk, hoo]; module
    intro i
    have h1 := norm_pairs (shrunk v o t i) (shrunk v o t (o i)) (shrunk v o t i₀) (shrunk v o t (o i₀))
    have h2 := norm_pairs (v i) (v (o i)) (v i₀) (v (o i₀))
    have h3 : (shrunk v o t i + shrunk v o t (o i)) - (shrunk v o t i₀ + shrunk v o t (o i₀)) =
        (1 + t) • ((v i + v (o i)) - (v i₀ + v (o i₀))) := by simp only [shrunk, hoo]; module
    simp only [hr] at h1
    rw [h3, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)] at h1
    have h4 : t * ‖(v i + v (o i)) - (v i₀ + v (o i₀))‖ ^ 2 = 0 := by
      linear_combination (h1 - r ^ 2 * h2) / 4 +
        (r + 1 - t) / 4 * ‖(v i + v (o i)) - (v i₀ + v (o i₀))‖ ^ 2 * r1
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left t0.ne')))
  set c : ℝ³ := (1 / 2 : ℝ) • (v i₀ + v (o i₀)) with hc
  refine ⟨c, fun i => ⟨o i, by rw [center, hc]; module⟩, fun ⟨d, hs, h, i₁, j₁, hd⟩ => hd ?_⟩
  -- an odd move
  obtain ⟨r, r0, hr⟩ := dist_of_path (w := fun i => v i + d i) hiso fun s hs' => by
    have h1 := isNopert_move (v := fun i => v i - c) (e := fun i => s • d i)
      (fun i => (hs i).imp fun j hj => ⟨hj.1, by rw [hj.2]⟩) (fun i n hn j => top_smul h hs'.1 hs'.2 i n hn j)
      (spansNopert_iff_isNopert.1 (SingularNoperts.spansNopert_of_image hiso.1 (a := c) one_pos
        (L := LinearIsometryEquiv.refl ℝ ℝ³) fun i => by simp only [one_smul, LinearIsometryEquiv.coe_refl, id]; module))
    exact SingularNoperts.spansNopert_of_image (spansNopert_iff_isNopert.2 h1) (a := -c) one_pos
      (L := LinearIsometryEquiv.refl ℝ ℝ³) fun i => by simp only [one_smul, LinearIsometryEquiv.coe_refl, id]; module
  obtain ⟨i₂, e1, e2⟩ := hs i₁
  obtain ⟨j₂, e3, e4⟩ := hs j₁
  beta_reduce at e1 e3
  have h1 := norm_pairs (v i₁ + d i₁) (v i₂ + d i₂) (v j₁ + d j₁) (v j₂ + d j₂)
  have h2 := norm_pairs (v i₁) (v i₂) (v j₁) (v j₂)
  have h3 : v i₁ + v i₂ - (v j₁ + v j₂) = 0 := by
    have e5 : v i₂ = (v i₂ - c) + c := by abel
    have e6 : v j₂ = (v j₂ - c) + c := by abel
    rw [e5, e6, e1, e3]; abel
  have h4 : v i₁ + d i₁ + (v i₂ + d i₂) - (v j₁ + d j₁ + (v j₂ + d j₂)) = (2 : ℝ) • (d i₁ - d j₁) := by
    rw [e2, e4, ← sub_eq_zero]
    refine Eq.trans ?_ h3
    module
  have h5 : ‖(2 : ℝ) • (d i₁ - d j₁)‖ ^ 2 = 0 := by
    rw [← h4, h1]
    simp only [hr]
    rw [h3, norm_zero] at h2
    linear_combination -r ^ 2 * h2
  have h6 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left two_ne_zero)

end MinimalityExtra.OppositeVertices
