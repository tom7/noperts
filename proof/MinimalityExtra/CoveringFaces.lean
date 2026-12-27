module

public import MinimalityExtra
public import MinimalityExtra.LinearDepth
public import MinimalityExtra.LevelPosition

/-!
# Two faces that contain all vertices

Proofs of `TwoFacesAtAnObtuseAngleIsLocallyRupert`, from `DepthsLikeALinearFunctionIsLocallyRupert`, and of
`TwoParallelFacesWithCommonEdgeNormalsIsLocallyRupert`, from the theorem on parallel faces at a largest ratio of their widths.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace CoveringFaces

/-- The change of `⟪u, x⟫` times the change of `⟪l, x⟫`, if the changes of `⟪m, x⟫` and `⟪n, x⟫` have opposite signs. -/
theorem product_pos {M N P X Y : ℝ} (hN : 0 < N) (hP : 0 < P) (hK : 0 < 2 * (M * N) - P ^ 2) (hXY : X * Y ≤ 0) (h : X ≠ 0 ∨ Y ≠ 0) :
    0 < (N * P * X - (2 * (M * N) - P ^ 2) * Y) * (2 * N * X - P * Y) := by
  set K := 2 * (M * N) - P ^ 2
  have e : (N * P * X - K * Y) * (2 * N * X - P * Y) = 2 * N ^ 2 * P * X ^ 2 + P * K * Y ^ 2 + (2 * N * K + N * P ^ 2) * -(X * Y) := by ring
  have h3 : 0 ≤ (2 * N * K + N * P ^ 2) * -(X * Y) := mul_nonneg (by positivity) (by linarith)
  rw [e]
  rcases h with h | h
  · have : 0 < 2 * N ^ 2 * P * X ^ 2 := by positivity
    have : 0 ≤ P * K * Y ^ 2 := by positivity
    linarith
  · have : 0 < P * K * Y ^ 2 := by positivity
    have : 0 ≤ 2 * N ^ 2 * P * X ^ 2 := by positivity
    linarith

theorem _root_.MinimalityExtra.twoFacesAtAnObtuseAngleIsLocallyRupert : TwoFacesAtAnObtuseAngleIsLocallyRupert := by
  intro V m n a b hV hcard hP hF
  have hm : m ≠ 0 := by rintro rfl; simp at hP
  have hn : n ≠ 0 := by rintro rfl; simp at hP
  have hM : 0 < ⟪m, m⟫ := real_inner_self_pos.2 hm
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hnm : ⟪n, m⟫ = ⟪m, n⟫ := real_inner_comm _ _
  have hC : ⟪m, n⟫ * ⟪m, n⟫ ≤ ⟪m, m⟫ * ⟪n, n⟫ := real_inner_mul_inner_self_le m n
  have hMN := mul_pos hM hN
  have hK : 0 < 2 * (⟪m, m⟫ * ⟪n, n⟫) - ⟪m, n⟫ ^ 2 := by linarith only [hC, hMN]
  set M := ⟪m, m⟫
  set N := ⟪n, n⟫
  set P := ⟪m, n⟫
  refine depthsLikeALinearFunctionIsLocallyRupert V ((2 * N) • m - P • n) ((N * P) • m - (2 * (M * N) - P ^ 2) • n) hV hcard ?_ ?_ ?_
  · intro h
    have h1 : ⟪(2 * N) • m - P • n, m⟫ = 0 := by rw [h, inner_zero_left]
    simp only [inner_sub_left, real_inner_smul_left] at h1
    rw [hnm] at h1
    change 2 * N * M - P * P = 0 at h1
    linarith only [hMN, hC, h1]
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hnm]
    change 2 * N * (N * P * M) - 2 * N * ((2 * (M * N) - P ^ 2) * P) - (P * (N * P * P) - P * ((2 * (M * N) - P ^ 2) * N)) = 0
    ring
  · intro v hv w hw _ _
    obtain ⟨v1, v2, v3⟩ := hF v hv
    obtain ⟨w1, w2, w3⟩ := hF w hw
    have hXY : ⟪m, w - v⟫ * ⟪n, w - v⟫ ≤ 0 := by
      rw [inner_sub_right, inner_sub_right]
      rcases v3 with v3 | v3 <;> rcases w3 with w3 | w3
      · rw [v3, w3]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · rw [v3, w3]; simp
    simp only [inner_sub_left (𝕜 := ℝ), real_inner_smul_left]
    by_cases h : ⟪m, w - v⟫ ≠ 0 ∨ ⟪n, w - v⟫ ≠ 0
    · exact Or.inr (product_pos hN hP hK hXY h)
    · push Not at h
      left; rw [h.1, h.2]; ring

/-- There is a direction with a largest ratio of the widths. -/
theorem exists_largestRatio {F G : Finset ℝ³} {n : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³)) (hab : a ≠ b)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (cF : 3 ≤ F.card) (cG : 3 ≤ G.card) :
    ∃ l : ℝ³, l ≠ 0 ∧ ⟪n, l⟫ = 0 ∧ IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hf⟩ := one_lt_card.1 (show 1 < F.card by omega)
  have neG : G.Nonempty := card_pos.1 (by omega)
  have hn := LevelPosition.ne_zero_of_planes hab hF hG hf₁ neG.choose_spec
  have wG : ∀ m, m ≠ 0 → ⟪n, m⟫ = 0 → 0 < widthAlong G m := fun m hm hnm => ParallelFaces.width_pos hG cG hn hm hnm
    fun x hx y hy z hz => Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV x (mem_union_right _ hx) y (mem_union_right _ hy)
      z (mem_union_right _ hz)
  set ρ : ℝ³ → ℝ := fun m => widthAlong F m / widthAlong G m with hρ
  have hom : ∀ m : ℝ³, ∀ c : ℝ, 0 < c → ρ (c • m) = ρ m := fun m c hc => by
    simp only [hρ, ParallelFaces.widthAlong_smul _ _ hc.le, mul_div_mul_left _ _ hc.ne']
  set K : Set ℝ³ := Metric.sphere 0 1 ∩ {m | ⟪n, m⟫ = 0} with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have norm : ∀ m : ℝ³, m ≠ 0 → ⟪n, m⟫ = 0 → ‖m‖⁻¹ • m ∈ K := fun m hm hnm => by
    refine ⟨by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)], ?_⟩
    simp only [Set.mem_ofPred_eq, real_inner_smul_right, hnm, mul_zero]
  have K0 : ∀ m ∈ K, m ≠ 0 := by rintro m ⟨h1, -⟩ rfl; simp at h1
  have hfn : ⟪n, f₁ - f₂⟫ = 0 := by rw [inner_sub_right, hF _ hf₁, hF _ hf₂, sub_self]
  obtain ⟨l, hl, hmax⟩ := hKc.exists_isMaxOn ⟨_, norm _ (sub_ne_zero.2 hf) hfn⟩ (f := ρ)
    ((ParallelFaces.continuous_widthAlong ⟨f₁, hf₁⟩).continuousOn.div (ParallelFaces.continuous_widthAlong neG).continuousOn
      fun m hm => (wG m (K0 m hm) hm.2).ne')
  refine ⟨l, K0 l hl, hl.2, Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds (K0 l hl))) fun m hm => ?_⟩
  change ρ m ≤ ρ l
  rw [← hom m ‖m‖⁻¹ (inv_pos.2 (norm_pos_iff.2 hm.2))]
  exact hmax (norm m hm.2 hm.1)

/-- In the level position, one end of `G` is an edge. -/
theorem exists_edge {F G : Finset ℝ³} {n l : ℝ³} (h : IsLevelPosition F G n l) :
    ∃ e : ℝ³, (e = l ∨ e = -l) ∧ ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ ⟪e, x⟫ = ⟪e, y⟫ ∧ ∀ z ∈ G, ⟪e, z⟫ ≤ ⟪e, x⟫ := by
  obtain ⟨c, -, -, ⟨r, hr, s, hs, h1⟩, ⟨r', hr', s', hs', h2⟩, -⟩ := h
  by_contra! hc
  have one : ∀ e : ℝ³, (e = l ∨ e = -l) → ∀ x ∈ endToward G e, ∀ y ∈ endToward G e, x = y := by
    intro e he x hx y hy
    have single : ∀ z ∈ endToward G e, z ∈ G ∧ ∀ v ∈ G, ⟪e, v⟫ ≤ ⟪e, z⟫ := fun z hz => by
      rcases ParallelFaces.end_cases hz with h | ⟨p, hp, q, hq, hne, hmax, heq⟩
      · exact h
      · obtain ⟨w, hw, hlt⟩ := hc e he p hp q hq hne heq
        exact absurd (hmax w hw) (not_le.2 hlt)
    obtain ⟨x1, x2⟩ := single x hx
    obtain ⟨y1, y2⟩ := single y hy
    by_contra hne
    obtain ⟨w, hw, hlt⟩ := hc e he x x1 y y1 hne (le_antisymm (y2 x x1) (x2 y y1))
    exact absurd (x2 w hw) (not_le.2 hlt)
  rw [one l (Or.inl rfl) r hr r' hr', one (-l) (Or.inr rfl) s hs s' hs'] at h1
  exact lt_asymm h1 h2

theorem _root_.MinimalityExtra.twoParallelFacesWithCommonEdgeNormalsIsLocallyRupert :
    TwoParallelFacesWithCommonEdgeNormalsIsLocallyRupert := by
  intro F G n a b hV hab hF hG cF cG hE
  by_contra hR
  obtain ⟨l, hl, hnl, hloc⟩ := exists_largestRatio hV hab hF hG cF cG
  have hL := (LevelPosition.openLevelPosition_of_largestRatio hV hab hF hG cF cG hnl hl hloc hR).1
  obtain ⟨e, he, hG'⟩ := exists_edge hL
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := card_pos.1 (show 0 < F.card by omega)
    obtain ⟨g, hg⟩ := card_pos.1 (show 0 < G.card by omega)
    exact hab ((hF f hf).symm.trans ((inner_zero_left _).trans ((inner_zero_left _).symm.trans (hG g hg))))
  obtain ⟨x, hx, y, hy, hne, hxy, hmax⟩ := hE e (by rcases he with rfl | rfl; exacts [hl, neg_ne_zero.2 hl])
    (by rcases he with rfl | rfl; exacts [hnl, by rw [inner_neg_right, hnl, neg_zero]]) hG'
  obtain ⟨c, h1, h2, -⟩ := hL
  have hd : ⟪cross n l, x⟫ = c ∧ ⟪cross n l, y⟫ = c := by
    have mx : x ∈ endToward F e := subset_convexHull ℝ _ ⟨hx, hmax⟩
    have my : y ∈ endToward F e := subset_convexHull ℝ _ ⟨hy, fun v hv => hxy ▸ hmax v hv⟩
    rcases he with rfl | rfl
    · exact ⟨h1 x mx, h1 y my⟩
    · exact ⟨h2 x mx, h2 y my⟩
  have hlxy : ⟪l, x⟫ = ⟪l, y⟫ := by
    rcases he with rfl | rfl
    · exact hxy
    · simpa only [inner_neg_left, neg_inj] using hxy
  have hc := LevelPosition.cross_ne_zero hn hl hnl
  obtain ⟨κ, hκ⟩ := ParallelFaces.exists_smul (w := x - y) hc (by rw [inner_sub_right, hF x hx, hF y hy, sub_self])
    (by rw [inner_sub_right, hlxy, sub_self])
  have h3 : ⟪cross n l, x - y⟫ = 0 := by rw [inner_sub_right, hd.1, hd.2, sub_self]
  rw [hκ, real_inner_smul_right] at h3
  have hk := (mul_eq_zero.1 h3).resolve_right (real_inner_self_pos.2 hc).ne'
  rw [hk, zero_smul] at hκ
  exact hne (sub_eq_zero.1 hκ)

end CoveringFaces

end MinimalityExtra

end
