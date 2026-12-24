module

public import MinimalityExtra.LinearDepth
public import MinimalityExtra.EdgeShadowTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Flat solids

Look along `u`, and let `l` be a direction on the screen. If each edge of the solid rises in both directions or falls in both, then the depths on the rim have one hill
(`LinearDepth.hasInwardMotion`), and the solid is locally Rupert.

Now let all edges make small angles with a plane, with the unit normal `n`. Take `u = a + n` and `l = a - n`, with a unit vector `a` in the plane. For an edge with the part
`p` in the plane and the height `h`, the product of the two changes is `⟪a, p⟫² - h²`. It is positive unless `a` is almost orthogonal to `p`. The lines of the bad `a` are an
interval of the length `2 arcsin (|h| / |p|)` in the circle of all lines, which has the length `π`. If the sum of the lengths is less than `π`, there is a line left.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MeasureTheory

namespace MinimalityExtra

namespace FlatSolids

/-! ### A line that is not close to finitely many lines -/

/-- `β` is less than the distance from `ψ` to the multiples of `π`. -/
theorem sin_lt_abs_sin {β ψ : ℝ} (h0 : 0 ≤ β) (h : β < ‖(ψ : AddCircle Real.pi)‖) : Real.sin β < |Real.sin ψ| := by
  have hpi := Real.pi_pos
  have h1 := AddCircle.norm_le_half_period (x := (ψ : AddCircle Real.pi)) Real.pi hpi.ne'
  rw [abs_of_pos hpi] at h1
  rw [AddCircle.norm_eq] at h h1
  set r := ψ - round (Real.pi⁻¹ * ψ) * Real.pi with hr
  have h2 : |Real.sin ψ| = |Real.sin r| := by
    rw [hr, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h2, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1 h

/-- Intervals of the lengths `2 β i` do not cover a circle of the length `π` if the sum is less than `π`. -/
theorem exists_angle {ι : Type*} (s : Finset ι) (c β : ι → ℝ) (hβ : ∀ i ∈ s, 0 ≤ β i) (h : ∑ i ∈ s, 2 * β i < Real.pi) :
    ∃ φ : ℝ, ∀ i ∈ s, Real.sin (β i) < |Real.sin (φ - c i)| := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  by_contra hcon
  push Not at hcon
  have hsub : (Set.univ : Set (AddCircle Real.pi)) ⊆ ⋃ i ∈ s, Metric.closedBall (c i : AddCircle Real.pi) (β i) := by
    intro x _
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, hi, hφ⟩ := hcon φ
    refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    exact absurd (sin_lt_abs_sin (hβ i hi) (not_le.1 hlt)) (not_lt.2 hφ)
  have h1 : ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (∑ i ∈ s, 2 * β i) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg zero_le_two (hβ i hi), ← AddCircle.measure_univ Real.pi]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le s _).trans (sum_le_sum fun i _ => ?_))
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i hi => mul_nonneg zero_le_two (hβ i hi))).1 h1) (not_le.2 h)

/-- A set of ordered pairs that is closed under the exchange has a half with one of `(x, y)` and `(y, x)`. -/
theorem exists_half {α : Type*} [DecidableEq α] (E : Finset (α × α)) (hs : ∀ e ∈ E, e.swap ∈ E) (hne : ∀ e ∈ E, e.1 ≠ e.2) (f : α × α → ℝ)
    (hf : ∀ e, f e.swap = f e) : ∃ H ⊆ E, (∀ e ∈ E, e ∈ H ∨ e.swap ∈ H) ∧ ∑ e ∈ E, f e = 2 * ∑ e ∈ H, f e := by
  classical
  refine ⟨E.filter fun e => WellOrderingRel e.1 e.2, filter_subset _ _, fun e he => ?_, ?_⟩
  · rcases trichotomous_of WellOrderingRel e.1 e.2 with h | h | h
    · exact Or.inl (mem_filter.2 ⟨he, h⟩)
    · exact absurd h (hne e he)
    · exact Or.inr (mem_filter.2 ⟨hs e he, h⟩)
  · rw [← sum_filter_add_sum_filter_not E (fun e => WellOrderingRel e.1 e.2), two_mul]
    congr 1
    refine sum_nbij' Prod.swap Prod.swap (fun e he => ?_) (fun e he => ?_) (fun e _ => e.swap_swap) (fun e _ => e.swap_swap) (fun e _ => (hf e).symm)
    · obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨hs e h1, ((trichotomous_of WellOrderingRel e.1 e.2).resolve_left h2).resolve_left (hne e h1)⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨hs e h1, fun h => asymm_of WellOrderingRel h h2⟩

/-! ### The direction in the plane -/

theorem exists_basis {n : ℝ³} (hn : ‖n‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ ℝ³, b 0 = n := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := ℝ³) (ι := Fin 3) (by simp)
    (v := fun _ => n) (s := {0}) (by
      constructor
      · intro i; simpa using hn
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  exact ⟨b, hb 0 rfl⟩

/-- The product of `cos φ e₁ + sin φ e₂` with a vector is the length of its part in the plane, times a cosine. -/
theorem exists_phase (b : OrthonormalBasis (Fin 3) ℝ ℝ³) (e : ℝ³) :
    ∃ c : ℝ, ∀ φ : ℝ, ⟪Real.cos φ • b 1 + Real.sin φ • b 2, e⟫ = ‖e - ⟪b 0, e⟫ • b 0‖ * Real.sin (φ - c) := by
  set z : ℂ := ⟨⟪b 1, e⟫, ⟪b 2, e⟫⟩ with hz
  have hn : ‖z‖ = ‖e - ⟪b 0, e⟫ • b 0‖ := by
    have h1 := b.sum_inner_mul_inner e e
    rw [Fin.sum_univ_three] at h1
    have h0 : ⟪b 0, b 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0]; norm_num
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, ← real_inner_self_eq_norm_sq, Complex.normSq_apply]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h0]
    rw [real_inner_comm (b 0) e, real_inner_comm (b 1) e, real_inner_comm (b 2) e] at h1
    rw [real_inner_comm (b 0) e]
    simp only [hz]
    linarith
  refine ⟨z.arg - Real.pi / 2, fun φ => ?_⟩
  have e1 : ⟪b 1, e⟫ = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have e2 : ⟪b 2, e⟫ = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  rw [← hn, show φ - (z.arg - Real.pi / 2) = φ - z.arg + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_sub, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, e1, e2]
  ring

/-- A solid with two vertices has an edge. -/
theorem exists_isEdge {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hcard : 2 ≤ V.card) : ∃ v w, IsEdge V v w := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.1 hcard
  obtain ⟨w, hw, -⟩ := Minimality.EdgeShadow.exists_edge_up hV (innerₛₗ ℝ (y - x)) hx hy (by
    rw [← sub_pos, innerₛₗ_apply_apply, innerₛₗ_apply_apply, ← inner_sub_right]
    exact real_inner_self_pos.2 (sub_ne_zero.2 hne.symm))
  exact ⟨x, w, hw⟩

end FlatSolids

open FlatSolids

theorem edgeDepthsLikeALinearFunctionIsLocallyRupert : EdgeDepthsLikeALinearFunctionIsLocallyRupert := by
  intro V u l hV hcard hu hl h
  have hW : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hN : ⟪u - l, u⟫ = ⟪u, u⟫ := by rw [inner_sub_left, hl, sub_zero]
  refine (LinearDepth.hasInwardMotion (n := u - l) (u := u) (Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV)
    hcard (by rw [hN]; exact hW.ne') fun v w hE hs => ?_).isLocallyRupert
  rcases h v w hE hs with h1 | h1
  · left; rw [inner_sub_left, h1, sub_self]
  · right
    rw [hN, inner_sub_left]
    have := mul_pos (mul_pos hW hW) h1
    linarith

theorem edgesRiseTogetherIsLocallyRupert : EdgesRiseTogetherIsLocallyRupert := by
  intro V u l hV hcard hl h
  refine edgeDepthsLikeALinearFunctionIsLocallyRupert V u l hV hcard ?_ hl fun v w hE _ => Or.inr (h v w hE)
  rintro rfl
  obtain ⟨v, w, hE⟩ := exists_isEdge hV (by omega)
  simpa using h v w hE

theorem smallAnglesWithAPlaneIsLocallyRupert : SmallAnglesWithAPlaneIsLocallyRupert := by
  classical
  intro V n hV hcard hn hne h
  obtain ⟨b, rfl⟩ := exists_basis hn
  set f : ℝ³ × ℝ³ → ℝ := fun e => Real.arcsin (|⟪b 0, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪b 0, e.2 - e.1⟫ • b 0‖) with hf
  choose c hc using fun e : ℝ³ × ℝ³ => exists_phase b (e.2 - e.1)
  obtain ⟨H, hHE, hH, hsum⟩ := exists_half ((V ×ˢ V).filter fun e => IsEdge V e.1 e.2)
    (fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, h2.symm⟩)
    (fun e he => (mem_filter.1 he).2.2.2.1) f (fun e => by
      simp only [hf, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub e.2 e.1, inner_neg_right, abs_neg, neg_smul, ← neg_sub', norm_neg])
  obtain ⟨φ, hφ⟩ := exists_angle H c f (fun e _ => Real.arcsin_nonneg.2 (by positivity)) (by rw [← mul_sum, ← hsum]; convert h)
  set a : ℝ³ := Real.cos φ • b 1 + Real.sin φ • b 2 with ha
  have bb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := b.inner_eq_ite
  have a0 : ⟪a, b 0⟫ = 0 := by simp [ha, inner_add_left, real_inner_smul_left, bb]
  have a1 : ⟪a, a⟫ = 1 := by
    simp only [ha, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, bb]
    simp only [ite_true, show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 1) = False by simp, ite_false]
    linarith [Real.sin_sq_add_cos_sq φ, sq (Real.sin φ), sq (Real.cos φ)]
  have key : ∀ e ∈ H, 0 < ⟪a - b 0, e.2 - e.1⟫ * ⟪a + b 0, e.2 - e.1⟫ := by
    intro e he
    have hE := (mem_filter.1 (hHE he)).2
    have hp : 0 < ‖e.2 - e.1 - ⟪b 0, e.2 - e.1⟫ • b 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne _ _ hE))
    have h1 := hφ e he
    have h2 : |⟪b 0, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪b 0, e.2 - e.1⟫ • b 0‖ ≤ 1 := by
      by_contra hcon
      rw [hf] at h1
      simp only at h1
      rw [Real.arcsin_of_one_le (not_le.1 hcon).le, Real.sin_pi_div_two] at h1
      exact absurd (Real.abs_sin_le_one _) (not_le.2 h1)
    simp only [hf] at h1
    rw [Real.sin_arcsin (by linarith [show 0 ≤ |⟪b 0, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪b 0, e.2 - e.1⟫ • b 0‖ by positivity]) h2,
      div_lt_iff₀ hp] at h1
    have h3 : |⟪b 0, e.2 - e.1⟫| < |⟪a, e.2 - e.1⟫| := by
      rw [ha, hc e φ, abs_mul, abs_norm, mul_comm]; exact h1
    have h4 := sq_lt_sq.2 h3
    rw [inner_sub_left a, inner_add_left a]
    linear_combination h4
  refine edgesRiseTogetherIsLocallyRupert V (a + b 0) (a - b 0) hV hcard ?_ fun v w hE => ?_
  · have b1 := real_inner_self_eq_norm_sq (b 0)
    rw [hn] at b1
    rw [inner_sub_left, inner_add_right a, inner_add_right (b 0), a1, a0, real_inner_comm, a0, b1]; norm_num
  · rcases hH (v, w) (mem_filter.2 ⟨mem_product.2 ⟨hE.1, hE.2.1⟩, hE⟩) with h1 | h1
    · exact key _ h1
    · have := key _ h1
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      rw [← neg_sub w v, inner_neg_right, inner_neg_right, neg_mul_neg] at this
      exact this

namespace FlatSolids

theorem arcsin_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.arcsin x ≤ Real.pi / 2 * x := by
  have h := Real.mul_le_sin (Real.arcsin_nonneg.2 h0) (Real.arcsin_le_pi_div_two x)
  rw [Real.sin_arcsin (by linarith) h1] at h
  have hpi := Real.pi_pos
  calc Real.arcsin x = Real.pi / 2 * (2 / Real.pi * Real.arcsin x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

open Classical in
/-- The bound with the number of the edges. If there are `m` edges, then `M = 2 m` is allowed, and the condition is `m h < p`. -/
theorem isLocallyRupert_of_card_edges {V : Finset ℝ³} {n : ℝ³} {M : ℝ} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hcard : 3 ≤ V.card) (hn : ‖n‖ = 1)
    (hM : (((V ×ˢ V).filter fun e => IsEdge V e.1 e.2).card : ℝ) ≤ M)
    (h : ∀ v w, IsEdge V v w → M * |⟪n, w - v⟫| < 2 * ‖w - v - ⟪n, w - v⟫ • n‖) : IsLocallyRupert V := by
  obtain ⟨v₀, w₀, h₀⟩ := exists_isEdge hV (by omega)
  have hne : ((V ×ˢ V).filter fun e => IsEdge V e.1 e.2).Nonempty := ⟨(v₀, w₀), mem_filter.2 ⟨mem_product.2 ⟨h₀.1, h₀.2.1⟩, h₀⟩⟩
  -- there are two ordered pairs at least
  have hM2 : 2 ≤ M := by
    have : 1 < ((V ×ˢ V).filter fun e => IsEdge V e.1 e.2).card := one_lt_card.2 ⟨(v₀, w₀), mem_filter.2 ⟨mem_product.2 ⟨h₀.1, h₀.2.1⟩, h₀⟩,
      (w₀, v₀), mem_filter.2 ⟨mem_product.2 ⟨h₀.2.1, h₀.1⟩, h₀.symm⟩, fun h => h₀.2.2.1 (congrArg Prod.fst h)⟩
    exact le_trans (by exact_mod_cast this) hM
  have hpi := Real.pi_pos
  have hp : ∀ v w, IsEdge V v w → 0 < ‖w - v - ⟪n, w - v⟫ • n‖ := fun v w hE => by
    have := h v w hE
    have : 0 ≤ M * |⟪n, w - v⟫| := by positivity
    linarith
  refine smallAnglesWithAPlaneIsLocallyRupert V n hV hcard hn (fun v w hE h0 => (hp v w hE).ne' (by rw [← h0, sub_self, norm_zero])) ?_
  calc _ < ∑ _e ∈ (V ×ˢ V).filter (fun e => IsEdge V e.1 e.2), Real.pi / M := ?_
    _ ≤ Real.pi := by
      rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left hM hpi.le
  refine sum_lt_sum_of_nonempty hne fun e he => ?_
  have hE := (mem_filter.1 he).2
  have h2 : |⟪n, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪n, e.2 - e.1⟫ • n‖ < 2 / M := by
    rw [div_lt_div_iff₀ (hp _ _ hE) (by linarith), mul_comm]; exact h _ _ hE
  have h3 : 2 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM2
  calc _ ≤ Real.pi / 2 * (|⟪n, e.2 - e.1⟫| / ‖e.2 - e.1 - ⟪n, e.2 - e.1⟫ • n‖) := arcsin_le (by positivity) (by linarith)
    _ < Real.pi / 2 * (2 / M) := mul_lt_mul_of_pos_left h2 (by positivity)
    _ = Real.pi / M := by field_simp

end FlatSolids

theorem flatSolidIsLocallyRupert : FlatSolidIsLocallyRupert := by
  classical
  intro V n hV hcard hn h
  refine isLocallyRupert_of_card_edges hV hcard hn ?_ h
  have h1 : ((V ×ˢ V).filter fun e => IsEdge V e.1 e.2) ⊆ V.offDiag := fun e he => by
    have hE := (mem_filter.1 he).2
    exact mem_offDiag.2 ⟨hE.1, hE.2.1, hE.2.2.1⟩
  have h2 := card_le_card h1
  rw [offDiag_card] at h2
  have h3 : (V.card * V.card - V.card : ℕ) = (V.card * (V.card - 1) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  rw [← h3]
  exact_mod_cast h2

end MinimalityExtra
