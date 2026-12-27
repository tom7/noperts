module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.ConstantWidth
import MinimalityExtra.SeptopertUnique
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Robust Noperts from a strictly convex body with a margin

* `sub_le_of_close`: let `h K u` be the largest `⟪u, x⟫` over `x ∈ K`.  If the points of `K` and `P` that
  reach farthest along `u` have distance at most `δ`, for each `u`, then `h K - h P` changes by at most
  `δ ‖a - b‖` between `a` and `b`.  Go from `b` to `a` in `n` equal steps.  In each step the change is at
  most the change predicted by the farthest points at the two ends, and the error terms telescope.  This
  gives `marginOfNearbySolid`.
* `exists_modulus`: for a strictly convex body, a point that reaches almost as far along `u` as the farthest
  point is close to it, uniformly in `u`.  So the vertices of a finite net of the boundary, with any further
  boundary points, are close to the farthest points of the body.
* `rigid_of_margin`: the inner copy is seen along `u`, and the outer copy is moved backwards, by a small turn
  about `-ω`.  Every vertex that is extreme in the inner copy then has to move outward.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open Minimality hiding cross

namespace Margin
open ConstantWidth MinimalityExtra

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## The margin of a nearby solid -/

section support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first `k` steps of the walk from `b` in the direction `D`. -/
theorem walk {X Y : E → E} (hX : ∀ u w, ⟪u, X w⟫ ≤ ⟪u, X u⟫) (hY : ∀ u w, ⟪u, Y w⟫ ≤ ⟪u, Y u⟫)
    {δ : ℝ} (h : ∀ u, ‖X u - Y u‖ ≤ δ) (b D : E) {e : ℝ} (he : 0 ≤ e) (k : ℕ) :
    (⟪b + (k * e) • D, X (b + (k * e) • D)⟫ - ⟪b + (k * e) • D, Y (b + (k * e) • D)⟫) -
      (⟪b, X b⟫ - ⟪b, Y b⟫) ≤
        k * (e * (δ * ‖D‖)) + e * (⟪D, Y (b + (k * e) • D)⟫ - ⟪D, Y b⟫) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, hu⟩ : ∃ u, u = b + (k * e) • D := ⟨_, rfl⟩
    have hw : b + (((k + 1 : ℕ) : ℝ) * e) • D = u + e • D := by
      rw [hu]; push_cast; module
    rw [← hu] at ih
    rw [hw]
    have h1 := hX u (u + e • D)
    have h2 := hY (u + e • D) u
    have h3 : ⟪D, X (u + e • D) - Y (u + e • D)⟫ ≤ δ * ‖D‖ :=
      (real_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))
    have h4 := mul_le_mul_of_nonneg_left h3 he
    rw [inner_sub_right] at h4
    simp only [inner_add_left, real_inner_smul_left] at h2 ⊢
    push_cast
    linarith

theorem sub_le_of_close {X Y : E → E} (hX : ∀ u w, ⟪u, X w⟫ ≤ ⟪u, X u⟫)
    (hY : ∀ u w, ⟪u, Y w⟫ ≤ ⟪u, Y u⟫) {δ : ℝ} (h : ∀ u, ‖X u - Y u‖ ≤ δ) (a b : E) :
    (⟪a, X a⟫ - ⟪a, Y a⟫) - (⟪b, X b⟫ - ⟪b, Y b⟫) ≤ δ * ‖a - b‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪a - b, Y a⟫ - ⟪a - b, Y b⟫ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|C| / ε)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 ≤ |C| / ε).trans_lt hn
  have h1 := walk hX hY h b (a - b) (e := 1 / n) (by positivity) n
  rw [mul_one_div_cancel hn0.ne', one_smul, add_sub_cancel, ← hC, ← mul_assoc,
    mul_one_div_cancel hn0.ne', one_mul] at h1
  have h2 : 1 / n * C ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [one_div, inv_mul_le_iff₀ hn0]
    exact (le_abs_self C).trans hn.le
  linarith

end support

theorem back_sub_inner (Ri Ro : M₃) (m : ℝ²) (x : ℝ³) :
    ⟪back Ri m - back Ro m, x⟫ = ⟪m, proj_xy (Ri.toEuclideanLin x) - proj_xy (Ro.toEuclideanLin x)⟫ := by
  rw [inner_sub_left, inner_back, inner_back, inner_sub_right]

/-- The distance of the two directions is at most the distance of the rotations. -/
theorem exists_unit (Ri Ro : M₃) {m : ℝ²} (hm : ‖m‖ = 1) (h : back Ri m ≠ back Ro m) :
    ∃ x : ℝ³, ‖x‖ = 1 ∧ ‖back Ri m - back Ro m‖ ≤ ‖Ri.toEuclideanLin x - Ro.toEuclideanLin x‖ := by
  have hpos : 0 < ‖back Ri m - back Ro m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨‖back Ri m - back Ro m‖⁻¹ • (back Ri m - back Ro m), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · obtain ⟨x, hx⟩ : ∃ x, x = ‖back Ri m - back Ro m‖⁻¹ • (back Ri m - back Ro m) := ⟨_, rfl⟩
    rw [← hx]
    have h1 : ⟪back Ri m - back Ro m, x⟫ = ‖back Ri m - back Ro m‖ := by
      rw [hx, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have h2 : proj_xy (Ri.toEuclideanLin x) - proj_xy (Ro.toEuclideanLin x) =
        proj_xy (Ri.toEuclideanLin x - Ro.toEuclideanLin x) := by
      ext i; fin_cases i <;> simp [proj_xy]
    rw [← h1, back_sub_inner, h2]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hm, one_mul]
    exact RupertStab.proj_norm _

theorem margin_of_nearby {K P : Set ℝ³} {c δ : ℝ} (hK : HasMargin K c) (hδ : δ ≤ c)
    (h : ∀ u : ℝ³, u ≠ 0 → ∃ x ∈ K, ∃ y ∈ P, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) ∧ (∀ q ∈ P, ⟪u, q⟫ ≤ ⟪u, y⟫) ∧
      ‖x - y‖ ≤ δ) : HasMargin P (c - δ) := by
  -- in the direction `0` all points reach equally far
  have h' : ∀ u : ℝ³, ∃ x ∈ K, ∃ y ∈ P, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) ∧ (∀ q ∈ P, ⟪u, q⟫ ≤ ⟪u, y⟫) ∧
      ‖x - y‖ ≤ δ := by
    intro u
    by_cases hu : u = 0
    · obtain ⟨x, hx, y, hy, -, -, hxy⟩ := h (EuclideanSpace.single 0 1) (by
        intro h0; simpa using congrArg norm h0)
      exact ⟨x, hx, y, hy, by simp [hu], by simp [hu], hxy⟩
    · exact h u hu
  choose X hXK Y hYP hX hY hXY using h'
  intro Ri hRi Ro hRo o
  obtain ⟨m, hm, p, hp, hpq⟩ := hK Ri hRi Ro hRo o
  refine ⟨m, hm, Y (back Ri m), hYP _, fun q hq x hx => ?_⟩
  have h1 := sub_le_of_close (fun u w => hX u _ (hXK w)) (fun u w => hY u _ (hYP w)) hXY
    (back Ri m) (back Ro m)
  have h2 := hX (back Ri m) p hp
  have h3 := hY (back Ro m) q hq
  have hW := hpq (X (back Ro m)) (hXK _)
  obtain ⟨W, hWe⟩ : ∃ W, W = ⟪m, o + proj_xy (Ri.toEuclideanLin p) -
    proj_xy (Ro.toEuclideanLin (X (back Ro m)))⟫ := ⟨_, rfl⟩
  rw [← hWe] at hW
  have h4 : W - δ * ‖back Ri m - back Ro m‖ ≤
      ⟪m, o + proj_xy (Ri.toEuclideanLin (Y (back Ri m))) - proj_xy (Ro.toEuclideanLin q)⟫ := by
    rw [hWe]
    simp only [inner_add_right, inner_sub_right, ← inner_back]
    linarith
  refine le_trans ?_ h4
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hXY 0)
  have h5 := hW x hx
  by_cases hab : back Ri m = back Ro m
  · rw [hab, sub_self, norm_zero, mul_zero, sub_zero]
    linarith only [h5, mul_nonneg hδ0 (norm_nonneg (Ri.toEuclideanLin x - Ro.toEuclideanLin x))]
  obtain ⟨z, hz, hzl⟩ := exists_unit Ri Ro hm hab
  have h6 := hW z hz
  have hc : 0 ≤ c := hδ0.trans hδ
  have h7 := mul_le_mul_of_nonneg_left hzl hc
  rcases le_total ‖back Ri m - back Ro m‖ ‖Ri.toEuclideanLin x - Ro.toEuclideanLin x‖ with h8 | h8
  · linarith [mul_le_mul_of_nonneg_left h8 hδ0]
  · linarith [mul_le_mul_of_nonneg_left h8 (sub_nonneg.mpr hδ)]

/-! ## Polytopes inscribed in a strictly convex body -/

section inscribed

variable {K : Set ℝ³}

theorem eq_of_top (hs : StrictConvex ℝ K) {u x y : ℝ³} (hu : u ≠ 0) (hx : x ∈ K) (hy : y ∈ K)
    (hmax : ∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) (hle : ⟪u, x⟫ ≤ ⟪u, y⟫) : x = y := by
  by_contra hne
  obtain ⟨z, hz, hlt⟩ := exists_farther
    (hs hx hy hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) hu
  have := hmax z hz
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hlt
  linarith only [hle, hlt, this]

/-- The points of `K` that reach almost as far along `u` as `x` are close to `x`. -/
theorem exists_modulus (hK : IsCompact K) (hs : StrictConvex ℝ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ u : ℝ³, ‖u‖ = 1 → ∀ x ∈ K, ∀ y ∈ K, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) →
      ⟪u, x⟫ - ⟪u, y⟫ < η → ‖x - y‖ < δ := by
  obtain ⟨C, hC⟩ : ∃ C : Set (ℝ³ × ℝ³ × ℝ³), C = (Metric.sphere 0 1 ×ˢ K ×ˢ K) ∩
      ({t | ∀ q ∈ K, ⟪t.1, q⟫ ≤ ⟪t.1, t.2.1⟫} ∩ {t | δ ≤ ‖t.2.1 - t.2.2‖}) := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hC]
    refine ((isCompact_sphere _ _).prod (hK.prod hK)).inter_right (IsClosed.inter ?_ ?_)
    · have : {t : ℝ³ × ℝ³ × ℝ³ | ∀ q ∈ K, ⟪t.1, q⟫ ≤ ⟪t.1, t.2.1⟫} =
          ⋂ q ∈ K, {t | ⟪t.1, q⟫ ≤ ⟪t.1, t.2.1⟫} := by ext t; simp
      rw [this]
      exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  rcases C.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun u hu x hx y hy hmax _ => ?_⟩
    by_contra hcon
    have : (u, x, y) ∈ C := by
      rw [hC]; exact ⟨⟨by simpa using hu, hx, hy⟩, hmax, not_lt.mp hcon⟩
    rw [h0] at this
    exact this
  · obtain ⟨⟨u₀, x₀, y₀⟩, ht, hmin⟩ := hCc.exists_isMinOn hne
      (f := fun t => ⟪t.1, t.2.1⟫ - ⟪t.1, t.2.2⟫) (by fun_prop)
    have ht' := ht
    rw [hC] at ht'
    obtain ⟨⟨hu, hx, hy⟩, hmax, hd⟩ := ht'
    refine ⟨⟪u₀, x₀⟫ - ⟪u₀, y₀⟫, ?_, fun u hu x hx y hy hmax hlt => ?_⟩
    · by_contra hcon
      have h1 : x₀ = y₀ := eq_of_top hs (norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp hu]; exact one_ne_zero)) hx hy hmax (by linarith [not_lt.mp hcon])
      have h2 : δ ≤ ‖x₀ - y₀‖ := hd
      rw [h1, sub_self, norm_zero] at h2
      linarith
    · by_contra hcon
      have h1 : (u, x, y) ∈ C := by
        rw [hC]; exact ⟨⟨by simpa using hu, hx, hy⟩, hmax, not_lt.mp hcon⟩
      have h2 : ⟪u₀, x₀⟫ - ⟪u₀, y₀⟫ ≤ ⟪u, x⟫ - ⟪u, y⟫ := hmin h1
      linarith

/-- Finite sets on the boundary that contain a fine net satisfy the hypothesis of `margin_of_nearby`. -/
theorem exists_net (hK : IsCompact K) (hs : StrictConvex ℝ K) (hne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set ℝ³, F.Finite ∧ F ⊆ frontier K ∧ ∀ S : Set ℝ³, S.Finite → F ⊆ S → S ⊆ frontier K →
      ∀ u : ℝ³, u ≠ 0 → ∃ x ∈ K, ∃ y ∈ S, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) ∧ (∀ q ∈ S, ⟪u, q⟫ ≤ ⟪u, y⟫) ∧
        ‖x - y‖ ≤ δ := by
  obtain ⟨η, hη, hmod⟩ := exists_modulus hK hs hδ
  have hfK : frontier K ⊆ K := hK.isClosed.frontier_subset
  obtain ⟨F, hFs, hF, hcov⟩ := (hK.of_isClosed_subset isClosed_frontier hfK).finite_cover_balls hη
  refine ⟨F, hF, hFs, fun S hS hFS hSK u hu => ?_⟩
  have hc : Continuous fun p : ℝ³ => ⟪u, p⟫ := by fun_prop
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have hxm' : ∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫ := fun q hq => hxm hq
  have hxf : x ∈ frontier K := by
    refine ⟨subset_closure hx, fun hi => ?_⟩
    obtain ⟨z, hz, hlt⟩ := exists_farther hi hu
    exact absurd (hxm' z hz) (not_le.mpr hlt)
  obtain ⟨s, hsF, hsx⟩ := Set.mem_iUnion₂.mp (hcov hxf)
  obtain ⟨y, hy, hym⟩ := Set.exists_max_image S (fun p => ⟪u, p⟫) hS ⟨s, hFS hsF⟩
  refine ⟨x, hx, y, hy, hxm', hym, (hmod (‖u‖⁻¹ • u) ?_ x hx y (hfK (hSK hy)) ?_ ?_).le⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro q hq
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hxm' q hq) (by positivity)
  · have hpos := norm_pos_iff.mpr hu
    have h1 : ⟪u, x⟫ - ⟪u, y⟫ ≤ ‖u‖ * ‖x - s‖ := by
      have := hym s (hFS hsF)
      have h2 := real_inner_le_norm u (x - s)
      rw [inner_sub_right] at h2
      linarith
    rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub, inv_mul_lt_iff₀ hpos]
    refine h1.trans_lt ?_
    rw [Metric.mem_ball, dist_eq_norm] at hsx
    exact mul_lt_mul_of_pos_left hsx hpos

theorem frontier_infinite (hK : IsCompact K) (hi : (interior K).Nonempty) : (frontier K).Infinite := by
  intro hfin
  have hrank : 1 < Module.rank ℝ ℝ³ := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hconn := (Set.Countable.isPathConnected_compl_of_one_lt_rank hrank hfin.countable).isConnected.isPreconnected
  obtain ⟨z, hz⟩ : ∃ z, z ∉ K := by
    by_contra hcon
    push Not at hcon
    exact noncompact_univ ℝ³ (Set.eq_univ_of_forall hcon ▸ hK)
  obtain ⟨x, hx⟩ := hi
  have hsplit : (frontier K)ᶜ ⊆ interior K ∪ Kᶜ := by
    intro p hp
    by_cases hpK : p ∈ K
    · left
      by_contra hpi
      exact hp ⟨subset_closure hpK, hpi⟩
    · exact Or.inr hpK
  obtain ⟨p, -, hp1, hp2⟩ := hconn _ _ isOpen_interior hK.isClosed.isOpen_compl hsplit
    ⟨x, fun h => h.2 hx, hx⟩ ⟨z, fun h => hz (hK.isClosed.frontier_subset h), hz⟩
  exact hp2 (interior_subset hp1)

/-- A single point has no positive margin. -/
theorem not_subsingleton {c : ℝ} (hc : 0 < c) (h : HasMargin K c) : ¬ K.Subsingleton := by
  intro hsub
  obtain ⟨-, -, p₀, hp₀, -⟩ := h 1 (one_mem _) 1 (one_mem _) 0
  obtain ⟨m, -, p, hp, hq⟩ := h Robust.halfTurn Robust.halfTurn_mem 1 (one_mem _)
    (proj_xy ((1 : M₃).toEuclideanLin p₀) - proj_xy (Robust.halfTurn.toEuclideanLin p₀))
  have h1 := hq p₀ hp₀ (EuclideanSpace.single 0 1) (by simp)
  rw [hsub hp hp₀, sub_add_cancel, sub_self, inner_zero_right] at h1
  have h2 : Robust.halfTurn.toEuclideanLin (EuclideanSpace.single 0 1 : ℝ³) -
      (1 : M₃).toEuclideanLin (EuclideanSpace.single 0 1) ≠ 0 := by
    intro h0
    have := congrFun (congrArg (fun x : ℝ³ => x.ofLp) h0) 0
    norm_num [Robust.halfTurn, Robust.tel_apply] at this
  linarith only [h1, mul_pos hc (norm_pos_iff.mpr h2)]

/-- Distinct boundary points of a strictly convex body are the vertices of their convex hull. -/
theorem vertex_of_frontier (hK : IsCompact K) (hs : StrictConvex ℝ K) {n : ℕ} {v : Fin n → ℝ³}
    (hinj : Function.Injective v) (hv : ∀ i, v i ∈ frontier K) (i : Fin n) :
    v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  have hfK : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hext : v i ∈ K.extremePoints ℝ := by
    refine ⟨hfK (hv i), fun a ha b hb hab => ?_⟩
    by_contra hne
    have hab' : a ≠ b := by
      rintro rfl
      rw [openSegment_same] at hab
      exact hne hab.symm
    obtain ⟨s, t, h1, h2, h3, h4⟩ := hab
    exact (hv i).2 (h4 ▸ hs ha hb hab' h1 h2 h3)
  have hconv := (hs.convex.mem_extremePoints_iff_convex_sdiff.mp hext).2
  intro hmem
  refine (convexHull_min ?_ hconv hmem).2 rfl
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨hfK (hv j), fun h => hj (hinj h)⟩

/-- Inscribed polytopes with nearly the same margin. Finitely many boundary points can be prescribed as
vertices. -/
theorem inscribed (hK : IsCompact K) (hs : StrictConvex ℝ K) {c c' : ℝ} (h : HasMargin K c)
    (hc' : 0 ≤ c') (hlt : c' < c) {F₀ : Set ℝ³} (hF₀ : F₀.Finite) (hF₀K : F₀ ⊆ frontier K) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧ F₀ ⊆ Set.range v ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧ HasMargin (Set.range v) c' := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp (not_subsingleton (hc'.trans_lt hlt) h)
  have hi : (interior K).Nonempty :=
    ⟨_, hs hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩
  have : Infinite (frontier K) := (frontier_infinite hK hi).to_subtype
  obtain ⟨F, hF, hFK, hnet⟩ := exists_net hK hs ⟨x, hx⟩ (sub_pos.mpr hlt)
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (frontier K), F ∪ F₀ ⊆ Subtype.val '' (F' : Set (frontier K)) :=
    ⟨((hF.union hF₀).preimage Subtype.val_injective.injOn).toFinset, fun p hp =>
      ⟨⟨p, Set.union_subset hFK hF₀K hp⟩, by simpa using hp, rfl⟩⟩
  refine ⟨F'.card, fun n hn => ?_⟩
  obtain ⟨S, hFS, hS⟩ := Infinite.exists_superset_card_eq F' n hn
  let e := (S.equivFinOfCardEq hS).symm
  let v : Fin n → ℝ³ := fun i => (e i).1.1
  have hv : ∀ i, v i ∈ frontier K := fun i => (e i).1.2
  have hinj : Function.Injective v := fun i j hij => e.injective (Subtype.ext (Subtype.ext hij))
  have hrange : F ∪ F₀ ⊆ Set.range v := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hF' hp
    exact ⟨e.symm ⟨q, hFS hq⟩, by simp [v]⟩
  refine ⟨v, hv, Set.subset_union_right.trans hrange, vertex_of_frontier hK hs hinj hv, ?_⟩
  have h1 := margin_of_nearby h (by linarith : c - c' ≤ c)
    (hnet (Set.range v) (Set.finite_range v) (Set.subset_union_left.trans hrange)
      (by rintro _ ⟨i, rfl⟩; exact hv i))
  rwa [sub_sub_cancel] at h1

end inscribed

/-! ## The margin of finitely many points -/

section finite

variable {n : ℕ} {v : Fin n → ℝ³} {c : ℝ}

theorem eq_of_fit (hc : 0 < c) (h : HasMargin (Set.range v) c) {Ri Ro : M₃} (hRi : Ri ∈ SO3)
    (hRo : Ro ∈ SO3) {o : ℝ²} (hfit : ShadowFits v Ri o Ro) : Ri = Ro := by
  obtain ⟨m, -, _, ⟨i, rfl⟩, hq⟩ := h Ri hRi Ro hRo o
  obtain ⟨j, hj⟩ : ∃ j, ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫ ≤ ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ := by
    by_contra hcon
    push Not at hcon
    have := convexHull_min (t := {y | ⟪m, y⟫ < ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫})
      (by rintro _ ⟨j, rfl⟩; exact hcon j) (convex_halfSpace_lt (innerₗ ℝ² m).isLinear _) (hfit i)
    exact lt_irrefl _ (Set.mem_ofPred_eq ▸ this)
  have hx : ∀ x : ℝ³, ‖x‖ = 1 → Ri.toEuclideanLin x = Ro.toEuclideanLin x := by
    intro x hx
    have h1 := hq _ ⟨j, rfl⟩ x hx
    rw [inner_sub_right] at h1
    have h2 : ‖Ri.toEuclideanLin x - Ro.toEuclideanLin x‖ ≤ 0 := by
      by_contra hcon
      linarith only [hj, h1, mul_pos hc (not_le.mp hcon)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  ext i k
  have h1 := congrFun (congrArg (fun x : ℝ³ => x.ofLp) (hx (EuclideanSpace.single k 1) (by simp))) i
  fin_cases k <;> simpa [Robust.tel_apply] using h1

/-- Some unit vector is moved by the rotation about `ω`. -/
theorem exists_moved {ω : ℝ³} (hω : ω ≠ 0) : ∃ x : ℝ³, ‖x‖ = 1 ∧ 0 < ‖cross ω x‖ := by
  by_contra hcon
  push Not at hcon
  have h : ∀ k : Fin 3, cross ω (EuclideanSpace.single k 1) = 0 := fun k =>
    norm_le_zero_iff.mp (hcon _ (by simp))
  apply hω
  have h0 := congrArg (fun x : ℝ³ => x.ofLp) (h 0)
  have h1 := congrArg (fun x : ℝ³ => x.ofLp) (h 1)
  have a1 := congrFun h0 1
  have a2 := congrFun h0 2
  have a3 := congrFun h1 2
  simp [cross] at a1 a2 a3
  ext i
  fin_cases i <;> simp [a1, a2, a3]

theorem rigid_of_margin (hc : 0 < c) (h : HasMargin (Set.range v) c) : RigidToFirstOrder v := by
  intro u ω τ hu hω
  obtain ⟨R, hR, r, -, hRu⟩ := exists_rotation_to_ez u hu
  obtain ⟨x, hx, hL⟩ := exists_moved hω
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, ‖cross ω (cross ω (v i))‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun i _ => norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s, s = c * ‖cross ω x‖ / (M + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsM : s * M < c * ‖cross ω x‖ := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [mul_pos hc hL]
  -- the outer copy is turned by a small angle about `-ω`
  obtain ⟨C, hC, hCz⟩ := NearSept.exists_turn_SO3 ω (-s)
  have hcr : ∀ a b : ℝ³, Minimality.cross a b = cross a b := fun _ _ => rfl
  simp only [hcr] at hCz
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * s / (1 + s ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hsub : ∀ z, z - C.toEuclideanLin z = k • (cross ω z - s • cross ω (cross ω z)) := by
    intro z
    rw [hCz, hk, neg_sq, mul_neg, neg_div]
    module
  have hmul : ∀ z, (R * C).toEuclideanLin z = R.toEuclideanLin (C.toEuclideanLin z) := by
    intro z
    ext i
    simp only [Robust.tel_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  obtain ⟨m, hm, p, hp, hq⟩ := h R hR (R * C) (mul_mem hR hC) (k • proj_xy (R.toEuclideanLin τ))
  have hm1 : ‖back R m‖ = 1 := by rw [norm_back hR, hm]
  refine ⟨back R m, ?_, fun i hi => ?_⟩
  · rw [inner_back, hRu]
    simp [PiLp.inner_apply, Fin.sum_univ_two, proj_xy, ez]
  have h1 := hq (v i) ⟨i, rfl⟩ x hx
  obtain ⟨j, rfl⟩ := hp
  have h2 := hi j
  rw [hmul, hmul, ← map_sub, RupertStab.rot_norm hR, hsub, norm_smul, Real.norm_of_nonneg hk0.le,
    inner_sub_right, inner_add_right, inner_smul_right, ← inner_back, ← inner_back, ← inner_back] at h1
  have h3 : ⟪back R m, C.toEuclideanLin (v i)⟫ = ⟪back R m, v i⟫ -
      k * (⟪back R m, cross ω (v i)⟫ - s * ⟪back R m, cross ω (cross ω (v i))⟫) := by
    have := congrArg (fun y => ⟪back R m, y⟫) (hsub (v i))
    simp only [inner_sub_right, inner_smul_right] at this
    linarith only [this]
  rw [h3] at h1
  have h4 : ‖cross ω x‖ ≤ ‖cross ω x - s • cross ω (cross ω x)‖ := by
    have a1 := real_inner_le_norm (cross ω x - s • cross ω (cross ω x)) (cross ω x)
    have a0 : ⟪cross ω (cross ω x), cross ω x⟫ = 0 := NearSept.inner_cross_self ω (cross ω x)
    rw [inner_sub_left, real_inner_smul_left, a0, mul_zero, sub_zero,
      real_inner_self_eq_norm_sq, sq] at a1
    exact le_of_mul_le_mul_right a1 hL
  have h5 : -M ≤ ⟪back R m, cross ω (cross ω (v i))⟫ := by
    have a1 := neg_le_of_abs_le (abs_real_inner_le_norm (back R m) (cross ω (cross ω (v i))))
    have a2 : ‖cross ω (cross ω (v i))‖ ≤ M := hM ▸
      Finset.single_le_sum (f := fun i => ‖cross ω (cross ω (v i))‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
    rw [hm1, one_mul] at a1
    linarith
  have h6 : k * (c * ‖cross ω x‖) ≤ k * (⟪back R m, τ⟫ + ⟪back R m, cross ω (v i)⟫ -
      s * ⟪back R m, cross ω (cross ω (v i))⟫) := by
    have := mul_le_mul_of_nonneg_left h4 (mul_pos hk0 hc).le
    linarith
  have h7 := le_of_mul_le_mul_left h6 hk0
  have h8 := mul_le_mul_of_nonneg_left h5 hs0.le
  rw [inner_add_right]
  linarith

/-- A nonempty family that is rigid to first order spans a solid: points in a plane with normal `ν`, seen
along `ν`, can be turned about an axis in the plane without a change of the shadow to first order. -/
theorem solid_of_rigid (hn : 0 < n) (h : RigidToFirstOrder v) :
    (interior (convexHull ℝ (Set.range v))).Nonempty := by
  by_contra hcon
  obtain ⟨ν, hν, d, hd⟩ : ∃ ν : ℝ³, ν ≠ 0 ∧ ∃ d : ℝ, ∀ i, ⟪ν, v i⟫ = d := by
    have hcop : Coplanar ℝ (Set.range v) := by
      rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨v ⟨0, hn⟩, Set.mem_range_self _⟩]
        at hcon
      have h1 := Submodule.finrank_lt hcon
      rw [finrank_euclideanSpace_fin] at h1
      rw [coplanar_iff_finrank_le_two]
      omega
    obtain ⟨ν, hν, d, hd⟩ := exists_plane_of_coplanar hcop
    exact ⟨ν, hν, d, fun i => hd _ ⟨i, rfl⟩⟩
  obtain ⟨ω, hω, hνω⟩ := Robust.exists_orthogonal hν
  obtain ⟨m, hm, hi⟩ := h ν ω (-(d / ⟪ν, ν⟫) • cross ω ν) hν hω
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, him⟩ := Finite.exists_max fun j => ⟪m, v j⟫
  have h1 := hi i him
  have hνν : 0 < ⟪ν, ν⟫ := real_inner_self_pos.mpr hν
  have key : ⟪ν, ν⟫ * ⟪m, cross ω (v i)⟫ = d * ⟪m, cross ω ν⟫ := by
    rw [← hd i]
    simp only [Robust.inner3, cross] at hm hνω ⊢
    simp
    linear_combination (ν 0 * (ω 1 * v i 2 - ω 2 * v i 1) + ν 1 * (ω 2 * v i 0 - ω 0 * v i 2) +
        ν 2 * (ω 0 * v i 1 - ω 1 * v i 0)) * hm +
      (m 0 * (ν 1 * v i 2 - ν 2 * v i 1) + m 1 * (ν 2 * v i 0 - ν 0 * v i 2) +
        m 2 * (ν 0 * v i 1 - ν 1 * v i 0)) * hνω
  rw [inner_add_right, inner_smul_right] at h1
  have h2 : ⟪m, cross ω (v i)⟫ = d / ⟪ν, ν⟫ * ⟪m, cross ω ν⟫ := by
    rw [div_mul_eq_mul_div, eq_div_iff hνν.ne', ← key]; ring
  rw [h2] at h1
  linarith

end finite

end Margin

namespace MinimalityExtra

theorem marginOfNearbySolid : MarginOfNearbySolid := fun _ _ _ _ hK hδ h =>
  Margin.margin_of_nearby hK hδ h

theorem inscribedPolytopesHaveMargin : InscribedPolytopesHaveMargin := by
  intro K c c' hK hs h hc' hlt
  obtain ⟨N, hN⟩ := Margin.inscribed hK hs h hc' hlt Set.finite_empty (Set.empty_subset _)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, h1, -, h2, h3⟩ := hN n hn
  exact ⟨v, h1, h2, h3⟩

theorem marginImpliesRigid : MarginImpliesRigid := fun _ _ _ hc h =>
  ⟨Margin.rigid_of_margin hc h, fun _ hRi _ hRo _ hfit => Margin.eq_of_fit hc h hRi hRo hfit⟩

/-- `RobustNopertsFromMargin`, where finitely many boundary points are prescribed as vertices. -/
theorem exists_robust_nopert_through {K : Set ℝ³} {c : ℝ} (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (hc : 0 < c) (h : HasMargin K c) {F₀ : Set ℝ³} (hF₀ : F₀.Finite) (hF₀K : F₀ ⊆ frontier K) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧ F₀ ⊆ Set.range v ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range v))).Nonempty ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w) := by
  obtain ⟨N, hN⟩ := Margin.inscribed hK hs h (half_pos hc).le (half_lt_self hc) hF₀ hF₀K
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, h1, h0, h2, h3⟩ := hN n hn
  obtain ⟨h4, h5⟩ := marginImpliesRigid n v _ (half_pos hc) h3
  obtain ⟨-, -, _, ⟨i, -⟩, -⟩ := h3 1 (one_mem _) 1 (one_mem _) 0
  exact ⟨v, h1, h0, h2, Margin.solid_of_rigid i.pos h4, rigidNopertIsRobust n v h4 h5⟩

theorem robustNopertsFromMargin : RobustNopertsFromMargin := by
  intro K c hK hs hc h
  obtain ⟨N, hN⟩ := exists_robust_nopert_through hK hs hc h Set.finite_empty (Set.empty_subset _)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, h1, -, h2⟩ := hN n hn
  exact ⟨v, h1, h2⟩

end MinimalityExtra
