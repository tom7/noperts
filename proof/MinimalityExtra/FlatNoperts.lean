module

public import MinimalityExtra
public import MinimalityExtra.RobustNopertsExist
public import MinimalityExtra.Revolution
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Nopert

/-!
# Noperts can be arbitrarily flat

Take the body `W` of constant width from `RobustNopertsExist`, with the support function `1 + a f` and a small `a`.
Cut it by two large balls to a flat body `K` (`lens`), such that the farthest points of `W` in all directions near the
horizontal plane remain (`mem_lens`).

* `exists_flat_body`: `K` has a margin.  For any two poses take the direction of the screen from `exists_const`,
  which is nearly horizontal in the body for the inner copy.  In this direction the inner copy of `K` reaches as far as
  the inner copy of `W`, and the outer copy of `K` reaches at most as far as the outer copy of `W`.
* `flatNopertsExist`: polytopes inscribed in `K` with many vertices are flat noperts.
* `widestInPlaneIsNotRupert`: the same idea without a margin.  Some direction of the screen is horizontal in the
  inner copy, so there the inner shadow has the largest possible width.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open ConstantWidth MinimalityExtra RobustExist

namespace FlatNopert

/-- The intersection of two large balls: a flat lens about the horizontal plane. -/
noncomputable def lens (τ : ℝ) : Set ℝ³ :=
  Metric.closedBall !₂[0, 0, 4 / τ] (4 / τ + τ) ∩ Metric.closedBall !₂[0, 0, -(4 / τ)] (4 / τ + τ)

theorem norm_sub_axis (p : ℝ³) (s : ℝ) : ‖p - !₂[0, 0, s]‖ ^ 2 = ‖p‖ ^ 2 - 2 * s * p 2 + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp; ring

theorem abs_le_of_mem_lens {τ : ℝ} {p : ℝ³} (hp : p ∈ lens τ) : |p 2| ≤ τ := by
  obtain ⟨h1, h2⟩ := hp
  rw [mem_closedBall_iff_norm] at h1 h2
  have h3 := (PiLp.norm_apply_le _ 2).trans h1
  have h4 := (PiLp.norm_apply_le _ 2).trans h2
  rw [Real.norm_eq_abs] at h3 h4
  have h5 := (abs_le.mp h3).1
  have h6 := (abs_le.mp h4).2
  simp at h5 h6
  rw [abs_le]
  constructor <;> linarith

/-- Points that are not far from the origin and close to the horizontal plane lie in the lens. -/
theorem mem_lens {τ : ℝ} (hτ : 0 < τ) {p : ℝ³} (hp : ‖p‖ ≤ 2) (hz : |p 2| ≤ τ / 2) : p ∈ lens τ := by
  have hs : 0 < 4 / τ := by positivity
  have hsτ : 4 / τ * τ = 4 := by field_simp
  have hp2 : ‖p‖ ^ 2 ≤ 4 := by nlinarith only [hp, norm_nonneg p]
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hs.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hs.le
  constructor <;> rw [mem_closedBall_iff_norm] <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
    rw [norm_sub_axis] <;> nlinarith [sq_nonneg τ]

theorem isCompact_lens (τ : ℝ) : IsCompact (lens τ) :=
  (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall

theorem strictConvex_lens (τ : ℝ) : StrictConvex ℝ (lens τ) :=
  (strictConvex_closedBall ℝ _ _).inter (strictConvex_closedBall ℝ _ _)

/-- A farthest point of `K` in some direction lies on the boundary. -/
theorem mem_frontier_of_top {K : Set ℝ³} {u x : ℝ³} (hu : u ≠ 0) (hx : x ∈ K) (h : ∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) :
    x ∈ frontier K := by
  refine ⟨subset_closure hx, fun hi => ?_⟩
  obtain ⟨z, hz, hlt⟩ := exists_farther hi hu
  exact absurd (h z hz) (not_le.mpr hlt)

/-- If the support function of a set is close to `1`, the farthest points of the set in the direction `u` are close
to `u`. -/
theorem near_of_support {K : Set ℝ³} {h : ℝ³ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ u, ‖u‖ = 1 → |h u - 1| ≤ t) (hle : ∀ p ∈ K, ∀ u, ‖u‖ = 1 → ⟪u, p⟫ ≤ h u)
    {u x : ℝ³} (hu : ‖u‖ = 1) (hx : x ∈ K) (hux : ⟪u, x⟫ = h u) :
    ‖x‖ ≤ 1 + t ∧ ‖x - u‖ ^ 2 ≤ 4 * t + t ^ 2 := by
  have h1 : ‖x‖ ≤ 1 + t := by
    by_cases h0 : x = 0
    · rw [h0, norm_zero]; positivity
    have hn := norm_ne_zero_iff.mpr h0
    have hw : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 := hle x hx _ hw
    have h3 := (abs_le.mp (hh _ hw)).2
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn] at h2
    linarith
  refine ⟨h1, ?_⟩
  have h4 := (abs_le.mp (hh u hu)).1
  rw [norm_sub_sq_real, hu, real_inner_comm, hux]
  nlinarith only [ht, h1, h4, norm_nonneg x]

/-- **A flat strictly convex body with a margin.** -/
theorem exists_flat_body {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ (K : Set ℝ³) (c : ℝ), IsCompact K ∧ StrictConvex ℝ K ∧ 0 < c ∧ HasMargin K c ∧ (∀ p ∈ K, |p 2| ≤ τ) ∧
      ∃ x ∈ frontier K, ∃ y ∈ frontier K, 2 ≤ ‖x - y‖ := by
  obtain ⟨f, hf, hodd, H1, H2⟩ := exists_poly
  obtain ⟨c, hc, hm⟩ := exists_const hf hodd H1 H2 (β := τ / 4) (by positivity)
  obtain ⟨G, C, hC, hG, hT⟩ := exists_grad (hf.of_le le_top)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℝ³) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (EuclideanSpace.single 0 1) (by simp))
  -- the size of the perturbation
  obtain ⟨t, ht⟩ : ∃ t, t = τ ^ 2 / 96 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 96 := by rw [ht]; nlinarith only [hτ, hτ1]
  obtain ⟨a, ha⟩ : ∃ a, a = min (1 / (2 * C)) (t / (M + 1)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min (by positivity) (by positivity)
  have haC : a * C ≤ 1 / 2 := by
    have h1 : a ≤ 1 / (2 * C) := ha ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have haM : a * M ≤ t := by
    have h1 : a ≤ t / (M + 1) := ha ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨W, hW, hs, hle, htop⟩ := exists_body hf.continuous ha0 haC hG hT
  have hh : ∀ u : ℝ³, ‖u‖ = 1 → |1 + a * f u - 1| ≤ t := fun u hu => by
    have h1 := hM u (by simpa using hu)
    rw [Real.norm_eq_abs] at h1
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ha0]
    exact (mul_le_mul_of_nonneg_left h1 ha0.le).trans haM
  -- the farthest points in the directions near the horizontal plane remain
  have htop' : ∀ u, ‖u‖ = 1 → |u 2| ≤ τ / 4 → ∃ x ∈ W ∩ lens τ, ⟪u, x⟫ = 1 + a * f u := by
    intro u hu hu2
    obtain ⟨x, hx, hux⟩ := htop u hu
    obtain ⟨h1, h2⟩ := near_of_support (h := fun u => 1 + a * f u) ht0.le hh hle hu hx hux
    refine ⟨x, ⟨hx, mem_lens hτ (by linarith) ?_⟩, hux⟩
    have h3 : ‖x - u‖ ≤ τ / 4 := by
      refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
      have h4 : t ^ 2 ≤ t := by nlinarith only [ht, ht0, ht1]
      linarith only [ht, ht0, h4]
    have h4 := (PiLp.norm_apply_le (x - u) 2).trans h3
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h4
    have h5 := abs_le.mp h4
    have h6 := abs_le.mp hu2
    rw [abs_le]
    constructor <;> linarith only [h5, h6]
  have hle' : ∀ p ∈ W ∩ lens τ, ∀ u, ‖u‖ = 1 → ⟪u, p⟫ ≤ 1 + a * f u := fun p hp => hle p hp.1
  refine ⟨W ∩ lens τ, _, hW.inter (isCompact_lens τ), hs.inter (strictConvex_lens τ),
    (by positivity : 0 < a * c / 36), margin_of_support ha0 hc hm hle' htop',
    fun p hp => abs_le_of_mem_lens hp.2, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ³, e = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  have he1 : ‖e‖ = 1 := by simp [he]
  have he2 : e 2 = 0 := by simp [he]
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he1]; exact one_ne_zero)
  obtain ⟨x, hx, hex⟩ := htop' e he1 (by rw [he2, abs_zero]; positivity)
  obtain ⟨y, hy, hey⟩ := htop' (-e) (by rw [norm_neg, he1]) (by rw [PiLp.neg_apply, he2, neg_zero, abs_zero]; positivity)
  refine ⟨x, mem_frontier_of_top he0 hx fun q hq => ?_, y,
    mem_frontier_of_top (neg_ne_zero.mpr he0) hy fun q hq => ?_, ?_⟩
  · rw [hex]; exact hle' q hq e he1
  · rw [hey]; exact hle' q hq (-e) (by rw [norm_neg, he1])
  · have h1 := real_inner_le_norm e (x - y)
    rw [hodd, inner_neg_left] at hey
    rw [he1, one_mul, inner_sub_right] at h1
    linarith

end FlatNopert

namespace MinimalityExtra
open FlatNopert

theorem flatNopertsExist : FlatNopertsExist := by
  intro ε hε
  obtain ⟨K, c, hK, hs, hc, hm, hz, x, hx, y, hy, hxy⟩ := exists_flat_body (lt_min hε one_pos) (min_le_right ε 1)
  obtain ⟨N, hN⟩ := exists_robust_nopert_through hK hs hc hm (F₀ := {x, y}) (Set.toFinite _)
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, h1, h2, h3⟩ := hN n hn
  obtain ⟨i, rfl⟩ := h2 (Set.mem_insert _ _)
  obtain ⟨j, rfl⟩ := h2 (Set.mem_insert_of_mem _ rfl)
  exact ⟨v, fun k => (hz _ (hK.isClosed.frontier_subset (h1 k))).trans (min_le_left _ _),
    ⟨i, j, by linarith⟩, h3⟩

theorem noFlatnessConstant : NoFlatnessConstant := by
  intro c hc
  obtain ⟨N, hN⟩ := flatNopertsExist (c / 4) (by positivity)
  obtain ⟨v, hz, ⟨i, j, hij⟩, -, hint, δ, hδ, hR⟩ := hN N le_rfl
  refine ⟨Finset.univ.image v, EuclideanSpace.single 2 1, -(c / 4), c / 2, v i, v j,
    (isNopert_iff _).2 ⟨by simpa using hint, hR v fun k => by simpa using hδ⟩, by simp, ?_,
    by simp, by simp, ?_⟩
  · intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    have h1 : ⟪(EuclideanSpace.single 2 1 : ℝ³), v k⟫ = v k 2 := by
      simp [EuclideanSpace.inner_single_left]
    have h2 := abs_le.mp (hz k)
    rw [h1]
    constructor <;> linarith
  · nlinarith

theorem widestInPlaneIsNotRupert : WidestInPlaneIsNotRupert := by
  intro K d ν hne hK hle hge Ri hRi o Ro hRo hsub
  obtain ⟨m, hm, h⟩ := exists_unit_perp (proj_xy (Ri.toEuclideanLin ν))
  rw [← inner_back] at h
  have h1 := Revolution.width_lt hne hK hsub (m := m) (norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero))
  have h2 := hle (back Ro m) (by rw [norm_back hRo, hm])
  have h3 := hge (back Ri m) (by rw [norm_back hRi, hm]) h
  linarith

theorem greatCircleIsNotRupert : GreatCircleIsNotRupert := by
  intro K z ν r hr hK hKB hcirc
  have hpt : ∀ u : ℝ³, ‖u‖ = 1 → ⟪u, ν⟫ = 0 → z + r • u ∈ K ∧ z - r • u ∈ K := fun u hu h => by
    have h' : ⟪ν, u⟫ = 0 := by rw [real_inner_comm]; exact h
    constructor <;> apply hcirc
    · rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
    · rw [add_sub_cancel_left, inner_smul_right, h', mul_zero]
    · rw [sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
    · rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, h', mul_zero, neg_zero]
  refine widestInPlaneIsNotRupert K (2 * r) ν ?_ hK (fun u hu => ?_) fun u hu h => ?_
  · obtain ⟨m, hm, h⟩ := exists_unit_perp (proj_xy ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin ν))
    rw [← inner_back] at h
    exact ⟨_, (hpt _ (by rw [norm_back (one_mem _), hm]) h).1⟩
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := abs_real_inner_le_norm u (a - b)
    have h2 := dist_triangle_right a b z
    have h3 := Metric.mem_closedBall.mp (hKB ha)
    have h4 := Metric.mem_closedBall.mp (hKB hb)
    rw [hu, one_mul, inner_sub_right, ← dist_eq_norm] at h1
    rw [Real.dist_eq]
    linarith
  · obtain ⟨h1, h2⟩ := hpt u hu h
    have h3 := (le_abs_self _).trans (Metric.dist_le_diam_of_mem
      ((hK.image (f := fun p => ⟪u, p⟫) (by fun_prop)).isBounded) ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩)
    simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu] at h3
    linarith

end MinimalityExtra
