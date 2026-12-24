module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import Rupert.Set
public import MinimalityExtra.RupertStable

/-!
# Bodies of constant width are not Rupert

Let the inner shadow lie in the outer one.  In each screen direction `m` both have the same width, so they
also reach equally far along `m` (`exists_top`).  Hence the inner shadow does not lie in the interior of the
outer one, and if both are convex, they are equal.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open Minimality hiding cross

namespace ConstantWidth

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The direction in space that the pose `R` turns to the screen direction `m`. -/
noncomputable def back (R : M₃) (m : ℝ²) : ℝ³ := Rᵀ.toEuclideanLin !₂[m 0, m 1, 0]

theorem inner_back (R : M₃) (m : ℝ²) (p : ℝ³) :
    ⟪back R m, p⟫ = ⟪m, proj_xy (R.toEuclideanLin p)⟫ := by
  rw [Robust.inner3]
  simp only [back, Robust.tel_apply, PiLp.inner_apply, Fin.sum_univ_two, proj_xy, Matrix.transpose_apply]
  simp; ring

theorem norm_back {R : M₃} (hR : R ∈ SO3) (m : ℝ²) : ‖back R m‖ = ‖m‖ := by
  rw [back, RupertStab.rot_norm (Robust.transpose_mem hR), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

/-- Near an interior point of `S` there are points of `S` farther along `m`. -/
theorem exists_farther {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {x m : E}
    (hx : x ∈ interior S) (hm : m ≠ 0) : ∃ y ∈ S, ⟪m, x⟫ < ⟪m, y⟫ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx
  have hpos := norm_pos_iff.mpr hm
  refine ⟨x + (δ / 2 / ‖m‖) • m, interior_subset (hball ?_), ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hpos.ne']
    linarith
  · rw [inner_add_right, inner_smul_right]
    have : 0 < δ / 2 / ‖m‖ * ⟪m, m⟫ := mul_pos (by positivity) (real_inner_self_pos.mpr hm)
    linarith

/-- If a shifted shadow lies in another one and both have the same width along `m`, then some point of the
inner shadow reaches as far along `m` as the outer shadow. -/
theorem exists_top {K : Set ℝ³} (hne : K.Nonempty) (hK : IsCompact K) {d : ℝ}
    (hd : ∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) {Ri Ro : M₃} (hRi : Ri ∈ SO3)
    (hRo : Ro ∈ SO3) {o : ℝ²}
    (hsub : { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆ { proj_xy (Ro.toEuclideanLin p) | p ∈ K })
    {m : ℝ²} (hm : ‖m‖ = 1) :
    ∃ p ∈ K, ∀ q ∈ K, ⟪m, proj_xy (Ro.toEuclideanLin q)⟫ ≤ ⟪m, o + proj_xy (Ri.toEuclideanLin p)⟫ := by
  have hc : ∀ u : ℝ³, Continuous fun p : ℝ³ => ⟪u, p⟫ := fun u => by fun_prop
  obtain ⟨p, hp, hpm⟩ := hK.exists_isMaxOn hne (hc (back Ri m)).continuousOn
  obtain ⟨p', hp', hpm'⟩ := hK.exists_isMinOn hne (hc (back Ri m)).continuousOn
  refine ⟨p, hp, fun q hq => ?_⟩
  have h1 : d ≤ ⟪back Ri m, p⟫ - ⟪back Ri m, p'⟫ := by
    rw [← hd (back Ri m) (by rw [norm_back hRi, hm])]
    refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (hpm hp')) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have a1 : ⟪back Ri m, a⟫ ≤ ⟪back Ri m, p⟫ := hpm ha
    have a2 : ⟪back Ri m, p'⟫ ≤ ⟪back Ri m, a⟫ := hpm' ha
    have b1 : ⟪back Ri m, b⟫ ≤ ⟪back Ri m, p⟫ := hpm hb
    have b2 : ⟪back Ri m, p'⟫ ≤ ⟪back Ri m, b⟫ := hpm' hb
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  obtain ⟨r, hr, hre⟩ := hsub ⟨p', hp', rfl⟩
  have h2 : ⟪back Ro m, q⟫ - ⟪back Ro m, r⟫ ≤ d := by
    rw [← hd (back Ro m) (by rw [norm_back hRo, hm])]
    exact (le_abs_self _).trans (Metric.dist_le_diam_of_mem (hK.image (hc _)).isBounded
      ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩)
  have h3 := congrArg (fun y => ⟪m, y⟫) hre
  simp only [inner_add_right] at h3 ⊢
  simp only [inner_back] at h1 h2
  linarith

/-- The unit ball has the width `2` in every direction. -/
theorem width_closedBall {u : ℝ³} (hu : ‖u‖ = 1) :
    Metric.diam ((fun p => ⟪u, p⟫) '' Metric.closedBall (0 : ℝ³) 1) = 2 := by
  have hle : ∀ p ∈ Metric.closedBall (0 : ℝ³) 1, |⟪u, p⟫| ≤ 1 := by
    intro p hp
    have h1 := abs_real_inner_le_norm u p
    rw [hu, one_mul] at h1
    exact h1.trans (mem_closedBall_zero_iff.mp hp)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have a1 := abs_le.mp (hle a ha)
    have b1 := abs_le.mp (hle b hb)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  · have hb : Bornology.IsBounded ((fun p => ⟪u, p⟫) '' Metric.closedBall (0 : ℝ³) 1) :=
      ((isCompact_closedBall _ _).image (by fun_prop)).isBounded
    have h1 := Metric.dist_le_diam_of_mem hb ⟨u, by simp [hu], rfl⟩ ⟨-u, by simp [hu], rfl⟩
    simp only [inner_neg_right, huu, Real.dist_eq] at h1
    norm_num at h1
    exact h1

end ConstantWidth

namespace MinimalityExtra
open ConstantWidth

theorem constantWidthIsNotRupert : ConstantWidthIsNotRupert := by
  intro K d hne hK hd Ri hRi o Ro hRo hsub
  have hm : ‖(EuclideanSpace.single 0 1 : ℝ²)‖ = 1 := by simp
  obtain ⟨p, hp, h⟩ := exists_top hne hK hd hRi hRo (hsub.trans interior_subset) hm
  obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ := exists_farther (hsub ⟨p, hp, rfl⟩) (norm_ne_zero_iff.mp (by rw [hm]; simp))
  exact absurd (h q hq) (not_le.mpr hlt)

/-- The same in terms of `IsRupertSet`. -/
theorem not_isRupertSet_of_constantWidth {K : Set ℝ³} {d : ℝ} (hne : K.Nonempty) (hK : IsCompact K)
    (hd : ∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) : ¬ IsRupertSet K := by
  rintro ⟨Ri, hRi, o, Ro, hRo, h⟩
  exact constantWidthIsNotRupert K d hne hK hd Ri hRi o Ro hRo (subset_closure.trans h)

theorem constantWidthShadowsFitOnlyIfEqual : ConstantWidthShadowsFitOnlyIfEqual := by
  intro K d hK hconv hd Ri hRi o Ro hRo hsub
  refine hsub.antisymm ?_
  rintro _ ⟨q, hq, rfl⟩
  by_contra hy
  have himg : { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } =
      (fun y => o + y) '' (RupertStab.gL Ri '' K) := by
    rw [Set.image_image]; rfl
  have hA : Convex ℝ { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } := by
    rw [himg]; exact (hconv.linear_image _).translate o
  have hAc : IsCompact { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } := by
    rw [himg]
    exact (hK.image (LinearMap.continuous_of_finiteDimensional _)).image (by fun_prop)
  obtain ⟨g, a, h1, h2⟩ := geometric_hahn_banach_closed_point hA hAc.isClosed hy
  obtain ⟨m, hm⟩ : ∃ m, m = (InnerProductSpace.toDual ℝ ℝ²).symm g := ⟨_, rfl⟩
  have hg : ∀ y, g y = ⟪m, y⟫ := fun y => by rw [hm, InnerProductSpace.toDual_symm_apply]
  have hlt : ∀ p ∈ K, ⟪m, o + proj_xy (Ri.toEuclideanLin p)⟫ < ⟪m, proj_xy (Ro.toEuclideanLin q)⟫ := by
    intro p hp
    rw [← hg, ← hg]
    exact (h1 _ ⟨p, hp, rfl⟩).trans h2
  have hm0 : 0 < ‖m‖ := by
    rw [norm_pos_iff]
    intro h0
    have := hlt q hq
    rw [h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨p, hp, h⟩ := exists_top ⟨q, hq⟩ hK hd hRi hRo hsub (m := ‖m‖⁻¹ • m)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'])
  have h3 := h q hq
  rw [real_inner_smul_left, real_inner_smul_left] at h3
  exact absurd (le_of_mul_le_mul_left h3 (inv_pos.mpr hm0)) (not_le.mpr (hlt p hp))

end MinimalityExtra
