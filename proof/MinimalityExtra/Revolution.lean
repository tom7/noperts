module

public import MinimalityExtra
public import MinimalityExtra.ConstantWidth

/-!
# Solids of revolution that are not Rupert

The width of a solid of revolution in the direction `u` depends only on `|u 2|`. Suppose that a shadow lies in the
interior of another one. Then the inner shadow has the smaller width in each screen direction. Turn the screen
direction once around. For one direction the outer width is the one at the equator, `F 0`, so there the inner
width is less than `F 0`; and for another direction the inner width is `F 0`. In between, the inner width passes the
largest value `F s₀`, where the outer one is not larger.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open Minimality hiding cross
open ConstantWidth MinimalityExtra

namespace Revolution

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- If a shifted shadow lies in the interior of another one, it has the smaller width in every direction. -/
theorem width_lt {K : Set ℝ³} (hne : K.Nonempty) (hK : IsCompact K) {Ri Ro : M₃} {o : ℝ²}
    (hsub : { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆ interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })
    {m : ℝ²} (hm : m ≠ 0) :
    Metric.diam ((fun p => ⟪back Ri m, p⟫) '' K) < Metric.diam ((fun p => ⟪back Ro m, p⟫) '' K) := by
  have hc : ∀ u : ℝ³, Continuous fun p : ℝ³ => ⟪u, p⟫ := fun u => by fun_prop
  obtain ⟨p, hp, hpm⟩ := hK.exists_isMaxOn hne (hc (back Ri m)).continuousOn
  obtain ⟨p', hp', hpm'⟩ := hK.exists_isMinOn hne (hc (back Ri m)).continuousOn
  have h1 : Metric.diam ((fun p => ⟪back Ri m, p⟫) '' K) ≤ ⟪back Ri m, p⟫ - ⟪back Ri m, p'⟫ := by
    refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (hpm hp')) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have a1 : ⟪back Ri m, a⟫ ≤ ⟪back Ri m, p⟫ := hpm ha
    have a2 : ⟪back Ri m, p'⟫ ≤ ⟪back Ri m, a⟫ := hpm' ha
    have b1 : ⟪back Ri m, b⟫ ≤ ⟪back Ri m, p⟫ := hpm hb
    have b2 : ⟪back Ri m, p'⟫ ≤ ⟪back Ri m, b⟫ := hpm' hb
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  obtain ⟨_, ⟨q, hq, rfl⟩, h2⟩ := exists_farther (hsub ⟨p, hp, rfl⟩) hm
  obtain ⟨_, ⟨q', hq', rfl⟩, h3⟩ := exists_farther (hsub ⟨p', hp', rfl⟩) (neg_ne_zero.2 hm)
  have h4 : ⟪back Ro m, q⟫ - ⟪back Ro m, q'⟫ ≤ Metric.diam ((fun p => ⟪back Ro m, p⟫) '' K) :=
    (le_abs_self _).trans (Metric.dist_le_diam_of_mem (hK.image (hc _)).isBounded ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩)
  simp only [inner_neg_left, inner_add_right, ← inner_back] at h2 h3
  linarith

/-- The unit vector of the screen with the angle `θ`. -/
noncomputable def dir (θ : ℝ) : ℝ² := !₂[Real.cos θ, Real.sin θ]

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [dir, Fin.sum_univ_two]

theorem back_dir (R : M₃) (θ : ℝ) : back R (dir θ) 2 = R 0 2 * Real.cos θ + R 1 2 * Real.sin θ := by
  rw [back, Robust.tel_apply]; simp [dir]

/-- Some direction of the screen is horizontal in space. -/
theorem exists_level (R : M₃) : ∃ θ : ℝ, back R (dir θ) 2 = 0 := by
  have hc : Continuous fun θ => back R (dir θ) 2 := by simp only [back_dir]; fun_prop
  have h0 : back R (dir Real.pi) 2 = -back R (dir 0) 2 := by simp [back_dir]
  rcases le_total (back R (dir 0) 2) 0 with h | h
  · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h⟩ ⟨Real.pi, by rw [h0]; linarith⟩
  · exact mem_range_of_exists_le_of_exists_ge hc ⟨Real.pi, by rw [h0]; linarith⟩ ⟨0, h⟩

theorem abs_apply_le {u : ℝ³} (hu : ‖u‖ = 1) (i : Fin 3) : |u i| ≤ 1 := by
  have := EuclideanSpace.norm_eq u ▸ hu
  have h := PiLp.norm_apply_le u i
  rwa [hu, Real.norm_eq_abs] at h

theorem isCompact_coin (a : ℝ) : IsCompact (roundCylinder a) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact IsClosed.inter (isClosed_le (f := fun p : ℝ³ => p 0 ^ 2 + p 1 ^ 2) (by fun_prop) continuous_const)
      (isClosed_le (f := fun p : ℝ³ => |p 2|) (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ³)) (r := √(1 + a ^ 2))).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have h2 : p 2 ^ 2 ≤ a ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hp.2 2
      rwa [sq_abs] at this
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith [hp.1]

/-- The support function of the cylinder. -/
theorem inner_coin_le {a : ℝ} {u p : ℝ³} (hu : ‖u‖ = 1) (hp : p ∈ roundCylinder a) :
    |⟪u, p⟫| ≤ √(1 - |u 2| ^ 2) + a * |u 2| := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 - |u 2| ^ 2 := by
    have := real_inner_self_eq_norm_sq u
    rw [hu, Robust.inner3] at this
    rw [sq_abs]; linarith
  have h1 : |u 0 * p 0 + u 1 * p 1| ≤ √(1 - |u 2| ^ 2) := by
    rw [← hu2]
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (u 0 * p 1 - u 1 * p 0), hp.1, sq_nonneg (u 0), sq_nonneg (u 1),
      mul_nonneg (add_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1))) (sub_nonneg.2 hp.1)]
  have h2 : |u 2 * p 2| ≤ a * |u 2| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)
  rw [Robust.inner3]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem exists_inner_coin {a : ℝ} (ha : 0 ≤ a) {u : ℝ³} (hu : ‖u‖ = 1) :
    ∃ p ∈ roundCylinder a, -p ∈ roundCylinder a ∧ ⟪u, p⟫ = √(1 - |u 2| ^ 2) + a * |u 2| := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 - |u 2| ^ 2 := by
    have := real_inner_self_eq_norm_sq u
    rw [hu, Robust.inner3] at this
    rw [sq_abs]; linarith
  obtain ⟨t, ht, htu⟩ : ∃ t : ℝ, |t| ≤ a ∧ u 2 * t = a * |u 2| := by
    rcases le_total 0 (u 2) with h | h
    · exact ⟨a, by rw [abs_of_nonneg ha], by rw [abs_of_nonneg h, mul_comm]⟩
    · exact ⟨-a, by rw [abs_neg, abs_of_nonneg ha], by rw [abs_of_nonpos h]; ring⟩
  set r := √(1 - |u 2| ^ 2) with hr
  have hr2 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [hr, Real.sq_sqrt (by rw [← hu2]; positivity), hu2]
  rcases (Real.sqrt_nonneg (1 - |u 2| ^ 2)).eq_or_lt with h0 | h0
  · rw [← hr] at h0
    have h00 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h01 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine ⟨!₂[0, 0, t], ⟨by simp, by simpa using ht⟩, ⟨by simp, by simpa using ht⟩, ?_⟩
    rw [Robust.inner3, ← h0, ← htu]; simp
  · rw [← hr] at h0
    have h1 : (u 0 / r) ^ 2 + (u 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_pos h0 2).ne']
    refine ⟨!₂[u 0 / r, u 1 / r, t], ⟨by simpa using h1.le, by simpa using ht⟩,
      ⟨by simpa using h1.le, by simpa using ht⟩, ?_⟩
    have h2 : u 0 * (u 0 / r) + u 1 * (u 1 / r) = r := by
      field_simp; linarith
    rw [Robust.inner3, ← htu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

theorem width_coin {a : ℝ} (ha : 0 ≤ a) {u : ℝ³} (hu : ‖u‖ = 1) :
    Metric.diam ((fun p => ⟪u, p⟫) '' roundCylinder a) = 2 * (√(1 - |u 2| ^ 2) + a * |u 2|) := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := abs_le.1 (inner_coin_le hu hp)
    have h2 := abs_le.1 (inner_coin_le hu hq)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · obtain ⟨p, hp, hp', h⟩ := exists_inner_coin ha hu
    have hb := ((isCompact_coin a).image (f := fun p => ⟪u, p⟫) (by fun_prop)).isBounded
    have h1 := (le_abs_self _).trans (Metric.dist_le_diam_of_mem hb ⟨p, hp, rfl⟩ ⟨-p, hp', rfl⟩)
    simp only [inner_neg_right, h] at h1
    linarith

end Revolution

namespace MinimalityExtra
open Revolution

theorem revolutionIsNotRupert : RevolutionIsNotRupert := by
  intro K F s₀ hne hK hs₀ hF hmax hmin Ri hRi o Ro hRo hsub
  have key : ∀ θ, F |back Ri (dir θ) 2| < F |back Ro (dir θ) 2| := by
    intro θ
    have h := width_lt hne hK hsub (m := dir θ) (norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero))
    rwa [hF _ (by rw [norm_back hRi, norm_dir]), hF _ (by rw [norm_back hRo, norm_dir])] at h
  obtain ⟨θ₀, h0⟩ := exists_level Ro
  obtain ⟨θ₁, h1⟩ := exists_level Ri
  have h2 : s₀ < |back Ri (dir θ₀) 2| := by
    by_contra h
    have h3 := key θ₀
    rw [h0, abs_zero] at h3
    exact absurd (hmin _ (abs_nonneg _) (not_lt.1 h)) (not_le.2 h3)
  obtain ⟨θ₂, h3⟩ := mem_range_of_exists_le_of_exists_ge (f := fun θ => |back Ri (dir θ) 2|) (c := s₀)
    (by simp only [back_dir]; fun_prop) ⟨θ₁, by simpa [h1] using hs₀⟩ ⟨θ₀, h2.le⟩
  have h4 := key θ₂
  simp only at h3
  rw [h3] at h4
  exact absurd (hmax _ (abs_nonneg _) (abs_apply_le (by rw [norm_back hRo, norm_dir]) 2)) (not_le.2 h4)

theorem coinIsNotRupert : CoinIsNotRupert := by
  intro a ha
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have hr : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 h1
  have hr2 : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt h1.le
  refine revolutionIsNotRupert (roundCylinder a) (fun s => 2 * (√(1 - s ^ 2) + a * s)) (a / √(1 + a ^ 2))
    ⟨0, by simp [roundCylinder, ha]⟩ (isCompact_coin a) (by positivity) (fun u hu => width_coin ha hu) ?_ ?_
  · intro s hs hs1
    have h2 : √(1 - (a / √(1 + a ^ 2)) ^ 2) = 1 / √(1 + a ^ 2) := by
      have h5 : 1 - (a / √(1 + a ^ 2)) ^ 2 = (1 / √(1 + a ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, hr2]; field_simp; ring
      rw [h5, Real.sqrt_sq (by positivity)]
    have h3 : √(1 - (a / √(1 + a ^ 2)) ^ 2) + a * (a / √(1 + a ^ 2)) = √(1 + a ^ 2) := by
      rw [h2]; field_simp; rw [hr2]
    have h4 : √(1 - s ^ 2) + a * s ≤ √(1 + a ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h5 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith [sq_nonneg (a * √(1 - s ^ 2) - s)]
    simp only [h3]; linarith
  · intro s hs hs1
    have h2 : s ^ 2 * (1 + a ^ 2) ≤ a ^ 2 := by
      have := pow_le_pow_left₀ hs hs1 2
      rw [div_pow, hr2, le_div_iff₀ h1] at this; exact this
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_nonneg (a * s), sq_nonneg a]
    have h3 : s ≤ a * √(1 - s ^ 2) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hs2]; linarith
    have h4 : 1 ≤ √(1 - s ^ 2) + a * s := by
      have h5 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs2
      have h6 := Real.sqrt_nonneg (1 - s ^ 2)
      have h7 : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left h3 hs, mul_nonneg ha hs, mul_nonneg h6 (mul_nonneg ha hs)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, mul_zero, add_zero]
    linarith

end MinimalityExtra
