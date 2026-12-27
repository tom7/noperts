module

public import MinimalityExtra.OneCloseOuterFace
public import MinimalityExtra.SlidingSides

/-!
# One view for all shapes with one close outer face, with a linear motion

Proofs of `TricappedWithCapsInTheOtherOrderIsLocallyRupert`, `TricappedWithTwoCornersAtOneLevelAndACloseOuterFaceIsLocallyRupert`, `OutlineBeyondABaseEdgeOfTricapped` and `TricappedWithLinearMotionIsLocallyRupert`. The notation is that of `MinimalityExtra.HubInFront` and `MinimalityExtra.ViewsAlongAHubFace`:
The numbers of the caps are `d` and `b`, the vectors from the hub to `1`, `2`, `3` are `l`, `m`, `w`, and the view is `ray x 0 z = z w - l`.

* `caps_order`, `isLocallyRupert_of_caps_order`: In the view along the edge `03`, the cap `6` is not higher than the cap `5`.
* `guard`: Two inequalities for the numbers of the caps, if `d 3 ≤ 1`. `isLocallyRupert_of_level`: The theorem with two corners at one level.
* `Beyond`, `beyond_of_not`: The conditions for the view, and why they are true for a solid that is not locally Rupert. `front`, `back`, `outline`: The faces and the outline.
* `det_screen`, `velocity`: The determinant and the velocity in coordinates. `strict_of_side`: The side of an outline as a determinant.
* `T`, `Tests`: The ten numbers. `Tests.add`, `Tests.smul`: They are linear in the products and in the shift. `isLocallyRupert_of_tests`: The theorem with the motion.
* `isLocallyRupert_of_tests'`: The same without the conditions for the view, if the caps are in the right order.
* `exT`, `exC`: Examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.LinearMotion

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {z : ℝ}

/-! ### Two inequalities for the lengths and angles -/

/-- If the cap `6` is higher than the cap `5` in the view along the edge `03`, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_caps_order (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) (h : ⟪x 3 - x 0, x 5⟫ < ⟪x 3 - x 0, x 6⟫) :
    IsLocallyRupert (univ.image x) := by
  rcases h12.eq_or_lt with E | h12
  · exact FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T hS.injective E (Or.inl (h3'.resolve_right (by rw [E]; exact lt_irrefl _)).ne)
  by_contra hN
  have h2 := lt_of_fold F h12.le
  obtain ⟨a1, a2, a3⟩ := order_at hS F hN h3 h2 (exists_turn F h2) le_rfl
  simp only [zero_smul, add_zero] at a1 a2 a3
  have a4 := cap_not_below hS F hN h3 h2
  rw [inner_sub_right _ (x 2), inner_sub_right _ (x 5)] at a4
  have h26 : ⟪x 3 - x 0, x 2⟫ < ⟪x 3 - x 0, x 6⟫ := by linarith
  have o : IsOpen {u : ℝ³ | ⟪e, u⟫ + ⟪f, u⟫ < (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)} := isOpen_lt (by fun_prop) (by fun_prop)
  have far : ⟪e, x 3 - x 0⟫ + ⟪f, x 3 - x 0⟫ < (d 1 - b 1 2) * (⟪e, x 3 - x 0⟫ + ⟪f, x 3 - x 0⟫ + ⟪g, x 3 - x 0⟫) := by rw [F.e3, F.f3, F.g3]; linarith
  obtain ⟨u, ⟨c1, c2, c3, c4, c5, c6⟩, hu, k⟩ := exists_tilt_edge F h12 h3
    (o.inter ((isOpen_heights 2 1).inter ((isOpen_heights 2 3).inter ((isOpen_heights 5 3).inter ((isOpen_heights 5 6).inter (isOpen_heights 2 6)))))) ⟨far, a1, a2, a3, h, h26⟩
  exact hN (isLocallyRupert_of_heights hS F hu k.le c1 c2 c3 c4 c5 c6)

/-- For a solid that is not locally Rupert, `w·5 ≥ w·6`. -/
theorem caps_order (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    ⟪x 3 - x 0, x 6 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ := by
  have := not_lt.1 fun h => hN (isLocallyRupert_of_caps_order hS F h12 h3 h3' h)
  rw [inner_sub_right _ (x 6), inner_sub_right _ (x 5)]; linarith

/-- The inequalities `b 2 3 < b 1 3` and `d 2 * d 3 < b 3 1`, also if `d 3 = 1`. -/
theorem guard (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    b 2 3 < b 1 3 ∧ d 2 * d 3 < b 3 1 := by
  have d1 := F.T.ci.d0
  have h2 := lt_of_fold F h12
  have h13 := (LevelOfACorner.ranking hS F hN h12 h23).1
  have lt : b 2 3 < b 1 3 := by
    have := mul_pos (sub_pos.2 ((div_lt_one F.T.cj.b0).2 h2)) (add_pos d1 F.T.cj.b0)
    linarith [not_similar hS F hN h12 h3 h3']
  refine ⟨lt, ?_⟩
  have k := not_lt.1 fun h => hN (LevelOfACorner.isLocallyRupert_of_hill' hS F h12 h23 h3 h3' h)
  refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
  have k1 := mul_lt_mul_of_pos_left F.T.jk d1
  have k2 := mul_le_mul_of_nonneg_left k F.T.cj.b1.le
  have k3 := mul_nonneg (mul_pos F.T.cj.b1 F.T.ck.b0).le (sub_nonneg.2 h13)
  have k4 := mul_pos (sub_pos.2 lt) F.T.ck.b0
  have k5 := mul_nonneg (sub_nonneg.2 h13) F.T.ck.b0.le
  linarith

/-- **Two corners at one level.** The condition on the caps follows from `guard`. -/
theorem isLocallyRupert_of_level (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1)
    (h : (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) * (⟪x 1 - x 0, x 2 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) <
      (⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 3 - x 0⟫)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have h13 := (LevelOfACorner.ranking hS F hN h12 h23).1
  have h2 := lt_of_fold F h12
  obtain ⟨-, G⟩ := guard hS F hN h12 h23 h3 h3'
  have b21 := F.T.cj.b0
  have b31 := F.T.ck.b0
  have d2 := F.T.cj.d0
  obtain ⟨-, -, h31, -, -⟩ := PathInTheBasePlane.order F.T hS.injective hN h12 h13 h23
  refine hN (PathInTheBasePlane.isLocallyRupert_of_same_height F.T hS.injective h12 h13 h23 ?_ (Or.inr ⟨?_, ?_⟩))
  · rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, show x 3 - x 1 = (x 3 - x 0) - (x 1 - x 0) by abel]
    generalize x 1 - x 0 = l at h ⊢
    generalize x 2 - x 0 = m at h ⊢
    generalize x 3 - x 0 = w at h ⊢
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm m w, real_inner_comm l w, real_inner_comm l m]
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, s = d 3 / b 3 1 := ⟨_, rfl⟩
    have hs' : b 3 1 * s = d 3 := by rw [hs]; field_simp
    rw [← hs]
    have s1 : s < 1 := by rw [hs]; exact (div_lt_one b31).2 h31
    have s2 : d 2 * s < 1 := lt_of_mul_lt_mul_left (a := b 3 1) (by linarith [congrArg (fun t => d 2 * t) hs']) b31.le
    linarith [mul_pos (sub_pos.2 h2) (sub_pos.2 s1)]
  · linarith [mul_pos b31 (sub_pos.2 ((div_lt_one b21).2 h2))]

/-! ### The view `z w - l` -/

/-- The conditions for the view. -/
structure Beyond (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (z : ℝ) : Prop where
  z1 : 1 < z
  h025 : b 1 3 < d 1 * z
  h124 : d 3 * (z - 1) < z

/-- If the caps are in the right order, then all `z > 1` satisfy the conditions, or the solid is locally Rupert. -/
theorem beyond_of_not (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (z1 : 1 < z) : Beyond d b z := by
  have h13 := (LevelOfACorner.ranking hS F hN h12 h23).1
  have := sub_pos.2 z1
  exact ⟨z1, by linarith [mul_pos F.T.ci.d0 this], by linarith [mul_nonneg (sub_nonneg.2 h3) this.le]⟩

theorem ray_zero : ray x 0 z = z • (x 3 - x 0) - (x 1 - x 0) := by rw [ray]; module

/-- The visible faces. -/
theorem front (F : Frame x d b e f g) (B : Beyond d b z) :
    ∀ t ∈ ({{1, 2, 3}, {2, 3, 5}, {1, 3, 6}, {0, 3, 5}, {0, 3, 6}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → 0 < ⟪n, ray x 0 z⟫ := by
  obtain ⟨ce, cf, cg⟩ := coords F 0 z
  obtain ⟨s1, s2, -, s4, -, -, -, s8, s9, -⟩ := F.signs
  have z0 := sub_pos.2 B.z1
  intro t ht n hn
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  on_goal 1 => obtain ⟨K, K0, k⟩ := s1 _ hn; have := mul_pos K0 z0
  on_goal 2 => obtain ⟨K, K0, k⟩ := s8 _ hn; have := mul_pos K0 (add_pos (mul_pos F.T.ci.d0 z0) one_pos)
  on_goal 3 => obtain ⟨K, K0, k⟩ := s9 _ hn; have := mul_pos K0 (mul_pos F.T.cj.d0 z0)
  on_goal 4 => obtain ⟨K, K0, k⟩ := s2 _ hn; have := mul_pos K0 F.T.ci.b0
  on_goal 5 => obtain ⟨K, K0, k⟩ := s4 _ hn; have := mul_pos K0 F.T.cj.d0
  all_goals rw [k]; simp only [E2, ce, cf, cg]; linarith

/-- The hidden faces. The face `024` is hidden because `025` is hidden and the edge `02` is convex. -/
theorem back (F : Frame x d b e f g) (B : Beyond d b z) :
    ∀ t ∈ ({{1, 2, 4}, {0, 2, 5}, {0, 1, 6}, {0, 2, 4}, {0, 1, 4}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → ⟪n, ray x 0 z⟫ < 0 := by
  obtain ⟨ce, cf, cg⟩ := coords F 0 z
  obtain ⟨-, -, s3, -, s5, s6, s7, -, -, s10⟩ := F.signs
  have z0 := zero_lt_one.trans B.z1
  have h024 : d 3 < b 3 1 * z := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ F.T.ci.d0.le
    linarith [F.T.ik, mul_pos (sub_pos.2 B.h025) F.T.ck.b0]
  intro t ht n hn
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  on_goal 1 => obtain ⟨K, K0, k⟩ := s10 _ hn; have := mul_pos K0 (sub_pos.2 B.h124)
  on_goal 2 => obtain ⟨K, K0, k⟩ := s3 _ hn; have := mul_pos K0 (sub_pos.2 B.h025)
  on_goal 3 => obtain ⟨K, K0, k⟩ := s5 _ hn; have := mul_pos K0 (mul_pos F.T.cj.d0 z0)
  on_goal 4 => obtain ⟨K, K0, k⟩ := s6 _ hn; have := mul_pos K0 (sub_pos.2 h024)
  on_goal 5 => obtain ⟨K, K0, k⟩ := s7 _ hn; have := mul_pos K0 (mul_pos F.T.ck.b1 z0)
  all_goals rw [k]; simp only [ce, cf, cg]; linarith

/-- The outline is `0, 6, 1, 2, 5`. -/
theorem outline (hS : Solid x) (F : Frame x d b e f g) (B : Beyond d b z) : HasOutline x (ray x 0 z) ![0, 6, 1, 2, 5] := by
  have p := front F B
  have n := back F B
  obtain ⟨m1, h1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, h2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, h4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, h8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, h9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, h10⟩ := hS {1, 2, 4} (by decide)
  refine ⟨ray_ne F 0 z, fun l => ?_⟩
  fin_cases l
  exacts [side h4 h5 (p _ (by decide) _ h4) (n _ (by decide) _ h5) 0 6, side h9 h5 (p _ (by decide) _ h9) (n _ (by decide) _ h5) 6 1,
    side h1 h10 (p _ (by decide) _ h1) (n _ (by decide) _ h10) 1 2, side h8 h3 (p _ (by decide) _ h8) (n _ (by decide) _ h3) 2 5,
    side h2 h3 (p _ (by decide) _ h2) (n _ (by decide) _ h3) 5 0]

/-! ### Determinants on the screen -/

/-- Proves an identity between inner products, cross products and determinants. -/
local macro "expand" : tactic => `(tactic| (
  simp only [MinimalityExtra.det3, MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-- The determinant in the coordinates for the basis `m`, `w` of the screen. The view is multiplied by the determinant of `l`, `m`, `w`, so that the sign does not depend on the orientation. -/
theorem det_screen (l m w : ℝ³) (z a1 a2 a3 c1 c2 c3 : ℝ) :
    MinimalityExtra.det3 (a1 • l + a2 • m + a3 • w) (c1 • l + c2 • m + c3 • w) (MinimalityExtra.det3 l m w • (z • w - l)) =
      MinimalityExtra.det3 l m w ^ 2 * ((a3 + z * a1) * c2 - a2 * (c3 + z * c1)) := by
  expand

/-- The rotation about `c₁ m × w + c₂ w × l + c₃ l × m`. -/
theorem velocity (l m w y o t : ℝ³) (c1 c2 c3 : ℝ) :
    MinimalityExtra.cross (c1 • MinimalityExtra.cross m w + c2 • MinimalityExtra.cross w l + c3 • MinimalityExtra.cross l m) y +
      (t - MinimalityExtra.cross (c1 • MinimalityExtra.cross m w + c2 • MinimalityExtra.cross w l + c3 • MinimalityExtra.cross l m) o) =
    t + (c2 * ⟪w, y - o⟫ - c3 * ⟪m, y - o⟫) • l + (c3 * ⟪l, y - o⟫ - c1 * ⟪w, y - o⟫) • m + (c1 * ⟪m, y - o⟫ - c2 * ⟪l, y - o⟫) • w := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> expand

/-- All other vertices are on the same side of a side of the outline. So one of them tells us the orientation. -/
theorem strict_of_side {u v : ℝ³} {k : ℝ} (hv : v = k • u) {a c j : Fin 7} (h : Side x u a c) (ja : j ≠ a) (jc : j ≠ c) (hj : 0 < MinimalityExtra.det3 (x c - x a) (x j - x a) v) :
    IsStrictSide (univ.image x) (x a) (x c) v := by
  obtain ⟨m, m1, m2, m3⟩ := h
  have m1 : ⟪m, v⟫ = 0 := by rw [hv, real_inner_smul_right, m1, mul_zero]
  obtain ⟨r, hr⟩ := LevelLine.eq_smul_cross (LevelLine.cross_ne_zero hj.ne') m1 m2
  have key : ∀ y, ⟪m, y⟫ = r * MinimalityExtra.det3 (x c - x a) y v := fun y => by rw [LevelLine.det_eq_inner, ← real_inner_smul_left, ← hr]
  have r0 : r < 0 := by
    have := m3 j ja jc
    rw [key] at this
    exact neg_of_mul_neg_left this hj.le
  intro y hy y1 y2
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  have := m3 i (fun h => y1 (by rw [h])) fun h => y2 (by rw [h])
  rw [key] at this
  exact pos_of_mul_neg_right this r0.le

/-! ### The motion -/

/-- One of the ten numbers. The side has the direction `(X, Y)` on the screen, and the end of the side is the point `y`, with `D * ⟪l, y⟫ = r`, `D * ⟪m, y⟫ = s`, `D * ⟪w, y⟫ = t`. -/
def T (z c1 c2 c3 p q X Y D r s t : ℝ) : ℝ := Y * (D * p - c1 * t + c3 * r) - X * (D * q + (c1 - z * c3) * s - c2 * r + z * c2 * t)

/-- **The ten numbers are positive**, for the products `ll`, `lm`, `lw`, `mm`, `mw`, `ww` and the shift `p m + q w`. -/
structure Tests (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (z c1 c2 c3 p q ll lm lw mm mw ww : ℝ) : Prop where
  h06 : 0 < T z c1 c2 c3 p q (-d 2) (b 2 1 * z + b 2 3) 1 0 0 0
  h60 : 0 < T z c1 c2 c3 p q (-d 2) (b 2 1 * z + b 2 3) (D d b 2 1 3) (b 2 1 * ll - d 2 * lm + b 2 3 * lw) (b 2 1 * lm - d 2 * mm + b 2 3 * mw) (b 2 1 * lw - d 2 * mw + b 2 3 * ww)
  h61 : 0 < T z c1 c2 c3 p q (d 2) (D d b 2 1 3 * z - (b 2 1 * z + b 2 3)) (D d b 2 1 3) (b 2 1 * ll - d 2 * lm + b 2 3 * lw) (b 2 1 * lm - d 2 * mm + b 2 3 * mw) (b 2 1 * lw - d 2 * mw + b 2 3 * ww)
  h16 : 0 < T z c1 c2 c3 p q (d 2) (D d b 2 1 3 * z - (b 2 1 * z + b 2 3)) 1 ll lm lw
  h12 : 0 < T z c1 c2 c3 p q 1 (-z) 1 ll lm lw
  h21 : 0 < T z c1 c2 c3 p q 1 (-z) 1 lm mm mw
  h25 : 0 < T z c1 c2 c3 p q (b 1 2 - D d b 1 2 3) (b 1 3 - d 1 * z) 1 lm mm mw
  h52 : 0 < T z c1 c2 c3 p q (b 1 2 - D d b 1 2 3) (b 1 3 - d 1 * z) (D d b 1 2 3) (-(d 1 * ll) + b 1 2 * lm + b 1 3 * lw) (-(d 1 * lm) + b 1 2 * mm + b 1 3 * mw) (-(d 1 * lw) + b 1 2 * mw + b 1 3 * ww)
  h50 : 0 < T z c1 c2 c3 p q (-b 1 2) (d 1 * z - b 1 3) (D d b 1 2 3) (-(d 1 * ll) + b 1 2 * lm + b 1 3 * lw) (-(d 1 * lm) + b 1 2 * mm + b 1 3 * mw) (-(d 1 * lw) + b 1 2 * mw + b 1 3 * ww)
  h05 : 0 < T z c1 c2 c3 p q (-b 1 2) (d 1 * z - b 1 3) 1 0 0 0

section Linear

variable {c1 c2 c3 p q ll lm lw mm mw ww p' q' ll' lm' lw' mm' mw' ww' : ℝ}

/-- The ten numbers are additive in the products and in the shift. So for fixed `c1`, `c2`, `c3` one needs a shift only for the corners of a cone of products. -/
theorem Tests.add (h : Tests d b z c1 c2 c3 p q ll lm lw mm mw ww) (h' : Tests d b z c1 c2 c3 p' q' ll' lm' lw' mm' mw' ww') :
    Tests d b z c1 c2 c3 (p + p') (q + q') (ll + ll') (lm + lm') (lw + lw') (mm + mm') (mw + mw') (ww + ww') := by
  constructor
  exacts [(add_pos h.h06 h'.h06).trans_eq (by simp only [T]; ring), (add_pos h.h60 h'.h60).trans_eq (by simp only [T]; ring), (add_pos h.h61 h'.h61).trans_eq (by simp only [T]; ring),
    (add_pos h.h16 h'.h16).trans_eq (by simp only [T]; ring), (add_pos h.h12 h'.h12).trans_eq (by simp only [T]; ring), (add_pos h.h21 h'.h21).trans_eq (by simp only [T]; ring),
    (add_pos h.h25 h'.h25).trans_eq (by simp only [T]; ring), (add_pos h.h52 h'.h52).trans_eq (by simp only [T]; ring), (add_pos h.h50 h'.h50).trans_eq (by simp only [T]; ring),
    (add_pos h.h05 h'.h05).trans_eq (by simp only [T]; ring)]

/-- The ten numbers are homogeneous in the products and in the shift. -/
theorem Tests.smul {k : ℝ} (k0 : 0 < k) (h : Tests d b z c1 c2 c3 p q ll lm lw mm mw ww) :
    Tests d b z c1 c2 c3 (k * p) (k * q) (k * ll) (k * lm) (k * lw) (k * mm) (k * mw) (k * ww) := by
  constructor
  exacts [(mul_pos k0 h.h06).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h60).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h61).trans_eq (by simp only [T]; ring),
    (mul_pos k0 h.h16).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h12).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h21).trans_eq (by simp only [T]; ring),
    (mul_pos k0 h.h25).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h52).trans_eq (by simp only [T]; ring), (mul_pos k0 h.h50).trans_eq (by simp only [T]; ring),
    (mul_pos k0 h.h05).trans_eq (by simp only [T]; ring)]

/-- One end of one side. The side is `a1 l + a2 m + a3 w`, up to the factor `k`. -/
theorem move {l m w y v : ℝ³} {k D a1 a2 a3 X Y r s t : ℝ} (hΔ : MinimalityExtra.det3 l m w ≠ 0) (k0 : 0 < k) (D0 : 0 < D) (hX : k * a2 = X) (hY : k * (a3 + z * a1) = Y)
    (hr : D * ⟪l, y⟫ = r) (hs : D * ⟪m, y⟫ = s) (ht : D * ⟪w, y⟫ = t) (h : 0 < T z c1 c2 c3 p q X Y D r s t)
    (hv : v = p • m + q • w + (c2 * ⟪w, y⟫ - c3 * ⟪m, y⟫) • l + (c3 * ⟪l, y⟫ - c1 * ⟪w, y⟫) • m + (c1 * ⟪m, y⟫ - c2 * ⟪l, y⟫) • w) :
    0 < MinimalityExtra.det3 (a1 • l + a2 • m + a3 • w) v (MinimalityExtra.det3 l m w • (z • w - l)) := by
  have e : v = (c2 * ⟪w, y⟫ - c3 * ⟪m, y⟫) • l + (p + (c3 * ⟪l, y⟫ - c1 * ⟪w, y⟫)) • m + (q + (c1 * ⟪m, y⟫ - c2 * ⟪l, y⟫)) • w := by rw [hv]; module
  rw [e, det_screen]
  refine mul_pos (pow_pos (abs_pos.2 hΔ) 2 |>.trans_eq (sq_abs _)) (pos_of_mul_pos_right (a := k * D) ?_ (mul_pos k0 D0).le)
  refine h.trans_eq ?_
  rw [T, ← hX, ← hY, ← hr, ← hs, ← ht]; ring

end Linear

/-- The determinant of `l`, `m`, `w` is not zero. -/
theorem det_ne (F : Frame x d b e f g) : MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := by
  intro h
  -- the cross product `m × w` is perpendicular to `l`, `m`, `w`, so it is zero
  obtain ⟨s, t, r, hc⟩ := F.T.span (MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0))
  have i1 : ⟪MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0), x 1 - x 0⟫ = 0 := by rw [← h]; expand
  have i2 : ⟪MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0), x 2 - x 0⟫ = 0 := by expand
  have i3 : ⟪MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0), x 3 - x 0⟫ = 0 := by expand
  have i : ⟪MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0), MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0)⟫ = 0 := by
    nth_rw 2 [hc]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, i1, i2, i3]; ring
  have c0 := inner_self_eq_zero.1 i
  -- but the Gram determinant of `m`, `w` is not zero, because `f`, `g` are dual to them
  have k : ⟪MinimalityExtra.cross (x 2 - x 0) (x 3 - x 0), MinimalityExtra.cross f g⟫ = ⟪f, x 2 - x 0⟫ * ⟪g, x 3 - x 0⟫ - ⟪f, x 3 - x 0⟫ * ⟪g, x 2 - x 0⟫ := by expand
  rw [c0, inner_zero_left, F.f2, F.f3, F.g2, F.g3] at k
  norm_num at k

/-- **The motion.** -/
theorem isLocallyRupert_of_tests (hS : Solid x) (F : Frame x d b e f g) (B : Beyond d b z) {c1 c2 c3 p q : ℝ}
    (H : Tests d b z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨-, o⟩ := outline hS F B
  have hΔ := det_ne F
  have D1 := F.T.ci.D0
  have D2 := F.T.cj.D0
  have z0 := zero_lt_one.trans B.z1
  have h025 := sub_pos.2 B.h025
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  have i5 := F.T.ci.inner
  have i6 := F.T.cj.inner
  have e5 := F.T.ci.eq
  have e6 := F.T.cj.eq
  obtain ⟨E1, hE1⟩ : ∃ E, E = D d b 1 2 3 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = D d b 2 1 3 := ⟨_, rfl⟩
  have hu : ray x 0 z = z • w - l := by rw [ray_zero, hl, hw]
  rw [← hl, ← hm, ← hw] at H hΔ
  rw [← hE1] at D1 i5 e5
  rw [← hE2] at D2 i6 e6
  rw [← hl, ← hm, ← hw] at e5 e6
  simp only [← hl, ← hm, ← hw] at i5 i6
  rw [hu] at o
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := H
  rw [← hE2] at H2 H3 H4
  rw [← hE1] at H7 H8 H9
  -- the caps in coordinates
  have v5 : x 5 - x 0 = (-(d 1) / E1) • l + (b 1 2 / E1) • m + (b 1 3 / E1) • w := by
    rw [← one_smul ℝ (x 5 - x 0), ← inv_mul_cancel₀ D1.ne', mul_smul, e5]; module
  have v6 : x 6 - x 0 = (b 2 1 / E2) • l + (-(d 2) / E2) • m + (b 2 3 / E2) • w := by
    rw [← one_smul ℝ (x 6 - x 0), ← inv_mul_cancel₀ D2.ne', mul_smul, e6]; module
  -- the sides
  have s06 : x 6 - x 0 = (b 2 1 / E2) • l + (-(d 2) / E2) • m + (b 2 3 / E2) • w := v6
  have s61 : x 1 - x 6 = (1 - b 2 1 / E2) • l + (d 2 / E2) • m + (-(b 2 3) / E2) • w := by
    rw [show x 1 - x 6 = l - (x 6 - x 0) by rw [hl]; abel, v6]; module
  have s12 : x 2 - x 1 = (-1 : ℝ) • l + (1 : ℝ) • m + (0 : ℝ) • w := by rw [show x 2 - x 1 = m - l by rw [hl, hm]; abel]; module
  have s25 : x 5 - x 2 = (-(d 1) / E1) • l + (b 1 2 / E1 - 1) • m + (b 1 3 / E1) • w := by
    rw [show x 5 - x 2 = (x 5 - x 0) - m by rw [hm]; abel, v5]; module
  have s50 : x 0 - x 5 = (d 1 / E1) • l + (-(b 1 2) / E1) • m + (-(b 1 3) / E1) • w := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, v5]; module
  have dir : ∀ {j : Fin 7} (a : Fin 7), x j - x a = (x j - x 0) - (x a - x 0) := fun a => by abel
  have Δ2 : 0 < MinimalityExtra.det3 l m w ^ 2 := by positivity
  have p1 : x 1 - x 0 = (1 : ℝ) • l + (0 : ℝ) • m + (0 : ℝ) • w := by rw [← hl]; module
  have p2 : x 2 - x 0 = (0 : ℝ) • l + (1 : ℝ) • m + (0 : ℝ) • w := by rw [← hm]; module
  have q6 : x 0 - x 6 = (-(b 2 1) / E2) • l + (d 2 / E2) • m + (-(b 2 3) / E2) • w := by rw [show x 0 - x 6 = -(x 6 - x 0) by abel, v6]; module
  have q1 : x 0 - x 1 = (-1 : ℝ) • l + (0 : ℝ) • m + (0 : ℝ) • w := by rw [show x 0 - x 1 = -l by rw [hl]; abel]; module
  have q2 : x 0 - x 2 = (0 : ℝ) • l + (-1 : ℝ) • m + (0 : ℝ) • w := by rw [show x 0 - x 2 = -m by rw [hm]; abel]; module
  have q5 : x 2 - x 5 = (d 1 / E1) • l + (1 - b 1 2 / E1) • m + (-(b 1 3) / E1) • w := by rw [show x 2 - x 5 = -(x 5 - x 2) by abel, s25]; module
  have t06 := strict_of_side (j := 1) rfl (o 0) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (z • w - l)) (by
    change 0 < MinimalityExtra.det3 (x 6 - x 0) (x 1 - x 0) _
    rw [s06, p1, det_screen]
    refine mul_pos Δ2 ((div_pos (mul_pos F.T.cj.d0 z0) D2).trans_eq (by ring)))
  have t61 := strict_of_side (j := 0) rfl (o 1) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (z • w - l)) (by
    change 0 < MinimalityExtra.det3 (x 1 - x 6) (x 0 - x 6) _
    rw [s61, q6, det_screen]
    refine mul_pos Δ2 ((div_pos (mul_pos F.T.cj.d0 z0) D2).trans_eq (by ring)))
  have t12 := strict_of_side (j := 0) rfl (o 2) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (z • w - l)) (by
    change 0 < MinimalityExtra.det3 (x 2 - x 1) (x 0 - x 1) _
    rw [s12, q1, det_screen]
    refine mul_pos Δ2 (z0.trans_eq (by ring)))
  have t25 := strict_of_side (j := 0) rfl (o 3) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (z • w - l)) (by
    change 0 < MinimalityExtra.det3 (x 5 - x 2) (x 0 - x 2) _
    rw [s25, q2, det_screen]
    refine mul_pos Δ2 ((div_pos h025 D1).trans_eq (by ring)))
  have t50 := strict_of_side (j := 2) rfl (o 4) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (z • w - l)) (by
    change 0 < MinimalityExtra.det3 (x 0 - x 5) (x 2 - x 5) _
    rw [s50, q5, det_screen]
    refine mul_pos Δ2 ((div_pos h025 D1).trans_eq (by ring)))
  -- the products of the vertices
  have r0 : ∀ y : ℝ³, 1 * ⟪y, x 0 - x 0⟫ = 0 := fun y => by rw [sub_self, inner_zero_right, mul_zero]
  have r1 : ∀ y : ℝ³, 1 * ⟪y, x 1 - x 0⟫ = ⟪y, l⟫ := fun y => by rw [← hl, one_mul]
  have r2 : ∀ y : ℝ³, 1 * ⟪y, x 2 - x 0⟫ = ⟪y, m⟫ := fun y => by rw [← hm, one_mul]
  have c21 := real_inner_comm l m
  have c31 := real_inner_comm l w
  have c32 := real_inner_comm m w
  have f21 : E2 * (d 2 / E2) = d 2 := mul_div_cancel₀ _ D2.ne'
  -- the motion
  have mv := fun j => velocity l m w (x j) (x 0) (p • m + q • w) c1 c2 c3
  have hv0 : MinimalityExtra.det3 l m w • (z • w - l) ≠ 0 := by
    intro h0
    have := (t12 (x 0) (mem_image_of_mem _ (mem_univ _)) (hS.injective.ne (by decide)) (hS.injective.ne (by decide)))
    change 0 < MinimalityExtra.det3 (x 2 - x 1) (x 0 - x 1) _ at this
    rw [h0] at this; simp [MinimalityExtra.det3] at this
  refine SidePlanes.isLocallyRupert_of_freeAt hv0 ?_
  have mem : ∀ j, x j ∈ univ.image x := fun j => mem_image_of_mem x (mem_univ _)
  have hK : MinimalityExtra.det3 (x 2 - x 1) (x 5 - x 2) (MinimalityExtra.det3 l m w • (z • w - l)) ≠ 0 := by
    have := t12 (x 5) (mem 5) (hS.injective.ne (by decide)) (hS.injective.ne (by decide))
    change 0 < MinimalityExtra.det3 (x 2 - x 1) (x 5 - x 1) _ at this
    refine (this.trans_eq ?_).ne'
    simp only [MinimalityExtra.det3, PiLp.sub_apply]; ring
  refine SlidingSides.freeAt_of_outline (k := 5) (r := fun i : ZMod 5 => x ((![0, 6, 1, 2, 5] : Fin 5 → Fin 7) i)) (ω := c1 • MinimalityExtra.cross m w + c2 • MinimalityExtra.cross w l + c3 • MinimalityExtra.cross l m)
    (τ := p • m + q • w - MinimalityExtra.cross (c1 • MinimalityExtra.cross m w + c2 • MinimalityExtra.cross w l + c3 • MinimalityExtra.cross l m) (x 0)) (fun i => mem _) (fun i => ?_) (i := 2) (j := 3) hK fun i => ?_
  · fin_cases i
    exacts [t06, t61, t12, t25, t50]
  · fin_cases i
    · change 0 < MinimalityExtra.det3 (x 6 - x 0) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 6 - x 0) (_ + _) _
      rw [s06]
      exact ⟨move hΔ D2 one_pos (by field_simp) (by field_simp; ring) (r0 l) (r0 m) (r0 w) H1 (mv 0),
        move hΔ D2 D2 (by field_simp) (by field_simp; ring) (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H2 (mv 6)⟩
    · change 0 < MinimalityExtra.det3 (x 1 - x 6) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 1 - x 6) (_ + _) _
      rw [s61]
      exact ⟨move hΔ D2 D2 (by field_simp) (by field_simp; ring) (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H3 (mv 6),
        move hΔ D2 one_pos (by field_simp) (by field_simp; ring) (r1 l) (by rw [r1, c21]) (by rw [r1, c31]) H4 (mv 1)⟩
    · change 0 < MinimalityExtra.det3 (x 2 - x 1) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 2 - x 1) (_ + _) _
      rw [s12]
      exact ⟨move hΔ one_pos one_pos (by ring) (by ring) (r1 l) (by rw [r1, c21]) (by rw [r1, c31]) H5 (mv 1),
        move hΔ one_pos one_pos (by ring) (by ring) (r2 l) (r2 m) (by rw [r2, c32]) H6 (mv 2)⟩
    · change 0 < MinimalityExtra.det3 (x 5 - x 2) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 5 - x 2) (_ + _) _
      rw [s25]
      exact ⟨move hΔ D1 one_pos (by field_simp) (by field_simp; ring) (r2 l) (r2 m) (by rw [r2, c32]) H7 (mv 2),
        move hΔ D1 D1 (by field_simp) (by field_simp; ring) (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H8 (mv 5)⟩
    · change 0 < MinimalityExtra.det3 (x 0 - x 5) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 0 - x 5) (_ + _) _
      rw [s50]
      exact ⟨move hΔ D1 D1 (by field_simp) (by field_simp; ring) (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H9 (mv 5),
        move hΔ D1 one_pos (by field_simp) (by field_simp; ring) (r0 l) (r0 m) (r0 w) H10 (mv 0)⟩

/-- **The motion, if the caps are in the right order.** Then every `z > 1` is possible, and there is no other condition for the view. -/
theorem isLocallyRupert_of_tests' (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (z1 : 1 < z) {c1 c2 c3 p q : ℝ}
    (H : Tests d b z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact hN (isLocallyRupert_of_tests hS F (beyond_of_not hS F hN h12 h23 h3 z1) H)

/-! ### The theorems -/

theorem _root_.MinimalityExtra.tricappedWithCapsInTheOtherOrderIsLocallyRupert : TricappedWithCapsInTheOtherOrderIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h3 h3' h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_caps_order hS F h12 h3 h3' h

theorem _root_.MinimalityExtra.tricappedWithTwoCornersAtOneLevelAndACloseOuterFaceIsLocallyRupert : TricappedWithTwoCornersAtOneLevelAndACloseOuterFaceIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 h3' g' h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_level hS F h12 h23 h3 h3' h

theorem _root_.MinimalityExtra.outlineBeyondABaseEdgeOfTricapped : OutlineBeyondABaseEdgeOfTricapped := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 z z1 h1 h2
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have B : Beyond d b z := ⟨z1, h1, h2⟩
  rw [← ray_zero]
  exact ⟨front F B, back F B, outline hS F B⟩

theorem _root_.MinimalityExtra.tricappedWithLinearMotionIsLocallyRupert : TricappedWithLinearMotionIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 z z1 h1 h2 k1 k2 k3 p q D₁ D₂ ll lm lw mm mw ww T' hub one two five six s06 s61 s12 s25 s50
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_tests hS F ⟨z1, h1, h2⟩ (c1 := k1) (c2 := k2) (c3 := k3) (p := p) (q := q) ⟨s06.1, s06.2, s61.1, s61.2, s12.1, s12.2, s25.1, s25.2, s50.1, s50.2⟩

/-! ### Examples -/

/-- An example for the motion. -/
noncomputable def exT : Fin 7 → ℝ³ :=
  ![0, !₂[14, 0, 1], !₂[15, 5, 0], !₂[1, 0, 6], !₂[41 / 3, 4 / 3, -1 / 10], !₂[29 / 131, 375 / 131, 396 / 131], !₂[1, -175 / 53, 148 / 53]]

/-- An example for the heights of the caps. -/
noncomputable def exC : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[9 / 10, 1 / 10, -1 / 10], !₂[-8 / 3, 2, 1 / 3], !₂[1 / 2, -1 / 4, 1 / 2]]

theorem exT_solid : Solid exT := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exT j⟫ = ⟪!₂[a, c, e], exT i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exT j⟫ < ⟪!₂[a, c, e], exT i⟫)) →
      ∃ m, IsOuterNormal exT t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 10 (-113) (-140) ?_
  on_goal 2 => refine key _ 175 (-2019) (-2450) ?_
  on_goal 3 => refine key _ (-3) 9 (-290) ?_
  on_goal 4 => refine key _ (-99) 297 (-274) ?_
  on_goal 5 => refine key _ (-750) (-74) 125 ?_
  on_goal 6 => refine key _ (-210) (-34) 35 ?_
  on_goal 7 => refine key _ 25 8 65 ?_
  on_goal 8 => refine key _ 125 (-43) (-90) ?_
  on_goal 9 => refine key _ 175 (-442) 455 ?_
  on_goal 10 => refine key _ 25 506 480 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exT, inner3] <;> norm_num)

theorem exC_solid : Solid exC := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exC j⟫ = ⟪!₂[a, c, e], exC i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exC j⟫ < ⟪!₂[a, c, e], exC i⟫)) →
      ∃ m, IsOuterNormal exC t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-1) ?_
  on_goal 2 => refine key _ 0 (-2) (-1) ?_
  on_goal 3 => refine key _ (-1) 0 (-9) ?_
  on_goal 4 => refine key _ (-1) 0 (-8) ?_
  on_goal 5 => refine key _ (-3) (-4) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 0 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 1 2 2 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exC, inner3] <;> norm_num)

/-- The example satisfies the hypotheses of the theorem with the motion. -/
theorem exT_isLocallyRupert : IsLocallyRupert (univ.image exT) := by
  refine tricappedWithLinearMotionIsLocallyRupert exT (7 / 5) (5 / 4) (4 / 3) (7 / 6) (4 / 3) (3 / 5) (4 / 5) (21 / 5) (8 / 5) exT_solid ?_ ?_ ?_ (5 / 4) (by norm_num) (by norm_num) (by norm_num) (-2) 1 (-2) 19 (-6) ?_ ?_ ?_ ?_ ?_
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exT]
  all_goals
    have l : exT 1 - exT 0 = !₂[14, 0, 1] := by ext l; fin_cases l <;> norm_num [exT]
    have m : exT 2 - exT 0 = !₂[15, 5, 0] := by ext l; fin_cases l <;> norm_num [exT]
    have w : exT 3 - exT 0 = !₂[1, 0, 6] := by ext l; fin_cases l <;> norm_num [exT]
    simp only [l, m, w, inner3]
    norm_num

theorem exC_isLocallyRupert : IsLocallyRupert (univ.image exC) := by
  refine tricappedWithCapsInTheOtherOrderIsLocallyRupert exC 2 (3 / 2) (1 / 4) 1 2 2 1 9 1 exC_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr (by norm_num)) ?_
  on_goal 1 => ext l; fin_cases l <;> norm_num [exC]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exC]
  on_goal 1 => ext l; fin_cases l <;> norm_num [exC]
  norm_num [exC, inner3]

/-- The solid `PathInTheBasePlane.ex` satisfies the hypotheses of the theorem with two corners at one level, with `d₃ = 1`. -/
theorem ex_level : IsLocallyRupert (univ.image PathInTheBasePlane.ex) := by
  obtain ⟨n1, n2, n3⟩ := PathInTheBasePlane.ex_numbers
  refine tricappedWithTwoCornersAtOneLevelAndACloseOuterFaceIsLocallyRupert _ _ _ _ _ _ _ _ _ _ PathInTheBasePlane.ex_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) ?_
  norm_num [PathInTheBasePlane.ex, inner3]

end Minimality.LinearMotion
