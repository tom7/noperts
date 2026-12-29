module

public import MinimalityExtra.LinearMotionSlopes

/-!
# The linear motion of a tetrahedron with three caps, in all views with the same visible faces

Proofs of `TricappedWithLinearMotionInACellIsLocallyRupert`, `TricappedWithASlidingCapIsLocallyRupert` and `TricappedWithSeventeenInequalitiesIsLocallyRupert`. The notation is that of `MinimalityExtra.LinearMotion`, but the view is `ray x y z = y m + z w - l`.

* `Cell`, `front`, `back`, `outline`: The conditions for the view, the faces and the outline. `Closed`, `Closed.near`: The same with equalities. A little larger `z` makes them strict.
* `T`, `Tests`: The ten numbers. `isLocallyRupert_of_tests`: The theorem with the motion. `tricappedWithLinearMotion`: The theorem for `y = 0` is a special case.
* `slopeG` to `slopeE`: The slopes of the sides, with their order (`slopeE_lt_slopeG`, `slopeB_add_slopeG`, `slopeB_add_slopeC`). `Slopes.tests`: The ten inequalities with slopes give the ten numbers.
* `exists_shift`: The shift for a cap that slides along a side. `Speed`, `isLocallyRupert_of_speed`: The theorem with the speed.
* `Seventeen`: The 17 inequalities, with names. `Seventeen.exists_speed`: They give a speed. `isLocallyRupert_of_seventeen`: The theorem for the view with `z = 1` and `y = d₂ / (2 b₂₁)`, for every rotation of the form `c₁ = 1 + y c₂ - θ`, `c₃ = -θ`.
* `exS`: The example. `slopeB_add_slopeE_neg`: `B + E` can be negative.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.LinearMotionInACell

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {y z : ℝ}

/-! ### The view -/

/-- The conditions for the view. -/
structure Cell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h123 : 1 < y + z
  h136 : y < d 2 * (y + z - 1)
  h025 : b 1 3 < d 1 * z
  h036 : b 2 1 * y < d 2
  h016 : 0 < b 2 3 * y + d 2 * z
  h124 : d 3 * (y + z - 1) < z

/-- The conditions for the view, where some faces may be seen from the side. -/
structure Closed (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h123 : 1 ≤ y + z
  h136 : y ≤ d 2 * (y + z - 1)
  h025 : b 1 3 ≤ d 1 * z
  h036 : b 2 1 * y < d 2
  h016 : 0 ≤ b 2 3 * y + d 2 * z
  h124 : d 3 * (y + z - 1) < z

/-- For `y ≥ 0` two conditions follow from the others. -/
theorem Closed.of_nonneg (F : Frame x d b e f g) (y0 : 0 ≤ y) (h136 : y ≤ d 2 * (y + z - 1)) (h025 : b 1 3 ≤ d 1 * z) (h036 : b 2 1 * y < d 2) (h124 : d 3 * (y + z - 1) < z) : Closed d b y z := by
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ci.b1.trans_le h025) F.T.ci.d0.le
  have s := nonneg_of_mul_nonneg_right (y0.trans h136) F.T.cj.d0
  exact ⟨by linarith, h136, h025, h036, (add_pos_of_nonneg_of_pos (mul_nonneg F.T.cj.b1.le y0) (mul_pos F.T.cj.d0 z0)).le, h124⟩

/-- A little larger `z` makes the conditions strict. -/
theorem Closed.near (F : Frame x d b e f g) (C : Closed d b y z) : ∀ᶠ z' in 𝓝[>] z, Cell d b y z' := by
  have o : ∀ᶠ z' in 𝓝 z, d 3 * (y + z' - 1) < z' := (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds C.h124
  filter_upwards [mem_nhdsWithin_of_mem_nhds o, self_mem_nhdsWithin] with z' h1 h2
  have h2 : z < z' := h2
  have k1 := mul_lt_mul_of_pos_left h2 F.T.ci.d0
  have k2 := mul_lt_mul_of_pos_left h2 F.T.cj.d0
  exact ⟨by linarith [C.h123], by linarith [C.h136], by linarith [C.h025], C.h036, by linarith [C.h016], h1⟩

/-- The face `035` is visible because `036` is visible and the edge `03` is convex. -/
theorem h035 (F : Frame x d b e f g) (h036 : b 2 1 * y < d 2) : d 1 * y < b 1 2 := by
  refine lt_of_mul_lt_mul_left (a := b 2 1) ?_ F.T.cj.b0.le
  linarith [F.T.ij, mul_pos (sub_pos.2 h036) F.T.ci.d0]

/-- The visible faces. -/
theorem front (F : Frame x d b e f g) (C : Cell d b y z) :
    ∀ t ∈ ({{1, 2, 3}, {2, 3, 5}, {1, 3, 6}, {0, 3, 5}, {0, 3, 6}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → 0 < ⟪n, ray x y z⟫ := by
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨s1, s2, -, s4, -, -, -, s8, s9, -⟩ := F.signs
  have z0 : 0 < y + z - 1 := by linarith [C.h123]
  intro t ht n hn
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  on_goal 1 => obtain ⟨K, K0, k⟩ := s1 _ hn; have := mul_pos K0 z0
  on_goal 2 => obtain ⟨K, K0, k⟩ := s8 _ hn; have := mul_pos K0 (add_pos (mul_pos F.T.ci.d0 z0) one_pos)
  on_goal 3 => obtain ⟨K, K0, k⟩ := s9 _ hn; have := mul_pos K0 (sub_pos.2 C.h136)
  on_goal 4 => obtain ⟨K, K0, k⟩ := s2 _ hn; have := mul_pos K0 (sub_pos.2 (h035 F C.h036))
  on_goal 5 => obtain ⟨K, K0, k⟩ := s4 _ hn; have := mul_pos K0 (sub_pos.2 C.h036)
  all_goals rw [k]; simp only [E2, ce, cf, cg]; linarith

/-- The hidden faces. The faces `024` and `014` are hidden because `025` and `016` are hidden and the edges `02` and `01` are convex. -/
theorem back (F : Frame x d b e f g) (C : Cell d b y z) :
    ∀ t ∈ ({{1, 2, 4}, {0, 2, 5}, {0, 1, 6}, {0, 2, 4}, {0, 1, 4}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → ⟪n, ray x y z⟫ < 0 := by
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨-, -, s3, -, s5, s6, s7, -, -, s10⟩ := F.signs
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ci.b1.trans C.h025) F.T.ci.d0.le
  have h024 : d 3 < b 3 1 * z := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ F.T.ci.d0.le
    linarith [F.T.ik, mul_pos (sub_pos.2 C.h025) F.T.ck.b0]
  have h014 : 0 < d 3 * y + b 3 2 * z := by
    refine pos_of_mul_pos_right (a := b 2 3) ?_ F.T.cj.b1.le
    linarith [mul_pos (sub_pos.2 F.T.jk) z0, mul_pos C.h016 F.T.ck.d0]
  intro t ht n hn
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  on_goal 1 => obtain ⟨K, K0, k⟩ := s10 _ hn; have := mul_pos K0 (sub_pos.2 C.h124)
  on_goal 2 => obtain ⟨K, K0, k⟩ := s3 _ hn; have := mul_pos K0 (sub_pos.2 C.h025)
  on_goal 3 => obtain ⟨K, K0, k⟩ := s5 _ hn; have := mul_pos K0 C.h016
  on_goal 4 => obtain ⟨K, K0, k⟩ := s6 _ hn; have := mul_pos K0 (sub_pos.2 h024)
  on_goal 5 => obtain ⟨K, K0, k⟩ := s7 _ hn; have := mul_pos K0 h014
  all_goals rw [k]; simp only [ce, cf, cg]; linarith

/-- The outline is `0, 6, 1, 2, 5`. -/
theorem outline (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) : HasOutline x (ray x y z) ![0, 6, 1, 2, 5] := by
  have p := front F C
  have n := back F C
  obtain ⟨m1, h1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, h2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, h4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, h8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, h9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, h10⟩ := hS {1, 2, 4} (by decide)
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side h4 h5 (p _ (by decide) _ h4) (n _ (by decide) _ h5) 0 6, side h9 h5 (p _ (by decide) _ h9) (n _ (by decide) _ h5) 6 1,
    side h1 h10 (p _ (by decide) _ h1) (n _ (by decide) _ h10) 1 2, side h8 h3 (p _ (by decide) _ h8) (n _ (by decide) _ h3) 2 5,
    side h2 h3 (p _ (by decide) _ h2) (n _ (by decide) _ h3) 5 0]

/-! ### The motion -/

/-- The determinant in the coordinates for the basis `m`, `w` of the screen. -/
theorem det_screen (l m w : ℝ³) (y z a1 a2 a3 c1 c2 c3 : ℝ) :
    MinimalityExtra.det3 (a1 • l + a2 • m + a3 • w) (c1 • l + c2 • m + c3 • w) (MinimalityExtra.det3 l m w • (y • m - l + z • w)) =
      MinimalityExtra.det3 l m w ^ 2 * ((a3 + z * a1) * (c2 + y * c1) - (a2 + y * a1) * (c3 + z * c1)) := by
  simp only [MinimalityExtra.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- One of the ten numbers. The side has the direction `(X, Y)` on the screen, and the end of the side is the point `u`, with `D * ⟪l, u⟫ = r`, `D * ⟪m, u⟫ = s`, `D * ⟪w, u⟫ = t`. -/
def T (y z c1 c2 c3 p q X Y D r s t : ℝ) : ℝ := Y * (D * p - c1 * t + c3 * r + y * (c2 * t - c3 * s)) - X * (D * q + (c1 - z * c3) * s - c2 * r + z * c2 * t)

/-- **The ten numbers are positive**, for the products `ll`, `lm`, `lw`, `mm`, `mw`, `ww` and the shift `p m + q w`. -/
structure Tests (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z c1 c2 c3 p q ll lm lw mm mw ww : ℝ) : Prop where
  h06 : 0 < T y z c1 c2 c3 p q (b 2 1 * y - d 2) (b 2 1 * z + b 2 3) 1 0 0 0
  h60 : 0 < T y z c1 c2 c3 p q (b 2 1 * y - d 2) (b 2 1 * z + b 2 3) (D d b 2 1 3) (b 2 1 * ll - d 2 * lm + b 2 3 * lw) (b 2 1 * lm - d 2 * mm + b 2 3 * mw) (b 2 1 * lw - d 2 * mw + b 2 3 * ww)
  h61 : 0 < T y z c1 c2 c3 p q (D d b 2 1 3 * y - (b 2 1 * y - d 2)) (D d b 2 1 3 * z - (b 2 1 * z + b 2 3)) (D d b 2 1 3) (b 2 1 * ll - d 2 * lm + b 2 3 * lw) (b 2 1 * lm - d 2 * mm + b 2 3 * mw) (b 2 1 * lw - d 2 * mw + b 2 3 * ww)
  h16 : 0 < T y z c1 c2 c3 p q (D d b 2 1 3 * y - (b 2 1 * y - d 2)) (D d b 2 1 3 * z - (b 2 1 * z + b 2 3)) 1 ll lm lw
  h12 : 0 < T y z c1 c2 c3 p q (1 - y) (-z) 1 ll lm lw
  h21 : 0 < T y z c1 c2 c3 p q (1 - y) (-z) 1 lm mm mw
  h25 : 0 < T y z c1 c2 c3 p q (b 1 2 - d 1 * y - D d b 1 2 3) (b 1 3 - d 1 * z) 1 lm mm mw
  h52 : 0 < T y z c1 c2 c3 p q (b 1 2 - d 1 * y - D d b 1 2 3) (b 1 3 - d 1 * z) (D d b 1 2 3) (-(d 1 * ll) + b 1 2 * lm + b 1 3 * lw) (-(d 1 * lm) + b 1 2 * mm + b 1 3 * mw) (-(d 1 * lw) + b 1 2 * mw + b 1 3 * ww)
  h50 : 0 < T y z c1 c2 c3 p q (d 1 * y - b 1 2) (d 1 * z - b 1 3) (D d b 1 2 3) (-(d 1 * ll) + b 1 2 * lm + b 1 3 * lw) (-(d 1 * lm) + b 1 2 * mm + b 1 3 * mw) (-(d 1 * lw) + b 1 2 * mw + b 1 3 * ww)
  h05 : 0 < T y z c1 c2 c3 p q (d 1 * y - b 1 2) (d 1 * z - b 1 3) 1 0 0 0

section Motion

variable {c1 c2 c3 p q ll lm lw mm mw ww : ℝ}

/-- One number stays positive if `z` changes a little. -/
theorem T_near {X D r s t : ℝ} {Y : ℝ → ℝ} (hY : Continuous Y) (h : 0 < T y z c1 c2 c3 p q X (Y z) D r s t) : ∀ᶠ z' in 𝓝 z, 0 < T y z' c1 c2 c3 p q X (Y z') D r s t :=
  (isOpen_lt continuous_const (show Continuous fun z' => T y z' c1 c2 c3 p q X (Y z') D r s t by simp only [T]; fun_prop)).mem_nhds h

/-- The ten numbers stay positive if `z` changes a little. -/
theorem Tests.near (H : Tests d b y z c1 c2 c3 p q ll lm lw mm mw ww) : ∀ᶠ z' in 𝓝 z, Tests d b y z' c1 c2 c3 p q ll lm lw mm mw ww := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := H
  have a1 : Continuous fun z => b 2 1 * z + b 2 3 := by fun_prop
  have a2 : Continuous fun z => D d b 2 1 3 * z - (b 2 1 * z + b 2 3) := by fun_prop
  have a3 : Continuous fun z : ℝ => -z := by fun_prop
  have a4 : Continuous fun z => b 1 3 - d 1 * z := by fun_prop
  have a5 : Continuous fun z => d 1 * z - b 1 3 := by fun_prop
  filter_upwards [T_near a1 H1, T_near a1 H2, T_near a2 H3, T_near a2 H4, T_near a3 H5, T_near a3 H6, T_near a4 H7, T_near a4 H8, T_near a5 H9, T_near a5 H10] with z' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- One end of one side. The side is `a1 l + a2 m + a3 w`, up to the factor `k`. -/
theorem move {l m w u v : ℝ³} {k D a1 a2 a3 X Y r s t : ℝ} (hΔ : MinimalityExtra.det3 l m w ≠ 0) (k0 : 0 < k) (D0 : 0 < D) (hX : k * (a2 + y * a1) = X) (hY : k * (a3 + z * a1) = Y)
    (hr : D * ⟪l, u⟫ = r) (hs : D * ⟪m, u⟫ = s) (ht : D * ⟪w, u⟫ = t) (h : 0 < T y z c1 c2 c3 p q X Y D r s t)
    (hv : v = p • m + q • w + (c2 * ⟪w, u⟫ - c3 * ⟪m, u⟫) • l + (c3 * ⟪l, u⟫ - c1 * ⟪w, u⟫) • m + (c1 * ⟪m, u⟫ - c2 * ⟪l, u⟫) • w) :
    0 < MinimalityExtra.det3 (a1 • l + a2 • m + a3 • w) v (MinimalityExtra.det3 l m w • (y • m - l + z • w)) := by
  have e : v = (c2 * ⟪w, u⟫ - c3 * ⟪m, u⟫) • l + (p + (c3 * ⟪l, u⟫ - c1 * ⟪w, u⟫)) • m + (q + (c1 * ⟪m, u⟫ - c2 * ⟪l, u⟫)) • w := by rw [hv]; module
  rw [e, det_screen]
  refine mul_pos (pow_pos (abs_pos.2 hΔ) 2 |>.trans_eq (sq_abs _)) (pos_of_mul_pos_right (a := k * D) ?_ (mul_pos k0 D0).le)
  refine h.trans_eq ?_
  rw [T, ← hX, ← hY, ← hr, ← hs, ← ht]; ring

/-- **The motion**, if no face is seen from the side. -/
theorem isLocallyRupert_of_tests_cell (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z)
    (H : Tests d b y z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨-, o⟩ := outline hS F C
  have hΔ := LinearMotion.det_ne F
  have D1 := F.T.ci.D0
  have D2 := F.T.cj.D0
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ci.b1.trans C.h025) F.T.ci.d0.le
  have h025 := sub_pos.2 C.h025
  have h016 := C.h016
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  have i5 := F.T.ci.inner
  have i6 := F.T.cj.inner
  have e5 := F.T.ci.eq
  have e6 := F.T.cj.eq
  obtain ⟨E1, hE1⟩ : ∃ E, E = D d b 1 2 3 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = D d b 2 1 3 := ⟨_, rfl⟩
  have hu : ray x y z = y • m - l + z • w := by rw [ray, hl, hm, hw]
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
  have s61 : x 1 - x 6 = (1 - b 2 1 / E2) • l + (d 2 / E2) • m + (-(b 2 3) / E2) • w := by
    rw [show x 1 - x 6 = l - (x 6 - x 0) by rw [hl]; abel, v6]; module
  have s12 : x 2 - x 1 = (-1 : ℝ) • l + (1 : ℝ) • m + (0 : ℝ) • w := by rw [show x 2 - x 1 = m - l by rw [hl, hm]; abel]; module
  have s25 : x 5 - x 2 = (-(d 1) / E1) • l + (b 1 2 / E1 - 1) • m + (b 1 3 / E1) • w := by
    rw [show x 5 - x 2 = (x 5 - x 0) - m by rw [hm]; abel, v5]; module
  have s50 : x 0 - x 5 = (d 1 / E1) • l + (-(b 1 2) / E1) • m + (-(b 1 3) / E1) • w := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, v5]; module
  have Δ2 : 0 < MinimalityExtra.det3 l m w ^ 2 := by positivity
  have p1 : x 1 - x 0 = (1 : ℝ) • l + (0 : ℝ) • m + (0 : ℝ) • w := by rw [← hl]; module
  have q6 : x 0 - x 6 = (-(b 2 1) / E2) • l + (d 2 / E2) • m + (-(b 2 3) / E2) • w := by rw [show x 0 - x 6 = -(x 6 - x 0) by abel, v6]; module
  have q1 : x 0 - x 1 = (-1 : ℝ) • l + (0 : ℝ) • m + (0 : ℝ) • w := by rw [show x 0 - x 1 = -l by rw [hl]; abel]; module
  have q2 : x 0 - x 2 = (0 : ℝ) • l + (-1 : ℝ) • m + (0 : ℝ) • w := by rw [show x 0 - x 2 = -m by rw [hm]; abel]; module
  have q5 : x 2 - x 5 = (d 1 / E1) • l + (1 - b 1 2 / E1) • m + (-(b 1 3) / E1) • w := by rw [show x 2 - x 5 = -(x 5 - x 2) by abel, s25]; module
  have t06 := LinearMotion.strict_of_side (j := 1) rfl (o 0) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (y • m - l + z • w)) (by
    change 0 < MinimalityExtra.det3 (x 6 - x 0) (x 1 - x 0) _
    rw [v6, p1, det_screen]
    refine mul_pos Δ2 ((div_pos h016 D2).trans_eq (by ring)))
  have t61 := LinearMotion.strict_of_side (j := 0) rfl (o 1) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (y • m - l + z • w)) (by
    change 0 < MinimalityExtra.det3 (x 1 - x 6) (x 0 - x 6) _
    rw [s61, q6, det_screen]
    refine mul_pos Δ2 ((div_pos h016 D2).trans_eq (by ring)))
  have t12 := LinearMotion.strict_of_side (j := 0) rfl (o 2) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (y • m - l + z • w)) (by
    change 0 < MinimalityExtra.det3 (x 2 - x 1) (x 0 - x 1) _
    rw [s12, q1, det_screen]
    refine mul_pos Δ2 (z0.trans_eq (by ring)))
  have t25 := LinearMotion.strict_of_side (j := 0) rfl (o 3) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (y • m - l + z • w)) (by
    change 0 < MinimalityExtra.det3 (x 5 - x 2) (x 0 - x 2) _
    rw [s25, q2, det_screen]
    refine mul_pos Δ2 ((div_pos h025 D1).trans_eq (by ring)))
  have t50 := LinearMotion.strict_of_side (j := 2) rfl (o 4) (by decide) (by decide) (v := MinimalityExtra.det3 l m w • (y • m - l + z • w)) (by
    change 0 < MinimalityExtra.det3 (x 0 - x 5) (x 2 - x 5) _
    rw [s50, q5, det_screen]
    refine mul_pos Δ2 ((div_pos h025 D1).trans_eq (by ring)))
  -- the products of the vertices
  have r0 : ∀ u : ℝ³, 1 * ⟪u, x 0 - x 0⟫ = 0 := fun u => by rw [sub_self, inner_zero_right, mul_zero]
  have r1 : ∀ u : ℝ³, 1 * ⟪u, x 1 - x 0⟫ = ⟪u, l⟫ := fun u => by rw [← hl, one_mul]
  have r2 : ∀ u : ℝ³, 1 * ⟪u, x 2 - x 0⟫ = ⟪u, m⟫ := fun u => by rw [← hm, one_mul]
  have c21 := real_inner_comm l m
  have c31 := real_inner_comm l w
  have c32 := real_inner_comm m w
  -- the motion
  have mv := fun j => LinearMotion.velocity l m w (x j) (x 0) (p • m + q • w) c1 c2 c3
  have hv0 : MinimalityExtra.det3 l m w • (y • m - l + z • w) ≠ 0 := by
    intro h0
    have := (t12 (x 0) (mem_image_of_mem _ (mem_univ _)) (hS.injective.ne (by decide)) (hS.injective.ne (by decide)))
    change 0 < MinimalityExtra.det3 (x 2 - x 1) (x 0 - x 1) _ at this
    rw [h0] at this; simp [MinimalityExtra.det3] at this
  refine SidePlanes.isLocallyRupert_of_freeAt hv0 ?_
  have mem : ∀ j, x j ∈ univ.image x := fun j => mem_image_of_mem x (mem_univ _)
  have hK : MinimalityExtra.det3 (x 2 - x 1) (x 5 - x 2) (MinimalityExtra.det3 l m w • (y • m - l + z • w)) ≠ 0 := by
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
      rw [v6]
      exact ⟨move hΔ D2 one_pos (by field_simp; ring) (by field_simp; ring) (r0 l) (r0 m) (r0 w) H1 (mv 0),
        move hΔ D2 D2 (by field_simp; ring) (by field_simp; ring) (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H2 (mv 6)⟩
    · change 0 < MinimalityExtra.det3 (x 1 - x 6) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 1 - x 6) (_ + _) _
      rw [s61]
      exact ⟨move hΔ D2 D2 (by field_simp; ring) (by field_simp; ring) (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H3 (mv 6),
        move hΔ D2 one_pos (by field_simp; ring) (by field_simp; ring) (r1 l) (by rw [r1, c21]) (by rw [r1, c31]) H4 (mv 1)⟩
    · change 0 < MinimalityExtra.det3 (x 2 - x 1) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 2 - x 1) (_ + _) _
      rw [s12]
      exact ⟨move hΔ one_pos one_pos (by ring) (by ring) (r1 l) (by rw [r1, c21]) (by rw [r1, c31]) H5 (mv 1),
        move hΔ one_pos one_pos (by ring) (by ring) (r2 l) (r2 m) (by rw [r2, c32]) H6 (mv 2)⟩
    · change 0 < MinimalityExtra.det3 (x 5 - x 2) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 5 - x 2) (_ + _) _
      rw [s25]
      exact ⟨move hΔ D1 one_pos (by field_simp; ring) (by field_simp; ring) (r2 l) (r2 m) (by rw [r2, c32]) H7 (mv 2),
        move hΔ D1 D1 (by field_simp; ring) (by field_simp; ring) (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H8 (mv 5)⟩
    · change 0 < MinimalityExtra.det3 (x 0 - x 5) (_ + _) _ ∧ 0 < MinimalityExtra.det3 (x 0 - x 5) (_ + _) _
      rw [s50]
      exact ⟨move hΔ D1 D1 (by field_simp; ring) (by field_simp; ring) (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H9 (mv 5),
        move hΔ D1 one_pos (by field_simp; ring) (by field_simp; ring) (r0 l) (r0 m) (r0 w) H10 (mv 0)⟩

/-- **The motion.** Some faces may be seen from the side. -/
theorem isLocallyRupert_of_tests (hS : Solid x) (F : Frame x d b e f g) (C : Closed d b y z)
    (H : Tests d b y z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨z', C', H'⟩ := ((C.near F).and (mem_nhdsWithin_of_mem_nhds H.near)).exists
  exact isLocallyRupert_of_tests_cell hS F C' H'

end Motion

/-! ### The slopes of the sides -/

/-- The slope of the side `06` is `-slopeG`. -/
noncomputable def slopeG (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : ℝ := (b 2 1 * z + b 2 3) / (d 2 - b 2 1 * y)

/-- The slope of the side `61`. -/
noncomputable def slopeB (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : ℝ := (b 2 3 * (z - 1) - (d 2 - 1) * z) / (d 2 + (1 + b 2 3 - d 2) * y)

/-- The slope of the side `12` is `-slopeC`. -/
noncomputable def slopeC (y z : ℝ) : ℝ := z / (1 - y)

/-- The slope of the side `25`. -/
noncomputable def slopeD (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : ℝ := (d 1 * z - b 1 3) / (1 + b 1 3 - d 1 + d 1 * y)

/-- The slope of the side `50` is `-slopeE`. -/
noncomputable def slopeE (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : ℝ := (d 1 * z - b 1 3) / (b 1 2 - d 1 * y)

/-- The views for which no side is vertical, and the inner sides are those of the example. -/
structure Flat (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop extends Closed d b y z where
  y0 : 0 ≤ y
  y1 : y < 1
  h13 : d 1 < 1 + b 1 3 + d 1 * y

section Order

variable (F : Frame x d b e f g) (V : Flat d b y z)
include F V

theorem Flat.z0 : 0 < z := pos_of_mul_pos_right (F.T.ci.b1.trans_le V.h025) F.T.ci.d0.le

/-- The side `61` goes to the right. -/
theorem Flat.right61 : 0 < d 2 + (1 + b 2 3 - d 2) * y := by
  linarith [mul_pos F.T.cj.d0 (sub_pos.2 V.y1), mul_nonneg F.T.cj.b1.le V.y0, V.y0]

theorem slopeE_nonneg : 0 ≤ slopeE d b y z := div_nonneg (sub_nonneg.2 V.h025) (sub_pos.2 (h035 F V.h036)).le

omit F in
theorem slopeD_nonneg : 0 ≤ slopeD d b y z := div_nonneg (sub_nonneg.2 V.h025) (by linarith [V.h13])

/-- The angle at the hub is smaller than 180 degrees. -/
theorem slopeE_lt_slopeG : slopeE d b y z < slopeG d b y z := by
  have h5 := sub_pos.2 (h035 F V.h036)
  have h6 := sub_pos.2 V.h036
  rw [slopeE, slopeG, div_lt_div_iff₀ h5 h6]
  linarith [mul_pos (sub_pos.2 F.T.ij) (V.z0 F), mul_pos F.T.cj.b1 h5, mul_pos F.T.ci.b1 h6]

/-- The angle at the cap `6` is smaller than 180 degrees. -/
theorem slopeB_add_slopeG : 0 < slopeB d b y z + slopeG d b y z := by
  have h6 := sub_pos.2 V.h036
  have h1 := V.right61 F
  have k : 0 < b 2 3 * y + d 2 * z := add_pos_of_nonneg_of_pos (mul_nonneg F.T.cj.b1.le V.y0) (mul_pos F.T.cj.d0 (V.z0 F))
  have D2 := F.T.cj.D0
  rw [slopeB, slopeG, div_add_div _ _ h1.ne' h6.ne']
  refine div_pos ((mul_pos D2 k).trans_eq ?_) (mul_pos h1 h6)
  rw [D]; ring

/-- The angle at the corner `1` is smaller than 180 degrees. -/
theorem slopeB_add_slopeC : 0 < slopeB d b y z + slopeC y z := by
  have h1 := V.right61 F
  have h2 := sub_pos.2 V.y1
  rw [slopeB, slopeC, div_add_div _ _ h1.ne' h2.ne']
  refine div_pos ((add_pos_of_pos_of_nonneg (V.z0 F) (mul_nonneg F.T.cj.b1.le (sub_nonneg.2 V.h123))).trans_eq ?_) (mul_pos h1 h2)
  ring

end Order

/-- The first coordinate of the velocity of the vertex `j` on the screen, for the basis `m`, `w`. -/
noncomputable def velX (x : Fin 7 → ℝ³) (y c1 c2 c3 : ℝ) (j : Fin 7) : ℝ :=
  c3 * ⟪x 1 - x 0, x j - x 0⟫ - c1 * ⟪x 3 - x 0, x j - x 0⟫ + y * (c2 * ⟪x 3 - x 0, x j - x 0⟫ - c3 * ⟪x 2 - x 0, x j - x 0⟫)

/-- The second coordinate of the velocity. -/
noncomputable def velY (x : Fin 7 → ℝ³) (z c1 c2 c3 : ℝ) (j : Fin 7) : ℝ :=
  c1 * ⟪x 2 - x 0, x j - x 0⟫ - c2 * ⟪x 1 - x 0, x j - x 0⟫ + z * (c2 * ⟪x 3 - x 0, x j - x 0⟫ - c3 * ⟪x 2 - x 0, x j - x 0⟫)

/-- The ten inequalities with the slopes `-G`, `B`, `-C`, `D`, `-E` of the sides `06`, `61`, `12`, `25`, `50`. The velocity of the hub is `(p, q)`, and `(p + X j, q + Y j)` is the velocity of the vertex `j`. -/
structure Slopes (G B C D E : ℝ) (X Y : Fin 7 → ℝ) (p q : ℝ) : Prop where
  h06 : -G * p < q
  h60 : -G * (p + X 6) < q + Y 6
  h61 : q + Y 6 < B * (p + X 6)
  h16 : q + Y 1 < B * (p + X 1)
  h12 : q + Y 1 < -C * (p + X 1)
  h21 : q + Y 2 < -C * (p + X 2)
  h25 : D * (p + X 2) < q + Y 2
  h52 : D * (p + X 5) < q + Y 5
  h50 : -E * (p + X 5) < q + Y 5
  h05 : -E * p < q

section Slope

variable {c1 c2 c3 p q : ℝ}

/-- A side whose inner side is above it. -/
theorem T_above {k a D X Y r s t : ℝ} {j : Fin 7} (k0 : 0 < k) (D0 : 0 < D) (hX : X = -k) (hY : Y = -(k * a)) (hr : D * ⟪x 1 - x 0, x j - x 0⟫ = r) (hs : D * ⟪x 2 - x 0, x j - x 0⟫ = s) (ht : D * ⟪x 3 - x 0, x j - x 0⟫ = t)
    (h : a * (p + velX x y c1 c2 c3 j) < q + velY x z c1 c2 c3 j) : 0 < T y z c1 c2 c3 p q X Y D r s t := by
  refine (mul_pos (mul_pos k0 D0) (sub_pos.2 h)).trans_eq ?_
  rw [T, velX, velY, hX, hY, ← hr, ← hs, ← ht]; ring

/-- A side whose inner side is below it. -/
theorem T_below {k a D X Y r s t : ℝ} {j : Fin 7} (k0 : 0 < k) (D0 : 0 < D) (hX : X = k) (hY : Y = k * a) (hr : D * ⟪x 1 - x 0, x j - x 0⟫ = r) (hs : D * ⟪x 2 - x 0, x j - x 0⟫ = s) (ht : D * ⟪x 3 - x 0, x j - x 0⟫ = t)
    (h : q + velY x z c1 c2 c3 j < a * (p + velX x y c1 c2 c3 j)) : 0 < T y z c1 c2 c3 p q X Y D r s t := by
  refine (mul_pos (mul_pos k0 D0) (sub_pos.2 h)).trans_eq ?_
  rw [T, velX, velY, hX, hY, ← hr, ← hs, ← ht]; ring

theorem velX_hub (x : Fin 7 → ℝ³) : velX x y c1 c2 c3 0 = 0 := by simp [velX]

theorem velY_hub (x : Fin 7 → ℝ³) : velY x z c1 c2 c3 0 = 0 := by simp [velY]

/-- The inequalities with the slopes give the ten numbers. -/
theorem Slopes.tests (F : Frame x d b e f g) (V : Flat d b y z)
    (H : Slopes (slopeG d b y z) (slopeB d b y z) (slopeC y z) (slopeD d b y z) (slopeE d b y z) (velX x y c1 c2 c3) (velY x z c1 c2 c3) p q) :
    Tests d b y z c1 c2 c3 p q ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫ := by
  have D1 := F.T.ci.D0
  have D2 := F.T.cj.D0
  have i5 := F.T.ci.inner
  have i6 := F.T.cj.inner
  have k6 := sub_pos.2 V.h036
  have k1 := V.right61 F
  have k2 := sub_pos.2 V.y1
  have k5 := sub_pos.2 (h035 F V.h036)
  have σ : 0 < 1 + b 1 3 - d 1 + d 1 * y := by linarith [V.h13]
  have c21 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c31 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c32 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have r0 : ∀ u : ℝ³, 1 * ⟪u, x 0 - x 0⟫ = 0 := fun u => by rw [sub_self, inner_zero_right, mul_zero]
  have eG : b 2 1 * z + b 2 3 = -((d 2 - b 2 1 * y) * -slopeG d b y z) := by rw [slopeG, mul_neg, neg_neg, mul_div_cancel₀ _ k6.ne']
  have eB : D d b 2 1 3 * z - (b 2 1 * z + b 2 3) = (d 2 + (1 + b 2 3 - d 2) * y) * slopeB d b y z := by rw [slopeB, mul_div_cancel₀ _ k1.ne', D]; ring
  have eC : -z = (1 - y) * -slopeC y z := by rw [slopeC, mul_neg, mul_div_cancel₀ _ k2.ne']
  have eD : b 1 3 - d 1 * z = -((1 + b 1 3 - d 1 + d 1 * y) * slopeD d b y z) := by rw [slopeD, mul_div_cancel₀ _ σ.ne']; ring
  have eE : d 1 * z - b 1 3 = -((b 1 2 - d 1 * y) * -slopeE d b y z) := by rw [slopeE, mul_neg, neg_neg, mul_div_cancel₀ _ k5.ne']
  have eX : b 1 2 - d 1 * y - D d b 1 2 3 = -(1 + b 1 3 - d 1 + d 1 * y) := by rw [D]; ring
  have eX' : D d b 2 1 3 * y - (b 2 1 * y - d 2) = d 2 + (1 + b 2 3 - d 2) * y := by rw [D]; ring
  have a0 : ∀ {s : ℝ}, s * p < q → s * (p + velX x y c1 c2 c3 0) < q + velY x z c1 c2 c3 0 := fun h => by rwa [velX_hub, velY_hub, add_zero, add_zero]
  constructor
  · exact T_above k6 one_pos (neg_sub _ _).symm eG (r0 _) (r0 _) (r0 _) (a0 H.h06)
  · exact T_above k6 D2 (neg_sub _ _).symm eG (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H.h60
  · exact T_below k1 D2 eX' eB (by rw [i6]; ring) (by rw [i6, c21]; ring) (by rw [i6, c31, c32]; ring) H.h61
  · exact T_below k1 one_pos eX' eB (one_mul _) (by rw [one_mul, c21]) (by rw [one_mul, c31]) H.h16
  · exact T_below k2 one_pos rfl eC (one_mul _) (by rw [one_mul, c21]) (by rw [one_mul, c31]) H.h12
  · exact T_below k2 one_pos rfl eC (one_mul _) (one_mul _) (by rw [one_mul, c32]) H.h21
  · exact T_above σ one_pos eX eD (one_mul _) (one_mul _) (by rw [one_mul, c32]) H.h25
  · exact T_above σ D1 eX eD (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H.h52
  · exact T_above k5 D1 (neg_sub _ _).symm eE (by rw [i5]; ring) (by rw [i5, c21]; ring) (by rw [i5, c31, c32]; ring) H.h50
  · exact T_above k5 one_pos (neg_sub _ _).symm eE (r0 _) (r0 _) (r0 _) (a0 H.h05)

/-- **The motion, with slopes.** -/
theorem isLocallyRupert_of_slopes (hS : Solid x) (F : Frame x d b e f g) (V : Flat d b y z)
    (H : Slopes (slopeG d b y z) (slopeB d b y z) (slopeC y z) (slopeD d b y z) (slopeE d b y z) (velX x y c1 c2 c3) (velY x z c1 c2 c3) p q) : IsLocallyRupert (univ.image x) :=
  isLocallyRupert_of_tests hS F V.toClosed (H.tests F V)

end Slope

/-! ### A cap slides along a side -/

section Slide

variable {G B C D E ξ : ℝ} {X Y : Fin 7 → ℝ}

/-- The nine inequalities for the speed `ξ` of the cap `6` along the side `61`. -/
structure Speed (B C D E : ℝ) (X Y : Fin 7 → ℝ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  hub : X 6 < ξ
  five : X 6 - X 5 < ξ
  one : ξ < X 6 - X 1
  h05 : -E * (ξ - X 6) < B * ξ - Y 6
  h52 : D * (ξ - X 6 + X 5) < B * ξ - Y 6 + Y 5
  h25 : D * (ξ - X 6 + X 2) < B * ξ - Y 6 + Y 2
  h21 : B * ξ - Y 6 + Y 2 < -C * (ξ - X 6 + X 2)
  h16 : Y 1 - Y 6 < B * (X 1 - X 6)

/-- **The shift.** The cap `6` has the velocity `(ξ, B ξ)`, and then everything is moved down a little. -/
theorem exists_shift (GE : E < G) (GB : 0 < B + G) (CB : 0 < B + C) (ED : 0 ≤ E + D) (H : Speed B C D E X Y ξ) : ∃ p q, Slopes G B C D E X Y p q := by
  obtain ⟨h0, h1, h2, h3, a1, a2, a3, a4, a5⟩ := H
  have k1 := mul_pos GB h0
  have k2 := mul_pos (sub_pos.2 GE) (sub_pos.2 h1)
  have k3 := mul_nonneg ED (show 0 ≤ ξ - X 6 + X 5 by linarith)
  have k4 := mul_pos CB (show 0 < X 6 - X 1 - ξ by linarith)
  obtain ⟨ε, ε0, hε⟩ := exists_between (lt_min k1 (lt_min (sub_pos.2 a1) (lt_min (sub_pos.2 a2) (sub_pos.2 a3))))
  simp only [lt_min_iff] at hε
  obtain ⟨e1, e2, e3, e4⟩ := hε
  exact ⟨ξ - X 6, B * ξ - Y 6 - ε, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The upper bounds for the speed: the corner `2` on the side `12`. -/
noncomputable def upperCm (B C : ℝ) (X Y : Fin 7 → ℝ) : ℝ := -(Y 2 - Y 6 + C * (X 2 - X 6)) / (B + C)

/-- The upper bounds for the speed: the vertex `j` on the side `25`. -/
noncomputable def upperD (B D : ℝ) (X Y : Fin 7 → ℝ) (j : Fin 7) : ℝ := (Y j - Y 6 - D * (X j - X 6)) / (D - B)

/-- **The 17 inequalities.** A name `P_Q` says that the lower bound `P` is smaller than the upper bound `Q`. The lower bounds are `AM`: the cap `6` on the side `06`, `XH`: the hub moves to the right, `XL`: the cap `5` moves to the right, `EH`: the hub on the side `50`.
The upper bounds are `Cm`: the corner `2` on `12`, `Dm`: the corner `2` on `25`, `DL`: the cap `5` on `25`, `Xl`: the corner `1` moves to the left. The last inequality is for the corner `1` on `61`. -/
structure Seventeen (B C D E : ℝ) (X Y : Fin 7 → ℝ) : Prop where
  AM_Cm : 0 < upperCm B C X Y
  AM_Dm : 0 < upperD B D X Y 2
  AM_DL : 0 < upperD B D X Y 5
  AM_Xl : 0 < X 6 - X 1
  XH_Cm : X 6 < upperCm B C X Y
  XH_Dm : X 6 < upperD B D X Y 2
  XH_DL : X 6 < upperD B D X Y 5
  XH_Xl : X 6 < X 6 - X 1
  XL_Cm : X 6 - X 5 < upperCm B C X Y
  XL_Dm : X 6 - X 5 < upperD B D X Y 2
  XL_DL : X 6 - X 5 < upperD B D X Y 5
  XL_Xl : X 6 - X 5 < X 6 - X 1
  EH_Cm : Y 6 + E * X 6 < (B + E) * upperCm B C X Y
  EH_Dm : Y 6 + E * X 6 < (B + E) * upperD B D X Y 2
  EH_DL : Y 6 + E * X 6 < (B + E) * upperD B D X Y 5
  EH_Xl : Y 6 + E * X 6 < (B + E) * (X 6 - X 1)
  Bl : Y 1 - Y 6 < B * (X 1 - X 6)

/-- **The interval for the speed.** Take a number a little smaller than the smallest upper bound. The sign of `B + E` does not matter. -/
theorem Seventeen.exists_speed (CB : 0 < B + C) (DB : B < D) (H : Seventeen B C D E X Y) : ∃ ξ, Speed B C D E X Y ξ := by
  let P : ℝ → Prop := fun U => 0 < U ∧ X 6 < U ∧ X 6 - X 5 < U ∧ Y 6 + E * X 6 < (B + E) * U
  obtain ⟨U, ⟨u1, u2, u3, u4⟩, hC, h2, h5, h1⟩ : ∃ U, P U ∧ U ≤ upperCm B C X Y ∧ U ≤ upperD B D X Y 2 ∧ U ≤ upperD B D X Y 5 ∧ U ≤ X 6 - X 1 := by
    refine ⟨min (upperCm B C X Y) (min (upperD B D X Y 2) (min (upperD B D X Y 5) (X 6 - X 1))), ?_, ?_⟩
    · exact min_rec' P ⟨H.AM_Cm, H.XH_Cm, H.XL_Cm, H.EH_Cm⟩ (min_rec' P ⟨H.AM_Dm, H.XH_Dm, H.XL_Dm, H.EH_Dm⟩ (min_rec' P ⟨H.AM_DL, H.XH_DL, H.XL_DL, H.EH_DL⟩ ⟨H.AM_Xl, H.XH_Xl, H.XL_Xl, H.EH_Xl⟩))
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have o4 : ∀ᶠ ξ in 𝓝 U, Y 6 + E * X 6 < (B + E) * ξ := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds u4
  have o := (lt_mem_nhds u1).and ((lt_mem_nhds u2).and ((lt_mem_nhds u3).and o4))
  obtain ⟨ξ, ⟨a1, a2, a3, a4⟩, hξ⟩ := ((o.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Iio U ∈ 𝓝[<] U)).exists
  have hξ : ξ < U := hξ
  have kC := (lt_div_iff₀ CB).1 (hξ.trans_le hC)
  have k2 := (lt_div_iff₀ (sub_pos.2 DB)).1 (hξ.trans_le h2)
  have k5 := (lt_div_iff₀ (sub_pos.2 DB)).1 (hξ.trans_le h5)
  exact ⟨ξ, a1, a2, a3, hξ.trans_le h1, by linarith, by linarith, by linarith, by linarith, H.Bl⟩

variable {c1 c2 c3 : ℝ}

/-- **A cap slides along a side.** -/
theorem isLocallyRupert_of_speed (hS : Solid x) (F : Frame x d b e f g) (V : Flat d b y z)
    (H : Speed (slopeB d b y z) (slopeC y z) (slopeD d b y z) (slopeE d b y z) (velX x y c1 c2 c3) (velY x z c1 c2 c3) ξ) : IsLocallyRupert (univ.image x) := by
  obtain ⟨p, q, h⟩ := exists_shift (slopeE_lt_slopeG F V) (slopeB_add_slopeG F V) (slopeB_add_slopeC F V) (add_nonneg (slopeE_nonneg F V) (slopeD_nonneg V)) H
  exact isLocallyRupert_of_slopes hS F V h

/-- **The 17 inequalities**, for all views of the cell with `B < D`. -/
theorem isLocallyRupert_of_seventeen (hS : Solid x) (F : Frame x d b e f g) (V : Flat d b y z) (DB : slopeB d b y z < slopeD d b y z)
    (H : Seventeen (slopeB d b y z) (slopeC y z) (slopeD d b y z) (slopeE d b y z) (velX x y c1 c2 c3) (velY x z c1 c2 c3)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨ξ, h⟩ := H.exists_speed (slopeB_add_slopeC F V) DB
  exact isLocallyRupert_of_speed hS F V h

end Slide

/-! ### One view for all shapes in the right order -/

/-- The view `y m + w - l` with `y = d 2 / (2 * b 2 1)` satisfies the conditions, or the solid is locally Rupert. -/
theorem flat_of_not (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h2 : 1 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    Flat d b (d 2 / (2 * b 2 1)) 1 := by
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have lt := lt_of_fold F h12
  have h13 := (LevelOfACorner.ranking hS F hN h12 h23).1
  have k := not_lt.1 fun h => hN (LevelOfACorner.isLocallyRupert_of_unimodal' hS F h12 h23 h3 h3' h)
  have k1 := pos_of_mul_pos_left ((mul_pos F.T.ci.d0 F.T.ck.b1).trans_le k) F.T.ck.b0.le
  obtain ⟨y, hy⟩ : ∃ y, y = d 2 / (2 * b 2 1) := ⟨_, rfl⟩
  have e : b 2 1 * y = d 2 / 2 := by rw [hy]; field_simp
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y < 1 := lt_of_mul_lt_mul_left (a := b 2 1) (by linarith) b21.le
  rw [← hy]
  have dy := mul_pos F.T.ci.d0 y0
  refine ⟨.of_nonneg F y0.le ?_ (by linarith) (by linarith) ?_, y0.le, y1, by linarith⟩
  · linarith [mul_nonneg (sub_nonneg.2 h2) y0.le]
  · linarith [mul_nonneg (sub_nonneg.2 h3) y0.le]

/-- For `z = 1` the side `61` does not go up, and the side `25` goes down to the left. -/
theorem slopeB_lt_slopeD (F : Frame x d b e f g) (V : Flat d b y 1) (h2 : 1 ≤ d 2) (h : b 1 3 < d 1 ∨ 1 < d 2) : slopeB d b y 1 < slopeD d b y 1 := by
  have k1 := V.right61 F
  have σ : 0 < 1 + b 1 3 - d 1 + d 1 * y := by linarith [V.h13]
  rcases h with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) k1.le).trans_lt (div_pos (by linarith) σ)
  · exact (div_neg_of_neg_of_pos (by linarith) k1).trans_le (slopeD_nonneg V)

/-- **The 17 inequalities at one view**, for every rotation with `c₁ - y c₂ - c₃ = 1`. With `v = y m + w - l`, the velocity of a point `P` is `(θ v·P - w·P, m·P + c v·P)`. -/
theorem isLocallyRupert_of_seventeen' (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h2 : 1 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) (h : b 1 3 < d 1 ∨ 1 < d 2) {θ c : ℝ}
    (hy : y = d 2 / (2 * b 2 1))
    (H : Seventeen (slopeB d b y 1) (slopeC y 1) (slopeD d b y 1) (slopeE d b y 1) (fun j => θ * ⟪y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), x j - x 0⟫ - ⟪x 3 - x 0, x j - x 0⟫)
      (fun j => ⟪x 2 - x 0, x j - x 0⟫ + c * ⟪y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), x j - x 0⟫)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have V := flat_of_not hS F hN h12 h23 h2 h3 h3'
  rw [← hy] at V
  refine hN (isLocallyRupert_of_seventeen hS F V (slopeB_lt_slopeD F V h2 h) (c1 := 1 + y * c - θ) (c2 := c) (c3 := -θ) ?_)
  convert H using 2 with j j
  · simp only [velX, inner_sub_left _ (x 1 - x 0), inner_add_left, real_inner_smul_left]; ring
  · simp only [velY, inner_sub_left _ (x 1 - x 0), inner_add_left, real_inner_smul_left]; ring

/-! ### The theorems -/

theorem _root_.MinimalityExtra.tricappedWithLinearMotionInACellIsLocallyRupert : TricappedWithLinearMotionInACellIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 y z h1 h2 h3 h4 h5 h6 k1 k2 k3 p q D₁ D₂ ll lm lw mm mw ww T' hub one two five six s06 s61 s12 s25 s50
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_tests hS F ⟨h1, h2, h3, h4, h5, h6⟩ (c1 := k1) (c2 := k2) (c3 := k3) (p := p) (q := q) ⟨s06.1, s06.2, s61.1, s61.2, s12.1, s12.2, s25.1, s25.2, s50.1, s50.2⟩

/-- The theorem for the views `z w - l` is the case `y = 0`. Here `z = 1` is allowed, too. -/
theorem tricappedWithLinearMotion : TricappedWithLinearMotionIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 z z1 h1 h2 k1 k2 k3 p q D₁ D₂ ll lm lw mm mw ww T' hub one two five six s06 s61 s12 s25 s50
  have hd2 : 0 < d₂ := by
    obtain ⟨d, b, e, f, g, F⟩ := exists_frame (show Solid x from hS)
    rw [(numbers F.T.rot.swap c2).1]
    exact F.T.cj.d0
  refine tricappedWithLinearMotionInACellIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 0 z (by linarith) ?_ h1.le (by linarith) ?_ (by linarith) k1 k2 k3 p q ?_ ?_ ?_ ?_ ?_
  · linarith [mul_pos hd2 (sub_pos.2 z1)]
  · linarith [mul_pos hd2 (one_pos.trans z1)]
  · exact ⟨s06.1.trans_eq (by simp only [hub, T']; ring), s06.2.trans_eq (by simp only [six, T']; ring)⟩
  · exact ⟨s61.1.trans_eq (by simp only [six, T']; ring), s61.2.trans_eq (by simp only [one, T']; ring)⟩
  · exact ⟨s12.1.trans_eq (by simp only [one, T']; ring), s12.2.trans_eq (by simp only [two, T']; ring)⟩
  · exact ⟨s25.1.trans_eq (by simp only [two, T']; ring), s25.2.trans_eq (by simp only [five, T']; ring)⟩
  · exact ⟨s50.1.trans_eq (by simp only [five, T']; ring), s50.2.trans_eq (by simp only [hub, T']; ring)⟩

theorem _root_.MinimalityExtra.tricappedWithASlidingCapIsLocallyRupert : TricappedWithASlidingCapIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 y z y0 y1 h1 h2 h3 h4 h13 k1 k2 k3 ξ g' X Y B C D E a1 a2 a3 a4 a5 a6 a7 a8 a9
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_speed hS F ⟨.of_nonneg F y0 h1 h2 h3 h4, y0, y1, h13⟩ (c1 := k1) (c2 := k2) (c3 := k3) (ξ := ξ) ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

theorem _root_.MinimalityExtra.tricappedWithSeventeenInequalitiesIsLocallyRupert : TricappedWithSeventeenInequalitiesIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h2 h3 h3' h K y B C D E θ η v X Y Cm Dm DL Xl H Bl
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have eB : slopeB d b y 1 = B := by simp only [slopeB, B]; congr 1; ring
  have eD : slopeD d b y 1 = D := by simp only [slopeD, D, mul_one]
  have eE : slopeE d b y 1 = E := by simp only [slopeE, E, mul_one]
  obtain ⟨a1, a2, a3, a4⟩ := H Cm (by simp)
  obtain ⟨b1, b2, b3, b4⟩ := H Dm (by simp)
  obtain ⟨c1, c2, c3, c4⟩ := H DL (by simp)
  obtain ⟨e1, e2, e3, e4⟩ := H Xl (by simp)
  refine isLocallyRupert_of_seventeen' hS F h12 h23 h2 h3 h3' h (y := y) (θ := θ) (c := 2 * b 2 1 / d 2 + η) rfl ?_
  rw [eB, eD, eE]
  exact ⟨a1, b1, c1, e1, a2, b2, c2, e2, a3, b3, c3, e3, a4, b4, c4, e4, Bl⟩

/-! ### The example -/

/-- An example for the three theorems. -/
noncomputable def exS : Fin 7 → ℝ³ :=
  ![0, !₂[5, 0, 3], !₂[5, 1, 5], !₂[0, 0, 4], !₂[19 / 4, 3 / 20, 59 / 20], !₂[-5 / 3, 2 / 3, 3], !₂[5 / 2, -1 / 4, 2]]

theorem exS_solid : Solid exS := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exS j⟫ = ⟪!₂[a, c, e], exS i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exS j⟫ < ⟪!₂[a, c, e], exS i⟫)) →
      ∃ m, IsOuterNormal exS t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 9 10 (-15) ?_
  on_goal 2 => refine key _ 3 (-10) (-5) ?_
  on_goal 3 => refine key _ 11 45 (-20) ?_
  on_goal 4 => refine key _ 1 70 (-15) ?_
  on_goal 5 => refine key _ (-2) (-5) 0 ?_
  on_goal 6 => refine key _ (-1) (-10) 0 ?_
  on_goal 7 => refine key _ 1 (-10) 5 ?_
  on_goal 8 => refine key _ 7 10 (-5) ?_
  on_goal 9 => refine key _ 1 (-30) 5 ?_
  on_goal 10 => refine key _ (-1) 2 3 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exS, inner3] <;> norm_num)

theorem exS_numbers : IsCapWithNumbers exS 1 2 3 5 (3 / 2) 1 1 ∧ IsCapWithNumbers exS 2 1 3 6 1 3 1 ∧ IsCapWithNumbers exS 3 1 2 4 (1 / 2) 8 (3 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [IsCapWithNumbers] <;> ext l <;> fin_cases l <;> norm_num [exS]

theorem exS_vectors : exS 1 - exS 0 = !₂[5, 0, 3] ∧ exS 2 - exS 0 = !₂[5, 1, 5] ∧ exS 3 - exS 0 = !₂[0, 0, 4] ∧ exS 5 - exS 0 = !₂[-5 / 3, 2 / 3, 3] ∧ exS 6 - exS 0 = !₂[5 / 2, -1 / 4, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext l <;> fin_cases l <;> norm_num [exS]

/-- **`B + E` can be negative.** The solid `LinearMotion.exT` has its caps in the right order, and `B + E < 0` in the view with `y = d₂ / (2 b₂₁)` and `z = 1`. So the inequality `(Y 6 + E X 6) / (B + E) < U` would have the wrong direction there, and we write it without the denominator. (This solid is locally Rupert, by `LinearMotion.exT_isLocallyRupert`.) -/
theorem slopeB_add_slopeE_neg : ∃ d b e f g, Frame LinearMotion.exT d b e f g ∧ b 1 2 < d 1 ∧ b 1 3 < d 1 ∧ b 2 3 < d 2 ∧ 1 < d 2 ∧ d 3 < 1 ∧ slopeB d b (d 2 / (2 * b 2 1)) 1 + slopeE d b (d 2 / (2 * b 2 1)) 1 < 0 := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame LinearMotion.exT_solid
  have c1 : IsCapWithNumbers LinearMotion.exT 1 2 3 5 (7 / 5) (5 / 4) (4 / 3) := by ext l; fin_cases l <;> norm_num [LinearMotion.exT]
  have c2 : IsCapWithNumbers LinearMotion.exT 2 1 3 6 (7 / 6) (4 / 3) (3 / 5) := by ext l; fin_cases l <;> norm_num [LinearMotion.exT]
  have c3 : IsCapWithNumbers LinearMotion.exT 3 1 2 4 (4 / 5) (21 / 5) (8 / 5) := by ext l; fin_cases l <;> norm_num [LinearMotion.exT]
  obtain ⟨a1, a2, a3⟩ := numbers F.T c1
  obtain ⟨b1, b2, b3⟩ := numbers F.T.rot.swap c2
  obtain ⟨e1, -, -⟩ := numbers F.T.rot c3
  refine ⟨d, b, e, f, g, F, ?_⟩
  rw [slopeB, slopeE, ← a1, ← a2, ← a3, ← b1, ← b2, ← b3, ← e1]
  norm_num

/-- The example satisfies the hypotheses of the theorem with the motion. The face `136` is seen from the side. -/
theorem exS_tests : IsLocallyRupert (univ.image exS) := by
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  obtain ⟨l, m, w, -, -⟩ := exS_vectors
  refine tricappedWithLinearMotionInACellIsLocallyRupert exS _ _ _ _ _ _ _ _ _ exS_solid n1 n2 n3 (1 / 6) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 5 0 13 (-8) ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [l, m, w, inner3]
    norm_num

/-- The example satisfies the hypotheses of the theorem with a sliding cap, with the speed `1`. -/
theorem exS_speed : IsLocallyRupert (univ.image exS) := by
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  obtain ⟨l, m, w, L, M⟩ := exS_vectors
  refine tricappedWithASlidingCapIsLocallyRupert exS _ _ _ _ _ _ _ _ _ exS_solid n1 n2 n3 (1 / 6) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 6 (-1) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    try simp only [l, m, w, L, M, inner3]
    norm_num

/-- The example satisfies the 17 inequalities with `K = 5`. -/
theorem exS_seventeen : IsLocallyRupert (univ.image exS) := by
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  obtain ⟨l, m, w, L, M⟩ := exS_vectors
  refine tricappedWithSeventeenInequalitiesIsLocallyRupert exS _ _ _ _ _ _ _ _ _ exS_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) 5 ?_ ?_
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, l, m, w, L, M, real_inner_smul_left, inner_sub_left, inner_add_left, inner3]
    norm_num

end Minimality.LinearMotionInACell
