module

public import MinimalityExtra.CrossingOnASegment
public import MinimalityExtra.LevelSideInAFacePlane
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid with two walls

Proof of `BipyramidWithTwoWallsHasAnAcuteAngle`.

- `lower_real`, `lower`: The algebra. Five comparisons of heights at two views in a plane give the position of the foot, and one more comparison of heights. `lower` holds in every real inner product space.
- `Walls`: The hypotheses. `Walls.map`: They do not change under a linear bijection.
- `Walls.rows_a`, `Walls.rows_b`: The comparisons of heights from the two quadrilateral outlines.
- `Walls.between`: The foot of the vertex `2` on the edge `15` is between the two walls.
- `unimodal`: The three outlines next to the view perpendicular to the edge.
- `tie`: The tilt for the case that `1`, `3`, `5` have the same height.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoWalls

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Turn Edge Low cycle4 cycle5 basis)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip exists_bip tilt left once outer_of)
open LevelSideInAFacePlane (direction)

/-! ### Algebra -/

/-- The heights at the view perpendicular to the edge. Example: `ρ = 4`, `τ = 1`, `ν = -1`, `l = 2`, `t = 0`, `a = 1`, `b = -1`, `(d1, d2, d3) = (2, -2, 1)`, `(e1, e2, e3) = (-1, 1, 0)`. -/
theorem lower_real {ρ τ ν l t a b d1 d2 d3 e1 e2 e3 : ℝ} (ρ0 : 0 < ρ) (τ0 : 0 < τ) (ta : t ≤ a) (bt : b ≤ t) (hd1 : 0 < d1) (hd3 : 0 < d3) (he1 : e1 < 0)
    (wall : (e1 * a + e2) * d3 = e3 * (d1 * a + d2)) (ha : d1 * a + d2 ≤ 0)
    (k : 0 < d1 * (1 - e3) + e1 * d3 ∨ 0 < d1 * (1 - e2 - e3) + e1 * (d2 + d3))
    (r1 : l ≤ (a - t) * (τ - ν)) (r2 : l + (a - t) * ν ≤ -e1 * ρ + e3 * l + (a - t) * ((e1 * t + e2) * τ + e3 * ν))
    (r3 : -d1 * ρ + d3 * l ≤ (t - b) * ((d1 * t + d2) * τ + d3 * ν)) :
    -d1 * ρ + d3 * l < 0 ∨ t = b ∧ -d1 * ρ + d3 * l = 0 ∧ 0 < l := by
  by_contra! h
  obtain ⟨g, h⟩ := h
  have dρ := mul_pos hd1 ρ0
  have l0 : 0 < l := pos_of_mul_pos_right (a := d3) (by linarith) hd3.le
  rcases bt.eq_or_lt with e | bt
  · subst e
    rw [sub_self, zero_mul] at r3
    exact absurd (h rfl (le_antisymm r3 g)) l0.not_ge
  have M : 0 ≤ (d1 * t + d2) * τ + d3 * ν := nonneg_of_mul_nonneg_right (g.trans r3) (sub_pos.2 bt)
  have al := sub_nonneg.2 ta
  rcases lt_or_ge 0 (d1 * (1 - e3) + e1 * d3) with κ | κ
  · have ed := mul_neg_of_neg_of_pos he1 hd3
    have e3' : 0 < 1 - e3 := pos_of_mul_pos_right (a := d1) (by linarith) hd1.le
    have i : (d1 * (1 - e3) + e1 * d3) * a + ((1 - e3) * d2 + d3 * e2) = d1 * a + d2 := by linear_combination wall
    have i' : (d1 * (1 - e3) + e1 * d3) * t + ((1 - e3) * d2 + d3 * e2) ≤ 0 := by linarith [mul_le_mul_of_nonneg_left ta κ.le]
    have p1 := mul_nonneg hd3.le (sub_nonneg.2 r2)
    have p2 := mul_nonneg (mul_nonneg al e3'.le) M
    have p3 := mul_nonneg (mul_nonneg al τ0.le) (neg_nonneg.2 i')
    have p4 := mul_nonneg e3'.le g
    have p5 := mul_pos κ ρ0
    linarith
  · have σ := k.resolve_left κ.not_gt
    rcases al.eq_or_lt with e | al
    · rw [← e, zero_mul] at r1; linarith
    have q1 := mul_nonneg hd1.le (sub_nonneg.2 r2)
    have q2 := mul_nonneg (neg_pos.2 he1).le g
    have q3 := mul_nonneg (neg_nonneg.2 κ) (sub_nonneg.2 r1)
    have q4 := mul_nonneg (mul_nonneg al.le (neg_pos.2 he1).le) M
    have q5 := mul_pos (mul_pos al τ0) σ
    linarith

section Vectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The view `t • T - S` is perpendicular to `T`. In the plane of `S` and `T` there are two more views with `a` and `b` in place of `t`, and there the heights of `0`, `T`, `N`, `D`, `E` satisfy five inequalities.
`lower_example` has integers that satisfy all hypotheses. -/
theorem lower {S T N D E : F} {t a b d1 d2 d3 e1 e2 e3 : ℝ} (hD : D = d1 • S + d2 • T + d3 • N) (hE : E = e1 • S + e2 • T + e3 • N) (T0 : T ≠ 0) (d0 : t • T - S ≠ 0) (dT : ⟪t • T - S, T⟫ = 0)
    (hd1 : 0 < d1) (hd3 : 0 < d3) (he1 : e1 < 0) (wall : (e1 * a + e2) * d3 = e3 * (d1 * a + d2)) (ha : d1 * a + d2 ≤ 0)
    (k : 0 < d1 * (1 - e3) + e1 * d3 ∨ 0 < d1 * (1 - e2 - e3) + e1 * (d2 + d3))
    (aT : 0 ≤ ⟪a • T - S, T⟫) (aN : ⟪a • T - S, N⟫ ≤ ⟪a • T - S, T⟫) (aE : ⟪a • T - S, N⟫ ≤ ⟪a • T - S, E⟫) (bT : ⟪b • T - S, T⟫ ≤ 0) (bD : ⟪b • T - S, D⟫ ≤ 0) :
    b ≤ t ∧ t ≤ a ∧ (⟪t • T - S, D⟫ < 0 ∨ t = b ∧ ⟪t • T - S, D⟫ = 0 ∧ 0 < ⟪t • T - S, N⟫) := by
  set d := t • T - S with hd
  have τ0 := real_inner_self_pos.2 T0
  have ρ0 := real_inner_self_pos.2 d0
  have eS : S = t • T - d := by rw [hd]; abel
  have w : ∀ r y, ⟪r • T - S, y⟫ = ⟪d, y⟫ + (r - t) * ⟪T, y⟫ := fun r y => by
    rw [hd]; simp only [inner_sub_left, real_inner_smul_left]; ring
  have Td : ⟪T, d⟫ = 0 := by rw [real_inner_comm]; exact dT
  have dc : ∀ p q r : ℝ, ⟪d, p • S + q • T + r • N⟫ = -p * ⟪d, d⟫ + r * ⟪d, N⟫ := fun p q r => by
    rw [eS]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, dT]; ring
  have Tc : ∀ p q r : ℝ, ⟪T, p • S + q • T + r • N⟫ = (p * t + q) * ⟪T, T⟫ + r * ⟪T, N⟫ := fun p q r => by
    rw [eS]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, Td]; ring
  simp only [w, dT, zero_add] at aT aN aE bT bD
  rw [hE, dc, Tc] at aE
  rw [hD, dc, Tc] at bD
  have ta : t ≤ a := sub_nonneg.1 (nonneg_of_mul_nonneg_left aT τ0)
  have bt : b ≤ t := by
    by_contra! h
    linarith [mul_pos (sub_pos.2 h) τ0]
  refine ⟨bt, ta, ?_⟩
  rw [hD, dc]
  exact lower_real (ν := ⟪T, N⟫) ρ0 τ0 ta bt hd1 hd3 he1 wall ha k (by linarith) (by linarith) (by linarith)

end Vectors

/-- The hypotheses of `lower` for `S = (0, 2, 0)`, `T = (1, 0, 0)`, `N = (-1, -1, 1)`, `D = (-3, 3, 1)`, `E = (1, -2, 0)`. -/
theorem lower_example : ⟪(0 : ℝ) • (!₂[1, 0, 0] : ℝ³) - !₂[0, 2, 0], !₂[-3, 3, 1]⟫ < 0 := by
  have h := lower (S := (!₂[0, 2, 0] : ℝ³)) (T := !₂[1, 0, 0]) (N := !₂[-1, -1, 1]) (D := !₂[-3, 3, 1]) (E := !₂[1, -2, 0]) (t := 0) (a := 1) (b := -1) (d1 := 2) (d2 := -2) (d3 := 1) (e1 := -1) (e2 := 1) (e3 := 0)
    (by ext i; fin_cases i <;> simp <;> norm_num) (by ext i; fin_cases i <;> simp) (fun h => by simpa using congrArg (fun v : ℝ³ => v 0) h) (fun h => by simpa using congrArg (fun v : ℝ³ => v 1) h)
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inl (by norm_num))
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]) (by simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num) (by simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]) (by simp [PiLp.inner_apply, Fin.sum_univ_three])
  exact h.2.2.resolve_right fun h => by linarith [h.1]

/-! ### Views next to a view -/

theorem near {ι : Type*} [Finite ι] (y : ι → ℝ³) (u v : ℝ³) {s : Set ℝ³} (hu : ∀ i, 0 < ⟪y i, u⟫ ∨ ⟪y i, u⟫ = 0 ∧ 0 < ⟪y i, v⟫) (h : ∀ w, (∀ i, 0 < ⟪y i, w⟫) → w ∈ s) : u ∈ closure s := by
  have c : Tendsto (fun ε : ℝ => u + ε • v) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun ε : ℝ => u + ε • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ((eventually_all.2 fun i => ?_).mono fun ε h' => h _ h')
  rcases hu i with h1 | ⟨h1, h2⟩
  · have c' : Continuous fun z : ℝ³ => ⟪y i, z⟫ := by fun_prop
    exact ((c'.tendsto u).comp c).eventually (lt_mem_nhds h1)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [inner_add_right, h1, zero_add, real_inner_smul_right]
    exact mul_pos hε h2

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³} {a b : ℝ}

theorem outline4 (hx : Function.Injective x) (w0 : w ≠ 0) {i j k l : Fin 7} (hr : Function.Injective ![i, j, k, l]) (e1 : Edge x s w i j) (e2 : Edge x s w j k) (e3 : Edge x s w k l) (e4 : Edge x s w l i) :
    HasOutline x w ![i, j, k, l] := by
  have E : ∀ m : Fin 4, Edge x s w ((![i, j, k, l] : Fin 4 → Fin 7) m) ((![i, j, k, l] : Fin 4 → Fin 7) (m + 1)) := by
    intro m; fin_cases m
    exacts [e1, e2, e3, e4]
  have n : ∀ m : Fin 4, m ≠ m + 1 := by decide
  refine EdgeRow.outline_of_sign (σ := s) w0 fun m c c1 c2 => ?_
  refine lt_of_lt_of_eq (left hx (hr.ne (n m)) (E m) c c1 c2) ?_
  simp only [LeverPentagon.S, det3, det3_expand]

/-- The rows of a quadrilateral, for limits of views. -/
theorem rows (hL : ¬ IsLocallyRupert (univ.image x)) {r : Fin 4 → Fin 7} (hr : Function.Injective r)
    (hu : u ∈ closure {u' | HasOutline x u' r ∧ 0 ≤ det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u' * det3 (x (r 2) - x (r 0)) (x (r 1) - x (r 0)) (x (r 3) - x (r 0))}) :
    ∀ i ∈ ({0, 2} : Finset (Fin 4)), ∀ j ∈ ({1, 3} : Finset (Fin 4)), ∀ p q, r i = p → r j = q → 0 ≤ ⟪u, x p - x q⟫ := fun i hi j hj p q hp hq => by
  subst hp hq
  exact CrossingOnASegment.row_nonneg (CrossingOnASegment.front_diagonal hr hu i hi j hj) (LinearEquiv.refl ℝ ℝ³) hL

/-! ### Sides of the outline -/

theorem edge_54 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 4, w⟫) (h' : ⟪U 3, w⟫ < 0) : Edge x s w 5 4 := H.s4p.rot.rot.edge H.hx 3 H.a4 H.a3 h h'
theorem edge_46 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 4, w⟫) (h' : ⟪V 3, w⟫ < 0) : Edge x s w 4 6 := H.s4q.rot.edge H.hx 3 H.b4 H.b3 h h'
theorem edge_53 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 3, w⟫) (h' : ⟪U 2, w⟫ < 0) : Edge x s w 5 3 := H.s3p.rot.rot.edge H.hx 2 H.a3 H.a2 h h'
theorem edge_36 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 3, w⟫) (h' : ⟪V 2, w⟫ < 0) : Edge x s w 3 6 := H.s3q.rot.edge H.hx 2 H.b3 H.b2 h h'
theorem edge_34 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 3, w⟫) (h' : ⟪V 3, w⟫ < 0) : Edge x s w 3 4 := H.s3p.edge H.hx 6 H.a3 H.b3 h h'

/-- At the apex `6`, the visible faces are consecutive. -/
theorem fan (H : Bip x s 5 6 U V) (h0 : 0 < ⟪V 0, u⟫) (h1 : ⟪V 1, u⟫ < 0) (h3 : ⟪V 3, u⟫ ≤ 0) : ⟪V 2, u⟫ < 0 := by
  by_contra! h2
  obtain ⟨w, hw⟩ := tilt V u (x 2 - x 4)
  have w2 := (hw 2).2.1 (h2.lt_or_eq.imp id fun e => ⟨e.symm, off' H.b2 2 4⟩)
  have w3 := (hw 3).2.2 (h3.lt_or_eq.imp id fun e => ⟨e, off H.b3 2 4⟩)
  exact once H.hx (by decide) (by decide) (by decide) (H.edge_q.1 ((hw 0).2.1 (.inl h0)) ((hw 1).2.2 (.inl h1))) (H.edge_q.2.2.1 w2 w3)

/-- The three outlines next to the view perpendicular to `15`. Each of them is unimodal. -/
theorem unimodal (H : Bip x s 5 6 U V) (u0 : 0 < ⟪U 0, w⟫) (u1 : ⟪U 1, w⟫ < 0) (u2 : ⟪U 2, w⟫ < 0) (u4 : 0 < ⟪U 4, w⟫) (v0 : 0 < ⟪V 0, w⟫) (v1 : ⟪V 1, w⟫ < 0) (v2 : ⟪V 2, w⟫ < 0) (v4 : 0 < ⟪V 4, w⟫)
    (u3 : ⟪U 3, w⟫ ≠ 0) (v3 : ⟪V 3, w⟫ ≠ 0) (h : 0 < ⟪U 3, w⟫ ∨ ⟪V 3, w⟫ < 0) (h36 : ⟪x 3, w⟫ ≠ ⟪x 6, w⟫) (h46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫)
    (h51 : ⟪x 5, w⟫ < ⟪x 1, w⟫) (h16 : ⟪x 1, w⟫ < ⟪x 6, w⟫) (h35 : ⟪V 3, w⟫ < 0 → ⟪x 3, w⟫ < ⟪x 5, w⟫) : IsLocallyRupert (univ.image x) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have e15 := H.edge_p.1 u0 u1
  have e61 := H.edge_q.1 v0 v1
  rcases lt_or_gt_of_ne v3 with v | v
  · have e46 := edge_46 H v4 v
    rcases lt_or_gt_of_ne u3 with k | k
    · have e54 := edge_54 H u4 k
      rcases lt_or_gt_of_ne h46 with h | h
      · exact cycle4 H.hx H.s0 w0 e61 e15 e54 e46 (.inl h16) (.inl h51) (.inr h)
      · exact cycle4 H.hx H.s0 w0 e46 e61 e15 e54 (.inl h) (.inl h16) (.inl h51)
    · have e53 := edge_53 H k u2
      have e34 := edge_34 H k v
      rcases lt_or_gt_of_ne h46 with h | h
      · exact cycle5 H.hx H.s0 w0 e61 e15 e53 e34 e46 (.inl h16) (.inl h51) (.inl (h35 v)) (.inr h)
      · exact cycle5 H.hx H.s0 w0 e46 e61 e15 e53 e34 (.inl h) (.inl h16) (.inl h51) (.inl (h35 v))
  · have k := h.resolve_right v.not_gt
    have e53 := edge_53 H k u2
    have e36 := edge_36 H v v2
    rcases lt_or_gt_of_ne h36 with h | h
    · exact cycle4 H.hx H.s0 w0 e61 e15 e53 e36 (.inl h16) (.inl h51) (.inr h)
    · exact cycle4 H.hx H.s0 w0 e36 e61 e15 e53 (.inl h) (.inl h16) (.inl h51)

/-! ### The hypotheses -/

/-- The view `r • (x 1 - x 5) - (x 2 - x 5)`. -/
noncomputable def view (x : Fin 7 → ℝ³) (r : ℝ) : ℝ³ := r • (x 1 - x 5) - (x 2 - x 5)

/-- A bipyramid with a wall at `a` and a wall at `b`. -/
structure Walls (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  hb : 0 < b
  hab : b < a
  ha : a < 1
  u3a : ⟪U 3, view x a⟫ = 0
  v3a : ⟪V 3, view x a⟫ < 0
  u4a : 0 < ⟪U 4, view x a⟫
  v4a : 0 < ⟪V 4, view x a⟫
  v3b : ⟪V 3, view x b⟫ = 0
  v0b : 0 < ⟪V 0, view x b⟫
  v4b : 0 < ⟪V 4, view x b⟫
  h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0
  h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  k : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ∨
    0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)

theorem Walls.map (W : Walls x U V a b) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Walls (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b := by
  have key : ∀ m v, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, A v⟫ = ⟪m, v⟫ := fun m v => by
    rw [LinearMap.adjoint_inner_left]; simp
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [key] using h i hi j
  have hv : ∀ r, view (fun i => A (x i)) r = A (view x r) := fun r => by simp only [view, map_sub, map_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have cc := mul_self_pos.2 c0
  have e : ∀ p q r p' q' r', det3 (A p) (A q) (A r) * det3 (A p') (A q') (A r') = c * c * (det3 p q r * det3 p' q' r') := fun p q r p' q' r' => by rw [hc, hc]; ring
  exact { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
          hb := W.hb, hab := W.hab, ha := W.ha
          u3a := by rw [hv, key]; exact W.u3a
          v3a := by rw [hv, key]; exact W.v3a
          u4a := by rw [hv, key]; exact W.u4a
          v4a := by rw [hv, key]; exact W.v4a
          v3b := by rw [hv, key]; exact W.v3b
          v0b := by rw [hv, key]; exact W.v0b
          v4b := by rw [hv, key]; exact W.v4b
          h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg cc W.h4
          h3 := by simp only [← map_sub, e]; exact mul_pos cc W.h3
          k := by simp only [← map_sub, e]; exact W.k.imp (mul_pos cc) (mul_pos cc) }

theorem Walls.bip (W : Walls x U V a b) : ∃ s, Bip x s 5 6 U V := by
  obtain ⟨s, A, B, H⟩ := exists_bip (x := x) (by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, W.a0⟩, ⟨_, W.a1⟩, ⟨_, W.a2⟩, ⟨_, W.a3⟩, ⟨_, W.a4⟩, ⟨_, W.b0⟩, ⟨_, W.b1⟩, ⟨_, W.b2⟩, ⟨_, W.b3⟩, _, W.b4⟩)
  exact ⟨s, { H with a0 := W.a0, a1 := W.a1, a2 := W.a2, a3 := W.a3, a4 := W.a4, b0 := W.b0, b1 := W.b1, b2 := W.b2, b3 := W.b3, b4 := W.b4 }⟩

theorem inner_view (m : ℝ³) (r : ℝ) : ⟪m, view x r⟫ = r * ⟪m, x 1 - x 5⟫ - ⟪m, x 2 - x 5⟫ := by
  rw [view, inner_sub_right, real_inner_smul_right]

/-- The signs of the faces between the walls. -/
structure Signs (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (u : ℝ³) : Prop where
  u0 : 0 < ⟪U 0, u⟫
  u1 : ⟪U 1, u⟫ = 0
  u2 : ⟪U 2, u⟫ < 0
  u4 : 0 < ⟪U 4, u⟫
  v0 : 0 < ⟪V 0, u⟫
  v1 : ⟪V 1, u⟫ < 0
  v2 : ⟪V 2, u⟫ < 0
  v4 : 0 < ⟪V 4, u⟫

theorem Walls.v3 (W : Walls x U V a b) : ⟪V 3, x 1 - x 5⟫ < 0 ∧ ∀ r, ⟪V 3, view x r⟫ = (r - b) * ⟪V 3, x 1 - x 5⟫ := by
  have h1 := W.v3a
  have h2 := W.v3b
  rw [inner_view] at h1 h2
  refine ⟨?_, fun r => by rw [inner_view]; linear_combination h2⟩
  have : 0 < (a - b) * -⟪V 3, x 1 - x 5⟫ := by linarith
  exact neg_pos.1 (pos_of_mul_pos_right this (sub_pos.2 W.hab).le)

theorem Walls.u3 (W : Walls x U V a b) : ⟪U 3, x 1 - x 5⟫ < 0 ∧ ∀ r, ⟪U 3, view x r⟫ = (r - a) * ⟪U 3, x 1 - x 5⟫ := by
  have h1 := W.u3a
  rw [inner_view] at h1
  exact ⟨off W.a3 1 5, fun r => by rw [inner_view]; linear_combination h1⟩

theorem Walls.signs (W : Walls x U V a b) (H : Bip x s 5 6 U V) {r : ℝ} (br : b ≤ r) (ra : r ≤ a) : Signs x U V (view x r) := by
  have r0 : 0 < r := W.hb.trans_le br
  have r1 : r < 1 := ra.trans_lt W.ha
  have v0 : 0 < ⟪V 0, view x r⟫ := by
    have h := W.v0b
    rw [inner_view] at h ⊢
    linarith [mul_le_mul_of_nonneg_right br (off' W.b0 1 5).le]
  have v1 : ⟪V 1, view x r⟫ < 0 := by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 r1) (off' W.b1 1 5)]
  have v3 : ⟪V 3, view x r⟫ ≤ 0 := by
    rw [W.v3.2]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 br) W.v3.1.le
  refine ⟨?_, ?_, ?_, ?_, v0, v1, fan H v0 v1 v3, ?_⟩
  · rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  · rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  · rw [inner_view, on W.a2 2 5]; linarith [mul_neg_of_pos_of_neg r0 (off W.a2 1 5)]
  · have h := W.u4a
    rw [inner_view] at h ⊢
    linarith [mul_le_mul_of_nonpos_right ra (off W.a4 1 5).le]
  · have h1 := W.v4a
    have h2 := W.v4b
    rw [inner_view] at h1 h2 ⊢
    have h := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 br) h1.le) (mul_pos (sub_pos.2 W.hab) h2)
    have h' := mul_nonneg (sub_nonneg.2 ra) h2.le
    have : 0 < (a - b) * (r * ⟪V 4, x 1 - x 5⟫ - ⟪V 4, x 2 - x 5⟫) := by
      rcases br.eq_or_lt with e | br'
      · subst e; exact mul_pos (sub_pos.2 W.hab) h2
      · have := mul_pos (sub_pos.2 br') h1; linarith
    exact pos_of_mul_pos_right this (sub_pos.2 W.hab).le

/-- The orientation of the solid. -/
theorem orient (H : Bip x s 5 6 U V) : 0 < s * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  refine lt_of_lt_of_eq (H.s1p 6 (by decide)) ?_
  simp only [det3_expand, det3, PiLp.sub_apply]; ring

theorem same {c p q : ℝ} (hp : 0 < c * p) (hq : 0 < c * q) : 0 ≤ p * q := by
  have : 0 < (p * q) * (c * c) := by linarith [mul_pos hp hq]
  exact (pos_of_mul_pos_left this (mul_self_nonneg c)).le

theorem same' {c o p : ℝ} (hc : 0 < c * o) (hp : 0 < p * o) : 0 < c * p := by
  have : 0 < (c * p) * (o * o) := by linarith [mul_pos hc hp]
  exact pos_of_mul_pos_left this (mul_self_nonneg o)

theorem det_14 (p1 p4 p5 p6 : ℝ³) : det3 (p4 - p1) (p5 - p1) (p6 - p1) = -det3 (p4 - p5) (p1 - p5) (p6 - p5) := by
  simp only [det3, PiLp.sub_apply]; ring

theorem det_56 (p1 p3 p5 p6 : ℝ³) : det3 (p6 - p5) (p3 - p5) (p1 - p5) = det3 (p3 - p5) (p1 - p5) (p6 - p5) := by
  simp only [det3, PiLp.sub_apply]; ring

/-- The views with the outline `1 5 4 6`, and the diagonal `14` is in front. -/
theorem outline_a (H : Bip x s 5 6 U V) (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) (w0 : 0 < ⟪U 0, w⟫) (w1 : ⟪U 1, w⟫ < 0) (w3 : ⟪U 3, w⟫ < 0) (w4 : 0 < ⟪U 4, w⟫)
    (z0 : 0 < ⟪V 0, w⟫) (z1 : ⟪V 1, w⟫ < 0) (z3 : ⟪V 3, w⟫ < 0) (z4 : 0 < ⟪V 4, w⟫) :
    HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) := by
  have e15 := H.edge_p.1 w0 w1
  refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e15 (edge_54 H w4 w3) (edge_46 H z4 z3) (H.edge_q.1 z0 z1), ?_⟩
  have p := left H.hx (by decide) e15 4 (by decide) (by decide)
  have e : Minimality.det3 (x 5 - x 1) (x 4 - x 1) w = det3 (x 5 - x 1) (x 4 - x 1) w := by simp only [det3_expand, det3]
  rw [e] at p
  refine same p ?_
  rw [det_14]
  exact same' (orient H) (by rw [neg_mul]; exact neg_pos.2 h4)

/-- The views with the outline `1 5 3 6`, and the diagonal `56` is in front. -/
theorem outline_b (H : Bip x s 5 6 U V) (h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)) (w0 : 0 < ⟪U 0, w⟫) (w1 : ⟪U 1, w⟫ < 0) (w2 : ⟪U 2, w⟫ < 0) (w3 : 0 < ⟪U 3, w⟫)
    (z0 : 0 < ⟪V 0, w⟫) (z1 : ⟪V 1, w⟫ < 0) (z2 : ⟪V 2, w⟫ < 0) (z3 : 0 < ⟪V 3, w⟫) :
    HasOutline x w ![5, 3, 6, 1] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5) := by
  have e53 := edge_53 H w3 w2
  refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e53 (edge_36 H z3 z2) (H.edge_q.1 z0 z1) (H.edge_p.1 w0 w1), ?_⟩
  have p := left H.hx (by decide) e53 6 (by decide) (by decide)
  have e : Minimality.det3 (x 3 - x 5) (x 6 - x 5) w = det3 (x 3 - x 5) (x 6 - x 5) w := by simp only [det3_expand, det3]
  rw [e] at p
  refine same p ?_
  rw [det_56]
  exact same' (orient H) h3

theorem neg_side {m u v : ℝ³} (h : ⟪m, u⟫ < 0 ∨ ⟪m, u⟫ = 0 ∧ ⟪m, v⟫ < 0) : 0 < ⟪-m, u⟫ ∨ ⟪-m, u⟫ = 0 ∧ 0 < ⟪-m, v⟫ := by
  simpa only [inner_neg_left, neg_pos, neg_eq_zero] using h

theorem neg_side' {m w : ℝ³} (h : 0 < ⟪-m, w⟫) : ⟪m, w⟫ < 0 := by rwa [inner_neg_left, neg_pos] at h

/-- At the first wall, `1` and `4` are at least as high as `5` and `6`. (`4` and `5` are not compared, because this is not used.) -/
theorem Walls.rows_a (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x a, x 1 - x 5⟫ ∧ 0 ≤ ⟪view x a, x 1 - x 6⟫ ∧ 0 ≤ ⟪view x a, x 4 - x 6⟫ := by
  have G := W.signs H W.hab.le le_rfl
  have c : view x a ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (x 6 - x 5) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, off W.a1 6 5⟩), neg_side (.inr ⟨W.u3a, off W.a3 6 5⟩), .inl G.u4, .inl G.v0, neg_side (.inl G.v1), neg_side (.inl W.v3a), .inl G.v4]
  have R := rows (r := ![1, 5, 4, 6]) hL (by decide) c
  exact ⟨R 0 (by decide) 1 (by decide) 1 5 rfl rfl, R 0 (by decide) 3 (by decide) 1 6 rfl rfl, R 2 (by decide) 3 (by decide) 4 6 rfl rfl⟩

/-- At the second wall, `5` is at least as high as `1` and `3`. (The same holds for `6`, but this is not used.) -/
theorem Walls.rows_b (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x b, x 5 - x 1⟫ ∧ 0 ≤ ⟪view x b, x 5 - x 3⟫ := by
  have G := W.signs H le_rfl W.hab.le
  have u3 : 0 < ⟪U 3, view x b⟫ := by rw [W.u3.2]; exact mul_pos_of_neg_of_neg (sub_neg.2 W.hab) W.u3.1
  have c : view x b ∈ closure {w | HasOutline x w ![5, 3, 6, 1] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)} := by
    refine near ![U 0, -U 1, -U 2, U 3, V 0, -V 1, -V 2, V 3] _ (x 3 - x 5) ?_ fun w hw =>
      outline_b H W.h3 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, off W.a1 3 5⟩), neg_side (.inl G.u2), .inl u3, .inl G.v0, neg_side (.inl G.v1), neg_side (.inl G.v2), .inr ⟨W.v3b, off' W.b3 3 5⟩]
  have R := rows (r := ![5, 3, 6, 1]) hL (by decide) c
  exact ⟨R 0 (by decide) 3 (by decide) 5 1 rfl rfl, R 0 (by decide) 1 (by decide) 5 3 rfl rfl⟩

/-! ### Coordinates -/

theorem coordinates {S T N : ℝ³} (h : det3 S T N ≠ 0) (y : ℝ³) : y = (det3 y T N / det3 S T N) • S + (det3 S y N / det3 S T N) • T + (det3 S T y / det3 S T N) • N := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals simp only [det3]; ring

/-- The view perpendicular to the edge is between the walls, and `3` is lower than `5` there or we are at the second wall. -/
theorem Walls.lower (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) {t : ℝ} (ht : ⟪view x t, x 1 - x 5⟫ = 0) :
    b ≤ t ∧ t ≤ a ∧ (⟪view x t, x 3 - x 5⟫ < 0 ∨ t = b ∧ ⟪view x t, x 3 - x 5⟫ = 0 ∧ 0 < ⟪view x t, x 6 - x 5⟫) := by
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; have := orient H; rw [e, mul_zero] at this; exact lt_irrefl _ this
  have oo := mul_self_pos.2 o0
  set o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) with ho
  have hD := coordinates o0 (x 3 - x 5)
  have hE := coordinates o0 (x 4 - x 5)
  rw [← ho] at hD hE
  have h4 := W.h4
  have h3 := W.h3
  have k := W.k
  rw [← ho] at h4 h3 k
  set d1 := det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) / o with hd1
  set d2 := det3 (x 2 - x 5) (x 3 - x 5) (x 6 - x 5) / o with hd2
  set d3 := det3 (x 2 - x 5) (x 1 - x 5) (x 3 - x 5) / o with hd3
  set e1 := det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) / o with he1
  set e2 := det3 (x 2 - x 5) (x 4 - x 5) (x 6 - x 5) / o with he2
  set e3 := det3 (x 2 - x 5) (x 1 - x 5) (x 4 - x 5) / o with he3
  have pd : ∀ {z : ℝ}, 0 < z * o → 0 < z / o := fun {z} h => by
    have : z / o = z * o / (o * o) := by field_simp
    rw [this]; exact div_pos h oo
  have p1 : 0 < d1 := pd h3
  have q1 : e1 < 0 := by
    have := pd (z := -det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5)) (by linarith)
    rw [neg_div] at this; linarith
  have ex : ∀ {m : ℝ³} {p q r : ℝ}, ⟪m, p • (x 2 - x 5) + q • (x 1 - x 5) + r • (x 6 - x 5)⟫ = p * ⟪m, x 2 - x 5⟫ + q * ⟪m, x 1 - x 5⟫ + r * ⟪m, x 6 - x 5⟫ := fun {m p q r} => by
    simp only [inner_add_right, real_inner_smul_right]
  have p3 : 0 < d3 := by
    have h1 := off W.a1 3 5
    rw [hD, ex, on W.a1 2 5, on W.a1 1 5] at h1
    have : 0 < d3 * -⟪U 1, x 6 - x 5⟫ := by linarith
    exact pos_of_mul_pos_left this (neg_pos.2 (off W.a1 6 5)).le
  have u3 := W.u3a
  rw [inner_view] at u3
  have n1 := off W.a3 1 5
  have n6 := off W.a3 6 5
  have f3 := on W.a3 3 5
  have f4 := on W.a3 4 5
  rw [hD, ex] at f3
  rw [hE, ex] at f4
  have g3 : (d1 * a + d2) * ⟪U 3, x 1 - x 5⟫ = -d3 * ⟪U 3, x 6 - x 5⟫ := by linear_combination f3 + d1 * u3
  have g4 : (e1 * a + e2) * ⟪U 3, x 1 - x 5⟫ = -e3 * ⟪U 3, x 6 - x 5⟫ := by linear_combination f4 + e1 * u3
  have wall : (e1 * a + e2) * d3 = e3 * (d1 * a + d2) := mul_right_cancel₀ n1.ne (by linear_combination d3 * g4 - e3 * g3)
  have la : d1 * a + d2 ≤ 0 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg h n1, mul_neg_of_pos_of_neg p3 n6]
  have kk : 0 < d1 * (1 - e3) + e1 * d3 ∨ 0 < d1 * (1 - e2 - e3) + e1 * (d2 + d3) := by
    refine k.imp (fun h => lt_of_lt_of_eq (pd h) ?_) fun h => lt_of_lt_of_eq (pd h) ?_
    · have e : det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) = det3 (d1 • (x 2 - x 5) + d2 • (x 1 - x 5) + d3 • (x 6 - x 5)) (x 1 - x 5) ((x 6 - x 5) - (e1 • (x 2 - x 5) + e2 • (x 1 - x 5) + e3 • (x 6 - x 5))) := by
        rw [← hD, ← hE, sub_sub_sub_cancel_right]
      rw [e, div_eq_iff o0, ho]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · have e : det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) = det3 (d1 • (x 2 - x 5) + d2 • (x 1 - x 5) + d3 • (x 6 - x 5)) ((x 1 - x 5) - (x 6 - x 5)) ((x 6 - x 5) - (e1 • (x 2 - x 5) + e2 • (x 1 - x 5) + e3 • (x 6 - x 5))) := by
        rw [← hD, ← hE, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      rw [e, div_eq_iff o0, ho]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  obtain ⟨r1, r2, r3⟩ := W.rows_a H hL
  obtain ⟨r4, r5⟩ := W.rows_b H hL
  have T0 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have d0 : view x t ≠ 0 := by
    intro e
    have h := off W.a0 2 5
    have : ⟪U 0, view x t⟫ = 0 := by rw [e, inner_zero_right]
    rw [inner_view, on W.a0 1 5] at this; linarith
  simp only [inner_sub_right] at r1 r2 r3 r4 r5
  refine TwoWalls.lower hD hE T0 d0 ht p1 p3 q1 wall la kk ?_ ?_ ?_ ?_ ?_
  · change 0 ≤ ⟪view x a, x 1 - x 5⟫; rw [inner_sub_right]; linarith
  · change ⟪view x a, x 6 - x 5⟫ ≤ ⟪view x a, x 1 - x 5⟫; simp only [inner_sub_right]; linarith
  · change ⟪view x a, x 6 - x 5⟫ ≤ ⟪view x a, x 4 - x 5⟫; simp only [inner_sub_right]; linarith
  · change ⟪view x b, x 1 - x 5⟫ ≤ 0; rw [inner_sub_right]; linarith
  · change ⟪view x b, x 3 - x 5⟫ ≤ 0; rw [inner_sub_right]; linarith

/-- The foot of the vertex `2` on the line `15` is between the walls. -/
theorem Walls.between (W : Walls x U V a b) (hL : ¬ IsLocallyRupert (univ.image x)) :
    b * ⟪x 1 - x 5, x 1 - x 5⟫ ≤ ⟪x 2 - x 5, x 1 - x 5⟫ ∧ ⟪x 2 - x 5, x 1 - x 5⟫ ≤ a * ⟪x 1 - x 5, x 1 - x 5⟫ := by
  obtain ⟨s, H⟩ := W.bip
  have h1 := (W.rows_a H hL).1
  have h2 := (W.rows_b H hL).1
  rw [← neg_sub (x 1), inner_neg_right] at h2
  simp only [view, inner_sub_left (_ • _), real_inner_smul_left] at h1 h2
  constructor <;> linarith

/-! ### The tilt -/

/-- `d` is perpendicular to the edge `T`, to the normal `m` and to `D`. The tilt makes `D` lower, or the face with the normal `n` becomes visible.
Example: `d = (0, 0, 1)`, `m = (0, 1, 0)`, `T = (1, 0, 0)`, `D = (0, -1, 0)`, `n = (-1, -1, 0)`. -/
theorem tie {d m n T D : ℝ³} (d0 : d ≠ 0) (T0 : T ≠ 0) (m0 : m ≠ 0) (dm : ⟪d, m⟫ = 0) (dT : ⟪d, T⟫ = 0) (mT : ⟪m, T⟫ = 0) (dD : ⟪d, D⟫ = 0) (mD : ⟪m, D⟫ < 0) (nT : ⟪n, T⟫ < 0) (nD : 0 < ⟪n, D⟫) :
    ∃ v : ℝ³, ⟪m, v⟫ < 0 ∧ 0 < ⟪T, v⟫ ∧ (⟪D, v⟫ < 0 ∨ 0 < ⟪n, v⟫) := by
  have mm := real_inner_self_pos.2 m0
  have TT := real_inner_self_pos.2 T0
  have Tm : ⟪T, m⟫ = 0 := by rw [real_inner_comm]; exact mT
  have ev : ∀ (y : ℝ³) (p q : ℝ), ⟪y, -m + (p / q) • T⟫ = -⟪y, m⟫ + p / q * ⟪y, T⟫ := fun y p q => by
    rw [inner_add_right, inner_neg_right, real_inner_smul_right]
  have good : ∀ p q : ℝ, 0 < p → 0 < q → ⟪m, -m + (p / q) • T⟫ < 0 ∧ 0 < ⟪T, -m + (p / q) • T⟫ := fun p q hp hq => by
    rw [ev, ev, mT, Tm]
    exact ⟨by linarith, by linarith [mul_pos (div_pos hp hq) TT]⟩
  have mD' : ⟪D, m⟫ < 0 := by rw [real_inner_comm]; exact mD
  rcases lt_or_ge ⟪D, T⟫ 0 with h | h
  · obtain ⟨g1, g2⟩ := good (1 - ⟪D, m⟫) (-⟪D, T⟫) (by linarith) (by linarith)
    refine ⟨_, g1, g2, .inl ?_⟩
    rw [ev]
    have : (1 - ⟪D, m⟫) / -⟪D, T⟫ * ⟪D, T⟫ = -(1 - ⟪D, m⟫) := by field_simp [h.ne]
    rw [this]; linarith
  · obtain ⟨α, β, γ, -, β0, γ0, e⟩ := basis d0 T0 m0 dT dm Tm
    have e' := e n D
    rw [dD, mul_zero, mul_zero, zero_add, real_inner_comm D T] at e'
    have nm : ⟪n, m⟫ < 0 := by
      by_contra! h'
      have k1 := mul_nonneg β0.le (mul_nonneg (neg_pos.2 nT).le h)
      have k2 := mul_nonneg γ0.le (mul_nonneg h' (neg_pos.2 mD).le)
      linarith
    obtain ⟨g1, g2⟩ := good (-⟪n, m⟫) (-2 * ⟪n, T⟫) (by linarith) (by linarith)
    refine ⟨_, g1, g2, .inr ?_⟩
    rw [ev]
    have : -⟪n, m⟫ / (-2 * ⟪n, T⟫) * ⟪n, T⟫ = ⟪n, m⟫ / 2 := by field_simp [nT.ne]
    rw [this]; linarith

/-- The outlines next to the view perpendicular to the edge. -/
theorem Walls.tilted (W : Walls x U V a b) (H : Bip x s 5 6 U V) {t : ℝ} (bt : b ≤ t) (ta : t ≤ a) (ht : ⟪view x t, x 1 - x 5⟫ = 0) (l : 0 ≤ ⟪view x t, x 6 - x 5⟫)
    (v1 : ⟪U 1, v⟫ < 0) (v2 : 0 < ⟪x 1 - x 5, v⟫) (v3 : ⟪view x t, x 6 - x 5⟫ = 0 → 0 < ⟪x 6 - x 1, v⟫)
    (h : ⟪view x t, x 3 - x 5⟫ < 0 ∨ t = b ∧ ⟪view x t, x 3 - x 5⟫ = 0 ∧ (⟪x 3 - x 5, v⟫ < 0 ∨ 0 < ⟪V 3, v⟫)) : IsLocallyRupert (univ.image x) := by
  have G := W.signs H bt ta
  obtain ⟨w, T⟩ := H.tilt (view x t) v
  rw [real_inner_comm] at ht l v3
  have i16 : ⟪x 6 - x 1, view x t⟫ = ⟪x 6 - x 5, view x t⟫ := by
    rw [inner_sub_left] at ht ⊢; rw [inner_sub_left]; linarith
  have h16 := T.xp 6 1 (by rw [i16]; exact l.lt_or_eq.imp id fun e => ⟨e.symm, v3 e.symm⟩)
  have h51 := T.xp 1 5 (.inr ⟨ht, v2⟩)
  have lt35 : ⟪x 3 - x 5, view x t⟫ < 0 ∨ ⟪x 3 - x 5, view x t⟫ = 0 ∧ ⟪x 3 - x 5, v⟫ < 0 → ⟪x 3, w⟫ < ⟪x 5, w⟫ := fun h => by
    refine T.xp 5 3 ?_
    simp only [← neg_sub (x 3) (x 5), inner_neg_left, neg_pos, neg_eq_zero]; exact h
  refine unimodal H (T.Ap 0 (.inl G.u0)) (T.An 1 (.inr ⟨G.u1, v1⟩)) (T.An 2 (.inl G.u2)) (T.Ap 4 (.inl G.u4)) (T.Bp 0 (.inl G.v0)) (T.Bn 1 (.inl G.v1)) (T.Bn 2 (.inl G.v2)) (T.Bp 4 (.inl G.v4))
    (T.A0 3) (T.B0 3) ?_ (T.x0 3 6 (by decide)) (T.x0 4 6 (by decide)) h51 h16 fun k => ?_
  · rcases ta.lt_or_eq with e | e
    · exact .inl (T.Ap 3 (.inl (by rw [W.u3.2]; exact mul_pos_of_neg_of_neg (sub_neg.2 e) W.u3.1)))
    · exact .inr (T.Bn 3 (.inl (by rw [e]; exact W.v3a)))
  · rw [real_inner_comm] at h
    rcases h with h | ⟨rfl, h, h' | h'⟩
    · exact lt35 (.inl h)
    · exact lt35 (.inr ⟨h, h'⟩)
    · exact absurd k (T.Bp 3 (.inr ⟨W.v3b, h'⟩)).not_gt

/-- The theorem for one solid. -/
theorem Walls.acute (W : Walls x U V a b) : IsLocallyRupert (univ.image x) ∨ 0 < ⟪cross (x 2 - x 5) (x 1 - x 5), cross (x 6 - x 5) (x 1 - x 5)⟫ := by
  by_contra! hh
  obtain ⟨hL, h⟩ := hh
  obtain ⟨s, H⟩ := W.bip
  have T0 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have TT := real_inner_self_pos.2 T0
  obtain ⟨t, ht⟩ : ∃ t, ⟪view x t, x 1 - x 5⟫ = 0 := ⟨⟪x 2 - x 5, x 1 - x 5⟫ / ⟪x 1 - x 5, x 1 - x 5⟫, by
    rw [view, inner_sub_left (_ • _), real_inner_smul_left, div_mul_cancel₀ _ TT.ne', sub_self]⟩
  have l : 0 ≤ ⟪view x t, x 6 - x 5⟫ := by
    have ht' := ht
    rw [view, inner_sub_left (_ • _), real_inner_smul_left] at ht'
    have e : ⟪cross (x 2 - x 5) (x 1 - x 5), cross (x 6 - x 5) (x 1 - x 5)⟫ = ⟪x 2 - x 5, x 6 - x 5⟫ * ⟪x 1 - x 5, x 1 - x 5⟫ - ⟪x 2 - x 5, x 1 - x 5⟫ * ⟪x 1 - x 5, x 6 - x 5⟫ := by
      simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [e] at h
    refine nonneg_of_mul_nonneg_left ?_ TT
    rw [view, inner_sub_left (_ • _), real_inner_smul_left]
    linear_combination h - ⟪x 1 - x 5, x 6 - x 5⟫ * ht'
  obtain ⟨bt, ta, c⟩ := W.lower H hL ht
  have m0 : U 1 ≠ 0 := H.ne_zero 1
  rcases c with c | ⟨e, c, l'⟩
  · obtain ⟨η, v1, v2, v3⟩ := direction (m := U 1) (T := x 1 - x 5) (Q := x 6 - x 1) T0 (on W.a1 1 5) (off W.a1 6 1)
    exact hL (W.tilted H bt ta ht l v3 v1 (fun _ => v2) (.inl c))
  · have G := W.signs H bt ta
    have d0 : view x t ≠ 0 := by intro e; have := G.u0; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
    obtain ⟨v, v1, v2, v3⟩ := tie (n := V 3) (D := x 3 - x 5) d0 T0 m0 (by rw [real_inner_comm]; exact G.u1) ht (on W.a1 1 5) c (off W.a1 3 5) W.v3.1 (off' W.b3 3 5)
    exact hL (W.tilted H bt ta ht l v1 v2 (fun h => absurd h l'.ne') (.inr ⟨e, c, v3⟩))

theorem _root_.MinimalityExtra.bipyramidWithTwoWallsHasAnAcuteAngle : BipyramidWithTwoWallsHasAnAcuteAngle := by
  intro x U V a b a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hb hab ha u3a v3a u4a v4a v3b v0b v4b o h4 h3 k A
  have := (Walls.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hb, hab, ha, u3a, v3a, u4a, v4a, v3b, v0b, v4b, h4, h3, k⟩ A).acute
  simpa only [map_sub] using this

/-! ### An example -/

/-- A bipyramid with two walls. The angle at the edge `15` is more than 90 degrees. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 2, 0], !₂[-1, 1, 1], !₂[-1, 0, 1], !₂[1, -1, 0], !₂[0, 0, 1], !₂[0, -1, -1]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem ex_walls : Walls ex ![!₂[2, 1, 2], !₂[1, 1, 2], !₂[0, 0, 1], !₂[0, -1, 1], !₂[1, 0, 1]] ![!₂[2, 1, -3], !₂[-4, 1, -3], !₂[-2, 0, -1], !₂[-1, -3, 1], !₂[1, 0, -1]] (1 / 3) (2 / 7) := by
  refine ⟨outer_of 2 ?_, outer_of 2 ?_, outer_of 1 ?_, outer_of 1 ?_, outer_of 1 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 1 ?_, outer_of 2 ?_, outer_of 1 ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 face
  all_goals simp [ex, view, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine ex_walls.acute.resolve_right ?_
  simp [ex, cross, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

end MinimalityExtra.TwoWalls
