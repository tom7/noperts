module

public import MinimalityExtra.CrossingOnASegment
public import MinimalityExtra.PlaneThroughTwoEdges
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# The view along an edge of a bipyramid

Proofs of `HeightsInTheViewAlongAnEdgeOfABipyramid` and `ProductsAtAnEdgeOfABipyramid`.

- `EdgeView`: The hypotheses. `EdgeView.map`: They do not change under a linear bijection.
- `EdgeView.turns`: In the projection along the edge `36`, the quadrilateral `5 0 6 2` turns to the left at each corner.
- `EdgeView.row`: So this direction has a positive product with all limits of views with the outline `5 0 6 2`.
- `no_two_peaks`: Of two crossing diagonals, the one in front does not have both ends lower than the ends of the other one.
- `unimodal_outline`: The pentagon next to the view along the edge `36`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeViewOfABipyramid

open Minimality.TricappedViews (on off off' inner3)
open Minimality.SideWall (Turn Edge Low same_sign cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip Tilt exists_bip left outer_of)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-! ### Views with the outline `5 0 6 2` -/

/-- Finitely many products are positive at `u`, or zero at `u` and positive at `v`. Then they are positive at views next to `u`. -/
theorem near {ι : Type*} [Finite ι] (y : ι → ℝ³) (u v : ℝ³) {t : Set ℝ³} (hu : ∀ i, 0 < ⟪y i, u⟫ ∨ ⟪y i, u⟫ = 0 ∧ 0 < ⟪y i, v⟫) (h : ∀ w, (∀ i, 0 < ⟪y i, w⟫) → w ∈ t) : u ∈ closure t := by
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

/-- The faces at the pentagon side `01` and `12` are visible, and the others at `0` and `2` are hidden. -/
structure Quad (U V : Fin 5 → ℝ³) (u : ℝ³) : Prop where
  u0 : 0 < ⟪U 0, u⟫
  u1 : 0 < ⟪U 1, u⟫
  u2 : ⟪U 2, u⟫ < 0
  u4 : ⟪U 4, u⟫ < 0
  v0 : 0 < ⟪V 0, u⟫
  v1 : 0 < ⟪V 1, u⟫
  v2 : ⟪V 2, u⟫ < 0
  v4 : ⟪V 4, u⟫ < 0

/-- Twice the area of the turn at `b`, from `a` to `b` to `c`, in the view `z`. -/
noncomputable def turn (x : Fin 7 → ℝ³) (a b c : Fin 7) (z : ℝ³) : ℝ := det3 (x b - x a) (x c - x b) z

theorem turn_of_edge (hx : Function.Injective x) {a b c : Fin 7} (h : Edge x s w a b) (ab : a ≠ b := by decide) (ca : c ≠ a := by decide) (cb : c ≠ b := by decide) : 0 < s * turn x a b c w := by
  refine lt_of_lt_of_eq (left hx ab h c ca cb) ?_
  simp only [turn, det3, det3_expand, PiLp.sub_apply]; ring

/-- The direction `z` turns to the left at each corner of `5 0 6 2`. -/
structure Turns (x : Fin 7 → ℝ³) (s : ℝ) (z : ℝ³) : Prop where
  t0 : 0 < s * turn x 5 0 6 z
  t1 : 0 < s * turn x 0 6 2 z
  t2 : 0 < s * turn x 6 2 5 z
  t3 : 0 < s * turn x 2 5 0 z

theorem Quad.edges (H : Bip x s 5 6 U V) (Q : Quad U V w) : Edge x s w 5 0 ∧ Edge x s w 0 6 ∧ Edge x s w 6 2 ∧ Edge x s w 2 5 :=
  ⟨H.edge_p0 Q.u0 Q.u4, H.edge_0q Q.v0 Q.v4, H.edge_q.2.1 Q.v1 Q.v2, H.edge_p.2.1 Q.u1 Q.u2⟩

theorem Quad.turns (H : Bip x s 5 6 U V) (Q : Quad U V w) : Turns x s w := by
  obtain ⟨e1, e2, e3, e4⟩ := Q.edges H
  exact ⟨turn_of_edge H.hx e1, turn_of_edge H.hx e2, turn_of_edge H.hx e3, turn_of_edge H.hx e4⟩

theorem Quad.outline (H : Bip x s 5 6 U V) (Q : Quad U V w) : HasOutline x w ![5, 0, 6, 2] := by
  obtain ⟨e1, e2, e3, e4⟩ := Q.edges H
  have w0 : w ≠ 0 := by rintro rfl; have := Q.u0; simp at this
  have E : ∀ m : Fin 4, Edge x s w ((![5, 0, 6, 2] : Fin 4 → Fin 7) m) ((![5, 0, 6, 2] : Fin 4 → Fin 7) (m + 1)) := by
    intro m; fin_cases m
    exacts [e1, e2, e3, e4]
  have n : ∀ m : Fin 4, (![5, 0, 6, 2] : Fin 4 → Fin 7) m ≠ (![5, 0, 6, 2] : Fin 4 → Fin 7) (m + 1) := by decide
  refine EdgeRow.outline_of_sign (σ := s) w0 fun m c c1 c2 => lt_of_lt_of_eq (left H.hx (n m) (E m) c c1 c2) ?_
  simp only [LeverPentagon.S, det3, det3_expand]

theorem same {c p q : ℝ} (hp : 0 < c * p) (hq : 0 < c * q) : 0 ≤ p * q := by
  have : 0 < (p * q) * (c * c) := by linarith [mul_pos hp hq]
  exact (pos_of_mul_pos_left this (mul_self_nonneg c)).le

/-- A limit of views with the outline `5 0 6 2`, and a direction with strict turns to the left. -/
theorem strictRow (H : Bip x s 5 6 U V) {z : ℝ³} (u0 : u ≠ 0) (z0 : z ≠ 0) (T : Turns x s z) (hu : u ∈ closure {w | Quad U V w}) : IsStrictRow x u z := by
  let r : Fin (1 + 3) → Fin 7 := ![5, 0, 6, 2]
  have sub : {w | Quad U V w} ⊆ {w | HasOutline x w r ∧ ∀ i, 0 ≤ turn x (r i) (r (i + 1)) (r (i + 2)) w * turn x (r i) (r (i + 1)) (r (i + 2)) z} := fun w Q => ⟨Quad.outline H Q, fun i => by
    have K := Quad.turns H Q
    fin_cases i
    exacts [same K.t0 T.t0, same K.t1 T.t1, same K.t2 T.t2, same K.t3 T.t3]⟩
  have ne : ∀ i, turn x (r i) (r (i + 1)) (r (i + 2)) z ≠ 0 := by
    intro i
    fin_cases i
    exacts [right_ne_zero_of_mul T.t0.ne', right_ne_zero_of_mul T.t1.ne', right_ne_zero_of_mul T.t2.ne', right_ne_zero_of_mul T.t3.ne']
  exact ⟨u0, z0, .inr ⟨1, r, by decide, closure_mono sub hu, .inr ne⟩⟩

/-- The closed cone of the views with the outline `5 0 6 2`, if it contains a view `v` with this outline. -/
theorem quad_closure (Q : Quad U V v) (u0 : 0 ≤ ⟪U 0, u⟫) (u1 : 0 ≤ ⟪U 1, u⟫) (u2 : ⟪U 2, u⟫ ≤ 0) (u4 : ⟪U 4, u⟫ ≤ 0) (v0 : 0 ≤ ⟪V 0, u⟫) (v1 : 0 ≤ ⟪V 1, u⟫) (v2 : ⟪V 2, u⟫ ≤ 0) (v4 : ⟪V 4, u⟫ ≤ 0) :
    u ∈ closure {w | Quad U V w} := by
  have p : ∀ {m : ℝ³}, 0 ≤ ⟪m, u⟫ → 0 < ⟪m, v⟫ → 0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, v⟫ := fun h h' => h.lt_or_eq.imp id fun e => ⟨e.symm, h'⟩
  have n : ∀ {m : ℝ³}, ⟪m, u⟫ ≤ 0 → ⟪m, v⟫ < 0 → 0 < ⟪-m, u⟫ ∨ ⟪-m, u⟫ = 0 ∧ 0 < ⟪-m, v⟫ := fun h h' => by
    simp only [inner_neg_left, neg_pos, neg_eq_zero]; exact h.lt_or_eq.imp id fun e => ⟨e, h'⟩
  have n' : ∀ {m w : ℝ³}, 0 < ⟪-m, w⟫ → ⟪m, w⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
  refine near ![U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4] u v (fun i => ?_) fun w hw => ⟨hw 0, hw 1, n' (hw 2), n' (hw 3), hw 4, hw 5, n' (hw 6), n' (hw 7)⟩
  fin_cases i
  exacts [p u0 Q.u0, p u1 Q.u1, n u2 Q.u2, n u4 Q.u4, p v0 Q.v0, p v1 Q.v1, n v2 Q.v2, n v4 Q.v4]

/-! ### The hypotheses -/

/-- A bipyramid with conditions on the views along the edges `36` and `23`. -/
structure EdgeView (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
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
  w0 : 0 < ⟪U 0, x 6 - x 3⟫
  w1 : 0 < ⟪U 1, x 6 - x 3⟫
  w4 : ⟪U 4, x 6 - x 3⟫ < 0
  k0 : 0 < ⟪U 0, x 2 - x 3⟫
  l0 : 0 < ⟪V 0, x 2 - x 3⟫
  k4 : ⟪U 4, x 2 - x 3⟫ < 0
  l4 : ⟪V 4, x 2 - x 3⟫ < 0

/-- The view along `04` is a limit of views with the outline `5 0 6 2`. (That `236` is not visible follows, see `EdgeView.v2`.) -/
def Case (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := 0 ≤ ⟪U 1, x 0 - x 4⟫ ∧ 0 ≤ ⟪V 1, x 0 - x 4⟫ ∧ ⟪U 2, x 0 - x 4⟫ ≤ 0

/-- The diagonal `03` passes in front of `24`. -/
def Front (x : Fin 7 → ℝ³) : Prop := det3 (x 2 - x 0) (x 3 - x 0) (x 4 - x 0) * det3 (x 2 - x 0) (x 3 - x 0) (x 6 - x 0) < 0

theorem adjoint_inner (A : ℝ³ ≃ₗ[ℝ] ℝ³) (m v : ℝ³) : ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, A v⟫ = ⟪m, v⟫ := by
  rw [LinearMap.adjoint_inner_left]; simp

theorem EdgeView.map (W : EdgeView x U V) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    EdgeView (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  constructor
  iterate 10 first | exact n W.a0 | exact n W.a1 | exact n W.a2 | exact n W.a3 | exact n W.a4 | exact n W.b0 | exact n W.b1 | exact n W.b2 | exact n W.b3 | exact n W.b4
  all_goals simp only [← map_sub, adjoint_inner]
  exacts [W.w0, W.w1, W.w4, W.k0, W.l0, W.k4, W.l4]

theorem Case.map (h : Case x U V) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Case (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) := by
  simpa only [Case, ← map_sub, adjoint_inner] using h

theorem Front.map (h : Front x) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : Front fun i => A (x i) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have := mul_neg_of_pos_of_neg (mul_self_pos.2 c0) h
  simp only [Front, ← map_sub, hc]
  linarith

theorem EdgeView.bip (W : EdgeView x U V) : ∃ s, Bip x s 5 6 U V := by
  obtain ⟨s, A, B, H⟩ := exists_bip (x := x) (by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, W.a0⟩, ⟨_, W.a1⟩, ⟨_, W.a2⟩, ⟨_, W.a3⟩, ⟨_, W.a4⟩, ⟨_, W.b0⟩, ⟨_, W.b1⟩, ⟨_, W.b2⟩, ⟨_, W.b3⟩, _, W.b4⟩)
  exact ⟨s, { H with a0 := W.a0, a1 := W.a1, a2 := W.a2, a3 := W.a3, a4 := W.a4, b0 := W.b0, b1 := W.b1, b2 := W.b2, b3 := W.b3, b4 := W.b4 }⟩

/-! ### The quadrilateral -/

/-- The turns of `5 0 6 2` in the projection along the edge `36`. At `6` and `2` this is the convexity at the face `236`, and at `5` and `0` it follows from the outline next to this view. -/
theorem EdgeView.turns (W : EdgeView x U V) (H : Bip x s 5 6 U V) : Turns x s (x 6 - x 3) := by
  have e50 := H.edge_p0 W.w0 W.w4
  have e25 := H.edge_p.2.1 W.w1 (off W.a2 6 3)
  refine ⟨?_, ?_, ?_, turn_of_edge H.hx e25⟩
  · refine lt_of_lt_of_eq (turn_of_edge (c := 3) H.hx e50) ?_
    simp only [turn, det3, PiLp.sub_apply]; ring
  · refine lt_of_lt_of_eq (H.s2q 0 (by decide)) ?_
    simp only [turn, det3, det3_expand, PiLp.sub_apply]; ring
  · refine lt_of_lt_of_eq (H.s2q 5 (by decide)) ?_
    simp only [turn, det3, det3_expand, PiLp.sub_apply]; ring

/-- A view with the outline `5 0 6 2`, next to the view along the edge `23`. -/
theorem EdgeView.exists_quad (W : EdgeView x U V) (H : Bip x s 5 6 U V) : ∃ v, Quad U V v := by
  obtain ⟨v, T⟩ := H.tilt (x 2 - x 3) (x 1 - x 2)
  exact ⟨v, T.Ap 0 (.inl W.k0), T.Ap 1 (.inl (off' W.a1 2 3)), T.An 2 (.inr ⟨on W.a2 2 3, off W.a2 1 2⟩), T.An 4 (.inl W.k4),
    T.Bp 0 (.inl W.l0), T.Bp 1 (.inl (off' W.b1 2 3)), T.Bn 2 (.inr ⟨on W.b2 2 3, off W.b2 1 2⟩), T.Bn 4 (.inl W.l4)⟩

theorem EdgeView.row (W : EdgeView x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (u0 : u ≠ 0) (hu : u ∈ closure {w | Quad U V w}) : 0 < ⟪u, x 6 - x 3⟫ :=
  CrossingOnASegment.row_pos (strictRow H u0 (sub_ne_zero.2 (H.hx.ne (by decide))) (W.turns H) hu) (LinearEquiv.refl ℝ ℝ³) hL

/-- `2` is higher than `3`. -/
theorem EdgeView.low3 (W : EdgeView x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 < ⟪x 2 - x 3, x 6 - x 3⟫ := by
  obtain ⟨v, Q⟩ := W.exists_quad H
  exact W.row H hL (sub_ne_zero.2 (H.hx.ne (by decide))) (quad_closure Q W.k0.le (off' W.a1 2 3).le (on W.a2 2 3).le W.k4.le W.l0.le (off' W.b1 2 3).le (on W.b2 2 3).le W.l4.le)

/-- The sign of a product with the normal of a face is the sign of a determinant. -/
theorem det_pos {F p q r y : ℝ³} (hp : ⟪F, p⟫ = 0) (hq : ⟪F, q⟫ = 0) (hr : ⟪F, r⟫ < 0) (h : 0 < s * -Minimality.det3 p q r) (hy : 0 < ⟪F, y⟫) : 0 < s * det3 p q y := by
  refine lt_of_lt_of_eq (same_sign (w' := -y) hp hq hr (by rwa [inner_neg_right, neg_neg_iff_pos]) h) ?_
  simp only [det3, det3_expand, PiLp.neg_apply]; ring

theorem det_nonpos {F p q r y : ℝ³} (hp : ⟪F, p⟫ = 0) (hq : ⟪F, q⟫ = 0) (hr : ⟪F, r⟫ < 0) (h : 0 < s * -Minimality.det3 p q r) (hy : ⟪F, y⟫ ≤ 0) : s * det3 p q y ≤ 0 := by
  have e : Minimality.det3 p q r * ⟪F, y⟫ = ⟪F, p⟫ * Minimality.det3 y q r + ⟪F, q⟫ * Minimality.det3 p y r + ⟪F, r⟫ * det3 p q y := by
    simp only [det3, det3_expand, inner3]; ring
  rw [hp, hq] at e
  by_contra! h'
  linarith [mul_pos h' (neg_pos.2 hr), mul_nonneg h.le (neg_nonneg.2 hy), congrArg (s * ·) e]

/-- `c` is between `a` and `b` in the projection along `e`. -/
theorem det_between (e a b c z : ℝ³) : det3 e a b * det3 e c z = det3 e c b * det3 e a z + det3 e a c * det3 e b z := by
  simp only [det3]; ring

/-- The heights along `n` of four points, if `n` is perpendicular to the view. -/
theorem flat (n p0 p2 p3 p4 p6 : ℝ³) :
    det3 (p2 - p3) (p6 - p3) (p0 - p4) * ⟪n, p0 - p3⟫ - det3 (p2 - p3) (p0 - p3) (p0 - p4) * ⟪n, p6 - p3⟫ - det3 (p6 - p0) (p3 - p0) (p0 - p4) * ⟪n, p2 - p3⟫ =
      det3 (p2 - p3) (p6 - p3) (p0 - p3) * ⟪n, p0 - p4⟫ := by
  simp only [det3, inner3, PiLp.sub_apply]; ring

/-- If `235` is not visible in the view along `04`, then `236` is not visible. -/
theorem EdgeView.v2 (W : EdgeView x U V) (H : Bip x s 5 6 U V) (h : ⟪U 2, x 0 - x 4⟫ ≤ 0) : ⟪V 2, x 0 - x 4⟫ ≤ 0 := by
  by_contra! h'
  have p6 : 0 < s * det3 (x 2 - x 3) (x 6 - x 3) (x 0 - x 4) := det_pos (on W.b2 2 3) (on W.b2 6 3) (off W.b2 0 3) (H.s2q 0 (by decide)) h'
  have p5 : s * det3 (x 3 - x 2) (x 5 - x 2) (x 0 - x 4) ≤ 0 := det_nonpos (on W.a2 3 2) (on W.a2 5 2) (off W.a2 0 2) (H.s2p 0 (by decide)) h
  have q5 : 0 ≤ s * det3 (x 2 - x 3) (x 5 - x 3) (x 0 - x 4) := by
    have : det3 (x 2 - x 3) (x 5 - x 3) (x 0 - x 4) = -det3 (x 3 - x 2) (x 5 - x 2) (x 0 - x 4) := by simp only [det3, PiLp.sub_apply]; ring
    rw [this]; linarith
  have a56 : 0 < s * det3 (x 2 - x 3) (x 5 - x 3) (x 6 - x 3) := by
    refine lt_of_lt_of_eq (H.s2p 6 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have a06 : 0 < s * det3 (x 2 - x 3) (x 0 - x 3) (x 6 - x 3) := by
    refine lt_of_lt_of_eq (H.s2q 0 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have a50 : 0 < s * det3 (x 2 - x 3) (x 5 - x 3) (x 0 - x 3) := by
    refine lt_of_lt_of_eq (H.s2p 0 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have p0 : 0 < s * det3 (x 2 - x 3) (x 0 - x 3) (x 0 - x 4) := by
    have e := det_between (x 2 - x 3) (x 5 - x 3) (x 6 - x 3) (x 0 - x 3) (x 0 - x 4)
    refine pos_of_mul_pos_right (a := s * det3 (x 2 - x 3) (x 5 - x 3) (x 6 - x 3)) ?_ a56.le
    refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos (mul_nonneg a06.le q5) (mul_pos a50 p6)) ?_
    linear_combination (-s * s) * e
  have p3 : 0 < s * det3 (x 6 - x 0) (x 3 - x 0) (x 0 - x 4) := by
    refine lt_of_lt_of_eq (H.s4q 3 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have e := flat (U 4) (x 0) (x 2) (x 3) (x 4) (x 6)
  rw [on W.a4 0 4, mul_zero] at e
  have k1 := mul_pos p6 (off' W.a4 0 3)
  have k2 := mul_pos p0 (neg_pos.2 W.w4)
  have k3 := mul_pos p3 (neg_pos.2 W.k4)
  linarith [congrArg (s * ·) e]

/-- `0` is higher than `4`. -/
theorem EdgeView.low4 (W : EdgeView x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (h : Case x U V) : 0 < ⟪x 0 - x 4, x 6 - x 3⟫ := by
  obtain ⟨v, Q⟩ := W.exists_quad H
  obtain ⟨h1, h2, h3⟩ := h
  exact W.row H hL (sub_ne_zero.2 (H.hx.ne (by decide))) (quad_closure Q (off' W.a0 0 4).le h1 h3 (on W.a4 0 4).le (off' W.b0 0 4).le h2 (W.v2 H h3) (on W.b4 0 4).le)

/-! ### The pentagon -/

/-- The four points `a b c d` are a quadrilateral that turns to the left, and `ac` does not pass in front of `bd`. Then `a` and `c` are not both higher than `b` and `d`. -/
theorem no_two_peaks {a b c d w : ℝ³} (h1 : 0 < s * det3 (c - b) (d - b) w) (h2 : 0 < s * det3 (b - a) (d - a) w) (h3 : 0 < s * det3 (c - a) (d - a) w) (h4 : 0 < s * det3 (b - a) (c - a) w)
    (h : 0 ≤ s * det3 (b - a) (c - a) (d - a)) (ab : ⟪b, w⟫ < ⟪a, w⟫) (cb : ⟪b, w⟫ < ⟪c, w⟫) (ad : ⟪d, w⟫ < ⟪a, w⟫) (cd : ⟪d, w⟫ < ⟪c, w⟫) : False := by
  have e : det3 (c - b) (d - b) w * ⟪a, w⟫ + det3 (b - a) (d - a) w * ⟪c, w⟫ - det3 (c - a) (d - a) w * ⟪b, w⟫ - det3 (b - a) (c - a) w * ⟪d, w⟫ = -det3 (b - a) (c - a) (d - a) * ⟪w, w⟫ := by
    simp only [det3, inner3, PiLp.sub_apply]; ring
  have e' : det3 (c - b) (d - b) w + det3 (b - a) (d - a) w = det3 (c - a) (d - a) w + det3 (b - a) (c - a) w := by
    simp only [det3, PiLp.sub_apply]; ring
  have p := mul_nonneg h (real_inner_self_nonneg (x := w))
  -- a number between the heights
  obtain ⟨m, m1, m2⟩ := exists_between (max_lt (lt_min ab cb) (lt_min ad cd))
  obtain ⟨m3, m4⟩ := max_lt_iff.1 m1
  obtain ⟨m5, m6⟩ := lt_min_iff.1 m2
  have k1 := mul_pos h1 (sub_pos.2 m5)
  have k2 := mul_pos h2 (sub_pos.2 m6)
  have k3 := mul_pos h3 (sub_pos.2 m3)
  have k4 := mul_pos h4 (sub_pos.2 m4)
  linarith [congrArg (s * ·) e, congrArg (s * m * ·) e']

/-- The outline `5 0 4 3 2` is unimodal, if all heights are different, `3` is lower than `2`, and `5` is higher than `0` or `2`. -/
theorem unimodal_outline (H : Bip x s 5 6 U V) (u0 : 0 < ⟪U 0, w⟫) (u1 : 0 < ⟪U 1, w⟫) (u2 : ⟪U 2, w⟫ < 0) (u3 : ⟪U 3, w⟫ < 0) (u4 : ⟪U 4, w⟫ < 0) (v2 : 0 < ⟪V 2, w⟫) (v3 : 0 < ⟪V 3, w⟫) (v4 : 0 < ⟪V 4, w⟫)
    (hd : ∀ i j : Fin 7, i ≠ j → ⟪x i, w⟫ ≠ ⟪x j, w⟫) (h32 : ⟪x 3, w⟫ < ⟪x 2, w⟫) (h4 : ⟪x 4, w⟫ < ⟪x 0, w⟫ ∨ 0 ≤ s * det3 (x 3 - x 4) (x 2 - x 4) (x 0 - x 4))
    (h5 : ⟪x 0, w⟫ < ⟪x 5, w⟫ ∨ ⟪x 2, w⟫ < ⟪x 5, w⟫) : IsLocallyRupert (univ.image x) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have hx := H.hx
  have s0 := H.s0
  have e50 := H.edge_p0 u0 u4
  have e04 : Edge x s w 0 4 := H.s4q.edge hx 5 H.b4 H.a4 v4 u4
  have e43 := H.edge_ring.2.2 v3 u3
  have e32 := H.edge_ring.2.1 v2 u2
  have e25 := H.edge_p.2.1 u1 u2
  have L : ∀ {a b : Fin 7}, Edge x s w a b → a ≠ b → ∀ c, c ≠ a → c ≠ b → 0 < s * det3 (x b - x a) (x c - x a) w := fun e ab c ca cb => by
    refine lt_of_lt_of_eq (left hx ab e c ca cb) ?_
    simp only [det3, det3_expand]
  have cyc : ∀ {a b c : ℝ³}, 0 < s * det3 (b - a) (c - a) w → 0 < s * det3 (c - b) (a - b) w := fun {a b c} h => by
    refine lt_of_lt_of_eq h ?_
    simp only [det3, PiLp.sub_apply]; ring
  -- `4` and `5` are not two peaks
  have n45 : ⟪x 0, w⟫ < ⟪x 5, w⟫ → ⟪x 0, w⟫ < ⟪x 4, w⟫ → ⟪x 3, w⟫ < ⟪x 5, w⟫ → ⟪x 3, w⟫ < ⟪x 4, w⟫ → False := by
    refine no_two_peaks (s := s) (L e04 (by decide) 3 (by decide) (by decide)) (L e50 (by decide) 3 (by decide) (by decide)) (cyc (cyc (L e43 (by decide) 5 (by decide) (by decide)))) (L e50 (by decide) 4 (by decide) (by decide)) ?_
    refine (lt_of_lt_of_eq (H.s3p 0 (by decide)) ?_).le
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  -- `2` and `4` are not two peaks
  have n24 : ⟪x 0, w⟫ < ⟪x 4, w⟫ → ⟪x 3, w⟫ < ⟪x 4, w⟫ → ⟪x 0, w⟫ < ⟪x 2, w⟫ → False := fun h1 h2 h3 =>
    no_two_peaks (s := s) (L e32 (by decide) 0 (by decide) (by decide)) (L e43 (by decide) 0 (by decide) (by decide)) (cyc (L e04 (by decide) 2 (by decide) (by decide))) (L e43 (by decide) 2 (by decide) (by decide))
      (h4.resolve_left h1.not_gt) h2 h32 h1 h3
  rcases lt_or_gt_of_ne (hd 5 2 (by decide)) with h52 | h25
  · -- `2` is a peak
    have h05 := h5.resolve_right h52.not_gt
    have h40 : ⟪x 4, w⟫ < ⟪x 0, w⟫ ∨ ⟪x 4, w⟫ < ⟪x 3, w⟫ := by
      by_contra! h
      exact n24 (lt_of_le_of_ne h.1 (hd 0 4 (by decide))) (lt_of_le_of_ne h.2 (hd 3 4 (by decide))) (h05.trans h52)
    exact cycle5 hx s0 w0 e25 e50 e04 e43 e32 (.inl h52) (.inl h05) h40 (.inr h32)
  · rcases lt_or_gt_of_ne (hd 0 5 (by decide)) with h05 | h50
    · -- `5` is a peak
      have h40 : ⟪x 4, w⟫ < ⟪x 0, w⟫ ∨ ⟪x 4, w⟫ < ⟪x 3, w⟫ := by
        by_contra! h
        exact n45 h05 (lt_of_le_of_ne h.1 (hd 0 4 (by decide))) (h32.trans h25) (lt_of_le_of_ne h.2 (hd 3 4 (by decide)))
      exact cycle5 hx s0 w0 e50 e04 e43 e32 e25 (.inl h05) h40 (.inr h32) (.inr h25)
    · rcases lt_or_gt_of_ne (hd 0 4 (by decide)) with h04 | h40
      · -- `4` is the peak
        exact cycle5 hx s0 w0 e43 e32 e25 e50 e04 (.inl ((h32.trans h25).trans (h50.trans h04))) (.inr h25) (.inr h50) (.inr h04)
      · -- `0` is the peak
        exact cycle5 hx s0 w0 e04 e43 e32 e25 e50 (.inl h40) (.inr h32) (.inr h25) (.inr h50)

/-- The apex `5` is not higher than `0` and `2`. -/
theorem EdgeView.low5 (W : EdgeView x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (h : Case x U V ∨ Front x) :
    ⟪x 5 - x 0, x 6 - x 3⟫ ≤ 0 ∧ ⟪x 5 - x 2, x 6 - x 3⟫ ≤ 0 := by
  by_contra hh
  have h5 : 0 < ⟪x 5 - x 0, x 6 - x 3⟫ ∨ 0 < ⟪x 5 - x 2, x 6 - x 3⟫ := by
    by_contra! h'; exact hh h'
  obtain ⟨w, T⟩ := H.tilt (x 6 - x 3) (x 6 - x 5)
  refine hL (unimodal_outline H (T.Ap 0 (.inl W.w0)) (T.Ap 1 (.inl W.w1)) (T.An 2 (.inl (off W.a2 6 3))) (T.An 3 (.inl (off W.a3 6 3))) (T.An 4 (.inl W.w4)) (T.Bp 2 (.inr ⟨on W.b2 6 3, off' W.b2 6 5⟩))
    (T.Bp 3 (.inr ⟨on W.b3 6 3, off' W.b3 6 5⟩)) (T.Bp 4 (.inl (off' W.b4 6 3))) T.x0 (T.xp 2 3 (.inl (W.low3 H hL))) (h.imp (fun h => T.xp 0 4 (.inl (W.low4 H hL h))) fun h => ?_)
    (h5.imp (fun h => T.xp 5 0 (.inl h)) fun h => T.xp 5 2 (.inl h)))
  have h6 : 0 < s * det3 (x 2 - x 0) (x 3 - x 0) (x 6 - x 0) * -1 := by
    refine lt_of_lt_of_eq (H.s2q 0 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have e : det3 (x 3 - x 4) (x 2 - x 4) (x 0 - x 4) = det3 (x 2 - x 0) (x 3 - x 0) (x 4 - x 0) := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e]
  by_contra! h'
  have := mul_pos h6 (neg_pos.2 h')
  have k := mul_nonneg (mul_self_nonneg s) (neg_pos.2 h).le
  linarith

/-! ### The theorems -/

theorem _root_.MinimalityExtra.heightsInTheViewAlongAnEdgeOfABipyramid : HeightsInTheViewAlongAnEdgeOfABipyramid := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w0 w1 w4 k0 l0 k4 l4 c front A hL h
  have W : EdgeView x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, w0, w1, w4, k0, l0, k4, l4⟩
  have W' := W.map A
  obtain ⟨s, H⟩ := W'.bip
  have e : ∀ i j, ⟪A (x i) - A (x j), A (x 6) - A (x 3)⟫ = h i - h j := fun i j => by rw [real_inner_comm, inner_sub_right]
  refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · have := W'.low3 H hL
    rw [e] at this; linarith
  · have := W'.low4 H hL (Case.map hc A)
    rw [e] at this; linarith
  · have := W'.low5 H hL (hc.imp (fun h => Case.map h A) fun h => Front.map h A)
    rw [e, e] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Other names of the vertices. -/
theorem rename {y : Fin 7 → ℝ³} {t t' : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal y t m) (σ : Fin 7 → Fin 7) (e : ∀ i, i ∈ t' ↔ σ i ∈ t) : IsOuterNormal (fun i => y (σ i)) t' m :=
  fun i hi j => ⟨fun hj => (h _ ((e i).1 hi) _).1 ((e j).1 hj), fun hj => (h _ ((e i).1 hi) _).2 (mt (e j).2 hj)⟩

theorem _root_.MinimalityExtra.productsAtAnEdgeOfABipyramid : ProductsAtAnEdgeOfABipyramid := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w4 w3 w0 k4 l4 k0 l0 c A hL
  let σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 5, 6]
  have im : (univ.image fun i => A (x (σ i))) = univ.image fun i => A (x i) := by
    have : univ.image σ = univ := by decide
    conv_rhs => rw [← this, image_image]
    rfl
  have := (heightsInTheViewAlongAnEdgeOfABipyramid (fun i => x (σ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0]
    (rename a4 σ (by decide)) (rename a3 σ (by decide)) (rename a2 σ (by decide)) (rename a1 σ (by decide)) (rename a0 σ (by decide))
    (rename b4 σ (by decide)) (rename b3 σ (by decide)) (rename b2 σ (by decide)) (rename b1 σ (by decide)) (rename b0 σ (by decide))
    w4 w3 w0 k4 l4 k0 l0 A (by rw [im]; exact hL)).2.2 c
  change ⟪A (x 6) - A (x 2), A (x 5)⟫ ≤ ⟪A (x 6) - A (x 2), A (x 0)⟫ ∧ ⟪A (x 6) - A (x 2), A (x 5)⟫ ≤ ⟪A (x 6) - A (x 2), A (x 3)⟫ at this
  rw [← neg_sub (A (x 6)), inner_neg_left, inner_neg_left, inner_sub_right, inner_sub_right]
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-! ### An example -/

/-- A bipyramid that satisfies the hypotheses, with both conditions of the last part. The apex `5` is higher than `2` in the view along the edge `36`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[-2, 3, 3], !₂[-1, 0, -1], !₂[0, 0, -1], !₂[3, -3, 0], !₂[1, 0, 3], !₂[0, 2, 1], !₂[-1, -1, -1]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-2, 6, -5], !₂[0, 2, -2], !₂[8, 6, -6], !₂[12, 7, 1], !₂[6, 6, 3]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-4, 0, -1], !₂[0, 0, -1], !₂[1, -1, -6], !₂[-9, -14, 8], !₂[-12, -12, 9]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem ex_edgeView : EdgeView ex exU exV := by
  refine ⟨outer_of 7 ?_, outer_of 2 ?_, outer_of 6 ?_, outer_of 15 ?_, outer_of 15 ?_, outer_of 5 ?_, outer_of 1 ?_, outer_of 6 ?_, outer_of 15 ?_, outer_of 15 ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 face
  all_goals simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

theorem ex_case : Case ex exU exV := by
  simp [Case, ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

theorem ex_front : Front ex := by
  simp [Front, ex, det3]
  norm_num

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  by_contra hL
  obtain ⟨s, H⟩ := ex_edgeView.bip
  have := (ex_edgeView.low5 H hL (.inl ex_case)).2
  simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at this
  norm_num at this

end MinimalityExtra.EdgeViewOfABipyramid
