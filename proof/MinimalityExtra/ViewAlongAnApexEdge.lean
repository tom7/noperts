module

public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.TwoWalls

/-!
# A bipyramid with a quadrilateral outline around a vertex of the pentagon

Proofs of `BipyramidWithAViewAlongAnApexEdgeIsLocallyRupert` and `BipyramidWithThreeViewsAtASideIsLocallyRupert`.

- `unimodal4`: A quadrilateral outline is unimodal, if a corner is lower than a neighbor, and the diagonal at the neighbor does not pass in front.
- `row1`, `row0`, `row_side`: The heights in the views with the outlines `0 5 2 6`, `4 5 1 6` and `0 1 2 6`.
- `Spoke`: The hypotheses of the first theorem. `Spoke.map`: They do not change under a linear bijection.
- `Spoke.coord0`, `Spoke.u4`, `Spoke.coord4`: Coordinates of `0` and `4` with the origin `2`. They show that `045` is visible in the view from `2` to `6`, and where `4` is.
- `Spoke.isLocallyRupert`: The outline `2 3 4 5 1` next to this view is unimodal.
- `Side3`: The hypotheses of the second theorem. `Side3.isLocallyRupert`: Three inequalities that contradict each other.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ViewAlongAnApexEdge

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge Low cycle4 cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip Tilt left outer_of)
open TwoWalls (edge_54)
open EdgeViewOfABipyramid (adjoint_inner no_two_peaks)
open AnglesOfABipyramid (bip_of edge_51 edge_52 edge_16)

variable {x : Fin 7 → ℝ³} {s m a c : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-! ### Quadrilateral outlines -/

/-- The outline `a b c d` is unimodal, if `d` is lower than `a` or `c`, and `ac` does not pass in front of `bd`. -/
theorem unimodal4 (H : Bip x s 5 6 U V) (T : Tilt x U V u v w) (w0 : w ≠ 0) {a b c d : Fin 7} (e1 : Edge x s w a b) (e2 : Edge x s w b c) (e3 : Edge x s w c d) (e4 : Edge x s w d a)
    (h : 0 ≤ s * det3 (x b - x a) (x c - x a) (x d - x a)) (l : ⟪x d, w⟫ < ⟪x a, w⟫ ∨ ⟪x d, w⟫ < ⟪x c, w⟫)
    (hn : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ Function.Injective ![a, b, c, d] ∧ Function.Injective ![b, c, d, a] ∧ Function.Injective ![c, d, a, b] := by decide) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨⟨ab, ac, ad, bc, bd, cd⟩, n1, n2, n3⟩ := hn
  have L : ∀ {a b : Fin 7}, Edge x s w a b → a ≠ b → ∀ c, c ≠ a → c ≠ b → 0 < s * det3 (x b - x a) (x c - x a) w := fun e ab c ca cb => by
    refine lt_of_lt_of_eq (left H.hx ab e c ca cb) ?_
    simp only [det3, det3_expand]
  have cyc : ∀ {a b c : ℝ³}, 0 < s * det3 (b - a) (c - a) w → 0 < s * det3 (c - b) (a - b) w := fun {a b c} h => by
    refine lt_of_lt_of_eq h ?_
    simp only [det3, PiLp.sub_apply]; ring
  have np := no_two_peaks (s := s) (L e2 bc d bd.symm cd.symm) (L e1 ab d ad.symm bd.symm) (cyc (cyc (L e3 cd a ac ad))) (L e1 ab c ac.symm bc.symm) h
  rcases lt_or_gt_of_ne (T.x0 c d cd) with cd' | dc
  · have da := l.resolve_right cd'.not_gt
    rcases lt_or_gt_of_ne (T.x0 a b ab) with ab' | ba
    · exact cycle4 H.hx H.s0 w0 e2 e3 e4 e1 (.inr cd') (.inr da) (.inr ab') n2
    · exact cycle4 H.hx H.s0 w0 e1 e2 e3 e4 (.inl ba) (.inr cd') (.inr da) n1
  · rcases lt_or_gt_of_ne (T.x0 a b ab) with ab' | ba
    · rcases lt_or_gt_of_ne (T.x0 b c bc) with bc' | cb
      · exact cycle4 H.hx H.s0 w0 e3 e4 e1 e2 (.inl dc) (.inr ab') (.inr bc') n3
      · exact cycle4 H.hx H.s0 w0 e2 e3 e4 e1 (.inl cb) (.inl dc) (.inr ab') n2
    · rcases lt_or_gt_of_ne (T.x0 a d ad) with ad' | da
      · exact cycle4 H.hx H.s0 w0 e3 e4 e1 e2 (.inl dc) (.inl ad') (.inl ba) n3
      · rcases lt_or_gt_of_ne (T.x0 b c bc) with bc' | cb
        · exact (np ba bc' da dc).elim
        · exact cycle4 H.hx H.s0 w0 e1 e2 e3 e4 (.inl ba) (.inl cb) (.inl dc) n1

theorem edge_05 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 4, w⟫) (h' : ⟪U 0, w⟫ < 0) : Edge x s w 0 5 := H.s4p.rot.edge H.hx 1 H.a4 H.a0 h h'
theorem edge_60 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 4, w⟫) (h' : ⟪V 0, w⟫ < 0) : Edge x s w 6 0 := H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 h h'
theorem edge_26 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 2, w⟫) (h' : ⟪V 1, w⟫ < 0) : Edge x s w 2 6 := H.s2q.rot.edge H.hx 1 H.b2 H.b1 h h'
theorem edge_45 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 3, w⟫) (h' : ⟪U 4, w⟫ < 0) : Edge x s w 4 5 := H.s3p.rot.edge H.hx 0 H.a3 H.a4 h h'
theorem edge_64 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 3, w⟫) (h' : ⟪V 4, w⟫ < 0) : Edge x s w 6 4 := H.s3q.rot.rot.edge H.hx 0 H.b3 H.b4 h h'
theorem edge_01 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 0, w⟫) (h' : ⟪V 0, w⟫ < 0) : Edge x s w 0 1 := H.s0p.edge H.hx 6 H.a0 H.b0 h h'
theorem edge_12 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 1, w⟫) (h' : ⟪V 1, w⟫ < 0) : Edge x s w 1 2 := H.s1p.edge H.hx 6 H.a1 H.b1 h h'

theorem pos_or {n : ℝ³} (h : 0 ≤ ⟪n, u⟫) (h' : 0 < ⟪n, v⟫) : 0 < ⟪n, u⟫ ∨ ⟪n, u⟫ = 0 ∧ 0 < ⟪n, v⟫ := h.lt_or_eq.imp id fun e => ⟨e.symm, h'⟩
theorem neg_or {n : ℝ³} (h : ⟪n, u⟫ ≤ 0) (h' : ⟪n, v⟫ < 0) : ⟪n, u⟫ < 0 ∨ ⟪n, u⟫ = 0 ∧ ⟪n, v⟫ < 0 := h.lt_or_eq.imp id fun e => ⟨e, h'⟩

/-- The faces at the sides `i` and `j` are hidden (or not visible), and the faces at `k` and `l` are visible (or not hidden). -/
structure Weak (U V : Fin 5 → ℝ³) (i j k l : Fin 5) (u : ℝ³) : Prop where
  ui : ⟪U i, u⟫ ≤ 0
  vi : ⟪V i, u⟫ ≤ 0
  uj : ⟪U j, u⟫ ≤ 0
  vj : ⟪V j, u⟫ ≤ 0
  uk : 0 ≤ ⟪U k, u⟫
  vk : 0 ≤ ⟪V k, u⟫
  ul : 0 ≤ ⟪U l, u⟫
  vl : 0 ≤ ⟪V l, u⟫

structure Strict (U V : Fin 5 → ℝ³) (i j k l : Fin 5) (u : ℝ³) : Prop where
  ui : ⟪U i, u⟫ < 0
  vi : ⟪V i, u⟫ < 0
  uj : ⟪U j, u⟫ < 0
  vj : ⟪V j, u⟫ < 0
  uk : 0 < ⟪U k, u⟫
  vk : 0 < ⟪V k, u⟫
  ul : 0 < ⟪U l, u⟫
  vl : 0 < ⟪V l, u⟫

/-- In a limit of views with the outline `0 5 2 6`, where `1` is hidden and `56` passes in front, `6` is not lower than `2`. -/
theorem row1 (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (o : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0))
    (S : Strict U V 0 1 2 4 v) (W : Weak U V 0 1 2 4 u) : 0 ≤ ⟪x 6 - x 2, u⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt u v
  have t4 := T.Ap 4 (pos_or W.ul S.ul)
  have w0 : w ≠ 0 := by rintro rfl; simp at t4
  have o1 : 0 < -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0)) := by
    refine lt_of_lt_of_eq (H.s0p 6 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have o2 : 0 < s * det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) := by
    refine pos_of_mul_pos_right (a := -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0))) ?_ o1.le
    refine lt_of_lt_of_eq (mul_pos (mul_self_pos.2 H.s0) o) ?_
    simp only [det3]; ring
  exact hL (unimodal4 H T w0 (edge_05 H t4 (T.An 0 (neg_or W.ui S.ui))) (edge_52 H (T.Ap 2 (pos_or W.uk S.uk)) (T.An 1 (neg_or W.uj S.uj)))
    (edge_26 H (T.Bp 2 (pos_or W.vk S.vk)) (T.Bn 1 (neg_or W.vj S.vj))) (edge_60 H (T.Bp 4 (pos_or W.vl S.vl)) (T.Bn 0 (neg_or W.vi S.vi))) o2.le
    (.inr (T.xp 2 6 (.inl (by rw [← neg_sub, inner_neg_left]; linarith)))))

/-- In a limit of views with the outline `4 5 1 6`, where `0` is hidden and `56` passes in front, `5` is not lower than `1`. -/
theorem row0 (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (o : 0 < det3 (x 5 - x 1) (x 6 - x 1) (x 0 - x 1) * det3 (x 5 - x 1) (x 6 - x 1) (x 4 - x 1))
    (S : Strict U V 4 0 1 3 v) (W : Weak U V 4 0 1 3 u) : 0 ≤ ⟪x 5 - x 1, u⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt u v
  have t3 := T.Ap 3 (pos_or W.ul S.ul)
  have w0 : w ≠ 0 := by rintro rfl; simp at t3
  have o1 : 0 < s * det3 (x 5 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    refine lt_of_lt_of_eq (H.s0p 6 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  have o2 : 0 < s * det3 (x 6 - x 1) (x 4 - x 1) (x 5 - x 1) := by
    refine pos_of_mul_pos_right (a := s * det3 (x 5 - x 1) (x 6 - x 1) (x 0 - x 1)) ?_ o1.le
    refine lt_of_lt_of_eq (mul_pos (mul_self_pos.2 H.s0) o) ?_
    simp only [det3]; ring
  exact hL (unimodal4 H T w0 (edge_16 H (T.Bp 1 (pos_or W.vk S.vk)) (T.Bn 0 (neg_or W.vj S.vj))) (edge_64 H (T.Bp 3 (pos_or W.vl S.vl)) (T.Bn 4 (neg_or W.vi S.vi)))
    (edge_45 H t3 (T.An 4 (neg_or W.ui S.ui))) (edge_51 H (T.Ap 1 (pos_or W.uk S.uk)) (T.An 0 (neg_or W.uj S.uj))) o2.le
    (.inl (T.xp 1 5 (.inl (by rw [← neg_sub, inner_neg_left]; linarith)))))

/-- In a limit of views with the outline `0 1 2 6`, `0` is not lower than `1` and `6`. -/
theorem row_side (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (u0 : 0 ≤ ⟪U 0, u⟫) (u1 : 0 ≤ ⟪U 1, u⟫) (v0 : ⟪V 0, u⟫ < 0) (v1 : ⟪V 1, u⟫ < 0) (v2 : 0 < ⟪V 2, u⟫) (v4 : 0 < ⟪V 4, u⟫) :
    0 ≤ ⟪x 0 - x 1, u⟫ ∧ 0 ≤ ⟪x 0 - x 6, u⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt u (x 1 - x 3)
  have t2 := T.Bp 2 (.inl v2)
  have w0 : w ≠ 0 := by rintro rfl; simp at t2
  have t0 := T.Bn 0 (.inl v0)
  have t1 := T.Bn 1 (.inl v1)
  have o : 0 < s * det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    refine lt_of_lt_of_eq (H.s0q 2 (by decide)) ?_
    simp only [det3, det3_expand, PiLp.sub_apply]; ring
  refine hL (unimodal4 H T w0 (edge_12 H (T.Ap 1 (pos_or u1 (off' H.a1 1 3))) t1) (edge_26 H t2 t1) (edge_60 H (T.Bp 4 (.inl v4)) t0) (edge_01 H (T.Ap 0 (pos_or u0 (off' H.a0 1 3))) t0) o.le ?_)
  have k : ∀ i j, ⟪x i - x j, u⟫ < 0 → 0 < ⟪x j - x i, u⟫ := fun i j h => by rw [← neg_sub, inner_neg_left]; linarith
  rcases lt_or_ge ⟪x 0 - x 1, u⟫ 0 with h1 | h1
  · exact .inl (T.xp 1 0 (.inl (k _ _ h1)))
  · exact .inr (T.xp 6 0 (.inl (k _ _ (h h1))))

/-! ### The view along the edge `26` -/

/-- A bipyramid with a view with the outline `0 5 2 6`, two views in the closed cone of these views, and conditions on the view from `2` to `6`. -/
structure Spoke (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (v : ℝ³) (m a : ℝ) : Prop where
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
  o : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)
  S : Strict U V 0 1 2 4 v
  m0 : 0 < m
  p0 : ⟪U 0, (x 3 - x 2) - m • (x 6 - x 2)⟫ ≤ 0
  q0 : ⟪V 0, (x 3 - x 2) - m • (x 6 - x 2)⟫ ≤ 0
  p1 : ⟪U 1, (x 3 - x 2) - m • (x 6 - x 2)⟫ ≤ 0
  p4 : 0 ≤ ⟪U 4, (x 3 - x 2) - m • (x 6 - x 2)⟫
  q4 : 0 ≤ ⟪V 4, (x 3 - x 2) - m • (x 6 - x 2)⟫
  a00 : 0 ≤ a
  r2 : 0 ≤ ⟪V 2, (x 2 - x 1) + a • (x 5 - x 1)⟫
  r4 : 0 ≤ ⟪U 4, (x 2 - x 1) + a • (x 5 - x 1)⟫
  t4 : 0 ≤ ⟪V 4, (x 2 - x 1) + a • (x 5 - x 1)⟫
  z0 : 0 < ⟪U 0, x 6 - x 2⟫
  z3 : ⟪U 3, x 6 - x 2⟫ < 0

/-- Determinants of images, up to a common factor that is not zero. -/
theorem det_map (A : ℝ³ ≃ₗ[ℝ] ℝ³) : ∃ c : ℝ, 0 < c * c ∧ ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  refine ⟨c, mul_self_pos.2 ?_, hc⟩
  rintro rfl
  have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
  simp [det3] at this

theorem normal_map (A : ℝ³ ≃ₗ[ℝ] ℝ³) {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) : IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n) := fun i hi j => by
  simpa only [adjoint_inner] using h i hi j

theorem Strict.map {i j k l : Fin 5} (S : Strict U V i j k l v) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Strict (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) i j k l (A v) := by
  constructor <;> simp only [adjoint_inner]
  exacts [S.ui, S.vi, S.uj, S.vj, S.uk, S.vk, S.ul, S.vl]

theorem Spoke.map (W : Spoke x U V v m a) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Spoke (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) (A v) m a := by
  obtain ⟨c, c0, hc⟩ := det_map A
  have o := mul_pos c0 W.o
  refine ⟨normal_map A W.a0, normal_map A W.a1, normal_map A W.a2, normal_map A W.a3, normal_map A W.a4, normal_map A W.b0, normal_map A W.b1, normal_map A W.b2, normal_map A W.b3, normal_map A W.b4,
    ?_, W.S.map A, W.m0, ?_, ?_, ?_, ?_, ?_, W.a00, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← map_sub, ← map_smul, ← map_add, adjoint_inner, hc]
  exacts [by linarith, W.p0, W.q0, W.p1, W.p4, W.q4, W.r2, W.r4, W.t4, W.z0, W.z3]

theorem Spoke.bip (W : Spoke x U V v m a) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-- The two views are limits of views with the outline `0 5 2 6`. -/
theorem Spoke.weak1 (W : Spoke x U V v m a) : Weak U V 0 1 2 4 ((x 3 - x 2) - m • (x 6 - x 2)) := by
  refine ⟨W.p0, W.q0, W.p1, ?_, ?_, ?_, W.p4, W.q4⟩ <;> rw [inner_sub_right, real_inner_smul_right]
  · rw [on W.b1 6 2]; linarith [off W.b1 3 2]
  · rw [on W.a2 3 2]; linarith [mul_neg_of_pos_of_neg W.m0 (off W.a2 6 2)]
  · rw [on W.b2 3 2, on W.b2 6 2]; simp

theorem Spoke.weak2 (W : Spoke x U V v m a) : Weak U V 0 1 2 4 ((x 2 - x 1) + a • (x 5 - x 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, W.r2, W.r4, W.t4⟩ <;> rw [inner_add_right, real_inner_smul_right]
  · rw [on W.a0 5 1]; linarith [off W.a0 2 1]
  · linarith [off W.b0 2 1, mul_nonneg W.a00 (neg_nonneg.2 (off W.b0 5 1).le)]
  · rw [on W.a1 2 1, on W.a1 5 1]; simp
  · rw [on W.b1 2 1]; linarith [mul_nonneg W.a00 (neg_nonneg.2 (off W.b1 5 1).le)]
  · linarith [off' W.a2 2 1, mul_nonneg W.a00 (off' W.a2 5 1).le]

/-- Coordinates with the origin `2`. -/
theorem Spoke.coord (W : Spoke x U V v m a) (i : Fin 7) : ∃ p q r : ℝ, (x i - x 2 = p • (x 5 - x 2) + q • (x 6 - x 2) + r • ((x 3 - x 2) - m • (x 6 - x 2))) ∧
    det3 (x 5 - x 2) (x 6 - x 2) (x i - x 2) = r * det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2) := by
  obtain ⟨s, H⟩ := W.bip
  have D : det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2) ≠ 0 := fun h => by
    have := H.s2p 6 (by decide)
    have e : det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2) = Minimality.det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 2) := by simp only [det3, det3_expand, PiLp.sub_apply]; ring
    rw [← e, h] at this; simp at this
  have e := TwoWalls.coordinates D (x i - x 2)
  have k : ∀ (p q r : ℝ) (P Q R : ℝ³), p • P + q • Q + r • R = p • P + (q + r * m) • Q + r • (R - m • Q) := fun p q r P Q R => by module
  exact ⟨_, _, det3 (x 5 - x 2) (x 6 - x 2) (x i - x 2) / det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2), e.trans (k _ _ _ _ _ _), (div_mul_cancel₀ _ D).symm⟩

theorem inner_comb {n y P Q R : ℝ³} {p q r : ℝ} (h : y = p • P + q • Q + r • R) : ⟪n, y⟫ = p * ⟪n, P⟫ + q * ⟪n, Q⟫ + r * ⟪n, R⟫ := by
  rw [h]; simp only [inner_add_right, real_inner_smul_right]

/-- In the first view, `i` is on the same side of the line `25` as `6`. -/
theorem Spoke.side (W : Spoke x U V v m a) {i : Fin 7} {p q r : ℝ} (h : x i - x 2 = p • (x 5 - x 2) + q • (x 6 - x 2) + r • ((x 3 - x 2) - m • (x 6 - x 2)))
    (h1 : ⟪U 1, x i - x 2⟫ < 0) (h2 : ⟪U 2, x i - x 2⟫ < 0) : 0 < q := by
  have e1 := inner_comb (n := U 1) h
  have e2 := inner_comb (n := U 2) h
  rw [on W.a1 5 2, mul_zero, zero_add] at e1
  rw [on W.a2 5 2, mul_zero, zero_add] at e2
  have k : 0 < ⟪U 2, (x 3 - x 2) - m • (x 6 - x 2)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, on W.a2 3 2]; linarith [mul_neg_of_pos_of_neg W.m0 (off W.a2 6 2)]
  have p1 := W.p1
  have n1 := off W.a1 6 2
  have n2 := off W.a2 6 2
  set k1 := ⟪U 1, (x 3 - x 2) - m • (x 6 - x 2)⟫
  set k2 := ⟪U 2, (x 3 - x 2) - m • (x 6 - x 2)⟫
  by_contra! hq
  have t1 := mul_pos k (neg_pos.2 h1)
  have t2 := mul_nonneg (neg_nonneg.2 p1) (neg_pos.2 h2).le
  have t3 := mul_nonneg (neg_nonneg.2 hq) (mul_pos k (neg_pos.2 n1)).le
  have t4 := mul_nonneg (neg_nonneg.2 hq) (mul_nonneg (neg_nonneg.2 p1) (neg_pos.2 n2).le)
  have e : k2 * ⟪U 1, x i - x 2⟫ - k1 * ⟪U 2, x i - x 2⟫ = q * (k2 * ⟪U 1, x 6 - x 2⟫ - k1 * ⟪U 2, x 6 - x 2⟫) := by rw [e1, e2]; ring
  linarith

theorem same_height {t : Finset (Fin 7)} {n p : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - p⟫ = ⟪n, x j - p⟫ := by
  rw [inner_sub_right, inner_sub_right, (h j hj i).1 hi]

/-- The face `045` is visible in the view from `2` to `6`. -/
theorem Spoke.u4 (W : Spoke x U V v m a) : 0 < ⟪U 4, x 6 - x 2⟫ := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨p, q, r, h, d⟩ := W.coord 0
  have q0 := W.side h (off W.a1 0 2) (off W.a2 0 2)
  have r0 : r < 0 := by
    have o1 : 0 < -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0)) := by
      refine lt_of_lt_of_eq (H.s0p 6 (by decide)) ?_
      simp only [det3, det3_expand, PiLp.sub_apply]; ring
    have o2 : 0 < -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)) := by
      refine pos_of_mul_pos_right (a := -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0))) ?_ o1.le
      refine lt_of_lt_of_eq (mul_pos (mul_self_pos.2 H.s0) W.o) ?_
      ring
    have o3 : 0 < -(s * det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2)) := by
      refine lt_of_lt_of_eq (H.s2p 6 (by decide)) ?_
      simp only [det3, det3_expand, PiLp.sub_apply]; ring
    have e : det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) = -det3 (x 5 - x 2) (x 6 - x 2) (x 0 - x 2) := by simp only [det3, PiLp.sub_apply]; ring
    rw [e, d] at o2
    by_contra! h'
    linarith [mul_nonneg h' o3.le]
  have e0 := inner_comb (n := U 0) h
  have e4 := inner_comb (n := U 4) h
  have k0 := off' W.a0 5 2
  have k4 := off' W.a4 5 2
  rw [same_height W.a0 0 5] at e0
  rw [same_height W.a4 0 5] at e4
  have p1 : p < 1 := by
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') k0.le, mul_pos q0 W.z0, mul_nonneg (neg_pos.2 r0).le (neg_nonneg.2 W.p0)]
  refine pos_of_mul_pos_right (a := q) ?_ q0.le
  linarith [mul_pos (sub_pos.2 p1) k4, mul_nonneg (neg_pos.2 r0).le W.p4]

/-- The position of `4`. -/
theorem Spoke.coord4 (W : Spoke x U V v m a) : ∃ α β γ : ℝ, (x 4 - x 2 = α • (x 6 - x 2) + β • (x 3 - x 2) + γ • (x 5 - x 2)) ∧ 0 < α ∧ 0 ≤ β ∧ 0 < γ ∧ γ < 1 ∧ 1 < β + γ := by
  obtain ⟨γ, q, β, h, -⟩ := W.coord 4
  have q0 := W.side h (off W.a1 4 2) (off W.a2 4 2)
  have e : x 4 - x 2 = (q - β * m) • (x 6 - x 2) + β • (x 3 - x 2) + γ • (x 5 - x 2) := by rw [h]; module
  have α0 : 0 < q - β * m := by
    have := inner_comb (n := U 2) e
    rw [on W.a2 3 2, on W.a2 5 2] at this
    by_contra! h'
    linarith [off W.a2 4 2, mul_nonneg (neg_nonneg.2 h') (neg_pos.2 (off W.a2 6 2)).le]
  have γ0 : 0 < γ := by
    have := inner_comb (n := V 2) e
    rw [on W.b2 3 2, on W.b2 6 2] at this
    by_contra! h'
    linarith [off W.b2 4 2, mul_nonneg (neg_nonneg.2 h') (neg_pos.2 (off W.b2 5 2)).le]
  have βγ : 1 < β + γ := by
    have := inner_comb (n := U 3) e
    rw [same_height W.a3 4 5 (by decide) (by decide), same_height W.a3 3 5] at this
    by_contra! h'
    linarith [mul_pos α0 (neg_pos.2 W.z3), mul_nonneg (sub_nonneg.2 h') (off' W.a3 5 2).le]
  have β0 : 0 ≤ β := by
    by_contra! h'
    have := inner_comb (n := U 0) h
    have k : ⟪U 0, x 4 - x 2⟫ < ⟪U 0, x 5 - x 2⟫ := by
      have := off W.a0 4 5
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    linarith [mul_pos q0 W.z0, mul_nonneg (neg_pos.2 h').le (neg_nonneg.2 W.p0), mul_pos (show 0 < γ - 1 by linarith) (off' W.a0 5 2)]
  refine ⟨q - β * m, β, γ, e, α0, β0, γ0, ?_, βγ⟩
  have := inner_comb (n := U 4) e
  rw [same_height W.a4 4 5] at this
  have k := W.p4
  rw [inner_sub_right, real_inner_smul_right] at k
  by_contra! h'
  linarith [mul_pos α0 W.u4, mul_nonneg β0 (add_nonneg k (mul_pos W.m0 W.u4).le), mul_nonneg (sub_nonneg.2 h') (off' W.a4 5 2).le]

/-- In the view from `2` to `6`, the vertex `4` is higher than `3` or `5`. -/
theorem Spoke.high4 (W : Spoke x U V v m a) (h3 : 0 ≤ ⟪x 3 - x 2, x 6 - x 2⟫) : ⟪x 3 - x 2, x 6 - x 2⟫ < ⟪x 4 - x 2, x 6 - x 2⟫ ∨ ⟪x 5 - x 2, x 6 - x 2⟫ < ⟪x 4 - x 2, x 6 - x 2⟫ := by
  by_contra! h
  obtain ⟨k3, k5⟩ := h
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨α, β, γ, e, α0, β0, γ0, γ1, βγ⟩ := W.coord4
  have z : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have e' := inner_comb (n := x 6 - x 2) e
  simp only [real_inner_comm (x 6 - x 2)] at e' h3 k3 k5
  have t := mul_pos α0 z
  have n4 : ⟪x 6 - x 2, x 4 - x 2⟫ < 0 := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left k3 β0, mul_le_mul_of_nonneg_left k5 γ0.le, mul_nonneg (sub_pos.2 βγ).le h']
  linarith [mul_nonneg β0 h3, mul_le_mul_of_nonneg_left k5 γ0.le, mul_pos (sub_pos.2 γ1) (neg_pos.2 n4)]

/-- The outline `2 3 4 5 1` is unimodal, if `2` is lower than `3`, `4` is higher than `3` or `5`, and `1` is lower than `2` or `5`. -/
theorem unimodal_outline (H : Bip x s 5 6 U V) (T : Tilt x U V u v w) (u0 : 0 < ⟪U 0, w⟫) (u1 : ⟪U 1, w⟫ < 0) (u2 : ⟪U 2, w⟫ < 0) (u3 : ⟪U 3, w⟫ < 0) (u4 : 0 < ⟪U 4, w⟫)
    (v1 : 0 < ⟪V 1, w⟫) (v2 : 0 < ⟪V 2, w⟫) (v3 : 0 < ⟪V 3, w⟫) (h2 : ⟪x 2, w⟫ < ⟪x 3, w⟫) (h4 : ⟪x 3, w⟫ < ⟪x 4, w⟫ ∨ ⟪x 5, w⟫ < ⟪x 4, w⟫)
    (h1 : ⟪x 1, w⟫ < ⟪x 2, w⟫ ∨ ⟪x 1, w⟫ < ⟪x 5, w⟫) : IsLocallyRupert (univ.image x) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have hx := H.hx
  have s0 := H.s0
  have e21 := H.edge_ring.1 v1 u1
  have e32 := H.edge_ring.2.1 v2 u2
  have e43 := H.edge_ring.2.2 v3 u3
  have e54 := edge_54 H u4 u3
  have e15 := H.edge_p.1 u0 u1
  rcases lt_or_gt_of_ne (T.x0 3 4 (by decide)) with h | h
  · rcases lt_or_gt_of_ne (T.x0 4 5 (by decide)) with h' | h'
    · -- `5` is the peak
      exact cycle5 hx s0 w0 e54 e43 e32 e21 e15 (.inl h') (.inl h) (.inl h2) h1
    · -- `4` is the peak
      exact cycle5 hx s0 w0 e43 e32 e21 e15 e54 (.inl h) (.inl h2) h1 (.inr h')
  · -- `3` is the peak
    exact cycle5 hx s0 w0 e32 e21 e15 e54 e43 (.inl h2) h1 (.inr (h4.resolve_left h.not_gt)) (.inr h)

theorem Spoke.isLocallyRupert (W : Spoke x U V v m a) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  have z : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have c12 : 0 < ⟪x 1 - x 2, x 1 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have w1 := row1 H hL W.o W.S W.weak1
  have w2 := row1 H hL W.o W.S W.weak2
  have h3 : 0 < ⟪x 3 - x 2, x 6 - x 2⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm] at w1
    linarith [mul_pos W.m0 z]
  have sb : ∀ i j, ⟪x i - x j, x 6 - x 2⟫ = ⟪x i - x 2, x 6 - x 2⟫ - ⟪x j - x 2, x 6 - x 2⟫ := fun i j => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have w2' : 0 ≤ ⟪x 2 - x 1, x 6 - x 2⟫ + a * ⟪x 5 - x 1, x 6 - x 2⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm, real_inner_comm (x 5 - x 1)] at w2; exact w2
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt c12 (-⟪x 1 - x 2, x 3 - x 2⟫)
  obtain ⟨w, T⟩ := H.tilt (x 6 - x 2) (-(x 1 - x 2) - η • (x 3 - x 2))
  have ev : ∀ n : ℝ³, ⟪n, -(x 1 - x 2) - η • (x 3 - x 2)⟫ = -⟪n, x 1 - x 2⟫ - η * ⟪n, x 3 - x 2⟫ := fun n => by rw [inner_sub_right, inner_neg_right, real_inner_smul_right]
  refine hL (unimodal_outline H T (T.Ap 0 (.inl W.z0)) (T.An 1 (.inl (off W.a1 6 2))) (T.An 2 (.inl (off W.a2 6 2))) (T.An 3 (.inl W.z3)) (T.Ap 4 (.inl W.u4))
    (T.Bp 1 (.inr ⟨on W.b1 6 2, by rw [ev, on W.b1 1 2]; linarith [mul_neg_of_pos_of_neg η0 (off W.b1 3 2)]⟩))
    (T.Bp 2 (.inr ⟨on W.b2 6 2, by rw [ev, on W.b2 3 2]; linarith [off W.b2 1 2]⟩)) (T.Bp 3 (.inl (off' W.b3 6 2))) (T.xp 3 2 (.inl h3))
    ((W.high4 h3.le).imp (fun h => T.xp 4 3 (.inl (by rw [sb]; linarith))) fun h => T.xp 4 5 (.inl (by rw [sb]; linarith))) ?_)
  rcases lt_or_ge 0 ⟪x 5 - x 1, x 6 - x 2⟫ with h | h
  · exact .inr (T.xp 5 1 (.inl h))
  · have h' : 0 ≤ ⟪x 2 - x 1, x 6 - x 2⟫ := by linarith [mul_nonneg W.a00 (neg_nonneg.2 h)]
    refine .inl (T.xp 2 1 (h'.lt_or_eq.imp id fun e => ⟨e.symm, ?_⟩))
    rw [← neg_sub (x 1), ev, inner_neg_left, inner_neg_left]
    linarith

/-! ### The view along the edge `15` -/

/-- A bipyramid with a view with the outline `4 5 1 6`, a view in the plane of `016` in the closed cone of these views, and conditions on the view from `1` to `5`. -/
structure Side3 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (v : ℝ³) (c : ℝ) : Prop where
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
  o : 0 < det3 (x 5 - x 1) (x 6 - x 1) (x 0 - x 1) * det3 (x 5 - x 1) (x 6 - x 1) (x 4 - x 1)
  S : Strict U V 4 0 1 3 v
  c0 : 0 ≤ c
  p1 : 0 ≤ ⟪U 1, (x 1 - x 0) + c • (x 6 - x 0)⟫
  p3 : 0 ≤ ⟪U 3, (x 1 - x 0) + c • (x 6 - x 0)⟫
  q3 : 0 ≤ ⟪V 3, (x 1 - x 0) + c • (x 6 - x 0)⟫
  z2 : 0 < ⟪V 2, x 5 - x 1⟫
  z4 : 0 < ⟪V 4, x 5 - x 1⟫

theorem Side3.map (W : Side3 x U V v c) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Side3 (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) (A v) c := by
  obtain ⟨d, d0, hd⟩ := det_map A
  have o := mul_pos d0 W.o
  refine ⟨normal_map A W.a0, normal_map A W.a1, normal_map A W.a2, normal_map A W.a3, normal_map A W.a4, normal_map A W.b0, normal_map A W.b1, normal_map A W.b2, normal_map A W.b3, normal_map A W.b4,
    ?_, W.S.map A, W.c0, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← map_sub, ← map_smul, ← map_add, adjoint_inner, hd]
  exacts [by linarith, W.p1, W.p3, W.q3, W.z2, W.z4]

theorem Side3.weak (W : Side3 x U V v c) : Weak U V 4 0 1 3 ((x 1 - x 0) + c • (x 6 - x 0)) := by
  refine ⟨?_, ?_, ?_, ?_, W.p1, ?_, W.p3, W.q3⟩ <;> rw [inner_add_right, real_inner_smul_right]
  · linarith [off W.a4 1 0, mul_nonneg W.c0 (neg_pos.2 (off W.a4 6 0)).le]
  · rw [on W.b4 6 0]; linarith [off W.b4 1 0]
  · rw [on W.a0 1 0]; linarith [mul_nonneg W.c0 (neg_pos.2 (off W.a0 6 0)).le]
  · rw [on W.b0 1 0, on W.b0 6 0]; simp
  · linarith [off' W.b1 1 0, mul_nonneg W.c0 (off' W.b1 6 0).le]

/-- Three strict inequalities stay true for a small positive number. -/
theorem small {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (p' q' r' : ℝ) : ∃ y : ℝ, 0 < y ∧ y * p' < p ∧ y * q' < q ∧ y * r' < r := by
  obtain ⟨y, y0, h⟩ := exists_pos_mul_lt (lt_min hp (lt_min hq hr)) (|p'| + |q'| + |r'|)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  have k1 := mul_nonneg y0.le (abs_nonneg p')
  have k2 := mul_nonneg y0.le (abs_nonneg q')
  have k3 := mul_nonneg y0.le (abs_nonneg r')
  refine ⟨y, y0, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self p') y0.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self q') y0.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self r') y0.le]

theorem Side3.isLocallyRupert (W : Side3 x U V v c) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have z : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have r1 := (row_side H hL (u := x 5 - x 1) (on W.a0 5 1).ge (on W.a1 5 1).ge (off W.b0 5 1) (off W.b1 5 1) W.z2 W.z4).2
  obtain ⟨y, y0, y1, y2, y4⟩ := small (neg_pos.2 (off W.b1 5 1)) W.z2 W.z4 (-⟪V 1, x 0 - x 1⟫) ⟪V 2, x 0 - x 1⟫ ⟪V 4, x 0 - x 1⟫
  have ev : ∀ n : ℝ³, ⟪n, (x 5 - x 1) - y • (x 0 - x 1)⟫ = ⟪n, x 5 - x 1⟫ - y * ⟪n, x 0 - x 1⟫ := fun n => by rw [inner_sub_right, real_inner_smul_right]
  have r2 := (row_side H hL (u := (x 5 - x 1) - y • (x 0 - x 1)) (by rw [ev, on W.a0 5 1, on W.a0 0 1]; simp)
    (by rw [ev, on W.a1 5 1]; linarith [mul_pos y0 (neg_pos.2 (off W.a1 0 1))]) (by rw [ev, on W.b0 0 1]; linarith [off W.b0 5 1])
    (by rw [ev]; linarith) (by rw [ev]; linarith) (by rw [ev]; linarith)).1
  rw [ev] at r2
  have r3 := row0 H hL W.o W.S W.weak
  rw [inner_add_right, real_inner_smul_right, ← neg_sub (x 0) (x 1), ← neg_sub (x 0) (x 6), inner_neg_right, inner_neg_right, real_inner_comm, real_inner_comm (x 0 - x 6)] at r3
  linarith [mul_pos y0 z, mul_nonneg W.c0 r1]

/-! ### The theorems -/

theorem _root_.MinimalityExtra.bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert : BipyramidWithAViewAlongAnApexEdgeIsLocallyRupert := by
  intro x U V v m a a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o ho s0 t0 s1 t1 s2 t2 s4 t4 u m0 p0 q0 p1 p4 q4 w a00 r2 r4 k4 z0 z3 A
  exact (Spoke.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ho, ⟨s0, t0, s1, t1, s2, t2, s4, t4⟩, m0, p0, q0, p1, p4, q4, a00, r2, r4, k4, z0, z3⟩ A).isLocallyRupert

theorem _root_.MinimalityExtra.bipyramidWithThreeViewsAtASideIsLocallyRupert : BipyramidWithThreeViewsAtASideIsLocallyRupert := by
  intro x U V v c a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o ho s4 t4 s0 t0 s1 t1 s3 t3 w c0 p1 p3 q3 z2 z4 A
  exact (Side3.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ho, ⟨s4, t4, s0, t0, s1, t1, s3, t3⟩, c0, p1, p3, q3, z2, z4⟩ A).isLocallyRupert

/-! ### Examples -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid that satisfies the hypotheses of the first theorem, with the view `(1, 2, 1)`, `m = 1 / 4` and `a = 0`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, -1, 0], !₂[-2, -2, -1], !₂[-2, 0, 0], !₂[0, 1, 1], !₂[1, 1, 1], !₂[1, -1, 1], !₂[-1, 0, -1]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[1, -3, 0], !₂[-3, -3, 6], !₂[-2, -1, 5], !₂[0, 0, 2], !₂[2, 0, 0]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[2, -1, -5], !₂[-2, 1, -2], !₂[-1, 3, -1], !₂[0, 2, -1], !₂[3, 2, -4]]

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := by
  refine bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert ex exU exV !₂[1, 2, 1] (1 / 4) 0 (outer_of 4 ?_) (outer_of 6 ?_) (outer_of 4 ?_) (outer_of 2 ?_) (outer_of 2 ?_)
    (outer_of 3 ?_) (outer_of 4 ?_) (outer_of 2 ?_) (outer_of 1 ?_) (outer_of 1 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  iterate 10 simp only [exU, exV]; face ex
  all_goals simp [ex, exU, exV, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- A bipyramid that satisfies the hypotheses of the second theorem, with the view `(3, -1, 2)` and `c = 0`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[-2, -1, -2], !₂[-1, -2, -1], !₂[1, -2, 0], !₂[1, 0, 1], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 0, -2]]

/-- The outer normals of `ex'` at the apex `5`. -/
noncomputable def exU' : Fin 5 → ℝ³ := ![!₂[-4, -1, 3], !₂[-2, -3, 4], !₂[0, -1, 2], !₂[0, 1, 1], !₂[-4, 2, 2]]

/-- The outer normals of `ex'` at the apex `6`. -/
noncomputable def exV' : Fin 5 → ℝ³ := ![!₂[1, -2, -3], !₂[2, -3, -4], !₂[6, 1, -2], !₂[3, 2, -1], !₂[-2, 4, -2]]

theorem ex'_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex' i)) := by
  refine bipyramidWithThreeViewsAtASideIsLocallyRupert ex' exU' exV' !₂[3, -1, 2] 0 (outer_of 3 ?_) (outer_of 4 ?_) (outer_of 2 ?_) (outer_of 1 ?_) (outer_of 2 ?_)
    (outer_of 6 ?_) (outer_of 8 ?_) (outer_of 4 ?_) (outer_of 2 ?_) (outer_of 4 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  iterate 10 simp only [exU', exV']; face ex'
  all_goals simp [ex', exU', exV', det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.ViewAlongAnApexEdge
