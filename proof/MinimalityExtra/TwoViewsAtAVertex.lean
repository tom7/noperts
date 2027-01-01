module

public import MinimalityExtra.PerpendicularSide
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid with two views at a vertex of the pentagon

Proof of `BipyramidWithTwoViewsAtVertexLocally`.

- `Label`: The hypotheses about one view in the plane of the face `016`. `Label.map`: They do not change under a linear bijection.
- `Num`: Coordinates with the origin `0`, and the inequalities that follow from the faces.
- `Label.hidden`, `Label.visible`, `Label.before`: The visible faces in the views `q • (x 6 - x 0) - (x 1 - x 0)`.
- `Label.lower`, `Label.upper`: The foot of `1` on the line `06` is between the wall and `6`.
- `Label.back`: The view from `6` to `0`. Here `345` must be hidden, so it must be visible in the opposite view. Otherwise the outline can have the corner `3`, too.
- `Label.angle`: The angle at the edge `06` between `1` and `5` is at least 90 degrees.
- `isLocallyRupert`: `Label.angle` for one direction of the pentagon contradicts `Label.back` for the other one.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoViewsAtAVertex

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge cycle4 cycle5)
open PlaneThroughTwoEdges (Bip Tilt outer_of)
open TwoWalls (edge_53 edge_36 edge_54)
open EdgeViewOfABipyramid (adjoint_inner rename)
open AnglesOfABipyramid (bip_of edge_52)

variable {x : Fin 7 → ℝ³} {s r t : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-! ### The hypotheses -/

/-- A bipyramid with conditions on one view in the plane of the face `016`. -/
structure Label (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r : ℝ) : Prop where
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
  o1 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)
  o4 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0)
  r0 : 0 < r
  k2 : ⟪U 2, r • (x 6 - x 0) - (x 1 - x 0)⟫ = 0
  l2 : ⟪V 2, r • (x 6 - x 0) - (x 1 - x 0)⟫ < 0
  l3 : 0 < ⟪V 3, r • (x 6 - x 0) - (x 1 - x 0)⟫
  k4 : 0 < ⟪U 4, r • (x 6 - x 0) - (x 1 - x 0)⟫
  g2 : 0 < ⟪U 2, x 6 - x 0⟫
  g3 : 0 < ⟪U 3, x 6 - x 0⟫

theorem Label.map (W : Label x U V r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Label (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) r := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : 0 < c * c := mul_self_pos.2 (by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this)
  have o1 := mul_pos c0 W.o1
  have o4 := mul_pos c0 W.o4
  constructor
  iterate 10 first | exact n W.a0 | exact n W.a1 | exact n W.a2 | exact n W.a3 | exact n W.a4 | exact n W.b0 | exact n W.b1 | exact n W.b2 | exact n W.b3 | exact n W.b4
  all_goals try simp only [← map_sub, ← map_smul, adjoint_inner, hc]
  exacts [by linarith, by linarith, W.r0, W.k2, W.l2, W.l3, W.k4, W.g2, W.g3]

theorem Label.bip (W : Label x U V r) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-- The other direction of the pentagon, and the apexes are exchanged. -/
def σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 6, 5]

theorem image_σ : (univ.image fun i => x (σ i)) = univ.image x := by
  have : univ.image σ = univ := by decide
  conv_rhs => rw [← this, image_image]
  rfl

/-! ### Coordinates -/

/-- The coordinates of `2`, `3` and `5`. The origin is `0`. In the view `r₀ • (x 6 - x 0) - (x 1 - x 0)`, the face `236` is seen from the side. -/
structure Num (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r J c k i d f a b m r₀ : ℝ) : Prop where
  hA : x 2 - x 0 = J • (x 5 - x 0) + c • (x 1 - x 0) + k • (x 6 - x 0)
  hB : x 3 - x 0 = i • (x 5 - x 0) - d • (x 1 - x 0) + f • (x 6 - x 0)
  hP : x 5 - x 0 = a • (x 4 - x 0) + b • (x 1 - x 0) - m • (x 6 - x 0)
  J0 : 0 < J
  J1 : J < 1
  c0 : 0 < c
  k0 : 0 < k
  i0 : 0 < i
  iJ : i < J
  d0 : 0 < d
  a1 : 1 < a
  b0 : 0 < b
  m4 : b * ⟪U 4, x 1 - x 0⟫ = m * ⟪U 4, x 6 - x 0⟫
  lo : 1 - i < f - d * r
  e2 : ⟪V 2, x 1 - x 0⟫ = r₀ * ⟪V 2, x 6 - x 0⟫
  rr : r < r₀
  r1 : r₀ < 1
  up : 1 - J < c * r₀ + k
  low : ⟪U 1, x 6 - x 0⟫ ≤ 0 → 1 ≤ J + c

theorem eqv {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - x 0⟫ = ⟪n, x j - x 0⟫ := by
  rw [inner_sub_right, inner_sub_right, (h j hj i).1 hi]

theorem ltv {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - x 0⟫ < ⟪n, x j - x 0⟫ := by
  rw [inner_sub_right, inner_sub_right]; linarith [(h j hj i).2 hi]

/-- `y > 0` from `y * n = z` with `z` and `n` negative. -/
theorem pos_of {y n z : ℝ} (h : z = y * n) (hz : z < 0) (hn : n < 0) : 0 < y := by
  by_contra! hy
  linarith [mul_nonneg_of_nonpos_of_nonpos hy hn.le]

theorem Label.num (W : Label x U V r) : ∃ J c k i d f a b m r₀ : ℝ, Num x U V r J c k i d f a b m r₀ := by
  have D : det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) ≠ 0 := left_ne_zero_of_mul W.o1.ne'
  have co : ∀ y : ℝ³, ∃ α β γ : ℝ, y = α • (x 5 - x 0) + β • (x 1 - x 0) + γ • (x 6 - x 0) ∧ det3 (x 5 - x 0) (x 6 - x 0) y = β * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := fun y =>
    ⟨_, det3 (x 5 - x 0) (x 6 - x 0) y / det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0), _, (TwoWalls.coordinates D y).trans (by abel), (div_mul_cancel₀ _ D).symm⟩
  obtain ⟨J, c, k, hA, dA⟩ := co (x 2 - x 0)
  obtain ⟨i, d', f, hB, dB⟩ := co (x 3 - x 0)
  obtain ⟨a', b', m', hC, dC⟩ := co (x 4 - x 0)
  have DD := mul_self_pos.2 D
  have o1 := W.o1
  have o4 := W.o4
  rw [dA] at o1
  rw [dB, dC] at o4
  have ev : ∀ {y : ℝ³} {α β γ : ℝ}, y = α • (x 5 - x 0) + β • (x 1 - x 0) + γ • (x 6 - x 0) → ∀ n : ℝ³, ⟪n, y⟫ = α * ⟪n, x 5 - x 0⟫ + β * ⟪n, x 1 - x 0⟫ + γ * ⟪n, x 6 - x 0⟫ := fun h n => by
    rw [h]; simp only [inner_add_right, real_inner_smul_right]
  have vA := ev hA
  have vB := ev hB
  have vC := ev hC
  have c0 : 0 < c := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.2 h) DD.le]
  -- the face `016`
  have J0 : 0 < J := by
    have := vA (V 0); rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 2 0) (off W.b0 5 0)
  have i0 : 0 < i := by
    have := vB (V 0); rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 3 0) (off W.b0 5 0)
  have a0' : 0 < a' := by
    have := vC (V 0); rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at this
    exact pos_of this (off W.b0 4 0) (off W.b0 5 0)
  -- the face `015`
  have k0 : 0 < k := by
    have := vA (U 0); rw [on W.a0 1 0, on W.a0 5 0, mul_zero, mul_zero, zero_add, zero_add] at this
    exact pos_of this (off W.a0 2 0) (off W.a0 6 0)
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / a' := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -(b' / a') := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = m' / a' := ⟨_, rfl⟩
  have aa : 0 < a := by rw [ha]; positivity
  have hP : x 5 - x 0 = a • (x 4 - x 0) + b • (x 1 - x 0) - m • (x 6 - x 0) := by
    rw [hC, ha, hb, hm]; match_scalars <;> field_simp <;> ring
  have vP : ∀ n : ℝ³, ⟪n, x 5 - x 0⟫ = a * ⟪n, x 4 - x 0⟫ + b * ⟪n, x 1 - x 0⟫ - m * ⟪n, x 6 - x 0⟫ := fun n => by
    nth_rw 1 [hP]; simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) n (a • (x 4 - x 0) + b • (x 1 - x 0)), real_inner_smul_right]
  -- the face `046`
  have b0 : 0 < b := by
    have := vP (V 4); rw [on W.b4 4 0, on W.b4 6 0, mul_zero, mul_zero, zero_add, sub_zero] at this
    exact pos_of this (off W.b4 5 0) (off W.b4 1 0)
  have b0' : b' < 0 := by
    have := mul_pos b0 a0'
    rw [hb, neg_mul, div_mul_cancel₀ _ a0'.ne'] at this; linarith
  have d0 : d' < 0 := by
    by_contra! h
    nlinarith [mul_nonneg (mul_nonneg (neg_pos.2 b0').le h) DD.le]
  have m4 : b * ⟪U 4, x 1 - x 0⟫ = m * ⟪U 4, x 6 - x 0⟫ := by
    have := vP (U 4); rw [on W.a4 4 0, on W.a4 5 0] at this; linarith
  -- the views
  have vv : ∀ n : ℝ³, ⟪n, r • (x 6 - x 0) - (x 1 - x 0)⟫ = r * ⟪n, x 6 - x 0⟫ - ⟪n, x 1 - x 0⟫ := fun n => by rw [inner_sub_right, real_inner_smul_right]
  have k2 := W.k2
  have l2 := W.l2
  have k4 := W.k4
  rw [vv] at k2 l2 k4
  -- the face `235`
  have G := W.g2
  have p2 := off' W.a2 5 0
  have G1 := ltv W.a2 6 5
  have eA := vA (U 2)
  have eB := vB (U 2)
  rw [eqv W.a2 2 5] at eA
  rw [eqv W.a2 3 5] at eB
  set π := ⟪U 2, x 5 - x 0⟫
  set g := ⟪U 2, x 6 - x 0⟫
  have e1 : ⟪U 2, x 1 - x 0⟫ = r * g := by linarith
  rw [e1] at eA eB
  have r0 := W.r0
  have J1 : J < 1 := by
    by_contra! h
    linarith [mul_nonneg (sub_nonneg.2 h) p2.le, mul_pos c0 (mul_pos r0 G), mul_pos k0 G]
  -- the face `236`
  have κ := off' W.b2 6 0
  have H1 := ltv W.b2 5 6
  have E1 := ltv W.b2 1 6
  have fA := vA (V 2)
  have fB := vB (V 2)
  rw [eqv W.b2 2 6] at fA
  rw [eqv W.b2 3 6] at fB
  set K := ⟪V 2, x 6 - x 0⟫
  set h := ⟪V 2, x 5 - x 0⟫
  set y := ⟪V 2, x 1 - x 0⟫
  have q : 0 < π * K - g * h := by
    have q1 := mul_pos G (sub_pos.2 H1)
    have q2 := mul_pos κ (sub_pos.2 G1)
    linarith
  have iJ : i < J := by
    by_contra! h'
    have q1 := mul_pos (mul_pos (show 0 < c - d' by linarith) G) (neg_pos.2 l2)
    have q2 := mul_nonneg (sub_nonneg.2 h') q.le
    have q3 : (J - i) * (π * K - g * h) + (c - d') * g * (r * K - y) = 0 := by linear_combination K * (eB - eA) - g * (fB - fA)
    linarith
  have i1 := iJ.trans J1
  have lo : 1 - i < f - -d' * r := by
    have q1 : (1 - i) * π = (f + d' * r) * g := by linarith
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h' G.le, mul_pos (sub_pos.2 i1) (sub_pos.2 G1)]
  have a1 : 1 < a := by
    have q1 := vP (U 2)
    rw [e1] at q1
    have q2 : 0 < m - b * r := by
      have := off W.a4 6 0
      by_contra! h'
      linarith [mul_nonneg_of_nonpos_of_nonpos h' this.le, mul_pos b0 k4]
    have q3 := ltv W.a2 4 5
    by_contra! h'
    linarith [mul_lt_mul_of_pos_left q3 aa, mul_le_mul_of_nonneg_right h' p2.le, mul_pos q2 G]
  refine ⟨J, c, k, i, -d', f, a, b, m, y / K, hA, by rw [hB]; module, hP, J0, J1, c0, k0, i0, iJ, neg_pos.2 d0, a1, b0, m4, lo, (div_mul_cancel₀ _ κ.ne').symm, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ κ]; linarith
  · rw [div_lt_one κ]; exact E1
  · have : (c * (y / K) + k) * K = K - J * h := by field_simp; linarith
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h' κ.le, mul_pos J0 (sub_pos.2 H1)]
  · intro n
    have q1 := vA (U 1)
    rw [eqv W.a1 2 5, eqv W.a1 1 5] at q1
    have q2 := off' W.a1 5 0
    by_contra! h'
    linarith [mul_pos (sub_pos.2 h') q2, mul_nonneg k0.le (neg_nonneg.2 n)]

/-! ### Sides of the outlines -/

theorem edge_05 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 4, w⟫) (h' : ⟪U 0, w⟫ < 0) : Edge x s w 0 5 := H.s4p.rot.edge H.hx 1 H.a4 H.a0 h h'
theorem edge_60 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 4, w⟫) (h' : ⟪V 0, w⟫ < 0) : Edge x s w 6 0 := H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 h h'
theorem edge_26 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 2, w⟫) (h' : ⟪V 1, w⟫ < 0) : Edge x s w 2 6 := H.s2q.rot.edge H.hx 1 H.b2 H.b1 h h'

/-- The faces at the vertex `1` are hidden in the views between the edges `01` and `16`. -/
theorem Label.hidden (W : Label x U V r) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    ⟪U 0, q • (x 6 - x 0) - (x 1 - x 0)⟫ < 0 ∧ ⟪V 0, q • (x 6 - x 0) - (x 1 - x 0)⟫ = 0 ∧ ⟪U 1, q • (x 6 - x 0) - (x 1 - x 0)⟫ < 0 ∧ ⟪V 1, q • (x 6 - x 0) - (x 1 - x 0)⟫ < 0 ∧ 0 < ⟪V 4, q • (x 6 - x 0) - (x 1 - x 0)⟫ := by
  simp only [inner_sub_right _ (q • (x 6 - x 0)), real_inner_smul_right]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [on W.a0 1 0]; linarith [mul_neg_of_pos_of_neg q0 (off W.a0 6 0)]
  · rw [on W.b0 1 0, on W.b0 6 0]; ring
  · have h1 := ltv W.a1 6 1
    have h2 := off' W.a1 1 0
    linarith [mul_lt_mul_of_pos_left h1 q0, mul_pos (sub_pos.2 q1) h2]
  · rw [eqv W.b1 6 1]
    linarith [mul_pos (sub_pos.2 q1) (off' W.b1 1 0)]
  · rw [on W.b4 6 0]; linarith [off W.b4 1 0]

/-- From the wall on, `235`, `345` and `346` are visible. -/
theorem Label.visible (W : Label x U V r) {q : ℝ} (hq : r ≤ q) :
    0 ≤ ⟪U 2, q • (x 6 - x 0) - (x 1 - x 0)⟫ ∧ (r < q → 0 < ⟪U 2, q • (x 6 - x 0) - (x 1 - x 0)⟫) ∧ 0 < ⟪U 3, q • (x 6 - x 0) - (x 1 - x 0)⟫ ∧ 0 < ⟪V 3, q • (x 6 - x 0) - (x 1 - x 0)⟫ := by
  have e : ∀ n : ℝ³, ⟪n, q • (x 6 - x 0) - (x 1 - x 0)⟫ = ⟪n, r • (x 6 - x 0) - (x 1 - x 0)⟫ + (q - r) * ⟪n, x 6 - x 0⟫ := fun n => by
    simp only [inner_sub_right _ (_ • (x 6 - x 0)), real_inner_smul_right]; ring
  have k3 : 0 < ⟪U 3, r • (x 6 - x 0) - (x 1 - x 0)⟫ := by
    obtain ⟨s, H⟩ := W.bip
    by_contra! h
    -- otherwise the outline leaves the corner `3` twice
    obtain ⟨w, T⟩ := H.tilt (r • (x 6 - x 0) - (x 1 - x 0)) (x 2 - x 4)
    have t2 := T.Ap 2 (.inr ⟨W.k2, off' W.a2 2 4⟩)
    have t3 := T.An 3 (h.lt_or_eq.imp id fun e => ⟨e, off W.a3 2 4⟩)
    exact PlaneThroughTwoEdges.once H.hx (by decide) (by decide) (by decide) (edge_36 H (T.Bp 3 (.inl W.l3)) (T.Bn 2 (.inl W.l2))) (H.edge_p.2.2.1 t2 t3)
  have q0 := sub_nonneg.2 hq
  refine ⟨?_, fun h => ?_, ?_, ?_⟩
  · rw [e, W.k2, zero_add]; exact mul_nonneg q0 W.g2.le
  · rw [e, W.k2, zero_add]; exact mul_pos (sub_pos.2 h) W.g2
  · rw [e]; exact add_pos_of_pos_of_nonneg k3 (mul_nonneg q0 W.g3.le)
  · rw [e]; exact add_pos_of_pos_of_nonneg W.l3 (mul_nonneg q0 (off' W.b3 6 0).le)

/-- Products with a view in the plane. -/
theorem view_inner (q : ℝ) (y : ℝ³) : ⟪y, q • (x 6 - x 0) - (x 1 - x 0)⟫ = q * ⟪y, x 6 - x 0⟫ - ⟪y, x 1 - x 0⟫ := by rw [inner_sub_right, real_inner_smul_right]

/-! ### Three facts -/

theorem view_ne (H : Bip x s 5 6 U V) (q : ℝ) : q • (x 6 - x 0) - (x 1 - x 0) ≠ 0 := fun h => by
  have := off H.b4 1 0
  have e := view_inner (x := x) q (V 4)
  rw [h, inner_zero_right, on H.b4 6 0] at e
  linarith

/-- The foot of `1` on the line `06` is not before the wall. -/
theorem Label.lower (W : Label x U V r) (hL : ¬ IsLocallyRupert (univ.image x)) : r * ⟪x 6 - x 0, x 6 - x 0⟫ ≤ ⟪x 1 - x 0, x 6 - x 0⟫ := by
  by_contra! hS
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨J, c, k, i, d, f, a, b, m, r₀, N⟩ := W.num
  obtain ⟨u0, v0, u1, v1, v4⟩ := W.hidden W.r0 (N.rr.trans N.r1)
  obtain ⟨-, -, u3, v3⟩ := W.visible le_rfl
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt W.g2 ⟪U 2, x 4 - x 0⟫
  obtain ⟨w, T⟩ := H.tilt (r • (x 6 - x 0) - (x 1 - x 0)) (-(x 6 - x 0) + η • (x 4 - x 0))
  have t2 := T.An 2 (.inr ⟨W.k2, by rw [inner_add_right, inner_neg_right, real_inner_smul_right]; linarith⟩)
  have t0 := T.Bn 0 (.inr ⟨v0, by rw [inner_add_right, inner_neg_right, on W.b0 6 0, neg_zero, zero_add, real_inner_smul_right]; exact mul_neg_of_pos_of_neg η0 (off W.b0 4 0)⟩)
  have tu3 := T.Ap 3 (.inl u3)
  have w0 : w ≠ 0 := by rintro rfl; simp at tu3
  have e53 := edge_53 H tu3 t2
  have e36 := edge_36 H (T.Bp 3 (.inl v3)) (T.Bn 2 (.inl W.l2))
  have e60 := edge_60 H (T.Bp 4 (.inl v4)) t0
  have e05 := edge_05 H (T.Ap 4 (.inl W.k4)) (T.An 0 (.inl u0))
  obtain ⟨y, hy⟩ : ∃ y, y = r • (x 6 - x 0) - (x 1 - x 0) := ⟨_, rfl⟩
  have gy : 0 < ⟪x 6 - x 0, y⟫ := by rw [hy, view_inner, real_inner_comm (x 1 - x 0)]; linarith
  have yy : ⟪x 1 - x 0, y⟫ = r * ⟪x 6 - x 0, y⟫ - ⟪y, y⟫ := by
    have : ⟪y, y⟫ = r * ⟪x 6 - x 0, y⟫ - ⟪x 1 - x 0, y⟫ := by nth_rw 1 [hy]; rw [inner_sub_left (_ • _), real_inner_smul_left]
    linarith
  have y0 := real_inner_self_pos.2 (view_ne H r)
  rw [← hy] at y0
  have B : i * ⟪x 5 - x 0, y⟫ + (1 - i) * ⟪x 6 - x 0, y⟫ < ⟪x 3 - x 0, y⟫ := by
    rw [N.hB, inner_add_left, inner_sub_left (_ • _), real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, yy]
    linarith [mul_pos (sub_pos.2 N.lo) gy, mul_pos N.d0 y0]
  have h06 := T.xp 6 0 (.inl (hy ▸ gy))
  have B' : ⟪x 5, w⟫ < ⟪x 3, w⟫ ∨ ⟪x 6, w⟫ < ⟪x 3, w⟫ := by
    have sb : ∀ i j, ⟪x i - x j, y⟫ = ⟪x i - x 0, y⟫ - ⟪x j - x 0, y⟫ := fun i j => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rcases lt_or_ge ⟪x 5 - x 0, y⟫ ⟪x 3 - x 0, y⟫ with h | h
    · exact .inl (T.xp 3 5 (.inl (by rw [← hy, sb]; linarith)))
    · refine .inr (T.xp 3 6 (.inl ?_))
      rw [← hy, sb]
      by_contra! h'
      linarith [mul_le_mul_of_nonneg_left h N.i0.le, mul_le_mul_of_nonneg_left (show ⟪x 3 - x 0, y⟫ ≤ ⟪x 6 - x 0, y⟫ by linarith) (sub_nonneg.2 (N.iJ.trans N.J1).le)]
  rcases lt_or_gt_of_ne (T.x0 5 3 (by decide)) with h | h
  · rcases lt_or_gt_of_ne (T.x0 6 3 (by decide)) with h' | h'
    · exact hL (cycle4 H.hx H.s0 w0 e36 e60 e05 e53 (.inl h') (.inl h06) (.inr h))
    · exact hL (cycle4 H.hx H.s0 w0 e60 e05 e53 e36 (.inl h06) (.inr h) (.inr h'))
  · have h' := B'.resolve_left h.not_gt
    exact hL (cycle4 H.hx H.s0 w0 e53 e36 e60 e05 (.inl h) (.inl h') (.inl h06))

/-- The view from `6` to `0`. -/
theorem Label.back (W : Label x U V r) (hL : ¬ IsLocallyRupert (univ.image x)) (S : 0 < ⟪x 1 - x 0, x 6 - x 0⟫) : 0 < ⟪x 4 - x 0, x 6 - x 0⟫ ∧ ⟪x 5 - x 0, x 6 - x 0⟫ ≤ ⟪x 4 - x 0, x 6 - x 0⟫ := by
  by_contra! hh
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨J, c, k, i, d, f, a, b, m, r₀, N⟩ := W.num
  have ng : ∀ y : ℝ³, ⟪y, x 0 - x 6⟫ = -⟪y, x 6 - x 0⟫ := fun y => by rw [← neg_sub, inner_neg_right]
  have C0 := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (4 : Fin 7) ≠ 0)))
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt C0 (-⟪x 4 - x 0, x 1 - x 0⟫)
  obtain ⟨w, T⟩ := H.tilt (x 0 - x 6) ((x 4 - x 0) + η • (x 1 - x 0))
  have sb : ∀ i j, ⟪x i - x j, x 0 - x 6⟫ = ⟪x j - x 0, x 6 - x 0⟫ - ⟪x i - x 0, x 6 - x 0⟫ := fun i j => by rw [ng, ← sub_sub_sub_cancel_right (x i) (x j) (x 0), inner_sub_left]; ring
  have tu0 := T.Ap 0 (.inl (off' W.a0 0 6))
  have w0 : w ≠ 0 := by rintro rfl; simp at tu0
  have tu4 := T.Ap 4 (.inl (off' W.a4 0 6))
  have tu2 := T.An 2 (.inl (by rw [ng]; linarith [W.g2]))
  have tu3 := T.An 3 (.inl (by rw [ng]; linarith [W.g3]))
  have tv0 := T.Bn 0 (.inr ⟨on W.b0 0 6, by rw [inner_add_right, real_inner_smul_right, on W.b0 1 0, mul_zero, add_zero]; exact off W.b0 4 0⟩)
  have tv4 := T.Bn 4 (.inr ⟨on W.b4 0 6, by rw [inner_add_right, real_inner_smul_right, on W.b4 4 0, zero_add]; exact mul_neg_of_pos_of_neg η0 (off W.b4 1 0)⟩)
  have tv1 := T.Bn 1 (.inl (off W.b1 0 6))
  have e40 : Edge x s w 4 0 := H.s4p.edge H.hx 6 H.a4 H.b4 tu4 tv4
  have e01 : Edge x s w 0 1 := H.s0p.edge H.hx 6 H.a0 H.b0 tu0 tv0
  have e54 := edge_54 H tu4 tu3
  have h10 := T.xp 0 1 (.inl (by rw [sb, sub_self, inner_zero_left]; linarith))
  have h4 : ⟪x 5, w⟫ < ⟪x 4, w⟫ ∨ ⟪x 0, w⟫ < ⟪x 4, w⟫ := by
    rcases lt_trichotomy 0 ⟪x 4 - x 0, x 6 - x 0⟫ with h | h | h
    · exact .inl (T.xp 4 5 (.inl (by rw [sb]; linarith [hh h])))
    · exact .inr (T.xp 4 0 (.inr ⟨by rw [ng, ← h, neg_zero], by rw [inner_add_right, real_inner_smul_right]; linarith⟩))
    · exact .inr (T.xp 4 0 (.inl (by rw [ng]; linarith)))
  rcases lt_or_gt_of_ne (T.A0 1) with h1 | h1
  · have e15 := H.edge_p.1 tu0 h1
    rcases lt_or_gt_of_ne (T.x0 5 4 (by decide)) with h | h
    · rcases lt_or_gt_of_ne (T.x0 0 4 (by decide)) with h' | h'
      · exact hL (cycle4 H.hx H.s0 w0 e40 e01 e15 e54 (.inl h') (.inl h10) (.inr h))
      · exact hL (cycle4 H.hx H.s0 w0 e01 e15 e54 e40 (.inl h10) (.inr h) (.inr h'))
    · exact hL (cycle4 H.hx H.s0 w0 e54 e40 e01 e15 (.inl h) (.inl (h4.resolve_left h.not_gt)) (.inl h10))
  · have e12 : Edge x s w 1 2 := H.s1p.edge H.hx 6 H.a1 H.b1 h1 tv1
    have e25 := H.edge_p.2.1 h1 tu2
    have n1 : ⟪U 1, x 6 - x 0⟫ ≤ 0 := by
      by_contra! h
      exact lt_asymm h1 (T.An 1 (.inl (by rw [ng]; linarith)))
    have lw := N.low n1
    have kN := mul_pos N.k0 (real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (6 : Fin 7) ≠ 0))))
    have A : ⟪x 2 - x 0, x 6 - x 0⟫ = J * ⟪x 5 - x 0, x 6 - x 0⟫ + c * ⟪x 1 - x 0, x 6 - x 0⟫ + k * ⟪x 6 - x 0, x 6 - x 0⟫ := by
      rw [N.hA]; simp only [inner_add_left, real_inner_smul_left]
    have h2 : ⟪x 2, w⟫ < ⟪x 1, w⟫ ∨ ⟪x 2, w⟫ < ⟪x 5, w⟫ := by
      rcases le_total ⟪x 5 - x 0, x 6 - x 0⟫ ⟪x 1 - x 0, x 6 - x 0⟫ with h | h
      · refine .inr (T.xp 5 2 (.inl ?_))
        rw [sb, A]
        rcases le_total ⟪x 5 - x 0, x 6 - x 0⟫ 0 with h' | h'
        · linarith [mul_nonneg (sub_nonneg.2 N.J1.le) (neg_nonneg.2 h'), mul_pos N.c0 S]
        · linarith [mul_le_mul_of_nonneg_left h N.c0.le, mul_nonneg (sub_nonneg.2 lw) h']
      · refine .inl (T.xp 1 2 (.inl ?_))
        rw [sb, A]
        linarith [mul_le_mul_of_nonneg_left h N.J0.le, mul_nonneg (sub_nonneg.2 lw) S.le]
    rcases lt_or_gt_of_ne (T.x0 5 4 (by decide)) with h | h
    · rcases lt_or_gt_of_ne (T.x0 0 4 (by decide)) with h' | h'
      · exact hL (cycle5 H.hx H.s0 w0 e40 e01 e12 e25 e54 (.inl h') (.inl h10) h2 (.inr h))
      · exact hL (cycle5 H.hx H.s0 w0 e01 e12 e25 e54 e40 (.inl h10) h2 (.inr h) (.inr h'))
    · exact hL (cycle5 H.hx H.s0 w0 e54 e40 e01 e12 e25 (.inl h) (.inl (h4.resolve_left h.not_gt)) (.inl h10) h2)

/-- `045` is visible up to the foot of `1` on the line `06`, and somewhat longer. -/
theorem Label.before (W : Label x U V r) (hL : ¬ IsLocallyRupert (univ.image x)) {q : ℝ} (S : 0 < ⟪x 1 - x 0, x 6 - x 0⟫) (hq : q * ⟪x 6 - x 0, x 6 - x 0⟫ ≤ ⟪x 1 - x 0, x 6 - x 0⟫) :
    0 < ⟪U 4, q • (x 6 - x 0) - (x 1 - x 0)⟫ := by
  obtain ⟨J, c, k, i, d, f, a, b, m, r₀, N⟩ := W.num
  obtain ⟨Z, X⟩ := W.back hL S
  have e : ⟪x 5 - x 0, x 6 - x 0⟫ = a * ⟪x 4 - x 0, x 6 - x 0⟫ + b * ⟪x 1 - x 0, x 6 - x 0⟫ - m * ⟪x 6 - x 0, x 6 - x 0⟫ := by
    nth_rw 1 [N.hP]; simp only [inner_add_left, inner_sub_left (a • (x 4 - x 0) + b • (x 1 - x 0)), real_inner_smul_left]
  have n0 : 0 ≤ ⟪x 6 - x 0, x 6 - x 0⟫ := real_inner_self_nonneg
  have k1 : b * q < m := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h n0, mul_le_mul_of_nonneg_left hq N.b0.le, mul_pos (sub_pos.2 N.a1) Z]
  have g := off W.a4 6 0
  rw [view_inner]
  refine pos_of_mul_pos_right (a := b) ?_ N.b0.le
  linarith [N.m4, mul_pos (sub_pos.2 k1) (neg_pos.2 g)]

/-- The foot of `1` on the line `06` is before `6`. -/
theorem Label.upper (W : Label x U V r) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x 1 - x 0, x 6 - x 0⟫ < ⟪x 6 - x 0, x 6 - x 0⟫ := by
  by_contra! hS
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨J, c, k, i, d, f, a, b, m, r₀, N⟩ := W.num
  have n0 : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  obtain ⟨q, q0, q1⟩ := exists_between N.r1
  have rq := N.rr.trans q0
  have qn := mul_lt_mul_of_pos_right q1 n0
  obtain ⟨u0, v0, u1, v1, v4⟩ := W.hidden (W.r0.trans rq) q1
  obtain ⟨-, u2, -, -⟩ := W.visible rq.le
  have u4 := W.before hL (q := q) (by linarith) (by linarith)
  have v2 : 0 < ⟪V 2, q • (x 6 - x 0) - (x 1 - x 0)⟫ := by
    rw [view_inner, N.e2, ← sub_mul]; exact mul_pos (sub_pos.2 q0) (off' W.b2 6 0)
  obtain ⟨w, T⟩ := H.tilt (q • (x 6 - x 0) - (x 1 - x 0)) (x 4 - x 0)
  have tu2 := T.Ap 2 (.inl (u2 rq))
  have w0 : w ≠ 0 := by rintro rfl; simp at tu2
  have e52 := edge_52 H tu2 (T.An 1 (.inl u1))
  have e26 := edge_26 H (T.Bp 2 (.inl v2)) (T.Bn 1 (.inl v1))
  have e60 := edge_60 H (T.Bp 4 (.inl v4)) (T.Bn 0 (.inr ⟨v0, off W.b0 4 0⟩))
  have e05 := edge_05 H (T.Ap 4 (.inl u4)) (T.An 0 (.inl u0))
  obtain ⟨y, hy⟩ : ∃ y, y = q • (x 6 - x 0) - (x 1 - x 0) := ⟨_, rfl⟩
  have gy : ⟪x 6 - x 0, y⟫ < 0 := by rw [hy, view_inner, real_inner_comm (x 1 - x 0)]; linarith
  have yy : ⟪x 1 - x 0, y⟫ = q * ⟪x 6 - x 0, y⟫ - ⟪y, y⟫ := by
    have : ⟪y, y⟫ = q * ⟪x 6 - x 0, y⟫ - ⟪x 1 - x 0, y⟫ := by nth_rw 1 [hy]; rw [inner_sub_left (_ • _), real_inner_smul_left]
    linarith
  have y0 : 0 ≤ ⟪y, y⟫ := real_inner_self_nonneg
  have A : ⟪x 2 - x 0, y⟫ < J * ⟪x 5 - x 0, y⟫ + (1 - J) * ⟪x 6 - x 0, y⟫ := by
    rw [N.hA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, yy]
    linarith [mul_pos (sub_pos.2 N.up) (neg_pos.2 gy), mul_nonneg N.c0.le y0, mul_pos (mul_pos N.c0 (sub_pos.2 q0)) (neg_pos.2 gy)]
  have sb : ∀ i j, ⟪x i - x j, y⟫ = ⟪x i - x 0, y⟫ - ⟪x j - x 0, y⟫ := fun i j => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have h60 := T.xp 0 6 (.inl (by rw [← hy, ← neg_sub, inner_neg_left]; linarith))
  have h2 : ⟪x 2, w⟫ < ⟪x 5, w⟫ ∨ ⟪x 2, w⟫ < ⟪x 6, w⟫ := by
    rcases lt_or_ge ⟪x 2 - x 0, y⟫ ⟪x 5 - x 0, y⟫ with h | h
    · exact .inl (T.xp 5 2 (.inl (by rw [← hy, sb]; linarith)))
    · refine .inr (T.xp 6 2 (.inl ?_))
      rw [← hy, sb]
      by_contra! h'
      linarith [mul_le_mul_of_nonneg_left h N.J0.le, mul_le_mul_of_nonneg_left (show ⟪x 6 - x 0, y⟫ ≤ ⟪x 2 - x 0, y⟫ by linarith) (sub_nonneg.2 N.J1.le)]
  rcases lt_or_gt_of_ne (T.x0 5 0 (by decide)) with h | h
  · exact hL (cycle4 H.hx H.s0 w0 e05 e52 e26 e60 (.inl h) h2 (.inr h60))
  · exact hL (cycle4 H.hx H.s0 w0 e52 e26 e60 e05 h2 (.inr h60) (.inr h))

/-- The angle at the edge `06` between `1` and `5` is at least 90 degrees. -/
theorem Label.angle (W : Label x U V r) (hL : ¬ IsLocallyRupert (univ.image x)) {q : ℝ} (hq : q * ⟪x 6 - x 0, x 6 - x 0⟫ = ⟪x 1 - x 0, x 6 - x 0⟫) :
    0 < q ∧ q < 1 ∧ ⟪x 5 - x 0, x 1 - x 0⟫ ≤ q * ⟪x 5 - x 0, x 6 - x 0⟫ := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨J, c, k, i, d, f, a, b, m, r₀, N⟩ := W.num
  have n0 : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have rq : r ≤ q := le_of_mul_le_mul_right ((W.lower hL).trans_eq hq.symm) n0
  have q0 := W.r0.trans_le rq
  have q1 : q < 1 := lt_of_mul_lt_mul_right (by rw [hq, one_mul]; exact W.upper hL) n0.le
  refine ⟨q0, q1, ?_⟩
  by_contra! hP
  have S : 0 < ⟪x 1 - x 0, x 6 - x 0⟫ := by rw [← hq]; exact mul_pos q0 n0
  obtain ⟨u0, v0, u1, v1, v4⟩ := W.hidden q0 q1
  obtain ⟨u2, -, u3, v3⟩ := W.visible rq
  have u4 := W.before hL S hq.le
  obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧ 0 < ⟪U 2, x 6 - x 0⟫ + η * ⟪U 2, x 4 - x 0⟫ := by
    obtain ⟨η, η0, h⟩ := exists_pos_mul_lt W.g2 (-⟪U 2, x 4 - x 0⟫)
    exact ⟨η, η0, by linarith⟩
  obtain ⟨w, T⟩ := H.tilt (q • (x 6 - x 0) - (x 1 - x 0)) ((x 6 - x 0) + η • (x 4 - x 0))
  have tu2 := T.Ap 2 (u2.lt_or_eq.imp id fun e => ⟨e.symm, by rw [inner_add_right, real_inner_smul_right]; exact hη⟩)
  have w0 : w ≠ 0 := by rintro rfl; simp at tu2
  have e52 := edge_52 H tu2 (T.An 1 (.inl u1))
  have e60 := edge_60 H (T.Bp 4 (.inl v4)) (T.Bn 0 (.inr ⟨v0, by rw [inner_add_right, on W.b0 6 0, zero_add, real_inner_smul_right]; exact mul_neg_of_pos_of_neg η0 (off W.b0 4 0)⟩))
  have e05 := edge_05 H (T.Ap 4 (.inl u4)) (T.An 0 (.inl u0))
  obtain ⟨y, hy⟩ : ∃ y, y = q • (x 6 - x 0) - (x 1 - x 0) := ⟨_, rfl⟩
  have gy : ⟪x 6 - x 0, y⟫ = 0 := by rw [hy, view_inner, real_inner_comm (x 1 - x 0)]; linarith
  have yy : ⟪x 1 - x 0, y⟫ = -⟪y, y⟫ := by
    have : ⟪y, y⟫ = q * ⟪x 6 - x 0, y⟫ - ⟪x 1 - x 0, y⟫ := by nth_rw 1 [hy]; rw [inner_sub_left (_ • _), real_inner_smul_left]
    rw [gy] at this; linarith
  have y0 := real_inner_self_pos.2 (view_ne H q)
  rw [← hy] at y0
  have py : ⟪x 5 - x 0, y⟫ < 0 := by rw [hy, view_inner]; linarith
  have sb : ∀ i j, ⟪x i - x j, y⟫ = ⟪x i - x 0, y⟫ - ⟪x j - x 0, y⟫ := fun i j => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have A : ⟪x 2 - x 0, y⟫ = J * ⟪x 5 - x 0, y⟫ - c * ⟪y, y⟫ := by
    rw [N.hA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, yy, gy]; ring
  have B : ⟪x 3 - x 0, y⟫ = i * ⟪x 5 - x 0, y⟫ + d * ⟪y, y⟫ := by
    rw [N.hB, inner_add_left, inner_sub_left (_ • _), real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, yy, gy]; ring
  have Z := (W.back hL S).1
  have h50 := T.xp 0 5 (.inl (by rw [← hy, ← neg_sub, inner_neg_left]; linarith))
  have h06 := T.xp 6 0 (.inr ⟨by rw [← hy]; exact gy, by rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 4 - x 0)]; exact add_pos n0 (mul_pos η0 Z)⟩)
  have h26 := T.xp 6 2 (.inl (by rw [← hy, sb, gy, A]; linarith [mul_pos N.J0 (neg_pos.2 py), mul_pos N.c0 y0]))
  have h23 := T.xp 3 2 (.inl (by rw [← hy, sb, A, B]; linarith [mul_pos (sub_pos.2 N.iJ) (neg_pos.2 py), mul_pos N.c0 y0, mul_pos N.d0 y0]))
  rcases lt_or_gt_of_ne (T.B0 2) with h | h
  · have e23 : Edge x s w 2 3 := H.s2p.edge H.hx 6 H.a2 H.b2 tu2 h
    have e36 := edge_36 H (T.Bp 3 (.inl v3)) h
    rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h' | h'
    · exact hL (cycle5 H.hx H.s0 w0 e60 e05 e52 e23 e36 (.inl h06) (.inl h50) (.inr h23) (.inr h'))
    · exact hL (cycle5 H.hx H.s0 w0 e36 e60 e05 e52 e23 (.inl h') (.inl h06) (.inl h50) (.inr h23))
  · exact hL (cycle4 H.hx H.s0 w0 e60 e05 e52 (edge_26 H h (T.Bn 1 (.inl v1))) (.inl h06) (.inl h50) (.inr h26))

/-- The theorem for one solid. -/
theorem isLocallyRupert (W : Label x U V r) (W' : Label (fun i => x (σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0] t) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have hL' : ¬ IsLocallyRupert (univ.image fun i => x (σ i)) := by rw [image_σ]; exact hL
  obtain ⟨s, H⟩ := W.bip
  have n0 : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have n5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  obtain ⟨q0, q1, h⟩ := W.angle hL (div_mul_cancel₀ ⟪x 1 - x 0, x 6 - x 0⟫ n0.ne')
  have h1 : t * ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := W'.lower hL'
  obtain ⟨h2, h3⟩ : 0 < ⟪x 1 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 1 - x 0, x 5 - x 0⟫ := W'.back hL' ((mul_pos W'.r0 n5).trans_le h1)
  rw [real_inner_comm] at h2
  rw [real_inner_comm, real_inner_comm (x 5 - x 0)] at h3
  have X := pos_of_mul_pos_right (h2.trans_le h) q0.le
  linarith [mul_pos (sub_pos.2 q1) X]

theorem _root_.MinimalityExtra.bipyramidWithTwoViewsAtVertexLocally : BipyramidWithTwoViewsAtVertexLocally := by
  intro x U V r t a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o o1 o4 v r0 k2 l2 l3 k4 g2 g3 w t0 k2' l2' l3' k4' g2' g3' A
  have W : Label x U V r := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, o1, o4, r0, k2, l2, l3, k4, g2, g3⟩
  have sw : ∀ i, det3 (x 6 - x 0) (x 5 - x 0) (x i - x 0) = -o i := fun i => by simp only [o, det3]; ring
  have W' : Label (fun i => x (σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0] t :=
    ⟨rename b4 σ (by decide), rename b3 σ (by decide), rename b2 σ (by decide), rename b1 σ (by decide), rename b0 σ (by decide),
      rename a4 σ (by decide), rename a3 σ (by decide), rename a2 σ (by decide), rename a1 σ (by decide), rename a0 σ (by decide),
      by change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 4 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 3 - x 0); rw [sw, sw, neg_mul_neg]; exact o4,
      by change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0); rw [sw, sw, neg_mul_neg]; exact o1,
      t0, k2', l2', l3', k4', g2', g3'⟩
  let B := fun n : ℝ³ => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n
  have e : ∀ n : Fin 5 → ℝ³, (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) ((![n 4, n 3, n 2, n 1, n 0] : Fin 5 → ℝ³) i)) = ![B (n 4), B (n 3), B (n 2), B (n 1), B (n 0)] := fun n => by
    funext i; fin_cases i <;> rfl
  have M := W'.map A
  rw [e, e] at M
  exact isLocallyRupert (W.map A) M

/-! ### An example -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid that satisfies the hypotheses, with `r = 1 / 3` and `t = 1 / 6`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[0, 3, 0], !₂[2, 1, 1], !₂[1, -1, 3], !₂[1, -2, 1], !₂[3, 0, 0], !₂[0, 0, 3]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[0, 0, -9], !₂[3, 3, 0], !₂[4, 1, 3], !₂[5, -4, 2], !₂[0, -3, -6]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-9, 0, 0], !₂[3, 6, 6], !₂[2, 2, 3], !₂[-2, -2, 1], !₂[-6, -3, 0]]

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := by
  refine bipyramidWithTwoViewsAtVertexLocally ex exU exV (1 / 3) (1 / 6) (outer_of 0 ?_) (outer_of 9 ?_) (outer_of 12 ?_) (outer_of 15 ?_) (outer_of 0 ?_)
    (outer_of 0 ?_) (outer_of 18 ?_) (outer_of 9 ?_) (outer_of 3 ?_) (outer_of 0 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  iterate 10 simp only [exU, exV]; face ex
  all_goals simp [ex, exU, exV, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.TwoViewsAtAVertex
