module

public import MinimalityExtra.SideParallelToTwoFaces

/-!
# A side of a bipyramid that is parallel to faces at the opposite vertex

Proofs of `BipyramidWithASideParallelToOneFaceIsLocallyRupert` and `BipyramidWithTwoParallelRingSidesIsLocallyRupert`.
With `d = x 2 - x 3`:

- `near_quad`: the views next to `d` with a quadrilateral as outline, under strict or first-order signs.
- `Base.rows`: in such views `0` is at least as high as the two apexes.
- `coords`: the vectors `x 5 - M`, `x 6 - M` and `d` are a basis.
- `core`: `d` is perpendicular to the plane of `0`, `5`, `6`, and two angles at the apexes are at least right angles.
  The outline is the pentagon.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiedSides

open Minimality.TricappedViews (on off off')
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (rows outline4)
open EdgeViewOfABipyramid (Quad Quad.edges turn turn_of_edge adjoint_inner rename)
open AnglesOfABipyramid (bip_of)
open SideParallelToTwoFaces (σ eq_of lt_of)
open SectionOfABipyramid (Coords low_false high_false same_case quadrilateral)

variable {x : Fin 7 → ℝ³} {s t α β : ℝ} {U V : Fin 5 → ℝ³} {u v w y d : ℝ³}

/-! ### Small changes -/

theorem near_neg {A B : ℝ} (h : A < 0 ∨ A = 0 ∧ B < 0) : ∀ᶠ e : ℝ in 𝓝[>] 0, A + e * B < 0 :=
  ThreeLargeEntries.near_neg h

theorem near_pos {A B : ℝ} (h : 0 < A ∨ A = 0 ∧ 0 < B) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < A + e * B := by
  refine (near_neg (A := -A) (B := -B) (h.imp (fun h => by linarith) fun h => ⟨by rw [h.1, neg_zero], by linarith [h.2]⟩)).mono
    fun e h => by linarith

/-- A lower bound for all small changes holds without change. -/
theorem lim {A B : ℝ} (h : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 ≤ A + e * B) : 0 ≤ A := by
  by_contra! a
  obtain ⟨e, h1, h2⟩ := (h.and (near_neg (B := B) (.inl a))).exists
  linarith

/-- The signs of the faces next to the view `d`, to first order in the direction `y`. -/
theorem near_quad
    (h0 : 0 < ⟪U 0, d⟫ ∨ ⟪U 0, d⟫ = 0 ∧ 0 < ⟪U 0, y⟫) (h1 : 0 < ⟪U 1, d⟫ ∨ ⟪U 1, d⟫ = 0 ∧ 0 < ⟪U 1, y⟫)
    (h2 : ⟪U 2, d⟫ < 0 ∨ ⟪U 2, d⟫ = 0 ∧ ⟪U 2, y⟫ < 0) (h4 : ⟪U 4, d⟫ < 0 ∨ ⟪U 4, d⟫ = 0 ∧ ⟪U 4, y⟫ < 0)
    (k0 : 0 < ⟪V 0, d⟫ ∨ ⟪V 0, d⟫ = 0 ∧ 0 < ⟪V 0, y⟫) (k1 : 0 < ⟪V 1, d⟫ ∨ ⟪V 1, d⟫ = 0 ∧ 0 < ⟪V 1, y⟫)
    (k2 : ⟪V 2, d⟫ < 0 ∨ ⟪V 2, d⟫ = 0 ∧ ⟪V 2, y⟫ < 0) (k4 : ⟪V 4, d⟫ < 0 ∨ ⟪V 4, d⟫ = 0 ∧ ⟪V 4, y⟫ < 0) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, Quad U V (d + e • y) := by
  have E : ∀ (N : ℝ³) (e : ℝ), ⟪N, d + e • y⟫ = ⟪N, d⟫ + e * ⟪N, y⟫ := fun N e => by
    rw [inner_add_right, real_inner_smul_right]
  filter_upwards [near_pos h0, near_pos h1, near_neg h2, near_neg h4, near_pos k0, near_pos k1, near_neg k2,
    near_neg k4] with e a b c f g h i j
  exact ⟨(E _ _).symm ▸ a, (E _ _).symm ▸ b, (E _ _).symm ▸ c, (E _ _).symm ▸ f, (E _ _).symm ▸ g,
    (E _ _).symm ▸ h, (E _ _).symm ▸ i, (E _ _).symm ▸ j⟩

/-! ### The solid -/

/-- The faces, the point `M` on the side `23`, and `0` in the plane of `0`, `5`, `6`. -/
structure Base (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ) : Prop where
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
  t0 : 0 ≤ t
  t1 : t ≤ 1
  e : x 0 - (x 3 + t • (x 2 - x 3)) =
    α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3)))

theorem Base.map (W : Base x U V t α β) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Base (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) t α β := by
  have n : ∀ {s m}, IsOuterNormal x s m →
      IsOuterNormal (fun i => A (x i)) s (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) :=
    fun h i hi j => by simpa only [adjoint_inner] using h i hi j
  refine ⟨n W.a0, n W.a1, n W.a2, n W.a3, n W.a4, n W.b0, n W.b1, n W.b2, n W.b3, n W.b4, W.t0, W.t1, ?_⟩
  have := congrArg A W.e
  simpa only [map_sub, map_add, map_smul] using this

/-- The pentagon in the other direction, and the apexes exchanged. -/
theorem Base.mirror (W : Base x U V t α β) :
    Base (fun i => x (σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0] (1 - t) β α := by
  have M : x 2 + (1 - t) • (x 3 - x 2) = x 3 + t • (x 2 - x 3) := by module
  refine ⟨rename W.b4 σ (by decide), rename W.b3 σ (by decide), rename W.b2 σ (by decide),
    rename W.b1 σ (by decide), rename W.b0 σ (by decide), rename W.a4 σ (by decide),
    rename W.a3 σ (by decide), rename W.a2 σ (by decide), rename W.a1 σ (by decide),
    rename W.a0 σ (by decide), sub_nonneg.2 W.t1, sub_le_self 1 W.t0, ?_⟩
  change x 0 - (x 2 + (1 - t) • (x 3 - x 2)) =
    β • (x 6 - (x 2 + (1 - t) • (x 3 - x 2))) + α • (x 5 - (x 2 + (1 - t) • (x 3 - x 2)))
  rw [M, add_comm (β • _)]; exact W.e

theorem Base.bip (W : Base x U V t α β) : ∃ s, Bip x s 5 6 U V :=
  bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

theorem image_mirror : (univ.image fun i => x (σ i)) = univ.image x := by
  have : univ.image σ = univ := by decide
  conv_rhs => rw [← this, image_image]
  rfl

/-- A normal of a face that contains both ends of the side `23` or not: the value at `M`. -/
theorem at_M {N : ℝ³} (t : ℝ) : ⟪N, x 3 + t • (x 2 - x 3)⟫ = t * ⟪N, x 2⟫ + (1 - t) * ⟪N, x 3⟫ := by
  rw [inner_add_right, real_inner_smul_right, inner_sub_right]; ring

theorem under_M (t0 : 0 ≤ t) (t1 : t ≤ 1) {N : ℝ³} {h : ℝ} (h2 : ⟪N, x 2⟫ < h) (h3 : ⟪N, x 3⟫ < h) :
    ⟪N, x 3 + t • (x 2 - x 3)⟫ < h := by
  rw [at_M]
  rcases t0.lt_or_eq with a | a
  · linarith [mul_pos a (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 h3).le]
  · rw [← a]; simpa using h3

/-- The signs of the normals at the side `23` and at the face `015` on the vectors from `M` to the apexes. -/
structure Signs (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (p q : ℝ³) : Prop where
  u0p : 0 < ⟪U 0, p⟫
  v0q : 0 < ⟪V 0, q⟫
  u2p : ⟪U 2, p⟫ = 0
  u2q : ⟪U 2, q⟫ < 0
  v2q : ⟪V 2, q⟫ = 0
  v2p : ⟪V 2, p⟫ < 0

theorem Base.signs (W : Base x U V t α β) :
    Signs x U V (x 5 - (x 3 + t • (x 2 - x 3))) (x 6 - (x 3 + t • (x 2 - x 3))) := by
  have e : ∀ {N : ℝ³} {f : Finset (Fin 7)}, IsOuterNormal x f N → (2 : Fin 7) ∈ f → (3 : Fin 7) ∈ f →
      ⟪N, x 3 + t • (x 2 - x 3)⟫ = ⟪N, x 2⟫ := fun h h2 h3 => by
    rw [at_M, eq_of h 3 2 h3 h2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [inner_sub_right]
  · exact sub_pos.2 (under_M W.t0 W.t1 (lt_of W.a0 2 5) (lt_of W.a0 3 5))
  · exact sub_pos.2 (under_M W.t0 W.t1 (lt_of W.b0 2 6) (lt_of W.b0 3 6))
  · rw [e W.a2 (by decide) (by decide), eq_of W.a2 5 2, sub_self]
  · rw [e W.a2 (by decide) (by decide)]; exact sub_neg.2 (lt_of W.a2 6 2)
  · rw [e W.b2 (by decide) (by decide), eq_of W.b2 6 2, sub_self]
  · rw [e W.b2 (by decide) (by decide)]; exact sub_neg.2 (lt_of W.b2 5 2)

/-- The products with the point `0`. -/
theorem Base.dot (W : Base x U V t α β) (N : ℝ³) :
    ⟪N, x 0 - (x 3 + t • (x 2 - x 3))⟫ =
      α * ⟪N, x 5 - (x 3 + t • (x 2 - x 3))⟫ + β * ⟪N, x 6 - (x 3 + t • (x 2 - x 3))⟫ := by
  rw [W.e, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Both coefficients of `0` are positive. -/
theorem Base.pos (W : Base x U V t α β) : 0 < α ∧ 0 < β := by
  have S := W.signs
  have e : ∀ {N : ℝ³} {f : Finset (Fin 7)}, IsOuterNormal x f N → (2 : Fin 7) ∈ f → (3 : Fin 7) ∈ f →
      (0 : Fin 7) ∉ f → ⟪N, x 0 - (x 3 + t • (x 2 - x 3))⟫ < 0 := fun {N f} h h2 h3 h0 => by
    rw [inner_sub_right, at_M, eq_of h 3 2 h3 h2, sub_neg]
    exact (lt_of h 0 2 h0 h2).trans_eq (by ring)
  constructor
  · have k := e W.b2 (by decide) (by decide) (by decide)
    rw [W.dot, S.v2q, mul_zero, add_zero] at k
    by_contra! h
    linarith [mul_nonneg_of_nonpos_of_nonpos h S.v2p.le]
  · have k := e W.a2 (by decide) (by decide) (by decide)
    rw [W.dot, S.u2p, mul_zero, zero_add] at k
    by_contra! h
    linarith [mul_nonneg_of_nonpos_of_nonpos h S.u2q.le]

/-- If the side `23` is parallel to the face `015`, then `α + β` is larger than `1`, and the sign of the face `015`
at the other apex is that of `1 - α`. -/
theorem Base.tied (W : Base x U V t α β) (k0 : ⟪U 0, x 2 - x 3⟫ = 0) :
    1 < α + β ∧ β * ⟪U 0, x 6 - (x 3 + t • (x 2 - x 3))⟫ = (1 - α) * ⟪U 0, x 5 - (x 3 + t • (x 2 - x 3))⟫ := by
  have S := W.signs
  have M : ⟪U 0, x 3 + t • (x 2 - x 3)⟫ = ⟪U 0, x 3⟫ := by
    rw [inner_add_right, real_inner_smul_right, k0, mul_zero, add_zero]
  have a : ⟪U 0, x 0 - (x 3 + t • (x 2 - x 3))⟫ = ⟪U 0, x 5 - (x 3 + t • (x 2 - x 3))⟫ := by
    rw [inner_sub_right, inner_sub_right, eq_of W.a0 0 5]
  have q : ⟪U 0, x 6 - (x 3 + t • (x 2 - x 3))⟫ < ⟪U 0, x 0 - (x 3 + t • (x 2 - x 3))⟫ := by
    rw [inner_sub_right, inner_sub_right]; exact sub_lt_sub_right (lt_of W.a0 6 0) _
  rw [a] at q
  have E := W.dot (U 0)
  rw [a] at E
  have k : β * ⟪U 0, x 6 - (x 3 + t • (x 2 - x 3))⟫ = (1 - α) * ⟪U 0, x 5 - (x 3 + t • (x 2 - x 3))⟫ := by
    linear_combination -E
  refine ⟨?_, k⟩
  have h := mul_lt_mul_of_pos_left q W.pos.2
  rw [k] at h
  have := lt_of_mul_lt_mul_right h S.u0p.le
  linarith

/-! ### The view along the side -/

/-- `2` is on the side of the viewer of the plane of `0`, `5`, `6`, or in this plane. -/
theorem Base.side (W : Base x U V t α β) (H : Bip x s 5 6 U V)
    (N : ∀ᶠ e : ℝ in 𝓝[>] 0, Quad U V ((x 2 - x 3) + e • y)) :
    0 ≤ s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) := by
  have lim : 0 ≤ s * turn x 5 0 6 (x 2 - x 3) := by
    by_contra! a
    have c : Continuous fun e : ℝ => s * turn x 5 0 6 ((x 2 - x 3) + e • y) := by
      simp only [turn, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have b : ∀ᶠ e : ℝ in 𝓝[>] 0, s * turn x 5 0 6 ((x 2 - x 3) + e • y) < 0 := by
      refine nhdsWithin_le_nhds ((c.tendsto 0).eventually (gt_mem_nhds ?_))
      simpa using a
    obtain ⟨e, h1, h2⟩ := (N.and b).exists
    exact lt_asymm (turn_of_edge (c := 6) H.hx (H.edge_p0 h1.u0 h1.u4)) h2
  have e1 : s * turn x 5 0 6 (x 2 - x 3) =
      s * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) -
        s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) := by
    simp only [turn, det3, PiLp.sub_apply]; ring
  have e2 : s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) =
      -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)) := by
    simp only [det3, PiLp.sub_apply]; ring
  have M : (1 - t) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) +
      t * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) = 0 := by
    obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
    have E := W.e
    rw [← hM] at E
    have k : (1 - t) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) +
        t * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) =
        det3 (x 5 - x 0) (x 6 - x 0) (M - x 0) := by
      rw [hM]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e5 : x 5 - x 0 = (x 5 - M) - (x 0 - M) := by abel
    have e6 : x 6 - x 0 = (x 6 - M) - (x 0 - M) := by abel
    have e0 : M - x 0 = -(x 0 - M) := by abel
    rw [k, e5, e6, e0, E]
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [e1] at lim
  rw [e2]
  by_contra! h
  have h2 := neg_neg_iff_pos.1 h
  have h3 := h2.trans_le (sub_nonneg.1 lim)
  have k : (1 - t) * (s * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0)) +
      t * (s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)) = 0 := by linear_combination s * M
  rcases W.t1.lt_or_eq with a | a
  · linarith [mul_pos (sub_pos.2 a) h3, mul_nonneg W.t0 h2.le]
  · rw [a] at k; linarith

/-- In the views next to `x 2 - x 3`, `0` is at least as high as `5` and `6`. If `0` and an apex have the same height
in the view `x 2 - x 3`, then this is also true to first order. -/
theorem Base.rows (W : Base x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x))
    (N : ∀ᶠ e : ℝ in 𝓝[>] 0, Quad U V ((x 2 - x 3) + e • y)) :
    (0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫ ∧ (⟪x 2 - x 3, x 0 - x 5⟫ = 0 → 0 ≤ ⟪y, x 0 - x 5⟫)) ∧
    (0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫ ∧ (⟪x 2 - x 3, x 0 - x 6⟫ = 0 → 0 ≤ ⟪y, x 0 - x 6⟫)) := by
  obtain ⟨s, H⟩ := W.bip
  have R : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫ + e * ⟪y, x 0 - x 5⟫ ∧
      0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫ + e * ⟪y, x 0 - x 6⟫ := by
    refine N.mono fun e hw => ?_
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_add_left]
    obtain ⟨w, ew⟩ : ∃ w, w = (x 2 - x 3) + e • y := ⟨_, rfl⟩
    rw [← ew] at hw ⊢
    obtain ⟨e1, e2, e3, e4⟩ := hw.edges H
    have w0 : w ≠ 0 := by rintro rfl; have := hw.u0; simp at this
    have c : w ∈ closure {w | HasOutline x w ![0, 6, 2, 5] ∧ 0 ≤ det3 (x 6 - x 0) (x 2 - x 0) w *
        det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)} := by
      refine subset_closure ⟨outline4 H.hx w0 (by decide) e2 e3 e4 e1, ?_⟩
      have p : 0 < s * det3 (x 6 - x 0) (x 2 - x 0) w := by
        refine lt_of_lt_of_eq (left H.hx (by decide) e2 2 (by decide) (by decide)) ?_
        simp only [det3, Minimality.det3_expand]
      have k : 0 ≤ (det3 (x 6 - x 0) (x 2 - x 0) w * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)) *
          (s * s) := by linarith [mul_nonneg p.le (W.side H N)]
      exact nonneg_of_mul_nonneg_left k (mul_self_pos.2 H.s0)
    have R := TwoWalls.rows (r := ![0, 6, 2, 5]) hL (by decide) c
    exact ⟨R 0 (by decide) 3 (by decide) 0 5 rfl rfl, R 0 (by decide) 1 (by decide) 0 6 rfl rfl⟩
  have z : ∀ B : ℝ, (∀ᶠ e : ℝ in 𝓝[>] 0, 0 ≤ 0 + e * B) → 0 ≤ B := fun B h => by
    obtain ⟨e, h, e0⟩ := (h.and self_mem_nhdsWithin).exists
    rw [zero_add] at h
    exact nonneg_of_mul_nonneg_right h e0
  refine ⟨⟨lim (R.mono fun _ h => h.1), fun k => z _ ?_⟩, lim (R.mono fun _ h => h.2), fun k => z _ ?_⟩
  · exact (R.mono fun _ h => h.1).mono fun _ h => by rwa [k] at h
  · exact (R.mono fun _ h => h.2).mono fun _ h => by rwa [k] at h

/-! ### A basis -/

/-- The vectors from `0` to the apexes and the side `23` are a basis. -/
theorem Base.coords (W : Base x U V t α β) (ab : 1 < α + β) (z : ℝ³) :
    ∃ a b c : ℝ, z = a • (x 5 - x 0) + b • (x 6 - x 0) + c • (x 2 - x 3) := by
  have S := W.signs
  obtain ⟨s, H⟩ := W.bip
  have d0 : x 2 - x 3 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have U2d : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have V2d : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  have E := W.e
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  rw [← hM] at S E
  have li : LinearIndependent ℝ ![x 5 - x 0, x 6 - x 0, x 2 - x 3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hg
    have e5 : x 5 - x 0 = (x 5 - M) - (x 0 - M) := by abel
    have e6 : x 6 - x 0 = (x 6 - M) - (x 0 - M) := by abel
    rw [e5, e6, E] at hg
    obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
    rw [← hp, ← hq] at S hg
    have h1 := congrArg (⟪U 2, ·⟫) hg
    have h2 := congrArg (⟪V 2, ·⟫) hg
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right, S.u2p, U2d] at h1
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right, S.v2q, V2d] at h2
    have k1 : g 0 * β + g 1 * (β - 1) = 0 := by
      have : (g 0 * β + g 1 * (β - 1)) * ⟪U 2, q⟫ = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 this).resolve_right S.u2q.ne
    have k2 : g 0 * (α - 1) + g 1 * α = 0 := by
      have : (g 0 * (α - 1) + g 1 * α) * ⟪V 2, p⟫ = 0 := by linear_combination -h2
      exact (mul_eq_zero.1 this).resolve_right S.v2p.ne
    have g0 : g 0 = 0 := by
      have : g 0 * (α + β - 1) = 0 := by linear_combination α * k1 - (β - 1) * k2
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have g1 : g 1 = 0 := by
      have : g 1 * (α + β - 1) = 0 := by linear_combination β * k2 - (α - 1) * k1
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [g0, g1] at hg
    simp only [zero_smul, zero_add] at hg
    have g2 := (smul_eq_zero.1 hg).resolve_right d0
    intro i; fin_cases i
    exacts [g0, g1, g2]
  have b := (basisOfLinearIndependentOfCardEqFinrank li (by simp)).sum_repr z
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at b
  exact ⟨_, _, _, b.symm⟩

/-! ### The view in the plane -/

/-- If `x 2 - x 3` is perpendicular to the plane of `0`, `5`, `6`, the sides `01` and `40` point to the two sides of
this plane, and the two angles at the apexes are at least right angles, then the solid is locally Rupert. -/
theorem core (W : Base x U V t α β) (za : ⟪x 2 - x 3, x 0 - (x 3 + t • (x 2 - x 3))⟫ = 0)
    (zp : ⟪x 2 - x 3, x 5 - (x 3 + t • (x 2 - x 3))⟫ = 0) (zq : ⟪x 2 - x 3, x 6 - (x 3 + t • (x 2 - x 3))⟫ = 0)
    (P : ⟪x 5 - (x 3 + t • (x 2 - x 3)), x 5 - (x 3 + t • (x 2 - x 3))⟫ ≤
      ⟪x 0 - (x 3 + t • (x 2 - x 3)), x 5 - (x 3 + t • (x 2 - x 3))⟫)
    (Q : ⟪x 6 - (x 3 + t • (x 2 - x 3)), x 6 - (x 3 + t • (x 2 - x 3))⟫ ≤
      ⟪x 0 - (x 3 + t • (x 2 - x 3)), x 6 - (x 3 + t • (x 2 - x 3))⟫)
    (h1 : 0 < ⟪x 2 - x 3, x 1 - x 0⟫) (h4 : ⟪x 2 - x 3, x 4 - x 0⟫ < 0) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  have t0 := W.t0
  have t1 := W.t1
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  rw [← hM] at za zp zq P Q
  have vM : ∀ m y : ℝ³, ⟪m, y - M⟫ = t * ⟪m, y - x 2⟫ + (1 - t) * ⟪m, y - x 3⟫ := fun m y => by
    rw [hM, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]; congr 1; module
  have nM : ⟪x 2 - x 3, M - x 0⟫ = 0 := by
    rw [← neg_sub (x 0), inner_neg_right, za, neg_zero]
  have nm : ∀ y, ⟪x 2 - x 3, y - x 0⟫ = 0 → ⟪x 2 - x 3, y - M⟫ = 0 := fun y h => by
    rw [← sub_sub_sub_cancel_right y M (x 0), inner_sub_right, h, nM, sub_zero]
  have pos : ∀ {m y : ℝ³}, 0 < ⟪m, y - x 2⟫ → 0 < ⟪m, y - x 3⟫ → 0 < ⟪m, y - M⟫ := fun {m y} a b => by
    rw [vM]
    rcases t0.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h a) (mul_nonneg (sub_nonneg.2 t1) b.le)
    · rw [← h]; simpa using b
  have nneg : ∀ {m y : ℝ³}, 0 ≤ ⟪m, y - x 2⟫ → 0 ≤ ⟪m, y - x 3⟫ → 0 ≤ ⟪m, y - M⟫ := fun {m y} a b => by
    rw [vM]; exact add_nonneg (mul_nonneg t0 a) (mul_nonneg (sub_nonneg.2 t1) b)
  have eq2 : ∀ {m y : ℝ³}, ⟪m, x 2 - x 3⟫ = 0 → ⟪m, y - M⟫ = ⟪m, y - x 2⟫ := fun {m y} a => by
    rw [hM, sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right, a, mul_zero, sub_zero,
      inner_sub_right, inner_sub_right]
    rw [inner_sub_right] at a
    linarith
  -- the point `K` where the line from `1` to `4` crosses the plane
  obtain ⟨a, b, a0, b0, ab, abn⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * ⟪x 2 - x 3, x 1 - x 0⟫ + b * ⟪x 2 - x 3, x 4 - x 0⟫ = 0 := by
    have d : 0 < ⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫ := by linarith
    exact ⟨-⟪x 2 - x 3, x 4 - x 0⟫ / (⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫), ⟪x 2 - x 3, x 1 - x 0⟫ / (⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫), div_pos (by linarith) d, div_pos h1 d,
      by field_simp; ring, by field_simp; ring⟩
  obtain ⟨K, hK⟩ : ∃ K, K = a • x 1 + b • x 4 := ⟨_, rfl⟩
  have vK : ∀ m y : ℝ³, ⟪m, K - y⟫ = a * ⟪m, x 1 - y⟫ + b * ⟪m, x 4 - y⟫ := fun m y => by
    rw [hK, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]; congr 1
    have : y = a • y + b • y := by rw [← add_smul, ab, one_smul]
    nth_rw 1 [this]; module
  have neg : ∀ {m y : ℝ³}, ⟪m, x 1 - y⟫ ≤ 0 → ⟪m, x 4 - y⟫ ≤ 0 → ⟪m, x 1 - y⟫ < 0 ∨ ⟪m, x 4 - y⟫ < 0 → ⟪m, K - y⟫ < 0 := fun {m y} h h' h'' => by
    rw [vK]
    rcases h'' with k | k
    · linarith [mul_neg_of_pos_of_neg a0 k, mul_nonneg b0.le (neg_nonneg.2 h')]
    · linarith [mul_neg_of_pos_of_neg b0 k, mul_nonneg a0.le (neg_nonneg.2 h)]
  have s0 : ∀ {m y : ℝ³}, ⟪m, y - M⟫ = ⟪m, y - x 0⟫ + ⟪m, x 0 - M⟫ := fun {m y} => by rw [← inner_add_right, sub_add_sub_cancel]
  have p5 : ⟪x 2 - x 3, x 5 - x 0⟫ = 0 := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 0) M, inner_sub_right, zp, za, sub_zero]
  have p6 : ⟪x 2 - x 3, x 6 - x 0⟫ = 0 := by
    rw [← sub_sub_sub_cancel_right (x 6) (x 0) M, inner_sub_right, zq, za, sub_zero]
  obtain ⟨lam, mu, α', β', C, eq, ek, dp⟩ := quadrilateral (n := x 2 - x 3) (d := x 0 - M) (p := x 5 - M) (q := x 6 - M) (k := K - M) (F := U 2) (G := V 2) (F' := U 0) (G' := V 0)
    (sub_ne_zero.2 (H.hx.ne (by decide))) za zp zq (nm _ (by rw [vK]; exact abn))
    (on W.a2 2 3) ((eq2 (on W.a2 2 3)).trans (on W.a2 5 2)) (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (off W.a2 0 2)) (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (off W.a2 6 2))
    (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (neg (off W.a2 1 2).le (off W.a2 4 2).le (.inl (off W.a2 1 2))))
    ((eq2 (on W.b2 2 3)).trans (on W.b2 6 2)) (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (off W.b2 0 2)) (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (off W.b2 5 2))
    (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (neg (off W.b2 1 2).le (off W.b2 4 2).le (.inl (off W.b2 1 2))))
    (pos (off' W.a0 0 2) (off' W.a0 0 3)) (by rw [s0, on W.a0 5 0, zero_add]) (by rw [s0]; linarith [off W.a0 6 0]) (by rw [s0]; linarith [neg (on W.a0 1 0).le (off W.a0 4 0).le (.inr (off W.a0 4 0))])
    (pos (off' W.b0 0 2) (off' W.b0 0 3)) (by rw [s0, on W.b0 6 0, zero_add]) (by rw [s0]; linarith [neg (on W.b0 1 0).le (off W.b0 4 0).le (.inr (off W.b0 4 0))])
  rw [eq] at Q
  have p0 : x 5 - M ≠ 0 := fun h => by
    have := pos (off' W.a0 5 2) (off' W.a0 5 3)
    rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  -- the ring views
  have view : ∀ r ∈ Set.Ioo (max 0 (mu - 1)) (min lam mu), (∀ i, 0 < ⟪U i, lam • (x 5 - M) - r • (x 0 - M)⟫ ∧ ⟪V i, lam • (x 5 - M) - r • (x 0 - M)⟫ < 0) := by
    rintro r ⟨r1, r2⟩ i
    obtain ⟨r3, r4⟩ := max_lt_iff.1 r1
    obtain ⟨r5, r6⟩ := lt_min_iff.1 r2
    have e1 : lam • (x 5 - M) - r • (x 0 - M) = r • (x 5 - x 0) + (lam - r) • (x 5 - M) := by module
    have e2 : lam • (x 5 - M) - r • (x 0 - M) = -((mu - r) • (x 6 - x 0) + (1 - mu + r) • (x 6 - M)) := by
      have : x 6 - x 0 = (mu • (x 0 - M) - lam • (x 5 - M)) - (x 0 - M) := by rw [← eq]; abel
      rw [this, eq]; module
    constructor
    · rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have c1 : 0 < lam - r := by linarith
      fin_cases i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg r3.le (on W.a0 5 0).ge) (mul_pos c1 (pos (off' W.a0 5 2) (off' W.a0 5 3)))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a1 5 0)) (mul_nonneg c1.le (nneg (on W.a1 5 2).ge (off' W.a1 5 3).le))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a2 5 0)) (mul_nonneg c1.le (nneg (on W.a2 5 2).ge (on W.a2 5 3).ge))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a3 5 0)) (mul_nonneg c1.le (nneg (off' W.a3 5 2).le (on W.a3 5 3).ge))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg r3.le (on W.a4 5 0).ge) (mul_pos c1 (pos (off' W.a4 5 2) (off' W.a4 5 3)))
    · rw [e2, inner_neg_right, neg_lt_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have c1 : 0 < mu - r := by linarith
      have c2 : 0 < 1 - mu + r := by linarith
      fin_cases i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg c1.le (on W.b0 6 0).ge) (mul_pos c2 (pos (off' W.b0 6 2) (off' W.b0 6 3)))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b1 6 0)) (mul_nonneg c2.le (nneg (on W.b1 6 2).ge (off' W.b1 6 3).le))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b2 6 0)) (mul_nonneg c2.le (nneg (on W.b2 6 2).ge (on W.b2 6 3).ge))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b3 6 0)) (mul_nonneg c2.le (nneg (off' W.b3 6 2).le (on W.b3 6 3).ge))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg c1.le (on W.b4 6 0).ge) (mul_pos c2 (pos (off' W.b4 6 2) (off' W.b4 6 3)))
  have flat : ∀ r : ℝ, ⟪x 2 - x 3, lam • (x 5 - M) - r • (x 0 - M)⟫ = 0 := fun r => by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, zp, za, mul_zero, mul_zero, sub_zero]
  -- the heights of `K`
  have k0 : ∀ u : ℝ³, ⟪u, K - M⟫ - ⟪u, x 0 - M⟫ = a * (⟪x 1, u⟫ - ⟪x 0, u⟫) + b * (⟪x 4, u⟫ - ⟪x 0, u⟫) := fun u => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right, vK, inner_sub_right, inner_sub_right]; simp only [real_inner_comm]
  have k2 : ∀ u : ℝ³, ⟪x 2 - x 3, u⟫ = 0 → ⟪u, K - M⟫ = a * (⟪x 1, u⟫ - ⟪x 2, u⟫) + b * (⟪x 4, u⟫ - ⟪x 2, u⟫) := fun u h => by
    rw [eq2 (by rw [real_inner_comm]; exact h), vK, inner_sub_right, inner_sub_right]; simp only [real_inner_comm]
  rcases same_case H hL isPreconnected_Ioo (f := fun r => lam • (x 5 - M) - r • (x 0 - M)) (by fun_prop) view (fun r _ => flat r) with h | h
  · refine low_false C dp p0 P Q fun r r1 r2 r3 r4 => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h r ⟨max_lt r1 r2, lt_min r3 r4⟩
    rw [← ek]
    constructor
    · rw [k2 _ (flat r)]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c3), mul_nonneg b0.le (sub_nonneg.2 c4)]
    · rw [← sub_nonpos, k0]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c1), mul_nonneg b0.le (sub_nonneg.2 c2)]
  · refine high_false C dp p0 P Q fun r r1 r2 r3 r4 => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h r ⟨max_lt r1 r2, lt_min r3 r4⟩
    rw [← ek]
    constructor
    · rw [k2 _ (flat r)]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c3), mul_nonneg b0.le (sub_nonneg.2 c4)]
    · rw [← sub_nonneg, k0]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c1), mul_nonneg b0.le (sub_nonneg.2 c2)]

/-! ### One face parallel to the side -/

/-- The views next to `x 2 - x 3` in the direction from `M` to `5`, a little to `6`. -/
theorem Base.one_views (W : Base x U V t α β) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ e : ℝ in 𝓝[>] 0, Quad U V ((x 2 - x 3) +
      e • ((x 5 - (x 3 + t • (x 2 - x 3))) + η • (x 6 - (x 3 + t • (x 2 - x 3))))) := by
  have S := W.signs
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  rw [← hp, ← hq] at S ⊢
  have E : ∀ (N : ℝ³) (η : ℝ), ⟪N, p + η • q⟫ = ⟪N, p⟫ + η * ⟪N, q⟫ := fun N η => by
    rw [inner_add_right, real_inner_smul_right]
  filter_upwards [self_mem_nhdsWithin, near_pos (B := ⟪U 0, q⟫) (.inl S.u0p)] with η η0 h0
  have η0' : 0 < η := η0
  refine near_quad (.inr ⟨k0, by rw [E]; exact h0⟩) (.inl (off' W.a1 2 3))
    (.inr ⟨on W.a2 2 3, ?_⟩) (.inl k4) (.inl l0) (.inl (off' W.b1 2 3)) (.inr ⟨on W.b2 2 3, ?_⟩) (.inl l4)
  · rw [E, S.u2p, zero_add]; exact mul_neg_of_pos_of_neg η0' S.u2q
  · rw [E, S.v2q, mul_zero, add_zero]; exact S.v2p

/-- The same views in the mirrored solid. Here `1 < α` is used. -/
theorem Base.one_views' (W : Base x U V t α β) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) (α1 : 1 < α) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ e : ℝ in 𝓝[>] 0, Quad ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0]
      ((x 3 - x 2) + e • ((x 6 - (x 3 + t • (x 2 - x 3))) + η • (x 5 - (x 3 + t • (x 2 - x 3))))) := by
  have S := W.signs
  have T := (W.tied k0).2
  have β0 := W.pos.2
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  rw [← hp, ← hq] at S T ⊢
  have U0q : ⟪U 0, q⟫ < 0 := by
    by_contra! h
    linarith [mul_nonneg β0.le h, mul_neg_of_neg_of_pos (sub_neg.2 α1) S.u0p]
  have E : ∀ (N : ℝ³) (η : ℝ), ⟪N, q + η • p⟫ = ⟪N, q⟫ + η * ⟪N, p⟫ := fun N η => by
    rw [inner_add_right, real_inner_smul_right]
  have n : ∀ N : ℝ³, ⟪N, x 3 - x 2⟫ = -⟪N, x 2 - x 3⟫ := fun N => by rw [← neg_sub, inner_neg_right]
  filter_upwards [self_mem_nhdsWithin, near_neg (B := ⟪U 0, p⟫) (.inl U0q)] with η η0 h0
  have η0' : 0 < η := η0
  refine near_quad (d := x 3 - x 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change 0 < ⟪V 4, x 3 - x 2⟫ ∨ _; exact .inl (by rw [n]; linarith)
  · change 0 < ⟪V 3, x 3 - x 2⟫ ∨ _; exact .inl (off' W.b3 3 2)
  · change _ ∨ ⟪V 2, x 3 - x 2⟫ = 0 ∧ ⟪V 2, q + η • p⟫ < 0
    exact .inr ⟨on W.b2 3 2, by rw [E, S.v2q, zero_add]; exact mul_neg_of_pos_of_neg η0' S.v2p⟩
  · change ⟪V 0, x 3 - x 2⟫ < 0 ∨ _; exact .inl (by rw [n]; linarith)
  · change 0 < ⟪U 4, x 3 - x 2⟫ ∨ _; exact .inl (by rw [n]; linarith)
  · change 0 < ⟪U 3, x 3 - x 2⟫ ∨ _; exact .inl (off' W.a3 3 2)
  · change _ ∨ ⟪U 2, x 3 - x 2⟫ = 0 ∧ ⟪U 2, q + η • p⟫ < 0
    exact .inr ⟨on W.a2 3 2, by rw [E, S.u2p, mul_zero, add_zero]; exact S.u2q⟩
  · change _ ∨ ⟪U 0, x 3 - x 2⟫ = 0 ∧ ⟪U 0, q + η • p⟫ < 0
    exact .inr ⟨by rw [n, k0, neg_zero], by rw [E]; exact h0⟩

theorem Base.one (W : Base x U V t α β) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) (α1 : 1 < α) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have hL' : ¬ IsLocallyRupert (univ.image fun i => x (σ i)) := by rw [image_mirror]; exact hL
  have N := W.one_views k0 l0 k4 l4
  have N' := W.one_views' k0 l0 k4 l4 α1
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have M' : x 2 + (1 - t) • (x 3 - x 2) = M := by rw [hM]; module
  rw [← hM] at N N'
  have R : ∀ᶠ η : ℝ in 𝓝[>] 0, _ := N.mono fun η h => W.rows hL h
  have R' : ∀ᶠ η : ℝ in 𝓝[>] 0, _ := N'.mono fun η h => W.mirror.rows (y := (x 6 - M) + η • (x 5 - M)) hL' h
  have n : ∀ y : ℝ³, ⟪x 3 - x 2, y⟫ = -⟪x 2 - x 3, y⟫ := fun y => by rw [← neg_sub, inner_neg_left]
  change ∀ᶠ η : ℝ in 𝓝[>] 0,
    (0 ≤ ⟪x 3 - x 2, x 0 - x 6⟫ ∧ (⟪x 3 - x 2, x 0 - x 6⟫ = 0 → 0 ≤ ⟪(x 6 - M) + η • (x 5 - M), x 0 - x 6⟫)) ∧
    (0 ≤ ⟪x 3 - x 2, x 0 - x 5⟫ ∧ (⟪x 3 - x 2, x 0 - x 5⟫ = 0 → 0 ≤ ⟪(x 6 - M) + η • (x 5 - M), x 0 - x 5⟫)) at R'
  obtain ⟨η, h, h'⟩ := (R.and R').exists
  have z5 : ⟪x 2 - x 3, x 0 - x 5⟫ = 0 := by
    have := h'.2.1
    rw [n] at this
    linarith [h.1.1]
  have z6 : ⟪x 2 - x 3, x 0 - x 6⟫ = 0 := by
    have := h'.1.1
    rw [n] at this
    linarith [h.2.1]
  -- the angles at the apexes
  have P5 : 0 ≤ ⟪x 5 - M, x 0 - x 5⟫ := by
    refine lim (B := ⟪x 6 - M, x 0 - x 5⟫) (R.mono fun η h => ?_)
    have := h.1.2 z5
    rwa [inner_add_left, real_inner_smul_left] at this
  have P6 : 0 ≤ ⟪x 6 - M, x 0 - x 6⟫ := by
    refine lim (B := ⟪x 5 - M, x 0 - x 6⟫) (R'.mono fun η h => ?_)
    have := h.1.2 (by rw [n, z6, neg_zero])
    rwa [inner_add_left, real_inner_smul_left] at this
  -- the side is perpendicular to the plane
  have k : ∀ y : ℝ³, ⟪x 2 - x 3, y - M⟫ = ⟪x 2 - x 3, x 0 - M⟫ - ⟪x 2 - x 3, x 0 - y⟫ := fun y => by
    rw [← inner_sub_right]; congr 1; abel
  have za : ⟪x 2 - x 3, x 0 - M⟫ = 0 := by
    have E := W.dot (x 2 - x 3)
    rw [← hM] at E
    rw [k (x 5), k (x 6), z5, z6, sub_zero] at E
    have F : (α + β - 1) * ⟪x 2 - x 3, x 0 - M⟫ = 0 := by linear_combination -E
    exact (mul_eq_zero.1 F).resolve_left (by linarith [(W.tied k0).1])
  have zp : ⟪x 2 - x 3, x 5 - M⟫ = 0 := by rw [k, za, z5, sub_zero]
  have zq : ⟪x 2 - x 3, x 6 - M⟫ = 0 := by rw [k, za, z6, sub_zero]
  have e05 : x 0 - x 5 = (x 0 - M) - (x 5 - M) := by abel
  have e06 : x 0 - x 6 = (x 0 - M) - (x 6 - M) := by abel
  rw [e05, inner_sub_right, real_inner_comm (x 0 - M) (x 5 - M)] at P5
  rw [e06, inner_sub_right, real_inner_comm (x 0 - M) (x 6 - M)] at P6
  -- the sides `01` and `40`
  obtain ⟨s, H⟩ := W.bip
  have dd : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have d5 : ⟪x 2 - x 3, x 5 - x 0⟫ = 0 := by rw [← neg_sub (x 0), inner_neg_right, z5, neg_zero]
  have d6 : ⟪x 2 - x 3, x 6 - x 0⟫ = 0 := by rw [← neg_sub (x 0), inner_neg_right, z6, neg_zero]
  have U0q : ⟪U 0, x 6 - x 0⟫ < 0 := off W.a0 6 0
  have U4q : ⟪U 4, x 6 - x 0⟫ < 0 := off W.a4 6 0
  have U0d : ⟪U 0, x 2 - x 3⟫ = 0 := k0
  have val : ∀ (m : ℝ³) (a b c : ℝ), ⟪m, a • (x 5 - x 0) + b • (x 6 - x 0) + c • (x 2 - x 3)⟫ =
      a * ⟪m, x 5 - x 0⟫ + b * ⟪m, x 6 - x 0⟫ + c * ⟪m, x 2 - x 3⟫ := fun m a b c => by
    simp only [inner_add_right, real_inner_smul_right]
  have h1 : 0 < ⟪x 2 - x 3, x 1 - x 0⟫ := by
    obtain ⟨a, b, c, e⟩ := W.coords (W.tied k0).1 (x 1 - x 0)
    have v0 := val (U 0) a b c
    have v4 := val (U 4) a b c
    rw [← e, on W.a0 1 0, on W.a0 5 0, U0d] at v0
    rw [← e, on W.a4 5 0] at v4
    have b0 : b = 0 := (mul_eq_zero.1 (show b * ⟪U 0, x 6 - x 0⟫ = 0 by linarith)).resolve_right U0q.ne
    rw [b0] at v4 e
    have c0 : 0 < c := by
      by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos h k4.le, show ⟪U 4, x 1 - x 0⟫ < 0 from off W.a4 1 0]
    rw [e, val, d5, d6]
    linarith [mul_pos c0 dd]
  have h4 : ⟪x 2 - x 3, x 4 - x 0⟫ < 0 := by
    obtain ⟨a, b, c, e⟩ := W.coords (W.tied k0).1 (x 4 - x 0)
    have v0 := val (U 0) a b c
    have v4 := val (U 4) a b c
    rw [← e, on W.a0 5 0, U0d] at v0
    rw [← e, on W.a4 4 0, on W.a4 5 0] at v4
    have b0 : 0 < b := by
      by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos h U0q.le, show ⟪U 0, x 4 - x 0⟫ < 0 from off W.a0 4 0]
    have c0 : c < 0 := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg b0 U4q, mul_nonpos_of_nonneg_of_nonpos h k4.le]
    rw [e, val, d5, d6]
    linarith [mul_neg_of_neg_of_pos c0 dd]
  refine hL (core W (t := t) ?_ ?_ ?_ ?_ ?_ h1 h4) <;> rw [← hM]
  exacts [za, zp, zq, by linarith, by linarith]

/-! ### Two faces parallel to the side -/

theorem Base.two (W : Base x U V t α β) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : ⟪V 0, x 2 - x 3⟫ = 0) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) (tp : 0 < t) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have S := W.signs
  have ab := (W.tied k0).1
  have α0 := W.pos.1
  have β0 := W.pos.2
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  rw [← hM] at S
  obtain ⟨d, hd⟩ : ∃ d, d = x 2 - x 3 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = x 0 - M := ⟨_, rfl⟩
  have U0a : ⟪U 0, a⟫ = ⟪U 0, x 5 - M⟫ := by rw [ha, inner_sub_right, inner_sub_right, eq_of W.a0 0 5]
  have V0a : ⟪V 0, a⟫ = ⟪V 0, x 6 - M⟫ := by rw [ha, inner_sub_right, inner_sub_right, eq_of W.b0 0 6]
  have E : ∀ N : ℝ³, ⟪N, a⟫ = α * ⟪N, x 5 - M⟫ + β * ⟪N, x 6 - M⟫ := fun N => by
    rw [ha, hM]; exact W.dot N
  have U2a : ⟪U 2, a⟫ < 0 := by rw [E, S.u2p, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg β0 S.u2q
  have V2a : ⟪V 2, a⟫ < 0 := by rw [E, S.v2q, mul_zero, add_zero]; exact mul_neg_of_pos_of_neg α0 S.v2p
  -- the first quadrilateral
  have N : ∀ᶠ e : ℝ in 𝓝[>] 0, Quad U V ((x 2 - x 3) + e • a) :=
    near_quad (.inr ⟨k0, by rw [U0a]; exact S.u0p⟩) (.inl (off' W.a1 2 3)) (.inr ⟨on W.a2 2 3, U2a⟩) (.inl k4)
      (.inr ⟨l0, by rw [V0a]; exact S.v0q⟩) (.inl (off' W.b1 2 3)) (.inr ⟨on W.b2 2 3, V2a⟩) (.inl l4)
  have R := W.rows hL N
  have A5 : 0 ≤ ⟪d, x 0 - x 5⟫ := by rw [hd]; exact R.1.1
  have A6 : 0 ≤ ⟪d, x 0 - x 6⟫ := by rw [hd]; exact R.2.1
  -- the side `01` is parallel to the side `23`
  obtain ⟨s, H⟩ := W.bip
  have dd : 0 < ⟪d, d⟫ := by rw [hd]; exact real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  obtain ⟨c, c0, ec⟩ : ∃ c : ℝ, 0 < c ∧ x 1 - x 0 = c • d := by
    obtain ⟨g, h, c, e⟩ := W.coords ab (x 1 - x 0)
    have val : ∀ m : ℝ³, ⟪m, x 1 - x 0⟫ =
        g * ⟪m, x 5 - x 0⟫ + h * ⟪m, x 6 - x 0⟫ + c * ⟪m, x 2 - x 3⟫ := fun m => by
      nth_rw 1 [e]; simp only [inner_add_right, real_inner_smul_right]
    have v0 := val (U 0)
    have w0 := val (V 0)
    have v4 := val (U 4)
    rw [on W.a0 1 0, on W.a0 5 0, k0] at v0
    rw [on W.b0 1 0, on W.b0 6 0, l0] at w0
    rw [on W.a4 5 0] at v4
    have h0 : h = 0 := (mul_eq_zero.1 (show h * ⟪U 0, x 6 - x 0⟫ = 0 by linarith)).resolve_right
      (show ⟪U 0, x 6 - x 0⟫ < 0 from off W.a0 6 0).ne
    have g0 : g = 0 := (mul_eq_zero.1 (show g * ⟪V 0, x 5 - x 0⟫ = 0 by linarith)).resolve_right
      (show ⟪V 0, x 5 - x 0⟫ < 0 from off W.b0 5 0).ne
    refine ⟨c, ?_, by rw [e, g0, h0, hd]; simp⟩
    rw [h0] at v4
    by_contra! n
    linarith [mul_nonneg_of_nonpos_of_nonpos n k4.le, show ⟪U 4, x 1 - x 0⟫ < 0 from off W.a4 1 0]
  have high : 0 < ⟪d, x 1 - x 6⟫ := by
    have e : x 1 - x 6 = (x 1 - x 0) + (x 0 - x 6) := by abel
    rw [e, inner_add_right, ec, real_inner_smul_right]
    linarith [mul_pos c0 dd]
  -- the second quadrilateral, in the numbering that starts at `1`, with the apexes exchanged
  let r : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 6, 5]
  have rimg : (univ.image fun i => x (r i)) = univ.image x := by
    have : univ.image r = univ := by decide
    conv_rhs => rw [← this, image_image]
    rfl
  have hL' : ¬ IsLocallyRupert (univ.image fun i => x (r i)) := by rw [rimg]; exact hL
  obtain ⟨s', H'⟩ : ∃ s', Bip (fun i => x (r i)) s' 5 6 ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0] :=
    bip_of (rename W.b1 r (by decide)) (rename W.b2 r (by decide)) (rename W.b3 r (by decide))
      (rename W.b4 r (by decide)) (rename W.b0 r (by decide)) (rename W.a1 r (by decide))
      (rename W.a2 r (by decide)) (rename W.a3 r (by decide)) (rename W.a4 r (by decide))
      (rename W.a0 r (by decide))
  have n : ∀ m : ℝ³, ⟪m, -a⟫ = -⟪m, a⟫ := fun m => inner_neg_right m a
  have N' : ∀ᶠ e : ℝ in 𝓝[>] 0, Quad ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0] (d + e • -a) := by
    refine near_quad ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hd]
    · change 0 < ⟪V 1, x 2 - x 3⟫ ∨ _; exact .inl (off' W.b1 2 3)
    · change _ ∨ ⟪V 2, x 2 - x 3⟫ = 0 ∧ 0 < ⟪V 2, -a⟫
      exact .inr ⟨on W.b2 2 3, by rw [n]; linarith⟩
    · change ⟪V 3, x 2 - x 3⟫ < 0 ∨ _; exact .inl (off W.b3 2 3)
    · change _ ∨ ⟪V 0, x 2 - x 3⟫ = 0 ∧ ⟪V 0, -a⟫ < 0
      exact .inr ⟨l0, by rw [n, V0a]; linarith [S.v0q]⟩
    · change 0 < ⟪U 1, x 2 - x 3⟫ ∨ _; exact .inl (off' W.a1 2 3)
    · change _ ∨ ⟪U 2, x 2 - x 3⟫ = 0 ∧ 0 < ⟪U 2, -a⟫
      exact .inr ⟨on W.a2 2 3, by rw [n]; linarith⟩
    · change ⟪U 3, x 2 - x 3⟫ < 0 ∨ _; exact .inl (off W.a3 2 3)
    · change _ ∨ ⟪U 0, x 2 - x 3⟫ = 0 ∧ ⟪U 0, -a⟫ < 0
      exact .inr ⟨k0, by rw [n, U0a]; linarith [S.u0p]⟩
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < ⟪d, x 1 - x 6⟫ + e * ⟪-a, x 1 - x 6⟫ := near_pos (.inl high)
  have R' : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 ≤ ⟪d, x 3 - x 5⟫ + e * ⟪-a, x 3 - x 5⟫ ∧
      0 ≤ ⟪d, x 3 - x 6⟫ + e * ⟪-a, x 3 - x 6⟫ := by
    refine (N'.and pos).mono fun e ⟨hw, hi⟩ => ?_
    rw [← real_inner_smul_left, ← inner_add_left] at hi
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_add_left]
    obtain ⟨w, ew⟩ : ∃ w, w = d + e • -a := ⟨_, rfl⟩
    rw [← ew] at hw hi ⊢
    obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = fun i => x (r i) := ⟨_, rfl⟩
    rw [← hy] at H' hL'
    obtain ⟨e1, e2, e3, e4⟩ := hw.edges H'
    have w0 : w ≠ 0 := by rintro rfl; have := hw.u0; simp at this
    have p1 : 0 < s' * det3 (y 6 - y 0) (y 2 - y 0) w := by
      refine lt_of_lt_of_eq (left H'.hx (by decide) e2 2 (by decide) (by decide)) ?_
      simp only [det3, Minimality.det3_expand]
    have p2 : 0 < s' * det3 (y 2 - y 6) (y 5 - y 6) w := by
      refine lt_of_lt_of_eq (left H'.hx (by decide) e3 5 (by decide) (by decide)) ?_
      simp only [det3, Minimality.det3_expand]
    have opp : det3 (y 5 - y 6) (y 2 - y 6) (y 0 - y 6) = -det3 (y 2 - y 0) (y 6 - y 0) (y 5 - y 0) := by
      simp only [det3, PiLp.sub_apply]; ring
    by_cases c : 0 ≤ det3 (y 6 - y 0) (y 2 - y 0) w * det3 (y 2 - y 0) (y 6 - y 0) (y 5 - y 0)
    · have k : w ∈ closure {w | HasOutline y w ![0, 6, 2, 5] ∧ 0 ≤ det3 (y 6 - y 0) (y 2 - y 0) w *
          det3 (y 2 - y 0) (y 6 - y 0) (y 5 - y 0)} :=
        subset_closure ⟨outline4 H'.hx w0 (by decide) e2 e3 e4 e1, c⟩
      have R := TwoWalls.rows (r := ![0, 6, 2, 5]) hL' (by decide) k
      have q1 := R 2 (by decide) 3 (by decide) 2 5 rfl rfl
      have q2 := R 2 (by decide) 1 (by decide) 2 6 rfl rfl
      rw [hy] at q1 q2
      exact ⟨q2, q1⟩
    · have c' : 0 ≤ det3 (y 2 - y 6) (y 5 - y 6) w * det3 (y 5 - y 6) (y 2 - y 6) (y 0 - y 6) := by
        rw [opp, mul_neg, neg_nonneg]
        have m := mul_neg_of_pos_of_neg (mul_pos p1 p2) (not_le.1 c)
        have m' : (det3 (y 2 - y 6) (y 5 - y 6) w * det3 (y 2 - y 0) (y 6 - y 0) (y 5 - y 0)) *
            ((det3 (y 6 - y 0) (y 2 - y 0) w) ^ 2 * s' ^ 2) ≤ 0 := by linarith
        refine nonpos_of_mul_nonpos_left m' (mul_pos (sq_pos_of_ne_zero fun h => ?_) (sq_pos_of_ne_zero H'.s0))
        rw [h, mul_zero] at p1
        exact lt_irrefl _ p1
      have k : w ∈ closure {w | HasOutline y w ![6, 2, 5, 0] ∧ 0 ≤ det3 (y 2 - y 6) (y 5 - y 6) w *
          det3 (y 5 - y 6) (y 2 - y 6) (y 0 - y 6)} :=
        subset_closure ⟨outline4 H'.hx w0 (by decide) e3 e4 e1 e2, c'⟩
      have R := TwoWalls.rows (r := ![6, 2, 5, 0]) hL' (by decide) k
      have q := R 2 (by decide) 3 (by decide) 5 0 rfl rfl
      rw [hy] at q
      change 0 ≤ ⟪w, x 6 - x 1⟫ at q
      rw [← neg_sub, inner_neg_right] at q
      linarith
  have B5 : 0 ≤ ⟪d, x 3 - x 5⟫ := lim (R'.mono fun _ h => h.1)
  have B6 : 0 ≤ ⟪d, x 3 - x 6⟫ := lim (R'.mono fun _ h => h.2)
  -- the heights over the plane
  have k : ∀ y z : ℝ³, ⟪d, y - z⟫ = ⟪d, y - M⟫ - ⟪d, z - M⟫ := fun y z => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have HB : ⟪d, x 3 - M⟫ = -(t * ⟪d, d⟫) := by
    have : x 3 - M = -(t • d) := by rw [hM, hd]; abel
    rw [this, inner_neg_right, real_inner_smul_right]
  have HD := E d
  rw [ha] at HD
  rw [k] at A5 A6 B5 B6
  have tb := mul_pos tp dd
  have hp : ⟪d, x 5 - M⟫ < 0 := by linarith
  have hq : ⟪d, x 6 - M⟫ < 0 := by linarith
  rcases le_total ⟪d, x 5 - M⟫ ⟪d, x 6 - M⟫ with h | h
  · have m1 := mul_le_mul_of_nonneg_left h α0.le
    have m2 := mul_neg_of_pos_of_neg (show 0 < α + β - 1 by linarith) hq
    linarith
  · have m1 := mul_le_mul_of_nonneg_left h β0.le
    have m2 := mul_neg_of_pos_of_neg (show 0 < α + β - 1 by linarith) hp
    linarith

end MinimalityExtra.TiedSides

namespace MinimalityExtra

open PlaneThroughTwoEdges (outer_of)

theorem bipyramidWithASideParallelToOneFaceIsLocallyRupert :
    BipyramidWithASideParallelToOneFaceIsLocallyRupert := by
  intro x U V t α β a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l0 k4 l4 t0 t1 e α1 A
  have W := TiedSides.Base.map (x := x) (U := U) (V := V) (t := t) (α := α) (β := β)
    ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, t0, t1, e⟩ A
  refine W.one ?_ ?_ ?_ ?_ α1 <;> simp only [← map_sub, EdgeViewOfABipyramid.adjoint_inner]
  exacts [k0, l0, k4, l4]

theorem bipyramidWithTwoParallelRingSidesIsLocallyRupert :
    BipyramidWithTwoParallelRingSidesIsLocallyRupert := by
  intro x U V t α β a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l0 k4 l4 tp t1 e A
  have W := TiedSides.Base.map (x := x) (U := U) (V := V) (t := t) (α := α) (β := β)
    ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, tp.le, t1, e⟩ A
  refine W.two ?_ ?_ ?_ ?_ tp <;> simp only [← map_sub, EdgeViewOfABipyramid.adjoint_inner]
  exacts [k0, l0, k4, l4]

/-! ### Examples -/

local macro "face" d:ident : tactic =>
  `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three,
    -inner_self_eq_norm_sq_to_K] <;> norm_num))

local macro "values" d:ident e:ident f:ident : tactic =>
  `(tactic| (simp [$d:ident, $e:ident, $f:ident, PiLp.inner_apply, Fin.sum_univ_three,
    -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A solid with one face parallel to the side `23`, and `α = 2`, `β = 1 / 2`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[2, 1/2, 0], !₂[3/2, 1/4, 1/2], !₂[0, 0, 1/2], !₂[0, 0, -1/2], !₂[7/10, 1/2, -1], !₂[1, 0, 0],
    !₂[0, 1, 0]]

noncomputable def exU : Fin 5 → ℝ³ :=
  ![!₂[1, -2, 0], !₂[1, -6, 2], !₂[0, -1, 0], !₂[5, -17, -10], !₂[10, -20, -13]]

noncomputable def exV : Fin 5 → ℝ³ :=
  ![!₂[1, 4, 3], !₂[-1, 6, 12], !₂[-1, 0, 0], !₂[-15, 7, -14], !₂[10, 40, -13]]

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) :=
  bipyramidWithASideParallelToOneFaceIsLocallyRupert ex exU exV (1/2) 2 (1/2)
    (outer_of 1 (by simp only [exU]; face ex)) (outer_of 1 (by simp only [exU]; face ex))
    (outer_of 0 (by simp only [exU]; face ex)) (outer_of 5 (by simp only [exU]; face ex))
    (outer_of 10 (by simp only [exU]; face ex)) (outer_of 4 (by simp only [exV]; face ex))
    (outer_of 6 (by simp only [exV]; face ex)) (outer_of 0 (by simp only [exV]; face ex))
    (outer_of 7 (by simp only [exV]; face ex)) (outer_of 40 (by simp only [exV]; face ex))
    (by values ex exU exV) (by values ex exU exV) (by values ex exU exV) (by values ex exU exV)
    (by norm_num) (by norm_num) (by ext i; fin_cases i <;> simp [ex]; norm_num) (by norm_num)
    (LinearEquiv.refl ℝ ℝ³)

/-- A solid with the sides `01` and `23` parallel. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[1, 1, 0], !₂[1, 1, 1/2], !₂[0, 0, 1/2], !₂[0, 0, -1/2], !₂[1/2, 1/2, -1], !₂[1, 0, 0],
    !₂[0, 1, 0]]

noncomputable def exU' : Fin 5 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[1, -1, 2], !₂[0, -1, 0], !₂[1, -3, -2], !₂[2, 0, -1]]

noncomputable def exV' : Fin 5 → ℝ³ :=
  ![!₂[0, 1, 0], !₂[-1, 1, 2], !₂[-1, 0, 0], !₂[-3, 1, -2], !₂[0, 2, -1]]

theorem ex'_isLocallyRupert : IsLocallyRupert (univ.image ex') :=
  bipyramidWithTwoParallelRingSidesIsLocallyRupert ex' exU' exV' (1/2) 1 1
    (outer_of 1 (by simp only [exU']; face ex')) (outer_of 1 (by simp only [exU']; face ex'))
    (outer_of 0 (by simp only [exU']; face ex')) (outer_of 1 (by simp only [exU']; face ex'))
    (outer_of 2 (by simp only [exU']; face ex')) (outer_of 1 (by simp only [exV']; face ex'))
    (outer_of 1 (by simp only [exV']; face ex')) (outer_of 0 (by simp only [exV']; face ex'))
    (outer_of 1 (by simp only [exV']; face ex')) (outer_of 2 (by simp only [exV']; face ex'))
    (by values ex' exU' exV') (by values ex' exU' exV') (by values ex' exU' exV')
    (by values ex' exU' exV') (by norm_num) (by norm_num)
    (by ext i; fin_cases i <;> simp [ex']; norm_num) (LinearEquiv.refl ℝ ℝ³)

end MinimalityExtra
