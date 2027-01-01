module

public import MinimalityExtra.SectionOfABipyramid
public import MinimalityExtra.ThreeLargeEntries
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A side of a bipyramid that is parallel to two faces

The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The side `23`
is parallel to the faces `015` and `046`. With `d = x 2 - x 3`, the plane of `0`, `5`, `6` meets
the side `23` in the point `M = x 3 + t • d`, and `x 0 - M = α • (x 5 - M) + β • (x 6 - M)` with
`1 < α` and `1 < β`. Then the solid is locally Rupert.

- `Ties`: the hypotheses. `Ties.map`: they do not change under a linear bijection. `Ties.mirror`:
  they do not change if the pentagon is read in the other direction and the apexes are exchanged.
  This exchanges `2` and `3`.
- `Ties.near_view`: views next to `x 2 - x 3` with the outline `0 6 2 5`.
- `Ties.rows`, `Ties.products`: what two such views and their mirror images say.
- `Ties.isLocallyRupert`: a view in the plane of `0`, `5`, `6`, where the outline is the pentagon.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SideParallelToTwoFaces

open Minimality.TricappedViews (on off off' gram)
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (rows outline4)
open EdgeViewOfABipyramid (Quad Quad.edges turn turn_of_edge adjoint_inner rename)
open AnglesOfABipyramid (bip_of)
open PerpendicularSide (ring)

variable {x : Fin 7 → ℝ³} {s t α β : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-- A bipyramid with a side that is parallel to two faces. -/
structure Ties (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ) : Prop where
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
  k0 : ⟪U 0, x 2 - x 3⟫ = 0
  l4 : ⟪V 4, x 2 - x 3⟫ = 0
  l0 : 0 < ⟪V 0, x 2 - x 3⟫
  k4 : ⟪U 4, x 2 - x 3⟫ < 0
  t0 : 0 ≤ t
  t1 : t ≤ 1
  e : x 0 - (x 3 + t • (x 2 - x 3)) =
    α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3)))
  α1 : 1 < α
  β1 : 1 < β

theorem Ties.map (W : Ties x U V t α β) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Ties (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) t α β := by
  have n : ∀ {s m}, IsOuterNormal x s m →
      IsOuterNormal (fun i => A (x i)) s (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) :=
    fun h i hi j => by simpa only [adjoint_inner] using h i hi j
  refine ⟨n W.a0, n W.a1, n W.a2, n W.a3, n W.a4, n W.b0, n W.b1, n W.b2, n W.b3, n W.b4,
    ?_, ?_, ?_, ?_, W.t0, W.t1, ?_, W.α1, W.β1⟩
  · simp only [← map_sub, adjoint_inner]; exact W.k0
  · simp only [← map_sub, adjoint_inner]; exact W.l4
  · simp only [← map_sub, adjoint_inner]; exact W.l0
  · simp only [← map_sub, adjoint_inner]; exact W.k4
  · have := congrArg A W.e
    simpa only [map_sub, map_add, map_smul] using this

/-- The pentagon in the other direction, and the apexes exchanged. -/
def σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 6, 5]

theorem Ties.mirror (W : Ties x U V t α β) :
    Ties (fun i => x (σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0]
      (1 - t) β α := by
  have n : ∀ m : ℝ³, ⟪m, x 3 - x 2⟫ = -⟪m, x 2 - x 3⟫ := fun m => by
    rw [← neg_sub, inner_neg_right]
  have M : x 2 + (1 - t) • (x 3 - x 2) = x 3 + t • (x 2 - x 3) := by module
  refine ⟨rename W.b4 σ (by decide), rename W.b3 σ (by decide), rename W.b2 σ (by decide),
    rename W.b1 σ (by decide), rename W.b0 σ (by decide), rename W.a4 σ (by decide),
    rename W.a3 σ (by decide), rename W.a2 σ (by decide), rename W.a1 σ (by decide),
    rename W.a0 σ (by decide), ?_, ?_, ?_, ?_, sub_nonneg.2 W.t1, sub_le_self 1 W.t0, ?_,
    W.β1, W.α1⟩
  · change ⟪V 4, x 3 - x 2⟫ = 0; rw [n, W.l4, neg_zero]
  · change ⟪U 0, x 3 - x 2⟫ = 0; rw [n, W.k0, neg_zero]
  · change 0 < ⟪U 4, x 3 - x 2⟫; rw [n]; linarith [W.k4]
  · change ⟪V 0, x 3 - x 2⟫ < 0; rw [n]; linarith [W.l0]
  · change x 0 - (x 2 + (1 - t) • (x 3 - x 2)) =
      β • (x 6 - (x 2 + (1 - t) • (x 3 - x 2))) + α • (x 5 - (x 2 + (1 - t) • (x 3 - x 2)))
    rw [M, add_comm (β • _)]; exact W.e

theorem Ties.bip (W : Ties x U V t α β) : ∃ s, Bip x s 5 6 U V :=
  bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-! ### The faces -/

theorem eq_of {m : ℝ³} {f : Finset (Fin 7)} (h : IsOuterNormal x f m) (i j : Fin 7)
    (hi : i ∈ f := by decide) (hj : j ∈ f := by decide) : ⟪m, x i⟫ = ⟪m, x j⟫ := (h j hj i).1 hi

theorem lt_of {m : ℝ³} {f : Finset (Fin 7)} (h : IsOuterNormal x f m) (i j : Fin 7)
    (hi : i ∉ f := by decide) (hj : j ∈ f := by decide) : ⟪m, x i⟫ < ⟪m, x j⟫ := (h j hj i).2 hi

/-! ### The point `M` -/

/-- A face has a larger value at its points than at a point of the side `23`,
    unless both ends are on
the face. -/
theorem at_M (W : Ties x U V t α β) {N : ℝ³} {h : ℝ} (h2 : ⟪N, x 2⟫ ≤ h) (h3 : ⟪N, x 3⟫ ≤ h) :
    ⟪N, x 3 + t • (x 2 - x 3)⟫ ≤ h := by
  rw [inner_add_right, real_inner_smul_right, inner_sub_right]
  linarith [mul_le_mul_of_nonneg_left h2 W.t0,
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 W.t1)]

theorem under_M (W : Ties x U V t α β) {N : ℝ³} {h : ℝ} (h2 : ⟪N, x 2⟫ < h) (h3 : ⟪N, x 3⟫ < h) :
    ⟪N, x 3 + t • (x 2 - x 3)⟫ < h := by
  have a := at_M W (N := N) (h := max ⟪N, x 2⟫ ⟪N, x 3⟫) (le_max_left _ _) (le_max_right _ _)
  exact a.trans_lt (max_lt h2 h3)

/-! ### The views next to the side -/

/-- The signs of the faces next to the view `x 2 - x 3`. -/
theorem Ties.near_view (W : Ties x U V t α β) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Quad U V ((x 2 - x 3) + ε • ((x 5 - (x 3 + t • (x 2 - x 3))) +
        η • (x 6 - (x 3 + t • (x 2 - x 3))))) := by
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have E := W.e
  rw [← hM] at E ⊢
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  rw [← hp, ← hq] at E ⊢
  have U0p : 0 < ⟪U 0, p⟫ := by
    rw [hp, inner_sub_right, sub_pos, hM]
    exact under_M W (lt_of W.a0 2 5) (lt_of W.a0 3 5)
  have V4q : 0 < ⟪V 4, q⟫ := by
    rw [hq, inner_sub_right, sub_pos, hM]
    exact under_M W (lt_of W.b4 2 6) (lt_of W.b4 3 6)
  have U2p : ⟪U 2, p⟫ = 0 := by
    rw [hp, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.a2 2 5, eq_of W.a2 3 5]
    ring
  have V2q : ⟪V 2, q⟫ = 0 := by
    rw [hq, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.b2 2 6, eq_of W.b2 3 6]
    ring
  have U2q : ⟪U 2, q⟫ < 0 := by
    rw [hq, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.a2 2 5, eq_of W.a2 3 5]
    linarith [lt_of W.a2 6 5]
  have V2p : ⟪V 2, p⟫ < 0 := by
    rw [hp, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.b2 2 6, eq_of W.b2 3 6]
    linarith [lt_of W.b2 5 6]
  have V4p : ⟪V 4, p⟫ < 0 := by
    have a : ⟪V 4, x 0 - M⟫ = ⟪V 4, q⟫ := by
      rw [hq, inner_sub_right, inner_sub_right, eq_of W.b4 0 6]
    rw [E, inner_add_right, real_inner_smul_right, real_inner_smul_right] at a
    refine neg_of_mul_neg_right (a := α) ?_ (zero_lt_one.trans W.α1).le
    linarith [mul_pos (sub_pos.2 W.β1) V4q]
  have U1d : 0 < ⟪U 1, x 2 - x 3⟫ := off' W.a1 2 3
  have V1d : 0 < ⟪V 1, x 2 - x 3⟫ := off' W.b1 2 3
  have U2d : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have V2d : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  filter_upwards [self_mem_nhdsWithin, LargeEntry.near_pos (⟪U 0, q⟫) U0p,
    ThreeLargeEntries.near_neg (A := ⟪V 4, p⟫) (B := ⟪V 4, q⟫) (.inl V4p)] with η η0 h0 h4
  have η0' : 0 < η := η0
  have E : ∀ (N : ℝ³) (ε : ℝ), ⟪N, (x 2 - x 3) + ε • (p + η • q)⟫ =
      ⟪N, x 2 - x 3⟫ + ε * (⟪N, p⟫ + η * ⟪N, q⟫) := fun N ε => by
    rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right]
  filter_upwards [self_mem_nhdsWithin,
    LargeEntry.near_pos (⟪U 1, p⟫ + η * ⟪U 1, q⟫) U1d,
    ThreeLargeEntries.near_neg (B := ⟪U 4, p⟫ + η * ⟪U 4, q⟫) (.inl W.k4),
    LargeEntry.near_pos (⟪V 0, p⟫ + η * ⟪V 0, q⟫) W.l0,
    LargeEntry.near_pos (⟪V 1, p⟫ + η * ⟪V 1, q⟫) V1d] with ε ε0 h1 h2 h3 h5
  have ε0' : 0 < ε := ε0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [E]
  · rw [W.k0, zero_add]; exact mul_pos ε0' h0
  · exact h1
  · rw [U2d, U2p, zero_add, zero_add]
    exact mul_neg_of_pos_of_neg ε0' (mul_neg_of_pos_of_neg η0' U2q)
  · exact h2
  · exact h3
  · exact h5
  · rw [V2d, V2q, mul_zero, add_zero, zero_add]; exact mul_neg_of_pos_of_neg ε0' V2p
  · rw [W.l4, zero_add]; exact mul_neg_of_pos_of_neg ε0' h4

/-! ### What the views say -/

/-- `2` is on the side of the viewer of the plane of `0`, `5`, `6`, or in this plane. -/
theorem Ties.side (W : Ties x U V t α β) (H : Bip x s 5 6 U V) :
    0 ≤ s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) := by
  -- the turn at `0` in the view along the side, as a limit
  have lim : 0 ≤ s * turn x 5 0 6 (x 2 - x 3) := by
    obtain ⟨η, h⟩ := W.near_view.exists
    obtain ⟨y, hy⟩ : ∃ y, y = (x 5 - (x 3 + t • (x 2 - x 3))) +
        η • (x 6 - (x 3 + t • (x 2 - x 3))) := ⟨_, rfl⟩
    rw [← hy] at h
    by_contra! a
    have c : Continuous fun ε : ℝ => s * turn x 5 0 6 ((x 2 - x 3) + ε • y) := by
      simp only [turn, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have b : ∀ᶠ ε : ℝ in 𝓝[>] 0, s * turn x 5 0 6 ((x 2 - x 3) + ε • y) < 0 := by
      refine nhdsWithin_le_nhds ((c.tendsto 0).eventually (gt_mem_nhds ?_))
      simpa using a
    obtain ⟨ε, h1, h2⟩ := (h.and b).exists
    exact lt_asymm (turn_of_edge (c := 6) H.hx (H.edge_p0 h1.u0 h1.u4)) h2
  have e1 : s * turn x 5 0 6 (x 2 - x 3) =
      s * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) -
        s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) := by
    simp only [turn, det3, PiLp.sub_apply]; ring
  have e2 : s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) =
      -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)) := by
    simp only [det3, PiLp.sub_apply]; ring
  -- `M` is in the plane of `0`, `5`, `6`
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

/-- In the views next to `x 2 - x 3`, `0` is at least as high as `5` and `6`. -/
theorem Ties.rows_near (W : Ties x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x))
    (hw : Quad U V w) : 0 ≤ ⟪w, x 0 - x 5⟫ ∧ 0 ≤ ⟪w, x 0 - x 6⟫ := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨e1, e2, e3, e4⟩ := hw.edges H
  have w0 : w ≠ 0 := by rintro rfl; have := hw.u0; simp at this
  have c : w ∈ closure {w | HasOutline x w ![0, 6, 2, 5] ∧ 0 ≤ det3 (x 6 - x 0) (x 2 - x 0) w *
      det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)} := by
    refine subset_closure ⟨outline4 H.hx w0 (by decide) e2 e3 e4 e1, ?_⟩
    have p : 0 < s * det3 (x 6 - x 0) (x 2 - x 0) w := by
      refine lt_of_lt_of_eq (left H.hx (by decide) e2 2 (by decide) (by decide)) ?_
      simp only [det3, Minimality.det3_expand]
    have k : 0 ≤ (det3 (x 6 - x 0) (x 2 - x 0) w * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)) *
        (s * s) := by linarith [mul_nonneg p.le (W.side H)]
    exact nonneg_of_mul_nonneg_left k (mul_self_pos.2 H.s0)
  have R := rows (r := ![0, 6, 2, 5]) hL (by decide) c
  exact ⟨R 0 (by decide) 3 (by decide) 0 5 rfl rfl, R 0 (by decide) 1 (by decide) 0 6 rfl rfl⟩

/-- In the view `x 2 - x 3`, `0` is at least as high as `5` and `6`. If `0` and `5` have the same
height there, then `5` is not higher than `0` in the direction from `M` to `5`. -/
theorem Ties.rows (W : Ties x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x)) :
    (0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫ ∧ 0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫) ∧
    (⟪x 2 - x 3, x 0 - x 5⟫ = 0 → 0 ≤ ⟪x 5 - (x 3 + t • (x 2 - x 3)), x 0 - x 5⟫) := by
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  have E : ∀ (y : ℝ³) (η ε : ℝ), ⟪(x 2 - x 3) + ε • (p + η • q), y⟫ =
      ⟪x 2 - x 3, y⟫ + ε * (⟪p, y⟫ + η * ⟪q, y⟫) := fun y η ε => by
    rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have N : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫ + ε * (⟪p, x 0 - x 5⟫ + η * ⟪q, x 0 - x 5⟫) ∧
      0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫ + ε * (⟪p, x 0 - x 6⟫ + η * ⟪q, x 0 - x 6⟫) := by
    refine W.near_view.mono fun η h => h.mono fun ε h => ?_
    rw [← hp, ← hq] at h
    have R := W.rows_near hL h
    rwa [E, E] at R
  have lim : ∀ A B : ℝ, (∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ A + ε * B) → 0 ≤ A := fun A B h => by
    by_contra! a
    obtain ⟨ε, h1, h2⟩ := (h.and (ThreeLargeEntries.near_neg (B := B) (.inl a))).exists
    linarith
  obtain ⟨η, h⟩ := N.exists
  refine ⟨⟨lim _ _ (h.mono fun _ h => h.1), lim _ _ (h.mono fun _ h => h.2)⟩, fun z => ?_⟩
  rw [← hp]
  refine lim _ (⟪q, x 0 - x 5⟫) (N.mono fun η h => ?_)
  obtain ⟨ε, h, ε0⟩ := (h.and self_mem_nhdsWithin).exists
  have h := h.1
  rw [z, zero_add] at h
  exact nonneg_of_mul_nonneg_right h ε0

/-- `d` is perpendicular to the plane of `0`, `5`, `6`, and two angles at the apexes are at least
right angles. -/
theorem Ties.products (W : Ties x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x)) :
    let M := x 3 + t • (x 2 - x 3)
    (⟪x 2 - x 3, x 0 - M⟫ = 0 ∧ ⟪x 2 - x 3, x 5 - M⟫ = 0 ∧ ⟪x 2 - x 3, x 6 - M⟫ = 0) ∧
    0 ≤ ⟪x 5 - M, x 0 - x 5⟫ ∧ 0 ≤ ⟪x 6 - M, x 0 - x 6⟫ := by
  intro M
  have R := W.rows hL
  have R' := W.mirror.rows (by
    have : (univ.image fun i => x (σ i)) = univ.image x := by
      have : univ.image σ = univ := by decide
      conv_rhs => rw [← this, image_image]
      rfl
    rw [this]; exact hL)
  have e : x 2 + (1 - t) • (x 3 - x 2) = M := by simp only [M]; module
  have n : ∀ y : ℝ³, ⟪x 3 - x 2, y⟫ = -⟪x 2 - x 3, y⟫ := fun y => by
    rw [← neg_sub, inner_neg_left]
  change (0 ≤ ⟪x 3 - x 2, x 0 - x 6⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 0 - x 5⟫) ∧
    (⟪x 3 - x 2, x 0 - x 6⟫ = 0 → 0 ≤ ⟪x 6 - (x 2 + (1 - t) • (x 3 - x 2)), x 0 - x 6⟫) at R'
  rw [n, n, e] at R'
  have z5 : ⟪x 2 - x 3, x 0 - x 5⟫ = 0 := by linarith [R.1.1, R'.1.2]
  have z6 : ⟪x 2 - x 3, x 0 - x 6⟫ = 0 := by linarith [R.1.2, R'.1.1]
  refine ⟨?_, R.2 z5, R'.2 (by rw [z6, neg_zero])⟩
  have k : ∀ y : ℝ³, ⟪x 2 - x 3, y - M⟫ = ⟪x 2 - x 3, x 0 - M⟫ - ⟪x 2 - x 3, x 0 - y⟫ := fun y => by
    rw [← inner_sub_right]; congr 1; abel
  have a : ⟪x 2 - x 3, x 0 - M⟫ = 0 := by
    have E : ⟪x 2 - x 3, x 0 - M⟫ = α * ⟪x 2 - x 3, x 5 - M⟫ + β * ⟪x 2 - x 3, x 6 - M⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← W.e]
    rw [k (x 5), k (x 6), z5, z6, sub_zero] at E
    have F : (α + β - 1) * ⟪x 2 - x 3, x 0 - M⟫ = 0 := by linear_combination -E
    exact (mul_eq_zero.1 F).resolve_left (by linarith [W.α1, W.β1])
  exact ⟨a, by rw [k, a, z5, sub_zero], by rw [k, a, z6, sub_zero]⟩

/-! ### The view in the plane -/

/-- A vector with the product `0` with `n` is a combination of two independent such vectors. -/
theorem span_two {n e d y : ℝ³} (n0 : n ≠ 0) (ne : ⟪n, e⟫ = 0) (nd : ⟪n, d⟫ = 0)
    (ny : ⟪n, y⟫ = 0) (ind : ∀ k : ℝ, d ≠ k • e) (e0 : e ≠ 0) : ∃ a b : ℝ, y = a • e + b • d := by
  refine SectionOfABipyramid.in_plane ne nd ny fun z => ?_
  have g : det3 e d n ^ 2 = ⟪n, n⟫ * (⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ ^ 2) + 2 * ⟪e, d⟫ * ⟪n, d⟫ * ⟪n, e⟫ -
      ⟪e, e⟫ * ⟪n, d⟫ ^ 2 - ⟪d, d⟫ * ⟪n, e⟫ ^ 2 := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [z, ne, nd] at g
  have E := real_inner_self_pos.2 e0
  have k : ⟪e, e⟫ • d - ⟪e, d⟫ • e ≠ 0 := fun h => by
    refine ind (⟪e, d⟫ / ⟪e, e⟫) ?_
    have := congrArg (⟪e, e⟫⁻¹ • ·) (sub_eq_zero.1 h)
    simpa only [inv_smul_smul₀ E.ne', smul_smul, inv_mul_eq_div] using this
  have p := real_inner_self_pos.2 k
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e d] at p
  have c : 0 < ⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ ^ 2 := by
    refine pos_of_mul_pos_right (a := ⟪e, e⟫) ?_ E.le
    linarith
  have := mul_pos (real_inner_self_pos.2 n0) c
  ring_nf at g this
  linarith

theorem Ties.isLocallyRupert (W : Ties x U V t α β) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨⟨za, zp, zq⟩, Pa, Qa⟩ := W.products hL
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have E := W.e
  rw [← hM] at za zp zq Pa Qa E
  obtain ⟨d, hd⟩ : ∃ d, d = x 2 - x 3 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = x 0 - M := ⟨_, rfl⟩
  rw [← hd, ← ha] at za
  rw [← hd, ← hp] at zp
  rw [← hd, ← hq] at zq
  rw [← ha, ← hp, ← hq] at E
  have e05 : x 0 - x 5 = a - p := by rw [ha, hp]; abel
  have e06 : x 0 - x 6 = a - q := by rw [ha, hq]; abel
  have e50 : x 5 - x 0 = p - a := by rw [ha, hp]; abel
  have e60 : x 6 - x 0 = q - a := by rw [ha, hq]; abel
  rw [← hp, e05, inner_sub_right] at Pa
  rw [← hq, e06, inner_sub_right] at Qa
  -- the faces at the apexes
  have above : ∀ (N : ℝ³) (y : ℝ³), ⟪N, x 2⟫ ≤ ⟪N, y⟫ → ⟪N, x 3⟫ ≤ ⟪N, y⟫ → 0 ≤ ⟪N, y - M⟫ :=
    fun N y h2 h3 => by
      rw [inner_sub_right, sub_nonneg, hM]; exact at_M W h2 h3
  have Up : ∀ i, 0 ≤ ⟪U i, p⟫ ∧ 0 ≤ ⟪U i, p - a⟫ ∧ 0 < ⟪U i, p⟫ + ⟪U i, p - a⟫ := by
    intro i
    have h : (⟪U i, x 2⟫ ≤ ⟪U i, x 5⟫ ∧ ⟪U i, x 3⟫ ≤ ⟪U i, x 5⟫) ∧ ⟪U i, x 0⟫ ≤ ⟪U i, x 5⟫ ∧
        (⟪U i, x 0⟫ < ⟪U i, x 5⟫ ∨ ⟪U i, x 2⟫ < ⟪U i, x 5⟫ ∧ ⟪U i, x 3⟫ < ⟪U i, x 5⟫) := by
      fin_cases i
      · exact ⟨⟨(lt_of W.a0 2 5).le, (lt_of W.a0 3 5).le⟩, (eq_of W.a0 0 5).le,
          .inr ⟨lt_of W.a0 2 5, lt_of W.a0 3 5⟩⟩
      · exact ⟨⟨(eq_of W.a1 2 5).le, (lt_of W.a1 3 5).le⟩, (lt_of W.a1 0 5).le,
          .inl (lt_of W.a1 0 5)⟩
      · exact ⟨⟨(eq_of W.a2 2 5).le, (eq_of W.a2 3 5).le⟩, (lt_of W.a2 0 5).le,
          .inl (lt_of W.a2 0 5)⟩
      · exact ⟨⟨(lt_of W.a3 2 5).le, (eq_of W.a3 3 5).le⟩, (lt_of W.a3 0 5).le,
          .inl (lt_of W.a3 0 5)⟩
      · exact ⟨⟨(lt_of W.a4 2 5).le, (lt_of W.a4 3 5).le⟩, (eq_of W.a4 0 5).le,
          .inr ⟨lt_of W.a4 2 5, lt_of W.a4 3 5⟩⟩
    obtain ⟨⟨h2, h3⟩, h0, hs⟩ := h
    have m := above (U i) (x 5) h2 h3
    rw [← hp] at m
    have o : 0 ≤ ⟪U i, p - a⟫ := by rw [← e50, inner_sub_right]; exact sub_nonneg.2 h0
    refine ⟨m, o, ?_⟩
    rcases hs with k | ⟨k2, k3⟩
    · have : 0 < ⟪U i, p - a⟫ := by rw [← e50, inner_sub_right]; exact sub_pos.2 k
      linarith
    · have : 0 < ⟪U i, p⟫ := by
        rw [hp, inner_sub_right, sub_pos, hM]; exact under_M W k2 k3
      linarith
  have Vq : ∀ i, 0 ≤ ⟪V i, q⟫ ∧ 0 ≤ ⟪V i, q - a⟫ ∧ 0 < ⟪V i, q⟫ + ⟪V i, q - a⟫ := by
    intro i
    have h : (⟪V i, x 2⟫ ≤ ⟪V i, x 6⟫ ∧ ⟪V i, x 3⟫ ≤ ⟪V i, x 6⟫) ∧ ⟪V i, x 0⟫ ≤ ⟪V i, x 6⟫ ∧
        (⟪V i, x 0⟫ < ⟪V i, x 6⟫ ∨ ⟪V i, x 2⟫ < ⟪V i, x 6⟫ ∧ ⟪V i, x 3⟫ < ⟪V i, x 6⟫) := by
      fin_cases i
      · exact ⟨⟨(lt_of W.b0 2 6).le, (lt_of W.b0 3 6).le⟩, (eq_of W.b0 0 6).le,
          .inr ⟨lt_of W.b0 2 6, lt_of W.b0 3 6⟩⟩
      · exact ⟨⟨(eq_of W.b1 2 6).le, (lt_of W.b1 3 6).le⟩, (lt_of W.b1 0 6).le,
          .inl (lt_of W.b1 0 6)⟩
      · exact ⟨⟨(eq_of W.b2 2 6).le, (eq_of W.b2 3 6).le⟩, (lt_of W.b2 0 6).le,
          .inl (lt_of W.b2 0 6)⟩
      · exact ⟨⟨(lt_of W.b3 2 6).le, (eq_of W.b3 3 6).le⟩, (lt_of W.b3 0 6).le,
          .inl (lt_of W.b3 0 6)⟩
      · exact ⟨⟨(lt_of W.b4 2 6).le, (lt_of W.b4 3 6).le⟩, (eq_of W.b4 0 6).le,
          .inr ⟨lt_of W.b4 2 6, lt_of W.b4 3 6⟩⟩
    obtain ⟨⟨h2, h3⟩, h0, hs⟩ := h
    have m := above (V i) (x 6) h2 h3
    rw [← hq] at m
    have o : 0 ≤ ⟪V i, q - a⟫ := by rw [← e60, inner_sub_right]; exact sub_nonneg.2 h0
    refine ⟨m, o, ?_⟩
    rcases hs with k | ⟨k2, k3⟩
    · have : 0 < ⟪V i, q - a⟫ := by rw [← e60, inner_sub_right]; exact sub_pos.2 k
      linarith
    · have : 0 < ⟪V i, q⟫ := by
        rw [hq, inner_sub_right, sub_pos, hM]; exact under_M W k2 k3
      linarith
  -- `p` and `q` are independent
  have V2q : ⟪V 2, q⟫ = 0 := by
    rw [hq, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.b2 2 6, eq_of W.b2 3 6]
    ring
  have V2p : ⟪V 2, p⟫ < 0 := by
    rw [hp, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_of W.b2 2 6, eq_of W.b2 3 6]
    linarith [lt_of W.b2 5 6]
  have q0 : q ≠ 0 := by
    intro h
    have U2q : ⟪U 2, q⟫ < 0 := by
      rw [hq, hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
        eq_of W.a2 2 5, eq_of W.a2 3 5]
      linarith [lt_of W.a2 6 5]
    rw [h, inner_zero_right] at U2q
    exact lt_irrefl _ U2q
  have ind : ∀ k : ℝ, p ≠ k • q := fun k h => by
    rw [h, real_inner_smul_right, V2q, mul_zero] at V2p
    exact lt_irrefl _ V2p
  -- the view
  have Pp : ⟪q, q⟫ ≤ ⟪a, q⟫ := by rw [real_inner_comm q a]; linarith
  have Pq : ⟪p, p⟫ ≤ ⟪a, p⟫ := by rw [real_inner_comm p a]; linarith
  have Q0 := real_inner_self_pos.2 q0
  have p0 : p ≠ 0 := fun h => ind 0 (by rw [h, zero_smul])
  have P0 := real_inner_self_pos.2 p0
  obtain ⟨L, hLq⟩ : ∃ L, L = ⟪a, q⟫ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⟪a, p⟫ := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hLq]; exact Q0.trans_le Pp
  have K0 : 0 < K := by rw [hK]; exact P0.trans_le Pq
  obtain ⟨w, hw⟩ : ∃ w, w = L • p - K • q := ⟨_, rfl⟩
  have aw : ⟪a, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hLq, ← hK]; ring
  have dw : ⟪d, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right, zp, zq]; ring
  have pw : 0 < ⟪p, w⟫ := by
    have c : 0 < ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2 := by
      have k : ⟪q, q⟫ • p - ⟪p, q⟫ • q ≠ 0 := fun h => by
        refine ind (⟪p, q⟫ / ⟪q, q⟫) ?_
        have := congrArg (⟪q, q⟫⁻¹ • ·) (sub_eq_zero.1 h)
        simpa only [inv_smul_smul₀ Q0.ne', smul_smul, inv_mul_eq_div] using this
      have r := real_inner_self_pos.2 k
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm p q] at r
      refine pos_of_mul_pos_right (a := ⟪q, q⟫) ?_ Q0.le
      linarith
    have e : ⟪p, w⟫ = β * (⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2) := by
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hLq, hK, E]
      simp only [inner_add_left, real_inner_smul_left, real_inner_comm p q]
      ring
    rw [e]; exact mul_pos (zero_lt_one.trans W.β1) c
  have qw : ⟪q, w⟫ < 0 := by
    have e : α * ⟪p, w⟫ + β * ⟪q, w⟫ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← E, aw]
    refine neg_of_mul_neg_right (a := β) ?_ (zero_lt_one.trans W.β1).le
    linarith [mul_pos (zero_lt_one.trans W.α1) pw]
  have Uw : ∀ i, 0 < ⟪U i, w⟫ := fun i => by
    obtain ⟨h1, h2, h3⟩ := Up i
    have c1 : 0 < L + K * (α - 1) / β :=
      add_pos_of_pos_of_nonneg L0 (div_nonneg (mul_nonneg K0.le (sub_nonneg.2 W.α1.le))
        (zero_le_one.trans W.β1.le))
    have c2 : 0 < K / β := div_pos K0 (zero_lt_one.trans W.β1)
    have b0 : β ≠ 0 := (zero_lt_one.trans W.β1).ne'
    have e : w = (L + K * (α - 1) / β) • p + (K / β) • (p - a) := by
      have eq : q = β⁻¹ • (a - α • p) := by rw [E, add_sub_cancel_left, inv_smul_smul₀ b0]
      rw [hw, eq]
      match_scalars
      all_goals field_simp
      ring
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases h1.lt_or_eq with k | k
    · linarith [mul_pos c1 k, mul_nonneg c2.le h2]
    · linarith [mul_pos c2 (show 0 < ⟪U i, p - a⟫ by linarith), mul_nonneg c1.le h1]
  have Vw : ∀ i, ⟪V i, w⟫ < 0 := fun i => by
    obtain ⟨h1, h2, h3⟩ := Vq i
    have c1 : 0 < K + L * (β - 1) / α :=
      add_pos_of_pos_of_nonneg K0 (div_nonneg (mul_nonneg L0.le (sub_nonneg.2 W.β1.le))
        (zero_le_one.trans W.α1.le))
    have c2 : 0 < L / α := div_pos L0 (zero_lt_one.trans W.α1)
    have a0 : α ≠ 0 := (zero_lt_one.trans W.α1).ne'
    have e : -w = (K + L * (β - 1) / α) • q + (L / α) • (q - a) := by
      have ep : p = α⁻¹ • (a - β • q) := by rw [E, add_sub_cancel_right, inv_smul_smul₀ a0]
      rw [hw, ep]
      match_scalars
      all_goals field_simp
      ring
    have k : 0 < ⟪V i, -w⟫ := by
      rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases h1.lt_or_eq with k | k
      · linarith [mul_pos c1 k, mul_nonneg c2.le h2]
      · linarith [mul_pos c2 (show 0 < ⟪V i, q - a⟫ by linarith), mul_nonneg c1.le h1]
    rwa [inner_neg_right, neg_pos] at k
  -- the heights of `1` and `4`
  have d0 : ∀ k : ℝ, ∀ e : ℝ³, ⟪U 4, e⟫ = 0 → d ≠ k • e := fun k e h c => by
    have n := W.k4
    rw [← hd, c, real_inner_smul_right, h, mul_zero] at n
    exact lt_irrefl _ n
  have d1 : ∀ k : ℝ, ∀ e : ℝ³, ⟪V 0, e⟫ = 0 → d ≠ k • e := fun k e h c => by
    have n := W.l0
    rw [← hd, c, real_inner_smul_right, h, mul_zero] at n
    exact lt_irrefl _ n
  have h1 : 0 < ⟪x 1 - x 0, w⟫ := by
    have U0d : ⟪U 0, d⟫ = 0 := by rw [hd]; exact W.k0
    have V4d : ⟪V 4, d⟫ = 0 := by rw [hd]; exact W.l4
    have U0e : ⟪U 0, p - a⟫ = 0 := by rw [← e50]; exact on W.a0 5 0
    have e0 : p - a ≠ 0 := by rw [← e50]; exact sub_ne_zero.2 (H.hx.ne (by decide))
    have n0 : U 0 ≠ 0 := fun h => by
      have := lt_of W.a0 2 0; rw [h] at this; simp at this
    obtain ⟨r, l, k⟩ := span_two (y := x 1 - x 0) n0 U0e U0d
      (on W.a0 1 0)
      (fun k => d0 k _ (by rw [← e50]; exact on W.a4 5 0)) e0
    have r0 : 0 < r := by
      have a1 : ⟪V 4, x 1 - x 0⟫ < 0 := by
        exact off W.b4 1 0
      have a2 : ⟪V 4, p - a⟫ < 0 := by
        rw [← e50]; exact off W.b4 5 0
      rw [k, inner_add_right, real_inner_smul_right, real_inner_smul_right, V4d, mul_zero,
        add_zero] at a1
      by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos h a2.le]
    rw [k, inner_add_left, real_inner_smul_left, real_inner_smul_left, dw, mul_zero, add_zero,
      inner_sub_left, aw, sub_zero]
    exact mul_pos r0 pw
  have h4 : ⟪x 4 - x 0, w⟫ < 0 := by
    have U0d : ⟪U 0, d⟫ = 0 := by rw [hd]; exact W.k0
    have V4d : ⟪V 4, d⟫ = 0 := by rw [hd]; exact W.l4
    have V4e : ⟪V 4, q - a⟫ = 0 := by rw [← e60]; exact on W.b4 6 0
    have e0 : q - a ≠ 0 := by rw [← e60]; exact sub_ne_zero.2 (H.hx.ne (by decide))
    have n0 : V 4 ≠ 0 := fun h => by
      have := lt_of W.b4 2 0; rw [h] at this; simp at this
    obtain ⟨r, l, k⟩ := span_two (y := x 4 - x 0) n0 V4e V4d
      (on W.b4 4 0)
      (fun k => d1 k _ (by rw [← e60]; exact on W.b0 6 0)) e0
    have r0 : 0 < r := by
      have a1 : ⟪U 0, x 4 - x 0⟫ < 0 := by
        exact off W.a0 4 0
      have a2 : ⟪U 0, q - a⟫ < 0 := by
        rw [← e60]; exact off W.a0 6 0
      rw [k, inner_add_right, real_inner_smul_right, real_inner_smul_right, U0d, mul_zero,
        add_zero] at a1
      by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos h a2.le]
    rw [k, inner_add_left, real_inner_smul_left, real_inner_smul_left, dw, mul_zero, add_zero,
      inner_sub_left, aw, sub_zero]
    exact mul_neg_of_pos_of_neg r0 qw
  have z : ⟪x 2 - x 3, w⟫ = 0 := by rw [← hd]; exact dw
  rcases ring H (u := w) (fun i _ => ⟨Uw i, Vw i⟩) (Uw 2).le (Vw 2).le z with R | R | R
  · exact hL R
  · rw [inner_sub_left] at h1; linarith [R.1]
  · rw [inner_sub_left] at h4; linarith [R.2.1]

theorem _root_.MinimalityExtra.bipyramidSideParallelToTwoFacesLocally :
    BipyramidSideParallelToTwoFacesLocally := by
  intro x U V t α β a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l4 l0 k4 t0 t1 e α1 β1 A
  exact Ties.isLocallyRupert (Ties.map
    ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l4, l0, k4, t0, t1, e, α1, β1⟩ A)

/-! ## An example -/

/-- The hypotheses can be satisfied. -/
noncomputable def pts : Fin 7 → ℝ³ :=
  ![!₂[6, 3, 0], !₂[6, -2, 0], !₂[-4, -6, 2], !₂[-5, 5, 2], !₂[1, 10, 3], !₂[-6, 6, 0],
    !₂[-2, -5, 6]]

theorem pts_isLocallyRupert : IsLocallyRupert (univ.image pts) := by
  have face : ∀ (s : Finset (Fin 7)) (a b c h : ℝ),
      (∀ j : Fin 7, (j ∈ s → ⟪(!₂[a, b, c] : ℝ³), pts j⟫ = h) ∧
        (j ∉ s → ⟪(!₂[a, b, c] : ℝ³), pts j⟫ < h)) → IsOuterNormal pts s !₂[a, b, c] :=
    fun s a b c h H => PlaneThroughTwoEdges.outer_of h H
  refine bipyramidSideParallelToTwoFacesLocally pts
    ![!₂[0, 0, -1], !₂[-2, -3, -16], !₂[-11, -1, 5], !₂[-1, 1, 1], !₂[3, 12, -23]]
    ![!₂[3, 0, 4], !₂[9, -22, 1], !₂[-44, -4, 23], !₂[-10, 7, 25], !₂[11, 1, 16]]
    (31 / 129) 87 43 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (LinearEquiv.refl ℝ ℝ³)
  · refine face {0, 1, 5} (0) (0) (-1) (0) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {1, 2, 5} (-2) (-3) (-16) (-6) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {2, 3, 5} (-11) (-1) (5) (60) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {3, 4, 5} (-1) (1) (1) (12) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {0, 4, 5} (3) (12) (-23) (54) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {0, 1, 6} (3) (0) (4) (18) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {1, 2, 6} (9) (-22) (1) (98) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {2, 3, 6} (-44) (-4) (23) (246) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {3, 4, 6} (-10) (7) (25) (135) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine face {0, 4, 6} (11) (1) (16) (69) fun j => ?_
    fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · ext i
    fin_cases i <;> simp [pts] <;> norm_num

end MinimalityExtra.SideParallelToTwoFaces
