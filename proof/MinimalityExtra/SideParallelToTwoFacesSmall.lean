module

public import MinimalityExtra.SideParallelToTwoFaces

@[expose] public section

/-!
# A side of a bipyramid that is parallel to two faces, with small coefficients

The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The side `23`
is parallel to the faces `015` and `046`. With `d = x 2 - x 3`, the plane of `0`, `5`, `6` meets
the side `23` in `M = x 3 + t • d`, and `x 0 - M = α • (x 5 - M) + β • (x 6 - M)` with `α ≤ 1` and
`β ≤ 1`. Then the solid is locally Rupert. The case `1 < α`, `1 < β` is
`bipyramidWithASideParallelToTwoFacesIsLocallyRupert`.

Heights are taken in the view `d`. Three pentagonal outlines next to this view show that `0` is at
least as high as `5` and `6`, or at most as high, and as high as one of them. Then the pentagon
`0 1 2 3 4` is seen along an apex edge.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SideParallelToTwoFacesSmall

open Minimality.TricappedViews (on off off')
open PlaneThroughTwoEdges (Bip)
open EdgeViewOfABipyramid (adjoint_inner rename)
open AnglesOfABipyramid (bip_of)
open Minimality.SideWall (Edge Low Turn cycle5)
open SideParallelToTwoFaces (σ eq_of lt_of span_two)

variable {x : Fin 7 → ℝ³} {s t α β : ℝ} {U V : Fin 5 → ℝ³} {u v w y : ℝ³}

/-- A bipyramid with a side that is parallel to two faces. -/
structure Cross (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ) : Prop where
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
  t0 : 0 < t
  t1 : t < 1
  e : x 0 - (x 3 + t • (x 2 - x 3)) =
    α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3)))

theorem Cross.map (W : Cross x U V t α β) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Cross (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) t α β := by
  have n : ∀ {s m}, IsOuterNormal x s m →
      IsOuterNormal (fun i => A (x i)) s (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) :=
    fun h i hi j => by simpa only [adjoint_inner] using h i hi j
  refine ⟨n W.a0, n W.a1, n W.a2, n W.a3, n W.a4, n W.b0, n W.b1, n W.b2, n W.b3, n W.b4,
    ?_, ?_, ?_, ?_, W.t0, W.t1, ?_⟩
  · simp only [← map_sub, adjoint_inner]; exact W.k0
  · simp only [← map_sub, adjoint_inner]; exact W.l4
  · simp only [← map_sub, adjoint_inner]; exact W.l0
  · simp only [← map_sub, adjoint_inner]; exact W.k4
  · have := congrArg A W.e
    simpa only [map_sub, map_add, map_smul] using this

/-- The pentagon in the other direction, and the apexes exchanged. -/
theorem Cross.mirror (W : Cross x U V t α β) :
    Cross (fun i => x (σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0]
      (1 - t) β α := by
  have n : ∀ m : ℝ³, ⟪m, x 3 - x 2⟫ = -⟪m, x 2 - x 3⟫ := fun m => by
    rw [← neg_sub, inner_neg_right]
  have M : x 2 + (1 - t) • (x 3 - x 2) = x 3 + t • (x 2 - x 3) := by module
  refine ⟨rename W.b4 σ (by decide), rename W.b3 σ (by decide), rename W.b2 σ (by decide),
    rename W.b1 σ (by decide), rename W.b0 σ (by decide), rename W.a4 σ (by decide),
    rename W.a3 σ (by decide), rename W.a2 σ (by decide), rename W.a1 σ (by decide),
    rename W.a0 σ (by decide), ?_, ?_, ?_, ?_, sub_pos.2 W.t1, sub_lt_self 1 W.t0, ?_⟩
  · change ⟪V 4, x 3 - x 2⟫ = 0; rw [n, W.l4, neg_zero]
  · change ⟪U 0, x 3 - x 2⟫ = 0; rw [n, W.k0, neg_zero]
  · change 0 < ⟪U 4, x 3 - x 2⟫; rw [n]; linarith [W.k4]
  · change ⟪V 0, x 3 - x 2⟫ < 0; rw [n]; linarith [W.l0]
  · change x 0 - (x 2 + (1 - t) • (x 3 - x 2)) =
      β • (x 6 - (x 2 + (1 - t) • (x 3 - x 2))) + α • (x 5 - (x 2 + (1 - t) • (x 3 - x 2)))
    rw [M, add_comm (β • _)]; exact W.e

theorem Cross.bip (W : Cross x U V t α β) : ∃ s, Bip x s 5 6 U V :=
  bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-! ### Views next to a view -/

/-- `N` is positive in the views `u + ε • y` with small `ε > 0`. -/
def Pos (u y N : ℝ³) : Prop := 0 < ⟪N, u⟫ ∨ ⟪N, u⟫ = 0 ∧ 0 < ⟪N, y⟫

theorem pos_of_nonneg {N : ℝ³} (h : 0 ≤ ⟪N, u⟫) (h' : 0 < ⟪N, y⟫) : Pos u y N :=
  h.lt_or_eq.imp id fun e => ⟨e.symm, h'⟩

theorem ne_near (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, a + ε * b ≠ 0 := by
  by_cases a0 : a = 0
  · have b0 : b ≠ 0 := h.resolve_left fun h => h a0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [a0, zero_add]; exact mul_ne_zero (ne_of_gt hε) b0
  · have c : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    exact nhdsWithin_le_nhds ((c.tendsto 0).eventually_ne (by simpa using a0))

theorem pos_near {a b : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < a + ε * b := by
  rcases h with h | ⟨h, k⟩
  · have c : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    exact nhdsWithin_le_nhds ((c.tendsto 0).eventually (lt_mem_nhds (by simpa using h)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h, zero_add]; exact mul_pos hε k

theorem Pos.view {N : ℝ³} (h : Pos u y N) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪N, u + ε • y⟫ := by
  simp only [inner_add_right, real_inner_smul_right]; exact pos_near h

theorem Pos.tilt {N : ℝ³} (h : Pos u y N) (z : ℝ³) : ∀ᶠ η : ℝ in 𝓝[>] 0, Pos u (y + η • z) N := by
  rcases h with h | ⟨h, k⟩
  · exact .of_forall fun _ => .inl h
  · refine (pos_near (b := ⟪N, z⟫) (.inl k)).mono fun η k => .inr ⟨h, ?_⟩
    rwa [inner_add_right, real_inner_smul_right]

/-- The five sides of a pentagonal outline, and a higher neighbor for three corners in a row. -/
structure Path (x : Fin 7 → ℝ³) (s : ℝ) (v : ℝ³) (a b c d e : Fin 7) : Prop where
  e1 : Edge x s v a b
  e2 : Edge x s v b c
  e3 : Edge x s v c d
  e4 : Edge x s v d e
  e5 : Edge x s v e a
  lc : Low x v b c d
  ld : Low x v c d e
  le : Low x v d e a

/-- Such an outline next to the view `u` has only one peak: of the two other corners, which are
neighbors, one is higher than the other after a small change of the view. -/
theorem unimodal (H : Bip x s 5 6 U V) {a b c d e : Fin 7} {L : List ℝ³} (hL : ∀ N ∈ L, Pos u y N)
    (P : ∀ v, (∀ N ∈ L, 0 < ⟪N, v⟫) → Path x s v a b c d e) (L0 : L ≠ [])
    (hn : Function.Injective ![a, b, c, d, e] := by decide) :
    IsLocallyRupert (univ.image x) := by
  have ab : a ≠ b := hn.ne (by decide : (0 : Fin 5) ≠ 1)
  obtain ⟨N, hN⟩ : ∃ N, N = x a - x b := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ sub_ne_zero.2 (H.hx.ne ab)
  have T : ∀ᶠ η : ℝ in 𝓝[>] 0, (∀ M ∈ L, Pos u (y + η • N) M) ∧ (⟪N, y⟫ + η * ⟪N, N⟫ ≠ 0) := by
    refine Filter.Eventually.and ?_ (ne_near _ _ (.inr (real_inner_self_pos.2 N0).ne'))
    exact (L.finite_toSet.eventually_all).2 fun M hM => (hL M hM).tilt N
  obtain ⟨η, h1, h2⟩ := T.exists
  have T' : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ M ∈ L, 0 < ⟪M, u + ε • (y + η • N)⟫) ∧
      ⟪N, u⟫ + ε * ⟪N, y + η • N⟫ ≠ 0 := by
    refine Filter.Eventually.and ((L.finite_toSet.eventually_all).2 fun M hM => (h1 M hM).view)
      (ne_near _ _ (.inr ?_))
    rwa [inner_add_right, real_inner_smul_right]
  obtain ⟨ε, k1, k2⟩ := T'.exists
  obtain ⟨v, hv⟩ : ∃ v, v = u + ε • (y + η • N) := ⟨_, rfl⟩
  rw [← hv] at k1
  have v0 : v ≠ 0 := by
    obtain ⟨M, hM⟩ := List.exists_mem_of_ne_nil L L0
    intro h
    have := k1 M hM
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have ne : ⟪x a, v⟫ - ⟪x b, v⟫ ≠ 0 := by
    rwa [← inner_sub_left, ← hN, hv, inner_add_right, real_inner_smul_right]
  have Q := P v k1
  have turn : Function.Injective ![b, c, d, e, a] := by
    have : ![b, c, d, e, a] = ![a, b, c, d, e] ∘ fun i => i + 1 := by
      funext i; fin_cases i <;> rfl
    rw [this]; exact hn.comp (add_left_injective 1)
  rcases lt_or_gt_of_ne (sub_ne_zero.1 ne) with h | h
  · exact cycle5 H.hx H.s0 v0 Q.e2 Q.e3 Q.e4 Q.e5 Q.e1 Q.lc Q.ld Q.le (.inr h)
      turn
  · exact cycle5 H.hx H.s0 v0 Q.e1 Q.e2 Q.e3 Q.e4 Q.e5 (.inl h) Q.lc Q.ld Q.le hn

/-! ### The faces -/

/-- The signs of the faces that do not contain the direction of the side `23`. -/
structure Far (U V : Fin 5 → ℝ³) (v : ℝ³) : Prop where
  a1 : 0 < ⟪U 1, v⟫
  a3 : 0 < ⟪-U 3, v⟫
  a4 : 0 < ⟪-U 4, v⟫
  b0 : 0 < ⟪V 0, v⟫
  b1 : 0 < ⟪V 1, v⟫
  b3 : 0 < ⟪-V 3, v⟫

theorem neg_of_neg {m v : ℝ³} (h : 0 < ⟪-m, v⟫) : ⟪m, v⟫ < 0 := by
  rwa [inner_neg_left, neg_pos] at h

/-- The outline `5 1 0 6 3`. -/
theorem pathR (H : Bip x s 5 6 U V) (F : Far U V v) (u0 : 0 < ⟪-U 0, v⟫) (u2 : 0 < ⟪U 2, v⟫)
    (v2 : 0 < ⟪V 2, v⟫) (v4 : 0 < ⟪-V 4, v⟫) (l1 : 0 < ⟪x 1 - x 0, v⟫) (l2 : 0 < ⟪x 0 - x 6, v⟫)
    (l3 : 0 < ⟪x 5 - x 3, v⟫) : Path x s v 5 1 0 6 3 := by
  rw [inner_sub_left, sub_pos] at l1 l2 l3
  exact ⟨H.s1p.rot.rot.edge H.hx 0 H.a1 H.a0 F.a1 (neg_of_neg u0),
    H.s0q.edge H.hx 5 H.b0 H.a0 F.b0 (neg_of_neg u0),
    H.edge_0q F.b0 (neg_of_neg v4),
    H.edge_q.2.2.1 v2 (neg_of_neg F.b3),
    H.edge_p.2.2.1 u2 (neg_of_neg F.a3),
    .inl l1, .inl l2, .inr l3⟩

/-- The same outline, read from `1`. -/
theorem pathR' (H : Bip x s 5 6 U V) (F : Far U V v) (u0 : 0 < ⟪-U 0, v⟫) (u2 : 0 < ⟪U 2, v⟫)
    (v2 : 0 < ⟪V 2, v⟫) (v4 : 0 < ⟪-V 4, v⟫) (l1 : 0 < ⟪x 0 - x 6, v⟫) (l2 : 0 < ⟪x 5 - x 3, v⟫)
    (l3 : 0 < ⟪x 1 - x 5, v⟫) : Path x s v 1 0 6 3 5 := by
  rw [inner_sub_left, sub_pos] at l1 l2 l3
  exact ⟨H.s0q.edge H.hx 5 H.b0 H.a0 F.b0 (neg_of_neg u0),
    H.edge_0q F.b0 (neg_of_neg v4),
    H.edge_q.2.2.1 v2 (neg_of_neg F.b3),
    H.edge_p.2.2.1 u2 (neg_of_neg F.a3),
    H.s1p.rot.rot.edge H.hx 0 H.a1 H.a0 F.a1 (neg_of_neg u0),
    .inl l1, .inr l2, .inr l3⟩

/-- The outline `2 5 0 4 6`. -/
theorem pathS (H : Bip x s 5 6 U V) (F : Far U V v) (u0 : 0 < ⟪U 0, v⟫) (u2 : 0 < ⟪-U 2, v⟫)
    (v2 : 0 < ⟪-V 2, v⟫) (v4 : 0 < ⟪V 4, v⟫) (l1 : 0 < ⟪x 5 - x 0, v⟫) (l2 : 0 < ⟪x 0 - x 4, v⟫)
    (l3 : 0 < ⟪x 2 - x 6, v⟫) : Path x s v 2 5 0 4 6 := by
  rw [inner_sub_left, sub_pos] at l1 l2 l3
  exact ⟨H.edge_p.2.1 F.a1 (neg_of_neg u2),
    H.edge_p0 u0 (neg_of_neg F.a4),
    H.s4q.edge H.hx 5 H.b4 H.a4 v4 (neg_of_neg F.a4),
    H.s4q.rot.edge H.hx 3 H.b4 H.b3 v4 (neg_of_neg F.b3),
    H.edge_q.2.1 F.b1 (neg_of_neg v2),
    .inl l1, .inl l2, .inr l3⟩

/-- The outline `6 2 3 5 0`. -/
theorem pathT (H : Bip x s 5 6 U V) (F : Far U V v) (u0 : 0 < ⟪U 0, v⟫) (u2 : 0 < ⟪U 2, v⟫)
    (v2 : 0 < ⟪-V 2, v⟫) (v4 : 0 < ⟪-V 4, v⟫) (l1 : 0 < ⟪x 2 - x 3, v⟫) (l2 : 0 < ⟪x 0 - x 5, v⟫)
    (l3 : 0 < ⟪x 6 - x 0, v⟫) : Path x s v 6 2 3 5 0 := by
  rw [inner_sub_left, sub_pos] at l1 l2 l3
  exact ⟨H.edge_q.2.1 F.b1 (neg_of_neg v2),
    H.s2p.edge H.hx 6 H.a2 H.b2 u2 (neg_of_neg v2),
    H.edge_p.2.2.1 u2 (neg_of_neg F.a3),
    H.edge_p0 u0 (neg_of_neg F.a4),
    H.edge_0q F.b0 (neg_of_neg v4),
    .inl l1, .inr l2, .inr l3⟩

/-- The pentagon `0 1 2 3 4`. -/
theorem pathRing (H : Bip x s 5 6 U V) (a : ∀ i, 0 < ⟪U i, v⟫) (b : ∀ i, 0 < ⟪-V i, v⟫)
    (l1 : 0 < ⟪x 1 - x 2, v⟫) (l2 : 0 < ⟪x 4 - x 3, v⟫) (l3 : 0 < ⟪x 0 - x 4, v⟫) :
    Path x s v 0 1 2 3 4 := by
  rw [inner_sub_left, sub_pos] at l1 l2 l3
  have b' := fun i => neg_of_neg (b i)
  exact ⟨H.s0p.edge H.hx 6 H.a0 H.b0 (a 0) (b' 0),
    H.s1p.edge H.hx 6 H.a1 H.b1 (a 1) (b' 1),
    H.s2p.edge H.hx 6 H.a2 H.b2 (a 2) (b' 2),
    H.s3p.edge H.hx 6 H.a3 H.b3 (a 3) (b' 3),
    H.s4p.edge H.hx 6 H.a4 H.b4 (a 4) (b' 4),
    .inl l1, .inr l2, .inr l3⟩

/-! ### The sides of the face planes -/

theorem at_M (W : Cross x U V t α β) {N y : ℝ³} (h2 : ⟪N, x 2⟫ ≤ ⟪N, y⟫)
    (h3 : ⟪N, x 3⟫ ≤ ⟪N, y⟫) : 0 ≤ ⟪N, y - (x 3 + t • (x 2 - x 3))⟫ := by
  have e : ⟪N, y - (x 3 + t • (x 2 - x 3))⟫ =
      t * (⟪N, y⟫ - ⟪N, x 2⟫) + (1 - t) * (⟪N, y⟫ - ⟪N, x 3⟫) := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [e]
  exact add_nonneg (mul_nonneg W.t0.le (sub_nonneg.2 h2))
    (mul_nonneg (sub_nonneg.2 W.t1.le) (sub_nonneg.2 h3))

theorem under_M (W : Cross x U V t α β) {N y : ℝ³} (h2 : ⟪N, x 2⟫ < ⟪N, y⟫)
    (h3 : ⟪N, x 3⟫ < ⟪N, y⟫) : 0 < ⟪N, y - (x 3 + t • (x 2 - x 3))⟫ := by
  have e : ⟪N, y - (x 3 + t • (x 2 - x 3))⟫ =
      t * (⟪N, y⟫ - ⟪N, x 2⟫) + (1 - t) * (⟪N, y⟫ - ⟪N, x 3⟫) := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [e]
  exact add_pos (mul_pos W.t0 (sub_pos.2 h2)) (mul_pos (sub_pos.2 W.t1) (sub_pos.2 h3))

/-- The face planes at the points `p = x 5 - M` and `q = x 6 - M`. -/
structure Values (U V : Fin 5 → ℝ³) (α β : ℝ) (p q : ℝ³) : Prop where
  U0p : 0 < ⟪U 0, p⟫
  V4q : 0 < ⟪V 4, q⟫
  U2p : ⟪U 2, p⟫ = 0
  V2q : ⟪V 2, q⟫ = 0
  U2q : ⟪U 2, q⟫ < 0
  V2p : ⟪V 2, p⟫ < 0
  U0q : β * ⟪U 0, q⟫ = (1 - α) * ⟪U 0, p⟫
  V4p : α * ⟪V 4, p⟫ = (1 - β) * ⟪V 4, q⟫
  α0 : 0 < α
  β0 : 0 < β
  αβ : 1 < α + β

theorem Cross.values (W : Cross x U V t α β) {M p q : ℝ³} (hM : M = x 3 + t • (x 2 - x 3))
    (hp : p = x 5 - M) (hq : q = x 6 - M) : Values U V α β p q := by
  have E := W.e
  rw [← hM, ← hp, ← hq] at E
  have U0p : 0 < ⟪U 0, p⟫ := by
    rw [hp, hM]; exact under_M W (lt_of W.a0 2 5) (lt_of W.a0 3 5)
  have V4q : 0 < ⟪V 4, q⟫ := by
    rw [hq, hM]; exact under_M W (lt_of W.b4 2 6) (lt_of W.b4 3 6)
  have onM : ∀ N : ℝ³, ∀ y : ℝ³, ⟪N, x 2⟫ = ⟪N, y⟫ → ⟪N, x 3⟫ = ⟪N, y⟫ → ⟪N, y - M⟫ = 0 :=
    fun N y h2 h3 => by
      rw [hM, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right, h2, h3]
      ring
  have U2p : ⟪U 2, p⟫ = 0 := hp ▸ onM _ _ (eq_of W.a2 2 5) (eq_of W.a2 3 5)
  have V2q : ⟪V 2, q⟫ = 0 := hq ▸ onM _ _ (eq_of W.b2 2 6) (eq_of W.b2 3 6)
  have d5 : ∀ N : ℝ³, ⟪N, q⟫ - ⟪N, p⟫ = ⟪N, x 6⟫ - ⟪N, x 5⟫ := fun N => by
    rw [hp, hq, inner_sub_right, inner_sub_right]; ring
  have U2q : ⟪U 2, q⟫ < 0 := by linarith [d5 (U 2), lt_of W.a2 6 5]
  have V2p : ⟪V 2, p⟫ < 0 := by linarith [d5 (V 2), lt_of W.b2 5 6]
  have a5 : ∀ N : ℝ³, ⟪N, x 0⟫ = ⟪N, x 5⟫ → ⟪N, x 0 - M⟫ = ⟪N, p⟫ := fun N h => by
    rw [hp, inner_sub_right, inner_sub_right, h]
  have a6 : ∀ N : ℝ³, ⟪N, x 0⟫ = ⟪N, x 6⟫ → ⟪N, x 0 - M⟫ = ⟪N, q⟫ := fun N h => by
    rw [hq, inner_sub_right, inner_sub_right, h]
  have ea : ∀ N : ℝ³, ⟪N, x 0 - M⟫ = α * ⟪N, p⟫ + β * ⟪N, q⟫ := fun N => by
    rw [E, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have U0q : β * ⟪U 0, q⟫ = (1 - α) * ⟪U 0, p⟫ := by
    linear_combination a5 (U 0) (eq_of W.a0 0 5) - ea (U 0)
  have V4p : α * ⟪V 4, p⟫ = (1 - β) * ⟪V 4, q⟫ := by
    linear_combination a6 (V 4) (eq_of W.b4 0 6) - ea (V 4)
  have β0 : 0 < β := by
    have h : ⟪U 2, x 0 - M⟫ < 0 := by
      have e : ⟪U 2, x 0 - M⟫ = ⟪U 2, x 0⟫ - ⟪U 2, x 5⟫ := by
        have := U2p
        rw [hp, inner_sub_right] at this
        rw [inner_sub_right]; linarith
      linarith [lt_of W.a2 0 5]
    rw [ea, U2p, mul_zero, zero_add] at h
    exact pos_of_mul_neg_left h U2q.le
  have α0 : 0 < α := by
    have h : ⟪V 2, x 0 - M⟫ < 0 := by
      have e : ⟪V 2, x 0 - M⟫ = ⟪V 2, x 0⟫ - ⟪V 2, x 6⟫ := by
        have := V2q
        rw [hq, inner_sub_right] at this
        rw [inner_sub_right]; linarith
      linarith [lt_of W.b2 0 6]
    rw [ea, V2q, mul_zero, add_zero] at h
    exact pos_of_mul_neg_left h V2p.le
  refine ⟨U0p, V4q, U2p, V2q, U2q, V2p, U0q, V4p, α0, β0, ?_⟩
  have h : ⟪U 0, q⟫ < ⟪U 0, p⟫ := by linarith [d5 (U 0), lt_of W.a0 6 5]
  have k := mul_lt_mul_of_pos_left h β0
  rw [U0q] at k
  have := lt_of_mul_lt_mul_right k U0p.le
  linarith

/-- The vertex `1`, from `0`: toward the apex `5`, and in the direction of the side `23`. -/
theorem Cross.one (W : Cross x U V t α β) :
    ∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ x 1 - x 0 = r • (x 5 - x 0) + z • (x 2 - x 3) := by
  obtain ⟨s, H⟩ := W.bip
  have e0 : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have n0 : U 0 ≠ 0 := fun h => by
    have := lt_of W.a0 2 0; rw [h] at this; simp at this
  have U0e : ⟪U 0, x 5 - x 0⟫ = 0 := on W.a0 5 0
  obtain ⟨r, z, k⟩ := span_two (y := x 1 - x 0) (d := x 2 - x 3) n0 U0e W.k0 (on W.a0 1 0)
    (fun c h => by
      have n := W.k4
      rw [h, real_inner_smul_right, on W.a4 5 0, mul_zero] at n
      exact lt_irrefl _ n) e0
  have ev : ∀ N : ℝ³, ⟪N, x 1 - x 0⟫ = r * ⟪N, x 5 - x 0⟫ + z * ⟪N, x 2 - x 3⟫ := fun N => by
    rw [k, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have r0 : 0 < r := by
    have a1 : ⟪V 4, x 1 - x 0⟫ < 0 := off W.b4 1 0
    have a2 : ⟪V 4, x 5 - x 0⟫ < 0 := off W.b4 5 0
    rw [ev, W.l4, mul_zero, add_zero] at a1
    exact pos_of_mul_neg_left a1 a2.le
  have z0 : 0 < z := by
    have a1 := ev (V 0)
    rw [on W.b0 1 0] at a1
    have a2 : ⟪V 0, x 5 - x 0⟫ < 0 := off W.b0 5 0
    refine pos_of_mul_pos_left (b := ⟪V 0, x 2 - x 3⟫) ?_ W.l0.le
    linarith [mul_neg_of_pos_of_neg r0 a2]
  refine ⟨r, z, r0, ?_, z0, k⟩
  have a1 : ⟪U 1, x 1 - x 0⟫ = ⟪U 1, x 5 - x 0⟫ := by
    rw [inner_sub_right, inner_sub_right, eq_of W.a1 1 5]
  have a2 : 0 < ⟪U 1, x 5 - x 0⟫ := off' W.a1 5 0
  have a3 : 0 < ⟪U 1, x 2 - x 3⟫ := off' W.a1 2 3
  rw [ev] at a1
  have h : 0 < (1 - r) * ⟪U 1, x 5 - x 0⟫ := by linarith [mul_pos z0 a3]
  have := pos_of_mul_pos_left h a2.le
  linarith

/-- The vertex `4`, from `0`. -/
theorem Cross.four (W : Cross x U V t α β) :
    ∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ x 4 - x 0 = r • (x 6 - x 0) - z • (x 2 - x 3) := by
  obtain ⟨r, z, h1, h2, h3, e⟩ := W.mirror.one
  change x 4 - x 0 = r • (x 6 - x 0) + z • (x 3 - x 2) at e
  refine ⟨r, z, h1, h2, h3, ?_⟩
  rw [e]; module

theorem Cross.far (W : Cross x U V t α β) (y : ℝ³) :
    ∀ N ∈ [U 1, -U 3, -U 4, V 0, V 1, -V 3], Pos (x 2 - x 3) y N := by
  have neg : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ < 0 → Pos (x 2 - x 3) y (-N) := fun N h =>
    .inl (by rw [inner_neg_left]; exact neg_pos.2 h)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.inl (off' W.a1 2 3), neg _ (off W.a3 2 3), neg _ W.k4, .inl W.l0, .inl (off' W.b1 2 3),
    neg _ (off W.b3 2 3)⟩

/-! ### Heights in the view along the side -/

/-- If the solid is not locally Rupert, then in the view along the side, `0` is not strictly
between `5` and `6` with `5` below. -/
theorem Cross.not_between (W : Cross x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x))
    (h1 : ⟪x 2 - x 3, x 0 - x 5⟫ > 0) (h2 : ⟪x 2 - x 3, x 6 - x 0⟫ > 0) : False := by
  obtain ⟨s, H⟩ := W.bip
  have dd : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  have face : ∀ N : ℝ³, 0 ≤ ⟪N, x 2 - x 3⟫ → 0 < ⟪N, x 5 - x 6⟫ →
      Pos (x 2 - x 3) (x 5 - x 6) N := fun _ a b => pos_of_nonneg a b
  have flip : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → ⟪N, x 5 - x 6⟫ < 0 →
      Pos (x 2 - x 3) (x 5 - x 6) (-N) := fun N a b => .inr
    ⟨by rw [inner_neg_left, a, neg_zero], by rw [inner_neg_left]; exact neg_pos.2 b⟩
  have high : ∀ N : ℝ³, 0 < ⟪x 2 - x 3, N⟫ → Pos (x 2 - x 3) (x 5 - x 6) N := fun N a =>
    .inl (by rwa [real_inner_comm])
  refine hL (unimodal H (u := x 2 - x 3) (y := x 5 - x 6) (a := 6) (b := 2) (c := 3) (d := 5) (e := 0)
    (L := [U 1, -U 3, -U 4, V 0, V 1, -V 3] ++ [U 0, U 2, -V 2, -V 4, x 2 - x 3, x 0 - x 5,
      x 6 - x 0]) ?_ (fun v h => ?_) (by simp))
  · refine List.forall_mem_append.2 ⟨W.far _, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨face _ W.k0.ge (off' W.a0 5 6), face _ (on W.a2 2 3).ge (off' W.a2 5 6),
      flip _ (on W.b2 2 3) (off W.b2 5 6), flip _ W.l4 (off W.b4 5 6), high _ dd, high _ h1,
      high _ h2⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at h
    obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, g1, g2, g3, g4, g5, g6, g7⟩ := h
    exact pathT H ⟨f1, f2, f3, f4, f5, f6⟩ g1 g2 g3 g4 g5 g6 g7

/-- The signs of the faces that contain the direction of the side `23`, in the views with tilts
toward `-p` and `-q`. -/
theorem Cross.signsR (W : Cross x U V t α β) (α1 : α ≤ 1) (β1 : β ≤ 1)
    {m n : ℝ} (m0 : 0 < m) (n0 : 0 < n) {M y : ℝ³} (hM : M = x 3 + t • (x 2 - x 3))
    (hy : y = -(m • (x 5 - M) + n • (x 6 - M))) :
    ∀ N ∈ [-U 0, U 2, V 2, -V 4], Pos (x 2 - x 3) y N := by
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  have F := W.values hM hp hq
  rw [← hp, ← hq] at hy
  have ey : ∀ N : ℝ³, ⟪N, y⟫ = -(m * ⟪N, p⟫ + n * ⟪N, q⟫) := fun N => by
    rw [hy, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have U0q : 0 ≤ ⟪U 0, q⟫ := by
    refine nonneg_of_mul_nonneg_right (a := β) ?_ F.β0
    rw [F.U0q]; exact mul_nonneg (sub_nonneg.2 α1) F.U0p.le
  have V4p : 0 ≤ ⟪V 4, p⟫ := by
    refine nonneg_of_mul_nonneg_right (a := α) ?_ F.α0
    rw [F.V4p]; exact mul_nonneg (sub_nonneg.2 β1) F.V4q.le
  have pos : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → 0 < ⟪N, y⟫ → Pos (x 2 - x 3) y N :=
    fun _ a b => .inr ⟨a, b⟩
  have neg : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → ⟪N, y⟫ < 0 → Pos (x 2 - x 3) y (-N) :=
    fun N a b => .inr ⟨by rw [inner_neg_left, a, neg_zero],
      by rw [inner_neg_left]; exact neg_pos.2 b⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨neg _ W.k0 ?_, pos _ (on W.a2 2 3) ?_, pos _ (on W.b2 2 3) ?_, neg _ W.l4 ?_⟩
  · rw [ey]; linarith [mul_pos m0 F.U0p, mul_nonneg n0.le U0q]
  · rw [ey, F.U2p]; linarith [mul_neg_of_pos_of_neg n0 F.U2q]
  · rw [ey, F.V2q]; linarith [mul_neg_of_pos_of_neg m0 F.V2p]
  · rw [ey]; linarith [mul_pos n0 F.V4q, mul_nonneg m0.le V4p]

/-- The pentagon `1 0 6 3 5` next to the view along the side, with tilts toward `-p` and `-q`. -/
theorem Cross.tiltR (W : Cross x U V t α β) (H : Bip x s 5 6 U V) (α1 : α ≤ 1) (β1 : β ≤ 1)
    {m n : ℝ} (m0 : 0 < m) (n0 : 0 < n) {M y : ℝ³} (hM : M = x 3 + t • (x 2 - x 3))
    (hy : y = -(m • (x 5 - M) + n • (x 6 - M)))
    (l1 : Pos (x 2 - x 3) y (x 0 - x 6)) (l2 : Pos (x 2 - x 3) y (x 5 - x 3))
    (l3 : Pos (x 2 - x 3) y (x 1 - x 5)) : IsLocallyRupert (univ.image x) := by
  refine unimodal H (u := x 2 - x 3) (y := y) (a := 1) (b := 0) (c := 6) (d := 3) (e := 5)
    (L := [U 1, -U 3, -U 4, V 0, V 1, -V 3] ++ ([-U 0, U 2, V 2, -V 4] ++ [x 0 - x 6,
      x 5 - x 3, x 1 - x 5])) ?_ (fun v h => ?_) (by simp)
  · refine List.forall_mem_append.2 ⟨W.far _,
      List.forall_mem_append.2 ⟨W.signsR α1 β1 m0 n0 hM hy, ?_⟩⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨l1, l2, l3⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at h
    obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, ⟨g1, g2, g3, g4⟩, g5, g6, g7⟩ := h
    exact pathR' H ⟨f1, f2, f3, f4, f5, f6⟩ g1 g2 g3 g4 g5 g6 g7

/-- If the solid is not locally Rupert, then in the view along the side, `0` is not strictly
between `5` and `6` with `6` below. -/
theorem Cross.not_between' (W : Cross x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x))
    (α1 : α ≤ 1) (β1 : β ≤ 1)
    (h1 : ⟪x 2 - x 3, x 5 - x 0⟫ > 0) (h2 : ⟪x 2 - x 3, x 0 - x 6⟫ > 0) : False := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨d, hd⟩ : ∃ d, d = x 2 - x 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have dd : 0 < ⟪d, d⟫ := by
    rw [hd]; exact real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  obtain ⟨r, z, r0, r1, z0, e1⟩ := W.one
  obtain ⟨r', z', r0', r1', z0', e4⟩ := W.four
  rw [← hd] at h1 h2 e1 e4
  have high : ∀ (y N : ℝ³), 0 < ⟪d, N⟫ → Pos (x 2 - x 3) y N := fun y N a =>
    .inl (by rwa [← hd, real_inner_comm])
  have l10 : 0 < ⟪d, x 1 - x 0⟫ := by
    rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_pos r0 h1, mul_pos z0 dd]
  have B : ⟪d, x 5 - x 3⟫ = ⟪d, x 5 - M⟫ + t * ⟪d, d⟫ := by
    rw [hM, ← hd, ← real_inner_smul_right, ← inner_add_right]; congr 1; abel
  by_cases hb : 0 < ⟪d, x 5 - x 3⟫
  · obtain ⟨y, hy⟩ : ∃ y, y = -((1 : ℝ) • (x 5 - M) + (1 : ℝ) • (x 6 - M)) := ⟨_, rfl⟩
    refine hL (unimodal H (u := x 2 - x 3) (y := y) (a := 5) (b := 1) (c := 0) (d := 6) (e := 3)
      (L := [U 1, -U 3, -U 4, V 0, V 1, -V 3] ++ ([-U 0, U 2, V 2, -V 4] ++ [x 1 - x 0,
        x 0 - x 6, x 5 - x 3])) ?_ (fun v h => ?_) (by simp))
    · refine List.forall_mem_append.2 ⟨W.far _,
        List.forall_mem_append.2 ⟨W.signsR α1 β1 one_pos one_pos hM hy, ?_⟩⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨high _ _ l10, high _ _ h2, high _ _ hb⟩
    · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at h
      obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, ⟨g1, g2, g3, g4⟩, g5, g6, g7⟩ := h
      exact pathR H ⟨f1, f2, f3, f4, f5, f6⟩ g1 g2 g3 g4 g5 g6 g7
  have q0 : ⟪d, x 6 - M⟫ < 0 := by
    have P0 : ⟪d, x 5 - M⟫ ≤ 0 := by
      linarith [mul_pos W.t0 dd, not_lt.1 hb]
    have e : ⟪d, x 6 - M⟫ = ⟪d, x 5 - M⟫ - ⟪d, x 5 - x 0⟫ - ⟪d, x 0 - x 6⟫ := by
      rw [← inner_sub_right, ← inner_sub_right]; congr 1; abel
    linarith
  have l04 : 0 < ⟪d, x 0 - x 4⟫ := by
    have e : ⟪d, x 0 - x 4⟫ = r' * ⟪d, x 0 - x 6⟫ + z' * ⟪d, d⟫ := by
      rw [← neg_sub (x 4), e4, ← neg_sub (x 6), inner_neg_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, inner_neg_right]
      ring
    rw [e]; linarith [mul_pos r0' h2, mul_pos z0' dd]
  have l26 : 0 < ⟪d, x 2 - x 6⟫ := by
    have e : ⟪d, x 2 - x 6⟫ = (1 - t) * ⟪d, d⟫ - ⟪d, x 6 - M⟫ := by
      rw [← real_inner_smul_right, ← inner_sub_right]; congr 1; rw [hM, hd]; module
    rw [e]; linarith [mul_pos (sub_pos.2 W.t1) dd]
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  have F := W.values hM hp hq
  have U0q : 0 ≤ ⟪U 0, q⟫ := by
    refine nonneg_of_mul_nonneg_right (a := β) ?_ F.β0
    rw [F.U0q]; exact mul_nonneg (sub_nonneg.2 α1) F.U0p.le
  have V4p : 0 ≤ ⟪V 4, p⟫ := by
    refine nonneg_of_mul_nonneg_right (a := α) ?_ F.α0
    rw [F.V4p]; exact mul_nonneg (sub_nonneg.2 β1) F.V4q.le
  have pos : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → 0 < ⟪N, p + q⟫ → Pos (x 2 - x 3) (p + q) N :=
    fun _ a b => .inr ⟨a, b⟩
  have neg : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → ⟪N, p + q⟫ < 0 → Pos (x 2 - x 3) (p + q) (-N) :=
    fun N a b => .inr ⟨by rw [inner_neg_left, a, neg_zero],
      by rw [inner_neg_left]; exact neg_pos.2 b⟩
  refine hL (unimodal H (u := x 2 - x 3) (y := p + q) (a := 2) (b := 5) (c := 0) (d := 4) (e := 6)
    (L := [U 1, -U 3, -U 4, V 0, V 1, -V 3] ++ [U 0, -U 2, -V 2, V 4, x 5 - x 0, x 0 - x 4,
      x 2 - x 6]) ?_ (fun v h => ?_) (by simp))
  · refine List.forall_mem_append.2 ⟨W.far _, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨pos _ W.k0 ?_, neg _ (on W.a2 2 3) ?_, neg _ (on W.b2 2 3) ?_, pos _ W.l4 ?_,
      high _ _ h1, high _ _ l04, high _ _ l26⟩
    · rw [inner_add_right]; linarith [F.U0p]
    · rw [inner_add_right, F.U2p, zero_add]; exact F.U2q
    · rw [inner_add_right, F.V2q, add_zero]; exact F.V2p
    · rw [inner_add_right]; linarith [F.V4q]
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at h
    obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, g1, g2, g3, g4, g5, g6, g7⟩ := h
    exact pathS H ⟨f1, f2, f3, f4, f5, f6⟩ g1 g2 g3 g4 g5 g6 g7

/-! ### The view along an apex edge -/

theorem nonneg_of_small {a b : ℝ} (h : ∀ m n : ℝ, 0 < m → 0 < n → 0 ≤ m * a + n * b) : 0 ≤ a := by
  by_contra! ha
  have c : 0 < -a / (2 * (|b| + 1)) := div_pos (neg_pos.2 ha) (by positivity)
  have k := h 1 _ one_pos c
  have e : -a / (2 * (|b| + 1)) * (|b| + 1) = -a / 2 := by field_simp
  have := mul_le_mul_of_nonneg_left (le_abs_self b) c.le
  rw [mul_add, mul_one] at e
  linarith

/-- The case that `0` is at least as high as `5` and `6`. -/
theorem Cross.high (W : Cross x U V t α β) (hL : ¬ IsLocallyRupert (univ.image x))
    (α1 : α ≤ 1) (β1 : β ≤ 1)
    (h5 : 0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫) (h6 : 0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫) : False := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨d, hd⟩ : ∃ d, d = x 2 - x 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  have F := W.values hM hp hq
  have E := W.e
  rw [← hM, ← hp, ← hq] at E
  have dd : 0 < ⟪d, d⟫ := by
    rw [hd]; exact real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))
  obtain ⟨r, z, r0, r1, z0, e1⟩ := W.one
  obtain ⟨r', z', r0', r1', z0', e4⟩ := W.four
  rw [← hd] at h5 h6 e1 e4
  -- the heights of `5`, `6` and `0` above `M`
  have k5 : ⟪d, x 0 - x 5⟫ = ⟪d, x 0 - M⟫ - ⟪d, p⟫ := by
    rw [hp, ← inner_sub_right]; congr 1; abel
  have k6 : ⟪d, x 0 - x 6⟫ = ⟪d, x 0 - M⟫ - ⟪d, q⟫ := by
    rw [hq, ← inner_sub_right]; congr 1; abel
  have ka : ⟪d, x 0 - M⟫ = α * ⟪d, p⟫ + β * ⟪d, q⟫ := by
    rw [E, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have L0 : 0 < α + β - 1 := sub_pos.2 F.αβ
  have P0 : 0 ≤ ⟪d, p⟫ := by
    refine nonneg_of_mul_nonneg_right (a := α + β - 1) ?_ L0
    have a := mul_le_mul_of_nonneg_left
      (show (1 - β) * ⟪d, q⟫ ≤ α * ⟪d, p⟫ by linarith) F.β0.le
    have b := mul_le_mul_of_nonneg_left
      (show (1 - α) * ⟪d, p⟫ ≤ β * ⟪d, q⟫ by linarith) (sub_nonneg.2 β1)
    linear_combination a + b
  have l15 : 0 < ⟪d, x 1 - x 5⟫ := by
    have e : ⟪d, x 1 - x 5⟫ = (1 - r) * ⟪d, x 0 - x 5⟫ + z * ⟪d, d⟫ := by
      have : x 1 - x 5 = (x 1 - x 0) - (x 5 - x 0) := by abel
      rw [this, e1, ← neg_sub (x 0), inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_neg_right]
      ring
    rw [e]; linarith [mul_nonneg (sub_nonneg.2 r1.le) h5, mul_pos z0 dd]
  have l53 : 0 < ⟪d, x 5 - x 3⟫ := by
    have e : ⟪d, x 5 - x 3⟫ = ⟪d, p⟫ + t * ⟪d, d⟫ := by
      rw [← real_inner_smul_right, ← inner_add_right, hp, hM, ← hd]; congr 1; abel
    rw [e]; linarith [mul_pos W.t0 dd]
  have high : ∀ (y N : ℝ³), 0 < ⟪d, N⟫ → Pos (x 2 - x 3) y N := fun y N a =>
    .inl (by rwa [← hd, real_inner_comm])
  have level : ∀ (y N : ℝ³), ⟪d, N⟫ = 0 → 0 < ⟪N, y⟫ → Pos (x 2 - x 3) y N := fun y N a b =>
    .inr ⟨by rwa [← hd, real_inner_comm], b⟩
  -- `0` is level with `6`
  have D6 : ⟪d, x 0 - x 6⟫ = 0 := by
    refine le_antisymm (not_lt.1 fun h => hL ?_) h6
    exact W.tiltR H α1 β1 one_pos one_pos hM rfl (high _ _ h) (high _ _ l53) (high _ _ l15)
  -- the view `w = x 0 - x 6`
  obtain ⟨w, hw⟩ : ∃ w, w = x 0 - x 6 := ⟨_, rfl⟩
  have dw : ⟪d, w⟫ = 0 := hw ▸ D6
  have waq : w = (x 0 - M) - q := by rw [hw, hq]; abel
  have side : ∀ m n : ℝ, 0 < m → 0 < n → 0 ≤ m * ⟪w, p⟫ + n * ⟪w, q⟫ := by
    intro m n m0 n0
    by_contra! k
    refine hL (W.tiltR H α1 β1 m0 n0 hM rfl (level _ _ (hw ▸ dw) ?_) (high _ _ l53)
      (high _ _ l15))
    rw [← hw, ← hp, ← hq, inner_neg_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    linarith
  have wp : 0 ≤ ⟪w, p⟫ := nonneg_of_small side
  have wq : 0 ≤ ⟪w, q⟫ := nonneg_of_small (b := ⟪w, p⟫) fun m n m0 n0 => by
    linarith [side n m n0 m0]
  have w0 : w ≠ 0 := hw ▸ sub_ne_zero.2 (H.hx.ne (by decide))
  have ww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 w0
  have wa : ⟪w, x 0 - M⟫ = ⟪w, w⟫ + ⟪w, q⟫ := by
    have : x 0 - M = w + q := by rw [waq]; abel
    rw [this, inner_add_right]
  have wd : ⟪w, d⟫ = 0 := by rw [real_inner_comm]; exact dw
  -- heights above `M` in the view `w`
  have m1 : ⟪w, x 1 - M⟫ = (1 - r) * ⟪w, x 0 - M⟫ + r * ⟪w, p⟫ := by
    have a : x 1 - M = (x 0 - M) + (x 1 - x 0) := by abel
    have b : x 5 - x 0 = p - (x 0 - M) := by rw [hp]; abel
    rw [a, e1, b]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, wd]
    ring
  have m4 : ⟪w, x 4 - M⟫ = (1 - r') * ⟪w, x 0 - M⟫ + r' * ⟪w, q⟫ := by
    have a : x 4 - M = (x 0 - M) + (x 4 - x 0) := by abel
    have b : x 6 - x 0 = q - (x 0 - M) := by rw [hq]; abel
    rw [a, e4, b]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, wd]
    ring
  have m2 : ⟪w, x 2 - M⟫ = 0 := by
    have a : x 2 - M = (1 - t) • d := by rw [hM, hd]; module
    rw [a, real_inner_smul_right, wd, mul_zero]
  have m3 : ⟪w, x 3 - M⟫ = 0 := by
    have a : x 3 - M = -(t • d) := by rw [hM, hd]; module
    rw [a, inner_neg_right, real_inner_smul_right, wd, mul_zero, neg_zero]
  have a0 : 0 < ⟪w, x 0 - M⟫ := by rw [wa]; linarith
  have diff : ∀ i j : Fin 7, ⟪x i - x j, w⟫ = ⟪w, x i - M⟫ - ⟪w, x j - M⟫ := fun i j => by
    rw [real_inner_comm, ← inner_sub_right]; congr 1; abel
  have l12 : 0 < ⟪x 1 - x 2, w⟫ := by
    rw [diff, m1, m2, sub_zero]
    linarith [mul_pos (sub_pos.2 r1) a0, mul_nonneg r0.le wp]
  have l43 : 0 < ⟪x 4 - x 3, w⟫ := by
    rw [diff, m4, m3, sub_zero]
    linarith [mul_pos (sub_pos.2 r1') a0, mul_nonneg r0'.le wq]
  have l04 : 0 < ⟪x 0 - x 4, w⟫ := by
    rw [diff, m4, wa]; linarith [mul_pos r0' ww]
  -- all faces at `5` are visible, and all faces at `6` are hidden
  have Uw : ∀ i, 0 ≤ ⟪U i, w⟫ := by
    intro i
    have h : (⟪U i, x 2⟫ ≤ ⟪U i, x 5⟫ ∧ ⟪U i, x 3⟫ ≤ ⟪U i, x 5⟫) ∧ ⟪U i, x 0⟫ ≤ ⟪U i, x 5⟫ := by
      fin_cases i
      · exact ⟨⟨(lt_of W.a0 2 5).le, (lt_of W.a0 3 5).le⟩, (eq_of W.a0 0 5).le⟩
      · exact ⟨⟨(eq_of W.a1 2 5).le, (lt_of W.a1 3 5).le⟩, (lt_of W.a1 0 5).le⟩
      · exact ⟨⟨(eq_of W.a2 2 5).le, (eq_of W.a2 3 5).le⟩, (lt_of W.a2 0 5).le⟩
      · exact ⟨⟨(lt_of W.a3 2 5).le, (eq_of W.a3 3 5).le⟩, (lt_of W.a3 0 5).le⟩
      · exact ⟨⟨(lt_of W.a4 2 5).le, (lt_of W.a4 3 5).le⟩, (eq_of W.a4 0 5).le⟩
    have k1 : 0 ≤ ⟪U i, p⟫ := by rw [hp, hM]; exact at_M W h.1.1 h.1.2
    have k2 : 0 ≤ ⟪U i, p - (x 0 - M)⟫ := by
      have : p - (x 0 - M) = x 5 - x 0 := by rw [hp]; abel
      rw [this, inner_sub_right]; exact sub_nonneg.2 h.2
    have e : β • w = (α + β - 1) • p + (1 - β) • (p - (x 0 - M)) := by
      rw [waq, E]; module
    have k := congrArg (fun y => ⟪U i, y⟫) e
    simp only [inner_add_right, real_inner_smul_right] at k
    refine nonneg_of_mul_nonneg_right (a := β) ?_ F.β0
    rw [k]
    exact add_nonneg (mul_nonneg L0.le k1) (mul_nonneg (sub_nonneg.2 β1) k2)
  have Vw : ∀ i, ⟪V i, w⟫ ≤ 0 := by
    intro i
    have h : ⟪V i, x 0⟫ ≤ ⟪V i, x 6⟫ := by
      fin_cases i
      · exact (eq_of W.b0 0 6).le
      · exact (lt_of W.b1 0 6).le
      · exact (lt_of W.b2 0 6).le
      · exact (lt_of W.b3 0 6).le
      · exact (eq_of W.b4 0 6).le
    rw [hw, inner_sub_right]; exact sub_nonpos.2 h
  have U56 : ∀ i, 0 < ⟪U i, x 5 - x 6⟫ := by
    intro i; fin_cases i
    exacts [off' W.a0 5 6, off' W.a1 5 6, off' W.a2 5 6, off' W.a3 5 6, off' W.a4 5 6]
  have V56 : ∀ i, ⟪V i, x 5 - x 6⟫ < 0 := by
    intro i; fin_cases i
    exacts [off W.b0 5 6, off W.b1 5 6, off W.b2 5 6, off W.b3 5 6, off W.b4 5 6]
  refine hL (unimodal H (u := w) (y := x 5 - x 6) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4)
    (L := [U 0, U 1, U 2, U 3, U 4, -V 0, -V 1, -V 2, -V 3, -V 4, x 1 - x 2, x 4 - x 3,
      x 0 - x 4]) ?_ (fun v h => ?_) (by simp))
  · have a : ∀ i, Pos w (x 5 - x 6) (U i) := fun i => pos_of_nonneg (Uw i) (U56 i)
    have b : ∀ i, Pos w (x 5 - x 6) (-V i) := fun i => pos_of_nonneg
      (by rw [inner_neg_left]; exact neg_nonneg.2 (Vw i))
      (by rw [inner_neg_left]; exact neg_pos.2 (V56 i))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨a 0, a 1, a 2, a 3, a 4, b 0, b 1, b 2, b 3, b 4, .inl l12, .inl l43, .inl l04⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
    obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, g1, g2, g3⟩ := h
    refine pathRing H (fun i => ?_) (fun i => ?_) g1 g2 g3
    · fin_cases i
      exacts [a0, a1, a2, a3, a4]
    · fin_cases i
      exacts [b0, b1, b2, b3, b4]

theorem Cross.isLocallyRupert (W : Cross x U V t α β) (α1 : α ≤ 1) (β1 : β ≤ 1) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have flip : ∀ a b : Fin 7, ⟪x 2 - x 3, x a - x b⟫ = -⟪x 2 - x 3, x b - x a⟫ := fun a b => by
    rw [← neg_sub (x b), inner_neg_right]
  have low : ⟪x 2 - x 3, x 0 - x 5⟫ ≤ 0 → ⟪x 2 - x 3, x 0 - x 6⟫ ≤ 0 → False := by
    intro h5 h6
    have hL' : ¬ IsLocallyRupert (univ.image fun i => x (σ i)) := by
      have : (univ.image fun i => x (σ i)) = univ.image x := by
        have : univ.image σ = univ := by decide
        conv_rhs => rw [← this, image_image]
        rfl
      rwa [this]
    have n : ∀ y : ℝ³, ⟪x 3 - x 2, y⟫ = -⟪x 2 - x 3, y⟫ := fun y => by
      rw [← neg_sub, inner_neg_left]
    refine W.mirror.high hL' β1 α1 ?_ ?_
    · change 0 ≤ ⟪x 3 - x 2, x 0 - x 6⟫
      rw [n]; exact neg_nonneg.2 h6
    · change 0 ≤ ⟪x 3 - x 2, x 0 - x 5⟫
      rw [n]; exact neg_nonneg.2 h5
  rcases le_or_gt 0 ⟪x 2 - x 3, x 0 - x 5⟫ with h5 | h5 <;>
    rcases le_or_gt 0 ⟪x 2 - x 3, x 0 - x 6⟫ with h6 | h6
  · exact W.high hL α1 β1 h5 h6
  · rcases h5.lt_or_eq with h | h
    · exact W.not_between hL h (by rw [flip]; exact neg_pos.2 h6)
    · exact low h.ge h6.le
  · rcases h6.lt_or_eq with h | h
    · exact W.not_between' hL α1 β1 (by rw [flip]; exact neg_pos.2 h5) h
    · exact low h5.le h.ge
  · exact low h5.le h6.le

end SideParallelToTwoFacesSmall

theorem bipyramidWithASideParallelToTwoFacesAndSmallCoefficientsIsLocallyRupert :
    BipyramidWithASideParallelToTwoFacesAndSmallCoefficientsIsLocallyRupert := by
  intro x U V t α β a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l4 l0 k4 t0 t1 e α1 β1 A
  exact SideParallelToTwoFacesSmall.Cross.isLocallyRupert
    (SideParallelToTwoFacesSmall.Cross.map
      ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l4, l0, k4, t0, t1, e⟩ A) α1 β1

/-! ## An example -/

namespace SideParallelToTwoFacesSmall

/-- The hypotheses can be satisfied. -/
noncomputable def pts : Fin 7 → ℝ³ :=
  ![!₂[0, 6, 6], !₂[2, 7, 3], !₂[2, 0, 0], !₂[-2, 0, 0], !₂[-2, 3, 7], !₂[0, 8, 0], !₂[0, 0, 8]]

theorem pts_isLocallyRupert : IsLocallyRupert (univ.image pts) := by
  have face : ∀ (s : Finset (Fin 7)) (a b c h : ℝ),
      (∀ j : Fin 7, (j ∈ s → ⟪(!₂[a, b, c] : ℝ³), pts j⟫ = h) ∧
        (j ∉ s → ⟪(!₂[a, b, c] : ℝ³), pts j⟫ < h)) → IsOuterNormal pts s !₂[a, b, c] :=
    fun s a b c h H => PlaneThroughTwoEdges.outer_of h H
  refine bipyramidWithASideParallelToTwoFacesAndSmallCoefficientsIsLocallyRupert pts
    ![!₂[0, 3, 1], !₂[12, 3, -7], !₂[0, 0, -1], !₂[-28, 7, -3], !₂[-4, 3, 1]]
    ![!₂[4, 1, 3], !₂[28, -3, 7], !₂[0, -1, 0], !₂[-12, -7, 3], !₂[0, 1, 3]]
    (1 / 2) (3 / 4) (3 / 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (LinearEquiv.refl ℝ ℝ³)
  · refine face {0, 1, 5} (0) (3) (1) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {1, 2, 5} (12) (3) (-7) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {2, 3, 5} (0) (0) (-1) (0) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {3, 4, 5} (-28) (7) (-3) (56) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {0, 4, 5} (-4) (3) (1) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {0, 1, 6} (4) (1) (3) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {1, 2, 6} (28) (-3) (7) (56) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {2, 3, 6} (0) (-1) (0) (0) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {3, 4, 6} (-12) (-7) (3) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · refine face {0, 4, 6} (0) (1) (3) (24) fun j => ?_
    fin_cases j <;> norm_num [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [pts] <;> norm_num

end SideParallelToTwoFacesSmall

end MinimalityExtra
