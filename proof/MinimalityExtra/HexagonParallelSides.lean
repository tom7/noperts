module

public import MinimalityExtra.HexagonContactLine
public import MinimalityExtra.OutlineSeparation

@[expose] public section

/-!
# Hexagonal outlines whose corners are separated by height

The outline is `l M w L m W`; the path `r` lists it as `m L w M l W`. The first two theorems are the cases of six
corners of `MinimalityExtra/OutlineSeparation.lean`.

* `isLocallyRupert_of_parallel_sides`: views near a view `u` in which the side `Wl` is parallel to `wL`, with `L, m, W` lower than `l, M, w`. The
  outline is needed only at the nearby views.
* `isLocallyRupert_of_farthest_vertex`: one side is fixed, any other corner is the farthest one from it, and its height separates the corners
  on the two ways to it.
* `isLocallyRupert_of_parallel_sides_cell`, `isLocallyRupert_of_farthest_corner_cell`: the same for the tetrahedron with three caps, in views with
  the hub on the side `wM` of the shadow.

The first two theorems prove the statements
`HexagonalParallelSidesUnequalArcsLocally` and
`HexagonalSeparatingFarthestCornerLocally` of `MinimalityExtra.lean`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SeparatedHeights

theorem outline_shift {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³} {r : Fin 6 → Fin n} (h : HasOutline x u r) : HasOutline x u fun i => r (i + 1) :=
  ⟨h.1, fun i => h.2 (i + 1)⟩

/-! ### Parallel sides -/

/-- **Two parallel sides, and a gap in height between the two arcs.** Let `u` be a limit of views with the outline `l M w L m W`, on both sides of the
plane of views in which `Wl` is parallel to `wL`. Suppose that at `u` the four other sides are not parallel to `wL` and turn as in a convex hexagon,
that
`l` and `W` have different shadows, and that a level `τ` separates `L, m, W` from `l, M, w`. Then the solid is locally Rupert. (`u` itself need not
have this outline.) -/
theorem isLocallyRupert_of_parallel_sides {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u l M w L m W : ℝ³} {τ : ℝ} (hr : Function.Injective r)
    (hx : (fun i => x (r i)) = ![m, L, w, M, l, W])
    (pos : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ 0 < det3 v (w - L) (l - W)) (neg : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ det3 v (w - L) (l - W) < 0)
    (n2 : 0 < det3 u (w - L) (w - M) * det3 u (w - L) (M - l)) (n4 : det3 u (w - L) (w - M) * det3 u (w - L) (W - m) < 0)
    (n5 : det3 u (w - L) (w - M) * det3 u (w - L) (m - L) < 0) (lW : cross u (l - W) ≠ 0)
    (zL : ⟪u, L⟫ < τ) (zm : ⟪u, m⟫ < τ) (zW : ⟪u, W⟫ < τ) (zl : τ < ⟪u, l⟫) (zM : τ < ⟪u, M⟫) (zw : τ < ⟪u, w⟫) :
    IsLocallyRupert (univ.image x) := by
  have p : ∀ i, x (r i) = ![m, L, w, M, l, W] i := fun i => congrFun hx i
  have rot : ∀ v, HasOutline x v r → HasOutline x v fun i => r (i + 1) := fun _ h => outline_shift h
  have e : ∀ i : Fin 6, x (r (i + 1)) = ![L, w, M, l, W, m] i := fun i => by rw [p]; fin_cases i <;> rfl
  refine OutlineSeparation.locally_of_parallel_sides_and_split_arcs (r := fun i => r (i + 1)) (u := u) (b := 3)
    (σ := det3 u (w - L) (w - M)) (τ := τ) (fun i j h => add_right_cancel (hr h)) (by decide) (by decide) ?_ ?_ (fun i => ?_) (fun i => ?_)
    ?_ (fun i => ?_) (fun i => ?_)
  · simp only [e]; exact pos.mono fun v h => ⟨rot v h.1, h.2⟩
  · simp only [e]; exact neg.mono fun v h => ⟨rot v h.1, h.2⟩
  · simp only [e]; fin_cases i <;> intro h1 h2 <;> first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | assumption
      | exact mul_self_pos.2 (left_ne_zero_of_mul n2.ne')
  · simp only [e]; fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | assumption
  · simp only [e]; exact lW
  · simp only [e]; fin_cases i <;> intro h1 h2 <;> first
      | exact absurd rfl h1
      | exact absurd h2 (by decide)
      | assumption
  · simp only [e]; fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | assumption

/-! ### A farthest corner -/

section corner

variable {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u : ℝ³}

/-- **The corner farthest from a side separates the heights.** The outline is a hexagon with the corners `r 0, …, r 5`. Let `r k` be the corner
farthest from the line of the side with the ends `r 5` and `r 0`: on the screen, the distance from this line increases along the path from `r 0` to
`r k` and decreases from `r k` to `r 5` (this is what the signs of the determinants say). If all corners on the path before `r k` are higher than
`r k`, and all corners after it are lower, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_farthest_vertex (hr : Function.Injective r) (hO : HasOutline x u r) {k : Fin 6} (k0 : k ≠ 0) (k5 : k ≠ 5)
    {σ : ℝ} (up : ∀ i, i < k → 0 < σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))))
    (down : ∀ i, k ≤ i → i ≠ 5 → σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i < k → ⟪u, x (r k)⟫ < ⟪u, x (r i)⟫) (low : ∀ i, k < i → ⟪u, x (r i)⟫ < ⟪u, x (r k)⟫) : IsLocallyRupert (univ.image x) :=
  OutlineSeparation.locally_of_farthest_corner hr hO k0 k5 up down high low

/-- The hypotheses can be satisfied, with `k = 4`: the corner next to the side is the farthest one. The direction of view is the third axis. -/
example : IsLocallyRupert (univ.image ![!₂[(0 : ℝ), 0, 1], !₂[-1, 1, 1], !₂[-1, 2, 1], !₂[0, 4, 1], !₂[2, 5, 0], !₂[3, 0, -1]]) := by
  refine isLocallyRupert_of_farthest_vertex (r := id) (u := !₂[0, 0, 1]) (k := 4) (σ := 1) Function.injective_id
    (EdgeRow.outline_of_sign (σ := -1) (fun h => by simpa using congrArg (fun v : ℝ³ => v 2) h) fun i j => ?_) (by decide) (by decide)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j <;> intro h1 h2 <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (norm_num [LeverPentagon.S, det3, Matrix.cons_val_succ, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h h' <;> first
      | exact absurd h (by decide)
      | exact absurd rfl h'
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])

end corner

end MinimalityExtra.SeparatedHeights

namespace MinimalityExtra

theorem hexagonalParallelSidesUnequalArcsLocally :
    HexagonalParallelSidesUnequalArcsLocally := by
  intro n x r u l M w L m W τ hr hx pos neg n2 n4 n5 lW zL zm zW zl zM zw
  refine SeparatedHeights.isLocallyRupert_of_parallel_sides hr hx (Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_)
    (Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_) n2 n4 n5 lW zL zm zW zl zM zw
  · obtain ⟨v, hv, h⟩ := pos ε hε
    exact ⟨v, mem_ball_iff_norm.2 hv, h⟩
  · obtain ⟨v, hv, h⟩ := neg ε hε
    exact ⟨v, mem_ball_iff_norm.2 hv, h⟩

theorem hexagonalSeparatingFarthestCornerLocally :
    HexagonalSeparatingFarthestCornerLocally :=
  fun _ _ _ _ _ hr hO k0 k5 _ up down high low => SeparatedHeights.isLocallyRupert_of_farthest_vertex hr hO k0 k5 up down high low

end MinimalityExtra

namespace MinimalityExtra.SeparatedHeights

/-! ### The tetrahedron with three caps -/

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! The distances of the corners from the line `wL` on the screen, up to one common factor, in the view `a l + b m + c w`. -/


/-- The corner `l`. -/
def _root_.Minimality.TricappedRows.Letters.fl (L : Letters) (a b c : ℝ) : ℝ := L.b12 * (a + b + c) + b
/-- The corner `m`. -/
def _root_.Minimality.TricappedRows.Letters.fm (L : Letters) (a b c : ℝ) : ℝ := L.d1 * (a + b + c) - a
/-- The hub. -/
def _root_.Minimality.TricappedRows.Letters.fH (L : Letters) (a b _c : ℝ) : ℝ := L.d1 * b + L.b12 * a
/-- The cap `M`. -/
noncomputable def _root_.Minimality.TricappedRows.Letters.fM (L : Letters) (a b c : ℝ) : ℝ :=
  (L.b21 * L.fl a b c - L.d2 * L.fm a b c + L.fH a b c) / L.D2
/-- The cap `W`. -/
noncomputable def _root_.Minimality.TricappedRows.Letters.fW (L : Letters) (a b c : ℝ) : ℝ :=
  (L.b31 * L.fl a b c + L.b32 * L.fm a b c + L.fH a b c) / L.D3

/-- The signs of the numbers of the caps. -/
structure Positive (L : Letters) : Prop where
  d1 : 0 < L.d1
  b12 : 0 < L.b12
  b13 : 0 < L.b13
  d2 : 0 < L.d2
  b21 : 0 < L.b21
  b23 : 0 < L.b23
  d3 : 0 < L.d3
  b31 : 0 < L.b31
  b32 : 0 < L.b32
  D1 : 0 < L.D1
  D2 : 0 < L.D2
  D3 : 0 < L.D3
  f12 : L.d1 * L.d2 < L.b12 * L.b21
  f23 : L.d2 * L.d3 < L.b23 * L.b32

theorem positive (M : Model x L) : Positive L := by
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have p5 := H.ci.D0
  have p6 := H.cj.D0
  have p4 := H.ck.D0
  simp only [D, ← a1, ← a2, ← a3, ← a4, ← a5, ← a6, ← a7, ← a8, ← a9] at p4 p5 p6
  exact ⟨a1 ▸ H.ci.d0, a2 ▸ H.ci.b0, a3 ▸ H.ci.b1, a4 ▸ H.cj.d0, a5 ▸ H.cj.b0, a6 ▸ H.cj.b1, a7 ▸ H.ck.d0, a8 ▸ H.ck.b0, a9 ▸ H.ck.b1,
    p5, p6, p4, by rw [a1, a4, a2, a5]; exact H.ij, by rw [a4, a7, a6, a9]; exact H.jk⟩

/-- The view `a l + b m + c w` is in the cell of the outline `l M w L m W`: the hypotheses of `outline_cell`. -/
structure InCell (L : Letters) (a b c : ℝ) : Prop where
  h1 : 0 < L.d1 * b + L.b12 * a
  h2 : 0 < L.d1 * c + L.b13 * a
  h3 : 0 < L.d2 * a + L.b21 * b
  h4 : 0 < L.d2 * c + L.b23 * b
  h5 : 0 < L.d3 * a + L.b31 * c
  h6 : 0 < L.d3 * b + L.b32 * c
  o1 : a < L.d1 * (a + b + c)
  o2 : b < L.d2 * (a + b + c)
  o3 : c < L.d3 * (a + b + c)

theorem InCell.outline {a b c : ℝ} (h : InCell L a b c) (M : Model x L) : HasOutline x (U x a b c) ![2, 5, 3, 6, 1, 4] :=
  outline_cell M h.h1 h.h2 h.h3 h.h4 h.h5 h.h6 h.o1 h.o2 h.o3

/-- The sum of the coefficients is positive. -/
theorem sum_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (o1 : a ≤ L.d1 * (a + b + c)) (o2 : b < L.d2 * (a + b + c)) :
    0 < a + b + c := by
  by_contra h
  have h := not_lt.1 h
  have a0 := o1.trans (mul_nonpos_of_nonneg_of_nonpos P.d1.le h)
  have b0 := o2.le.trans (mul_nonpos_of_nonneg_of_nonpos P.d2.le h)
  linarith [mul_nonpos_of_nonneg_of_nonpos P.d1.le b0, mul_nonpos_of_nonneg_of_nonpos P.b12.le a0]

theorem fl_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (o1 : a ≤ L.d1 * (a + b + c)) : 0 < L.fl a b c := by
  have h : 0 < L.d1 * L.fl a b c := by unfold Letters.fl; linarith [mul_le_mul_of_nonneg_left o1 P.b12.le]
  exact pos_of_mul_pos_right h P.d1.le

theorem fM_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (h3 : 0 ≤ L.d2 * a + L.b21 * b)
    (S0 : 0 < a + b + c) : 0 < L.fM a b c := by
  refine div_pos ?_ P.D2
  have := mul_pos (sub_pos.2 P.f12) S0
  unfold Letters.fl Letters.fm Letters.fH
  linarith

theorem lever_pos (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o3 : c < L.d3 * (a + b + c)) :
    0 < L.b32 * (a + b + c) + b := by
  have h : 0 < L.d3 * (L.b32 * (a + b + c) + b) := by linarith [mul_lt_mul_of_pos_left o3 P.b32]
  exact pos_of_mul_pos_right h P.d3.le

/-- If `W` is not closer to the line `wL` than `l`, then `l` is farther than `M`. -/
theorem fM_lt_fl (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o2 : b < L.d2 * (a + b + c)) (o3 : c < L.d3 * (a + b + c))
    (l0 : 0 < L.fl a b c) (h : L.fl a b c ≤ L.fW a b c) : L.fM a b c < L.fl a b c := by
  have K := lever_pos P h6 o3
  have X : 0 ≤ L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c := by
    have := (le_div_iff₀ P.D3).1 h
    unfold Letters.D3 at this
    linarith
  have al : 0 < (L.d3 * b + L.b32 * c) * L.b23 + (L.d3 * b + L.b32 * c) * L.d3 +
      (L.d3 * (a + b + c) - c) * (L.b23 * L.b32 - L.d2 * L.d3) := by
    have := mul_pos (sub_pos.2 o3) (sub_pos.2 P.f23)
    have := mul_pos h6 P.b23
    have := mul_pos h6 P.d3
    linarith
  have G : 0 < L.d3 * ((L.b32 * (a + b + c) + b) * ((1 - L.d2 + L.b23) * L.fl a b c + L.d2 * L.fm a b c - L.fH a b c)) := by
    have e1 := mul_pos al l0
    have e2 := mul_nonneg P.d3.le (mul_nonneg (sub_pos.2 o2).le X)
    have e : L.d3 * ((L.b32 * (a + b + c) + b) * ((1 - L.d2 + L.b23) * L.fl a b c + L.d2 * L.fm a b c - L.fH a b c)) =
      ((L.d3 * b + L.b32 * c) * L.b23 + (L.d3 * b + L.b32 * c) * L.d3 +
        (L.d3 * (a + b + c) - c) * (L.b23 * L.b32 - L.d2 * L.d3)) * L.fl a b c +
      L.d3 * ((L.d2 * (a + b + c) - b) * (L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c)) := by
      unfold Letters.fl Letters.fm Letters.fH; ring
    rw [e]; linarith
  have g := pos_of_mul_pos_right (pos_of_mul_pos_right G P.d3.le) K.le
  unfold Letters.fM
  rw [div_lt_iff₀ P.D2]
  unfold Letters.D2
  linarith

/-- If `l` and `W` are equally far from the line `wL`, then `m` is closer. -/
theorem fm_lt_fl (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o3 : c < L.d3 * (a + b + c))
    (l0 : 0 < L.fl a b c) (h : L.fl a b c = L.fW a b c) : L.fm a b c < L.fl a b c := by
  have K := lever_pos P h6 o3
  have X : L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c = 0 := by
    have := (eq_div_iff P.D3.ne').1 h
    unfold Letters.D3 at this
    linarith
  have G : 0 < (L.b32 * (a + b + c) + b) * (L.fl a b c - L.fm a b c) := by
    have e : (L.b32 * (a + b + c) + b) * (L.fl a b c - L.fm a b c) = L.fl a b c * (L.d3 * (a + b + c) - c) := by
      unfold Letters.fl Letters.fm Letters.fH at *; linear_combination -(a + b + c) * X
    rw [e]; exact mul_pos l0 (sub_pos.2 o3)
  linarith [pos_of_mul_pos_right G K.le]

/-! ### The distances -/

theorem gram_identity (e f g l m w : ℝ³) : det3 e f g * det3 l m w =
    ⟪e, l⟫ * (⟪f, m⟫ * ⟪g, w⟫ - ⟪f, w⟫ * ⟪g, m⟫) - ⟪e, m⟫ * (⟪f, l⟫ * ⟪g, w⟫ - ⟪f, w⟫ * ⟪g, l⟫) +
      ⟪e, w⟫ * (⟪f, l⟫ * ⟪g, m⟫ - ⟪f, m⟫ * ⟪g, l⟫) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem edges_independent (M : Model x L) : det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  have h := gram_identity e f g (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)
  rw [F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] at h
  intro h0
  rw [h0] at h
  norm_num at h

/-- On the screen, the distances of the corners from the line `wL` are a common multiple `v` of the numbers `fl`, `fm`, `fM`, `fW`. -/
theorem distances (M : Model x L) : ∃ v : ℝ, v ≠ 0 ∧ ∀ a b c : ℝ,
    det3 (U x a b c) (x 3 - x 5) (x 1 - x 5) = v * L.fl a b c ∧ det3 (U x a b c) (x 3 - x 5) (x 2 - x 5) = v * L.fm a b c ∧
    det3 (U x a b c) (x 3 - x 5) (x 6 - x 5) = v * L.fM a b c ∧ det3 (U x a b c) (x 3 - x 5) (x 4 - x 5) = v * L.fW a b c ∧
    det3 (U x a b c) (x 3 - x 5) (x 3 - x 5) = 0 := by
  have P := positive M
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  refine ⟨det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1, div_ne_zero (edges_independent M) P.D1.ne', fun a b c => ?_⟩
  have base : ∀ S : ℝ³, L.D1 * det3 (U x a b c) (x 3 - x 5) S =
      det3 (U x a b c) (L.d1 • (x 1 - x 0) - L.b12 • (x 2 - x 0) + (1 - L.d1 + L.b12) • (x 3 - x 0)) S := fun S => by
    have e : L.d1 • (x 1 - x 0) - L.b12 • (x 2 - x 0) + (1 - L.d1 + L.b12) • (x 3 - x 0) = L.D1 • (x 3 - x 5) := by
      unfold Letters.D1
      linear_combination (norm := module) -k1
    rw [e]
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have shift : ∀ y : ℝ³, det3 (U x a b c) (x 3 - x 5) (y - x 5) = det3 (U x a b c) (x 3 - x 5) (y - x 3) := fun y => by
    simp only [det3, PiLp.sub_apply]; ring
  have p1 : det3 (U x a b c) (x 3 - x 5) (x 1 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fl a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fl, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p2 : det3 (U x a b c) (x 3 - x 5) (x 2 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fm a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p0 : det3 (U x a b c) (x 3 - x 5) (x 0 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fH a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fH, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p3 : det3 (U x a b c) (x 3 - x 5) (x 3 - x 5) = 0 := by simp only [det3]; ring
  have lin : ∀ (p q r s t : ℝ) (y₁ y₂ y₃ y₄ : ℝ³), det3 (U x a b c) (x 3 - x 5) (p • y₁ + q • y₂ + r • y₃ + s • y₄) =
      p * det3 (U x a b c) (x 3 - x 5) y₁ + q * det3 (U x a b c) (x 3 - x 5) y₂ + r * det3 (U x a b c) (x 3 - x 5) y₃ +
        s * det3 (U x a b c) (x 3 - x 5) y₄ := fun p q r s t y₁ y₂ y₃ y₄ => by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have smul : ∀ (t : ℝ) (y : ℝ³), det3 (U x a b c) (x 3 - x 5) (t • y) = t * det3 (U x a b c) (x 3 - x 5) y := fun t y => by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨p1, p2, ?_, ?_, p3⟩
  · have e : L.D2 • (x 6 - x 5) = L.b21 • (x 1 - x 5) + (-L.d2) • (x 2 - x 5) + L.b23 • (x 3 - x 5) + (1 : ℝ) • (x 0 - x 5) := by
      unfold Letters.D2
      linear_combination (norm := module) -k2
    have h := smul L.D2 (x 6 - x 5)
    rw [e, lin _ _ _ _ 0, p1, p2, p3, p0] at h
    unfold Letters.fM
    rw [mul_div_assoc', eq_div_iff P.D2.ne']
    linear_combination -h
  · have e : L.D3 • (x 4 - x 5) = L.b31 • (x 1 - x 5) + L.b32 • (x 2 - x 5) + (-L.d3) • (x 3 - x 5) + (1 : ℝ) • (x 0 - x 5) := by
      unfold Letters.D3
      linear_combination (norm := module) -k3
    have h := smul L.D3 (x 4 - x 5)
    rw [e, lin _ _ _ _ 0, p1, p2, p3, p0] at h
    unfold Letters.fW
    rw [mul_div_assoc', eq_div_iff P.D3.ne']
    linear_combination -h

/-- The four products of determinants in the two theorems above, from the order of the distances. -/
theorem side_products {u C l M w Lc m W : ℝ³} {v fl fm fM fW : ℝ} (v0 : v ≠ 0) (e1 : det3 u C (l - Lc) = v * fl) (e2 : det3 u C (m - Lc) = v * fm)
    (e6 : det3 u C (M - Lc) = v * fM) (e4 : det3 u C (W - Lc) = v * fW) (e3 : det3 u C (w - Lc) = 0) (M0 : 0 < fM) (Ml : fM < fl)
    (mW : fm < fW) (m0 : 0 < fm) :
    0 < det3 u C (w - M) * det3 u C (M - l) ∧ det3 u C (w - M) * det3 u C (W - m) < 0 ∧ det3 u C (w - M) * det3 u C (m - Lc) < 0 ∧
      (fl < fW → 0 < det3 u C (w - M) * det3 u C (l - W)) := by
  have sub : ∀ p q : ℝ³, det3 u C (p - q) = det3 u C (p - Lc) - det3 u C (q - Lc) := fun p q => by
    simp only [det3, PiLp.sub_apply]; ring
  have v2 := mul_self_pos.2 v0
  rw [sub w M, sub M l, sub W m, sub l W, e1, e2, e3, e4, e6]
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 Ml))]
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 mW))]
  · linarith [mul_pos v2 (mul_pos M0 m0)]
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 h))]

theorem corners (x : Fin 7 → ℝ³) : (fun i => x ((![2, 5, 3, 6, 1, 4] : Fin 6 → Fin 7) i)) = ![x 2, x 5, x 3, x 6, x 1, x 4] := by
  ext i : 1; fin_cases i <;> rfl

theorem continuous_view (x : Fin 7 → ℝ³) {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun t => U x (a t) (b t) (c t) := by unfold U; fun_prop

theorem ev {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) : ∀ᶠ t in 𝓝 0, f t < g t :=
  hf.continuousAt.eventually_lt hg.continuousAt h

/-- **Two parallel sides of the shadow of a tetrahedron with three caps.** The vertices are `l = x 1`, `m = x 2`, `w = x 3`, `W = x 4`, `L = x 5`,
`M = x 6`. The view `u = b₂₁ l - d₂ m + c w` is in the plane of the face `036`, so that the hub is on the side `wM` of the shadow. Suppose that
the sides `wL`, `Wl` are parallel in this view, and that a level separates the heights of `L, m, W` from those of `l, M, w`. Then the solid is
locally Rupert. (In the numbers `s = d₂ / b₂₁`, `r = b₂₃ / d₂`, `z = c / b₂₁` the two conditions on `c` say `z > r s` and `z > s - (1 - 1 / d₁)`.) -/
theorem isLocallyRupert_of_parallel_sides_cell (M : Model x L) (p1 : L.b12 < L.d1) (c3 : 1 ≤ L.d3) {c τ : ℝ} (hc : L.b23 < c)
    (o1 : L.b21 < L.d1 * (L.b21 - L.d2 + c)) {u : ℝ³} (hu : u = U x L.b21 (-L.d2) c) (par : det3 u (x 3 - x 5) (x 1 - x 4) = 0)
    (zL : ⟪u, x 5⟫ < τ) (zm : ⟪u, x 2⟫ < τ) (zW : ⟪u, x 4⟫ < τ) (zl : τ < ⟪u, x 1⟫) (zM : τ < ⟪u, x 6⟫) (zw : τ < ⟪u, x 3⟫) :
    IsLocallyRupert (univ.image x) := by
  have P := positive M
  have c0 : 0 < c := P.b23.trans hc
  have b2 : L.d2 < L.b21 := by
    have h1 := mul_lt_mul_of_pos_right p1 P.b21
    exact lt_of_mul_lt_mul_left (P.f12.trans h1) P.d1.le
  have o1' : L.b21 < L.d1 * (L.b21 + -L.d2 + c) := by linarith
  have h1 : 0 < L.d1 * -L.d2 + L.b12 * L.b21 := by linarith [P.f12]
  have h6 : 0 < L.d3 * -L.d2 + L.b32 * c := by linarith [P.f23, mul_lt_mul_of_pos_left hc P.b32]
  have o2 : -L.d2 < L.d2 * (L.b21 + -L.d2 + c) := by linarith [mul_pos P.d2 (show 0 < L.b21 - L.d2 + c by linarith), P.d2]
  have o3 : c < L.d3 * (L.b21 + -L.d2 + c) := by linarith [mul_nonneg (sub_nonneg.2 c3) (show 0 ≤ L.b21 - L.d2 + c by linarith)]
  have S0 := sum_pos P h1 o1'.le o2
  have l0 := fl_pos P h1 o1'.le
  have m0 : 0 < L.fm L.b21 (-L.d2) c := sub_pos.2 o1'
  have M0 := fM_pos P h1 (by linarith) S0
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, e6, e4, e3⟩ := dist L.b21 (-L.d2) c
  have sub : ∀ p q r C : ℝ³, det3 p C (q - r) = det3 p C (q - x 5) - det3 p C (r - x 5) := fun p q r C => by
    simp only [det3, PiLp.sub_apply]; ring
  have lW : L.fl L.b21 (-L.d2) c = L.fW L.b21 (-L.d2) c := by
    rw [hu, sub, e1, e4, ← mul_sub] at par
    exact sub_eq_zero.1 ((mul_eq_zero.1 par).resolve_left v0)
  have Ml := fM_lt_fl P h6 o2 o3 l0 lW.le
  have mW := fm_lt_fl P h6 o3 l0 lW
  obtain ⟨n2, n4, n5, -⟩ := side_products v0 e1 e2 e6 e4 e3 M0 Ml (lW ▸ mW) m0
  -- `X` is a positive multiple of the difference of the distances of `W` and `l`
  let X : ℝ → ℝ → ℝ → ℝ := fun a b c => L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c
  have hX : ∀ a b c, det3 (U x a b c) (x 3 - x 5) (x 1 - x 4) = -v * X a b c / L.D3 := fun a b c => by
    obtain ⟨e1, -, -, e4, -⟩ := dist a b c
    rw [sub, e1, e4, eq_div_iff P.D3.ne']
    unfold Letters.fW
    rw [sub_mul, mul_assoc v (_ / _), div_mul_cancel₀ _ P.D3.ne']
    simp only [X, Letters.D3]; ring
  have X0 : X L.b21 (-L.d2) c = 0 := by
    have h := hX L.b21 (-L.d2) c
    rw [← hu, par, eq_comm, div_eq_iff P.D3.ne', zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 v0)
  have Xc : 0 < L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12 :=
    add_pos_of_pos_of_nonneg (mul_pos P.b32 (sub_pos.2 p1)) (mul_nonneg (sub_nonneg.2 c3) P.b12.le)
  have path : ∀ σ : ℝ, σ ≠ 0 → ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ 0 < -(v * σ) * det3 y (x 3 - x 5) (x 1 - x 4) := fun σ s0 => by
    have lim : Tendsto (fun ε : ℝ => U x L.b21 (-L.d2 + ε ^ 2) (c + σ * ε)) (𝓝[>] 0) (𝓝 u) := by
      have h := (continuous_view x (a := fun _ => L.b21) (b := fun ε : ℝ => -L.d2 + ε ^ 2) (c := fun ε : ℝ => c + σ * ε) (by fun_prop) (by fun_prop)
        (by fun_prop)).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, ← hu] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine lim.frequently (Eventually.frequently ?_)
    have E : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t in 𝓝[>] 0, f t < g t :=
      fun hf hg h => nhdsWithin_le_nhds (ev hf hg h)
    filter_upwards [self_mem_nhdsWithin,
      E (f := fun _ => 0) (g := fun ε => L.d1 * (-L.d2 + ε ^ 2) + L.b12 * L.b21) (by fun_prop) (by fun_prop) (by simpa using h1),
      E (f := fun _ => 0) (g := fun ε => L.d1 * (c + σ * ε) + L.b13 * L.b21) (by fun_prop) (by fun_prop)
        (by simpa using add_pos (mul_pos P.d1 c0) (mul_pos P.b13 P.b21)),
      E (f := fun _ => 0) (g := fun ε => L.d2 * (c + σ * ε) + L.b23 * (-L.d2 + ε ^ 2)) (by fun_prop) (by fun_prop)
        (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]; linarith [mul_lt_mul_of_pos_left hc P.d2]),
      E (f := fun _ => 0) (g := fun ε => L.d3 * L.b21 + L.b31 * (c + σ * ε)) (by fun_prop) (by fun_prop)
        (by simpa using add_pos (mul_pos P.d3 P.b21) (mul_pos P.b31 c0)),
      E (f := fun _ => 0) (g := fun ε => L.d3 * (-L.d2 + ε ^ 2) + L.b32 * (c + σ * ε)) (by fun_prop) (by fun_prop) (by simpa using h6),
      E (f := fun _ => L.b21) (g := fun ε => L.d1 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o1'),
      E (f := fun ε => -L.d2 + ε ^ 2) (g := fun ε => L.d2 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o2),
      E (f := fun ε => c + σ * ε) (g := fun ε => L.d3 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o3),
      E (f := fun _ => 0) (g := fun ε => σ * ε * (L.b32 * L.d1 + L.d1 - (1 - L.d3 + L.b32) * (L.b12 + 1)) +
        σ ^ 2 * (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12)) (by fun_prop) (by fun_prop)
        (by simpa using mul_pos (pow_pos (abs_pos.2 s0) 2 |>.trans_eq (sq_abs σ)) Xc)] with ε ε0 q1 q2 q4 q5 q6 q7 q8 q9 q10
    replace ε0 : 0 < ε := ε0
    refine ⟨InCell.outline ⟨q1, q2, by linarith [mul_pos P.b21 (pow_pos ε0 2)], q4, q5, q6, q7, q8, q9⟩ M, ?_⟩
    rw [hX]
    have e : -(v * σ) * (-v * X L.b21 (-L.d2 + ε ^ 2) (c + σ * ε) / L.D3) = v ^ 2 * (ε * (σ * ε * (L.b32 * L.d1 + L.d1 - (1 - L.d3 + L.b32) *
        (L.b12 + 1)) + σ ^ 2 * (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12))) / L.D3 := by
      rw [← mul_div_assoc]
      congr 1
      rw [← sub_eq_zero]
      simp only [X, Letters.fl, Letters.fm, Letters.fH] at X0 ⊢
      linear_combination v ^ 2 * σ * X0
    rw [e]
    have := mul_pos (pow_pos (abs_pos.2 v0) 2 |>.trans_eq (sq_abs v)) (mul_pos ε0 q10)
    exact div_pos this P.D3
  have pos : ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ 0 < det3 y (x 3 - x 5) (x 1 - x 4) :=
    (path (-v) (neg_ne_zero.2 v0)).mono fun y h => ⟨h.1, pos_of_mul_pos_right (by linarith [h.2]) (mul_self_nonneg v)⟩
  have neg : ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ det3 y (x 3 - x 5) (x 1 - x 4) < 0 :=
    (path v v0).mono fun y h => ⟨h.1, neg_pos.1 (pos_of_mul_pos_right (a := v * v) (by linarith [h.2]) (mul_self_nonneg v))⟩
  refine isLocallyRupert_of_parallel_sides (by decide) (corners x) pos neg (hu ▸ n2) (hu ▸ n4) (hu ▸ n5) (fun h0 => ?_) zL zm zW zl zM zw
  -- the shadows of `l` and `W` are different
  have y : det3 (x 1 - x 0) u (x 1 - x 4) = 0 := by rw [det3_eq_inner, h0, inner_zero_right]
  have k3 := M.k3
  unfold IsCapWithNumbers at k3
  have e : L.D3 • (x 1 - x 4) = (1 - L.d3 + L.b32) • (x 1 - x 0) + (-L.b32) • (x 2 - x 0) + L.d3 • (x 3 - x 0) := by
    unfold Letters.D3
    linear_combination (norm := module) k3
  have z : L.D3 * det3 (x 1 - x 0) u (x 1 - x 4) = (L.d3 * -L.d2 + L.b32 * c) * det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) := by
    have q : L.D3 * det3 (x 1 - x 0) u (x 1 - x 4) = det3 (x 1 - x 0) u (L.D3 • (x 1 - x 4)) := by
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [q, e, hu]
    simp only [det3, U, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [y, mul_zero, eq_comm] at z
  exact edges_independent M ((mul_eq_zero.1 z).resolve_left h6.ne')

/-! ### A farthest corner, for the tetrahedron with three caps -/

/-- The strict inequalities that hold at a view in the closed cell and at the views near it. -/
structure Stable (x : Fin 7 → ℝ³) (L : Letters) (a b c : ℝ) : Prop where
  h1 : 0 < L.d1 * b + L.b12 * a
  h2 : 0 < L.d1 * c + L.b13 * a
  h5 : 0 < L.d3 * a + L.b31 * c
  h6 : 0 < L.d3 * b + L.b32 * c
  o2 : b < L.d2 * (a + b + c)
  o3 : c < L.d3 * (a + b + c)
  lW : L.fl a b c < L.fW a b c
  mW : L.fm a b c < L.fW a b c
  zL : ⟪U x a b c, x 5⟫ < ⟪U x a b c, x 4⟫
  zm : ⟪U x a b c, x 2⟫ < ⟪U x a b c, x 4⟫
  zl : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 1⟫
  zM : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 6⟫
  zw : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 3⟫

theorem Stable.eventually {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (h : Stable x L (a 0) (b 0) (c 0)) :
    ∀ᶠ t in 𝓝 0, Stable x L (a t) (b t) (c t) := by
  have cU := continuous_view x ha hb hc
  have cl : Continuous fun t => L.fl (a t) (b t) (c t) := by unfold Letters.fl; fun_prop
  have cm : Continuous fun t => L.fm (a t) (b t) (c t) := by unfold Letters.fm; fun_prop
  have cH : Continuous fun t => L.fH (a t) (b t) (c t) := by unfold Letters.fH; fun_prop
  have cW : Continuous fun t => L.fW (a t) (b t) (c t) := by unfold Letters.fW; fun_prop
  filter_upwards [ev (f := fun _ => 0) (g := fun t => L.d1 * b t + L.b12 * a t) (by fun_prop) (by fun_prop) h.h1,
    ev (f := fun _ => 0) (g := fun t => L.d1 * c t + L.b13 * a t) (by fun_prop) (by fun_prop) h.h2,
    ev (f := fun _ => 0) (g := fun t => L.d3 * a t + L.b31 * c t) (by fun_prop) (by fun_prop) h.h5,
    ev (f := fun _ => 0) (g := fun t => L.d3 * b t + L.b32 * c t) (by fun_prop) (by fun_prop) h.h6,
    ev (f := fun t => b t) (g := fun t => L.d2 * (a t + b t + c t)) (by fun_prop) (by fun_prop) h.o2,
    ev (f := fun t => c t) (g := fun t => L.d3 * (a t + b t + c t)) (by fun_prop) (by fun_prop) h.o3,
    ev cl cW h.lW,
    ev cm cW h.mW,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 5⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (by fun_prop) (by fun_prop) h.zL,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 2⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (by fun_prop) (by fun_prop) h.zm,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 1⟫) (by fun_prop) (by fun_prop) h.zl,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 6⟫) (by fun_prop) (by fun_prop) h.zM,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 3⟫) (by fun_prop) (by fun_prop) h.zw]
    with t t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩

/-- The statement for a view in the open cell. -/
theorem Stable.isLocallyRupert (M : Model x L) {a b c : ℝ} (h : Stable x L a b c) (h3 : 0 < L.d2 * a + L.b21 * b)
    (h4 : 0 < L.d2 * c + L.b23 * b) (o1 : a < L.d1 * (a + b + c)) : IsLocallyRupert (univ.image x) := by
  have P := positive M
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, e6, e4, e3⟩ := dist a b c
  have l0 := fl_pos P h.h1 o1.le
  obtain ⟨n2, n4, n5, n3⟩ := side_products v0 e1 e2 e6 e4 e3 (fM_pos P h.h1 h3.le (sum_pos P h.h1 o1.le h.o2))
    (fM_lt_fl P h.h6 h.o2 h.o3 l0 h.lW.le) h.mW (sub_pos.2 o1)
  have n3 := n3 h.lW
  have O : HasOutline x (U x a b c) ![3, 6, 1, 4, 2, 5] := by
    have k := outline_shift (outline_shift (InCell.outline ⟨h.h1, h.h2, h3, h4, h.h5, h.h6, o1, h.o2, h.o3⟩ M))
    convert k using 1
    decide
  refine isLocallyRupert_of_farthest_vertex (k := 3) (σ := det3 (U x a b c) (x 3 - x 5) (x 3 - x 6)) (by decide) O (by decide) (by decide)
    ?_ ?_ ?_ ?_ <;> intro i <;> fin_cases i
  exacts [fun _ => mul_self_pos.2 (left_ne_zero_of_mul n2.ne'), fun _ => n2, fun _ => n3, fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ _ => n4, fun _ _ => n5, fun _ h => absurd rfl h, fun _ => h.zw, fun _ => h.zM,
    fun _ => h.zl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => h.zm, fun _ => h.zL]

/-- **The corner `W` farthest from the side `wL`, for the tetrahedron with three caps.** Let `u = b₂₁ l - d₂ m + c w` be as in
`isLocallyRupert_of_parallel_sides_cell`; here `c` can also be at the end of the interval, that is, equal to the larger one of its two bounds. Suppose
that on the screen `W` is farther from the line `wL` than `l` and `m`, that `L`, `m` are lower than `W`, and that `l`, `M`, `w` are higher. Then the
solid is locally Rupert. -/
theorem isLocallyRupert_of_farthest_corner_cell (M : Model x L) (p1 : L.b12 < L.d1) (c3 : 1 ≤ L.d3) {c : ℝ} (hc : L.b23 ≤ c)
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + c)) {u : ℝ³} (hu : u = U x L.b21 (-L.d2) c)
    (fl : |det3 u (x 3 - x 5) (x 1 - x 5)| < |det3 u (x 3 - x 5) (x 4 - x 5)|)
    (fm : |det3 u (x 3 - x 5) (x 2 - x 5)| < |det3 u (x 3 - x 5) (x 4 - x 5)|)
    (zL : ⟪u, x 5⟫ < ⟪u, x 4⟫) (zm : ⟪u, x 2⟫ < ⟪u, x 4⟫) (zl : ⟪u, x 4⟫ < ⟪u, x 1⟫) (zM : ⟪u, x 4⟫ < ⟪u, x 6⟫) (zw : ⟪u, x 4⟫ < ⟪u, x 3⟫) :
    IsLocallyRupert (univ.image x) := by
  have P := positive M
  have c0 : 0 < c := P.b23.trans_le hc
  have b2 : L.d2 < L.b21 := by
    have h1 := mul_lt_mul_of_pos_right p1 P.b21
    exact lt_of_mul_lt_mul_left (P.f12.trans h1) P.d1.le
  have o1' : L.b21 ≤ L.d1 * (L.b21 + -L.d2 + c) := by linarith
  have h1 : 0 < L.d1 * -L.d2 + L.b12 * L.b21 := by linarith [P.f12]
  have h6 : 0 < L.d3 * -L.d2 + L.b32 * c := by linarith [P.f23, mul_le_mul_of_nonneg_left hc P.b32.le]
  have o2 : -L.d2 < L.d2 * (L.b21 + -L.d2 + c) := by linarith [mul_pos P.d2 (show 0 < L.b21 - L.d2 + c by linarith), P.d2]
  have o3 : c < L.d3 * (L.b21 + -L.d2 + c) := by linarith [mul_nonneg (sub_nonneg.2 c3) (show 0 ≤ L.b21 - L.d2 + c by linarith)]
  have l0 := fl_pos P h1 o1'
  have m0 : 0 ≤ L.fm L.b21 (-L.d2) c := sub_nonneg.2 o1'
  have W0 : 0 < L.fW L.b21 (-L.d2) c := by
    refine div_pos ?_ P.D3
    have := mul_pos P.b31 l0
    have := mul_nonneg P.b32.le m0
    have : 0 < L.fH L.b21 (-L.d2) c := h1
    linarith
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, -, e4, -⟩ := dist L.b21 (-L.d2) c
  rw [hu, e1, e4, abs_mul, abs_mul, abs_of_pos l0, abs_of_pos W0] at fl
  rw [hu, e2, e4, abs_mul, abs_mul, abs_of_nonneg m0, abs_of_pos W0] at fm
  have S : Stable x L L.b21 (-L.d2) c := by
    subst hu
    exact ⟨h1, add_pos (mul_pos P.d1 c0) (mul_pos P.b13 P.b21), add_pos (mul_pos P.d3 P.b21) (mul_pos P.b31 c0), h6, o2, o3,
      lt_of_mul_lt_mul_left fl (abs_nonneg v), lt_of_mul_lt_mul_left fm (abs_nonneg v), zL, zm, zl, zM, zw⟩
  have E := Stable.eventually (x := x) (L := L) (a := fun _ => L.b21) (b := fun t => -L.d2 + t) (c := fun t => c + t) (by fun_prop) (by fun_prop)
    (by fun_prop) (by simpa using S)
  obtain ⟨t, t1, t0⟩ := ((E.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace t0 : 0 < t := t0
  refine t1.isLocallyRupert M ?_ ?_ ?_
  · linarith [mul_pos P.b21 t0]
  · linarith [mul_pos P.b23 t0, mul_pos P.d2 t0, mul_le_mul_of_nonneg_left hc P.d2.le]
  · linarith [mul_pos P.d1 t0]

/-! ### Examples: the hypotheses can be satisfied -/

section examples
open Minimality.LevelCornerViews (exSolid)

/-- The solid of both examples. -/
theorem example_model : Model (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])
    ⟨1, 9 / 10, 3 / 5, 1, 5 / 4, 1 / 2, 1, 10 / 3, 5, 13 / 9, 805 / 144, 13 / 9, 49 / 36, 4 / 9, 19 / 9⟩ :=
  exSolid_model (E := !₂[5 / 8, -5 / 12, 7 / 12]) (F := !₂[-1 / 2, 1 / 3, 1 / 3]) (G := !₂[1, 1 / 3, -2 / 3])
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

/-- Parallel sides at `c = 2`: the heights of `L, m, W` are `-7 / 45`, `1 / 3`, `43 / 75`, those of `l, M, w` are `4 / 3`, `8 / 7`, `4 / 3`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])) := by
  refine isLocallyRupert_of_parallel_sides_cell example_model (c := 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

/-- `W` is the farthest corner at `c = 43 / 20`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])) := by
  refine isLocallyRupert_of_farthest_corner_cell example_model (c := 43 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num [abs_lt, lt_abs])

end examples

end MinimalityExtra.SeparatedHeights
