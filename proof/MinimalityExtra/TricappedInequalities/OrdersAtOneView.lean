module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.HexagonParallelSides
public import MinimalityExtra.TricappedSignsAlongAHubEdge
public import MinimalityExtra.TricappedMasterRows

@[expose] public section

/-!
# The order of the heights at one view, for a tetrahedron with three caps

Part 1, for any solid with a hexagonal outline:

* `isLocallyRupert_of_farthest_vertex`: if the corner farthest from one side separates the heights, then the solid is locally Rupert.

Part 2, for the tetrahedron with three caps. Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3`, and let `L`, `M`, `W` be the
caps `5`, `6`, `4`. We look along `u = b₂₁ l - d₂ m + c w` with `c ≥ b₂₃`. At `c = b₂₃` this is the direction from the hub to `M`.

* `isLocallyRupert_of_two_levels_cell`: if `W` is not closer to the line `wL` than `l`, and `L < m < W < l, M, w` for the heights, then the solid is
  locally Rupert.

Suppose now that the solid is not locally Rupert.

* `capRows`: linear inequalities for the inner products of the edges, in the ratios of the numbers of the caps.
* `orders`: `m < w`, `m < l`, `L < w`, `W < w` and `W < l` for the heights in all these views.
* `cap_five_lt_two`: `L < m` at `c = b₂₃`.
* `cap_five_lt_cap_four`: `L < W` at `c = b₂₃`, if `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁`.
* `comparison_of_parallel_sides`, `comparison_of_farthest_corner`: so in the two theorems `isLocallyRupert_of_parallel_sides_cell` and
  `isLocallyRupert_of_two_levels_cell` only a few comparisons are left, and one of these is wrong.
* `exists_wrong_comparison`: one of the two cases always occurs.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SeparatedHeights

/-! ### Any corner that is farthest from a side -/

section corner

variable {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u : ℝ³}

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

/-! ### Two corners at separating heights, for the tetrahedron with three caps -/

section cell

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- The statement for a view in the open cell. `W` is farther from the line `wL` than `l`, and `m`, `W` are not equally far. -/
theorem InCell.isLocallyRupert (M : Model x L) {a b c : ℝ} (h : InCell L a b c) (lW : L.fl a b c < L.fW a b c) (mW : L.fm a b c ≠ L.fW a b c)
    (zL : ⟪U x a b c, x 5⟫ < ⟪U x a b c, x 2⟫) (zm : ⟪U x a b c, x 2⟫ < ⟪U x a b c, x 4⟫) (zl : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 1⟫)
    (zM : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 6⟫) (zw : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 3⟫) : IsLocallyRupert (univ.image x) := by
  have P := positive M
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, e6, e4, e3⟩ := dist a b c
  have l0 := fl_pos P h.h1 h.o1.le
  have m0 : 0 < L.fm a b c := sub_pos.2 h.o1
  have M0 := fM_pos P h.h1 h.h3.le (sum_pos P h.h1 h.o1.le h.o2)
  have Ml := fM_lt_fl P h.h6 h.o2 h.o3 l0 lW.le
  have v2 := mul_self_pos.2 v0
  have sub : ∀ p q : ℝ³, det3 (U x a b c) (x 3 - x 5) (p - q) =
      det3 (U x a b c) (x 3 - x 5) (p - x 5) - det3 (U x a b c) (x 3 - x 5) (q - x 5) := fun p q => by
    simp only [det3, PiLp.sub_apply]; ring
  have s0 : 0 < -v * det3 (U x a b c) (x 3 - x 5) (x 3 - x 6) := by rw [sub, e3, e6]; linarith [mul_pos v2 M0]
  have s1 : 0 < -v * det3 (U x a b c) (x 3 - x 5) (x 6 - x 1) := by rw [sub, e1, e6]; linarith [mul_pos v2 (sub_pos.2 Ml)]
  have s2 : 0 < -v * det3 (U x a b c) (x 3 - x 5) (x 1 - x 4) := by rw [sub, e1, e4]; linarith [mul_pos v2 (sub_pos.2 lW)]
  have s3 : -v * det3 (U x a b c) (x 3 - x 5) (x 4 - x 2) = v * v * (L.fm a b c - L.fW a b c) := by rw [sub, e2, e4]; ring
  have s4 : -v * det3 (U x a b c) (x 3 - x 5) (x 2 - x 5) < 0 := by rw [e2]; linarith [mul_pos v2 m0]
  have O : HasOutline x (U x a b c) ![3, 6, 1, 4, 2, 5] := by
    have h := outline_shift (outline_shift (h.outline M))
    convert h using 1
    decide
  rcases lt_or_gt_of_ne mW with f | f
  · have s3' : -v * det3 (U x a b c) (x 3 - x 5) (x 4 - x 2) < 0 := by rw [s3]; exact mul_neg_of_pos_of_neg v2 (sub_neg.2 f)
    refine isLocallyRupert_of_farthest_vertex (k := 3) (σ := -v) (by decide) O (by decide) (by decide) ?_ ?_ ?_ ?_ <;> intro i <;> fin_cases i
    exacts [fun _ => s0, fun _ => s1, fun _ => s2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => s3', fun _ _ => s4,
      fun _ h => absurd rfl h, fun _ => zw, fun _ => zM, fun _ => zl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => zm, fun _ => zL.trans zm]
  · have s3' : 0 < -v * det3 (U x a b c) (x 3 - x 5) (x 4 - x 2) := by rw [s3]; exact mul_pos v2 (sub_pos.2 f)
    refine isLocallyRupert_of_farthest_vertex (k := 4) (σ := -v) (by decide) O (by decide) (by decide) ?_ ?_ ?_ ?_ <;> intro i <;> fin_cases i
    exacts [fun _ => s0, fun _ => s1, fun _ => s2, fun _ => s3', fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => s4,
      fun _ h => absurd rfl h, fun _ => zm.trans zw, fun _ => zm.trans zM, fun _ => zm.trans zl, fun _ => zm, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => zL]

/-- A direction in which one linear function increases and another one is not constant. -/
theorem exists_direction {B₁ C₁ B₂ C₂ : ℝ} (h1 : 0 < C₁) (h2 : C₂ < B₂) : ∃ β, 0 ≤ β ∧ 0 < B₁ + β * C₁ ∧ B₂ + β * C₂ ≠ 0 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = |B₁| / C₁ + 1 := ⟨_, rfl⟩
  have b0 : 0 < β := by rw [hβ]; positivity
  have b1 : 0 < B₁ + β * C₁ := by
    rw [hβ, add_mul, div_mul_cancel₀ _ h1.ne']; linarith [neg_abs_le B₁]
  by_cases h : B₂ + β * C₂ = 0
  · refine ⟨β + 1, by linarith, by linarith, fun h' => ?_⟩
    have c0 : C₂ = 0 := by linarith
    rw [c0] at h h2
    linarith
  · exact ⟨β, b0.le, b1, h⟩

/-- **Two corners at separating heights, for the tetrahedron with three caps.** Let `u = b₂₁ l - d₂ m + c w` be as in
`isLocallyRupert_of_farthest_corner_cell`. Suppose that on the screen `W` is not closer to the line `wL` than `l`, and that the heights satisfy
`L < m < W` and `W < l`, `W < M`, `W < w`. Then the solid is locally Rupert. The farthest corner is `W` or `m`, and both separate the heights. -/
theorem isLocallyRupert_of_two_levels_cell (M : Model x L) (p1 : L.b12 < L.d1) (c3 : 1 ≤ L.d3) {c : ℝ} (hc : L.b23 ≤ c)
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + c)) (fl : L.fl L.b21 (-L.d2) c ≤ L.fW L.b21 (-L.d2) c) {u : ℝ³} (hu : u = U x L.b21 (-L.d2) c)
    (zL : ⟪u, x 5⟫ < ⟪u, x 2⟫) (zm : ⟪u, x 2⟫ < ⟪u, x 4⟫) (zl : ⟪u, x 4⟫ < ⟪u, x 1⟫) (zM : ⟪u, x 4⟫ < ⟪u, x 6⟫) (zw : ⟪u, x 4⟫ < ⟪u, x 3⟫) :
    IsLocallyRupert (univ.image x) := by
  subst hu
  have P := positive M
  have c0 : 0 < c := P.b23.trans_le hc
  have h1 : 0 < L.d1 * -L.d2 + L.b12 * L.b21 := by linarith [P.f12]
  have h6 : 0 < L.d3 * -L.d2 + L.b32 * c := by linarith [P.f23, mul_le_mul_of_nonneg_left hc P.b32.le]
  have b2 : L.d2 < L.b21 := lt_of_mul_lt_mul_left (P.f12.trans (mul_lt_mul_of_pos_right p1 P.b21)) P.d1.le
  have o2 : -L.d2 < L.d2 * (L.b21 + -L.d2 + c) := by linarith [mul_pos P.d2 (show 0 < L.b21 - L.d2 + c by linarith), P.d2]
  have o3 : c < L.d3 * (L.b21 + -L.d2 + c) := by linarith [mul_nonneg (sub_nonneg.2 c3) (show 0 ≤ L.b21 - L.d2 + c by linarith)]
  -- `D₃` times the differences of the distances
  have D := P.D3
  have w : ∀ a b c : ℝ, L.D3 * L.fW a b c = L.b31 * L.fl a b c + L.b32 * L.fm a b c + L.fH a b c := fun a b c => by
    unfold Letters.fW; rw [mul_div_cancel₀ _ D.ne']
  obtain ⟨β, β0, s1, s2⟩ := exists_direction
    (B₁ := (L.b31 - L.D3) * (L.b12 + 1) + L.b32 * L.d1 + L.d1) (C₁ := (L.b31 - L.D3) * L.b12 + L.b32 * L.d1)
    (B₂ := L.b31 * (L.b12 + 1) + (L.b32 - L.D3) * L.d1 + L.d1) (C₂ := L.b31 * L.b12 + (L.b32 - L.D3) * L.d1)
    (by unfold Letters.D3; linarith [mul_pos P.b32 (sub_pos.2 p1), mul_nonneg (sub_nonneg.2 c3) P.b12.le]) (by linarith [P.b31, P.d1])
  have d1 : ∀ t : ℝ, L.D3 * (L.fW L.b21 (-L.d2 + t) (c + β * t) - L.fl L.b21 (-L.d2 + t) (c + β * t)) =
      L.D3 * (L.fW L.b21 (-L.d2) c - L.fl L.b21 (-L.d2) c) +
        t * ((L.b31 - L.D3) * (L.b12 + 1) + L.b32 * L.d1 + L.d1 + β * ((L.b31 - L.D3) * L.b12 + L.b32 * L.d1)) := fun t => by
    rw [mul_sub, mul_sub, w, w]; unfold Letters.fl Letters.fm Letters.fH; ring
  have d2 : ∀ t : ℝ, L.D3 * (L.fW L.b21 (-L.d2 + t) (c + β * t) - L.fm L.b21 (-L.d2 + t) (c + β * t)) =
      L.D3 * (L.fW L.b21 (-L.d2) c - L.fm L.b21 (-L.d2) c) +
        t * (L.b31 * (L.b12 + 1) + (L.b32 - L.D3) * L.d1 + L.d1 + β * (L.b31 * L.b12 + (L.b32 - L.D3) * L.d1)) := fun t => by
    rw [mul_sub, mul_sub, w, w]; unfold Letters.fl Letters.fm Letters.fH; ring
  obtain ⟨g, hg⟩ : ∃ g, g = L.D3 * (L.fW L.b21 (-L.d2) c - L.fm L.b21 (-L.d2) c) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = L.b31 * (L.b12 + 1) + (L.b32 - L.D3) * L.d1 + L.d1 + β * (L.b31 * L.b12 + (L.b32 - L.D3) * L.d1) := ⟨_, rfl⟩
  have E : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t in 𝓝[>] 0, f t < g t :=
    fun hf hg h => nhdsWithin_le_nhds (ev hf hg h)
  have apart : ∀ᶠ t : ℝ in 𝓝[>] 0, g + t * s ≠ 0 := by
    by_cases g0 : g = 0
    · filter_upwards [self_mem_nhdsWithin] with t t0
      rw [g0, zero_add]; exact mul_ne_zero (ne_of_gt t0) (hs ▸ s2)
    · have h : Continuous fun t : ℝ => g + t * s := by fun_prop
      exact nhdsWithin_le_nhds (h.continuousAt.eventually_ne (by simpa using g0))
  have cont : ∀ i, Continuous fun t : ℝ => ⟪U x L.b21 (-L.d2 + t) (c + β * t), x i⟫ := fun i => by unfold U; fun_prop
  have near : ∀ i j, ⟪U x L.b21 (-L.d2) c, x i⟫ < ⟪U x L.b21 (-L.d2) c, x j⟫ →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪U x L.b21 (-L.d2 + t) (c + β * t), x i⟫ < ⟪U x L.b21 (-L.d2 + t) (c + β * t), x j⟫ :=
    fun i j h => E (cont i) (cont j) (by simpa only [mul_zero, add_zero] using h)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, t0, ta, q1, q6, q8, q9, y1, y2, y3, y4, y5⟩ := (pos.and (apart.and
    ((E (f := fun _ => 0) (g := fun t => L.d1 * (-L.d2 + t) + L.b12 * L.b21) (by fun_prop) (by fun_prop) (by simpa using h1)).and
    ((E (f := fun _ => 0) (g := fun t => L.d3 * (-L.d2 + t) + L.b32 * (c + β * t)) (by fun_prop) (by fun_prop) (by simpa using h6)).and
    ((E (f := fun t => -L.d2 + t) (g := fun t => L.d2 * (L.b21 + (-L.d2 + t) + (c + β * t))) (by fun_prop) (by fun_prop) (by simpa using o2)).and
    ((E (f := fun t => c + β * t) (g := fun t => L.d3 * (L.b21 + (-L.d2 + t) + (c + β * t))) (by fun_prop) (by fun_prop) (by simpa using o3)).and
    ((near 5 2 zL).and ((near 2 4 zm).and ((near 4 1 zl).and ((near 4 6 zM).and (near 4 3 zw))))))))))).exists
  have bt : 0 ≤ β * t := mul_nonneg β0 t0.le
  refine InCell.isLocallyRupert M (a := L.b21) (b := -L.d2 + t) (c := c + β * t)
    ⟨q1, ?_, ?_, ?_, ?_, q6, ?_, q8, q9⟩ ?_ (fun h => ta ?_) y1 y2 y3 y4 y5
  · exact add_pos (mul_pos P.d1 (by linarith)) (mul_pos P.b13 P.b21)
  · linarith [mul_pos P.b21 t0]
  · linarith [mul_pos P.b23 t0, mul_nonneg P.d2.le bt, mul_le_mul_of_nonneg_left hc P.d2.le]
  · exact add_pos (mul_pos P.d3 P.b21) (mul_pos P.b31 (by linarith))
  · linarith [mul_pos P.d1 t0, mul_nonneg P.d1.le bt]
  · refine sub_pos.1 (pos_of_mul_pos_right ?_ D.le)
    rw [d1]; exact add_pos_of_nonneg_of_pos (mul_nonneg D.le (sub_nonneg.2 fl)) (mul_pos t0 s1)
  · rw [hg, hs, ← d2, h, sub_self, mul_zero]

/-- The hypotheses can be satisfied, at `c = 2`: `W` and `l` are equally far, and the heights of `L`, `m`, `W`, `M`, `l`, `w` are `-7 / 45`, `1 / 3`,
`43 / 75`, `8 / 7`, `4 / 3`, `4 / 3`. -/
example : IsLocallyRupert (univ.image (Minimality.LevelCornerViews.exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])) := by
  refine isLocallyRupert_of_two_levels_cell example_model (c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Letters.fW, Letters.fl, Letters.fm, Letters.fH, Letters.D3]) rfl ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, Minimality.LevelCornerViews.exSolid, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

end cell

end MinimalityExtra.SeparatedHeights

namespace MinimalityExtra.TricappedOrdersAtOneView

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  SeparatedHeights

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! ### The rows -/

/-- The cap `6` is not lower than the hub in the view `l - (1 - t) m - t w`. -/
theorem capRowLow (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uM (1, -(1 - L.t), -L.t) := by
  have P' := S.pos
  have T' := S.ratios
  have t1 : L.t < 1 := T'.tq.trans T'.q1
  obtain ⟨ε, e0, e1⟩ := exists_between (show (0 : ℝ) < min ((1 - L.t) / 4) (min (L.q - L.t) (1 / (2 * L.d1))) from
    lt_min (by linarith) (lt_min (by linarith [T'.tq]) (by have := P'.d1; positivity)))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  obtain ⟨e2, e4⟩ := lt_min_iff.1 e2
  rw [lt_div_iff₀ (by have := P'.d1; positivity)] at e4
  refine lim0 (b := L.dot L.uM (0, 2 * ε, -ε)) fun θ θ0 θ1 => ?_
  have p0 : 0 < θ * ε := mul_pos θ0 e0
  have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
  have p2 := mul_le_mul_of_nonneg_left p1 P'.d1.le
  have c1 : L.d1 * (1 - (1 - L.t - 2 * (θ * ε)) - (L.t + θ * ε)) < 1 := by
    have e : 1 - (1 - L.t - 2 * (θ * ε)) - (L.t + θ * ε) = θ * ε := by ring
    rw [e]; linarith
  have c2 : L.b21 * (1 - L.t - 2 * (θ * ε)) < L.d2 := by
    have := (lt_div_iff₀ P'.b21).1 (show 1 - L.t - 2 * (θ * ε) < L.s by linarith [T'.st])
    linarith
  have c3 : L.d3 < L.b31 * (L.t + θ * ε) := by
    have := (div_lt_iff₀ P'.b31).1 (show L.t < L.t + θ * ε by linarith)
    linarith
  have c4 : L.d1 * (1 - L.t - 2 * (θ * ε)) < L.b12 := by
    have := (lt_div_iff₀ P'.d1).1 (show 1 - L.t - 2 * (θ * ε) < L.p by linarith [T'.st, T'.sp])
    linarith
  have c5 : L.d1 * (L.t + θ * ε) < L.b13 := by
    have := (lt_div_iff₀ P'.d1).1 (show L.t + θ * ε < L.q by linarith)
    linarith
  have k := (R.p213.quad _ _ (show 0 < 1 - L.t - 2 * (θ * ε) by linarith) (show 0 < L.t + θ * ε by linarith [T'.t0]) (by linarith)
    c1 c2 c3 c4 c5).2.1
  simp only [h_swap, h_rot] at k
  rw [show perm231 (perm132 5) = 6 by decide, h_six P'] at k
  have := mul_nonneg k P'.mu.le
  rw [div_mul_cancel₀ _ P'.mu.ne'] at this
  refine this.trans_eq ?_
  simp only [Letters.dot]; ring

/-- Inequalities between the inner products of the edges at the hub. `L.uM` is the direction of the cap `6`, `L.vn` is `l - s m - (1 - s) w`,
`vy` is `w - m`, and `vw` is `w`. -/
structure CapRows (L : Letters) : Prop where
  low : 0 ≤ L.dot L.uM (1, -(1 - L.t), -L.t)
  mid : 0 ≤ L.dot L.uM (1, L.t - (1 - L.dlt), -L.t)
  high : 0 ≤ L.dot L.uM (1, -(1 - L.q), -L.q)
  Mw : 0 < L.dot L.uM vw
  Mm : 0 ≤ L.dot L.uM (0, 1, 0)
  Mwl : 0 ≤ L.dot L.uM (-1, 0, 1)
  Mwm : 0 < L.dot L.uM vy
  MA : 0 ≤ L.dot L.uM L.vn
  Aw : 0 ≤ L.dot vw L.vn
  Awm : 0 ≤ L.dot vy L.vn
  ww : 0 < L.dot vw vw
  wwm : 0 < L.dot vw vy
  wwl : 0 ≤ L.dot vw (-1, 0, 1)

/-- The angle at the edge `03` and the base edge `31`. -/
theorem edgeRow (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ L.dot vw (-1, 0, 1) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, -, a6⟩ := numbers F.T.rot.swap M.k2
  have k := TricappedSignsAlongAHubEdge.edge_row M.solid F hN (a4 ▸ S.d2) (by rw [← a1, ← a3]; exact S.h13) (by rw [← a4, ← a6]; exact S.h23)
  rw [inner_sub_right, ← M.g33, real_inner_comm, ← M.g13] at k
  simp only [Letters.dot, vw]; linarith

/-- **The rows.** The solid is not locally Rupert. -/
theorem capRows (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : CapRows L := by
  have R := rows30 M hN
  have T := S.ratios
  have δ0 := dlt_pos S
  have δ1 := dlt_le S
  have r0 : 0 < L.r := T.h0.trans T.hr
  have q1 := quadW S R le_rfl T.sp.le
  have Aw : 0 ≤ L.dot vw L.vn := q1.1
  have Awm : 0 ≤ L.dot vy L.vn := by
    have e : L.dot vy L.vn = L.dot vw (1, -L.s, -(1 - L.s)) - L.dot (0, 1, 0) (1, -L.s, -(1 - L.s)) := by
      simp only [Letters.dot, Letters.vn, vy, vw]; ring
    rw [e]; exact sub_nonneg.2 q1.2.2.1
  have ww : 0 < L.dot vw vw := by
    have k := M.gram 0 0 1 (by norm_num)
    simp only [Letters.dot, vw]; linarith
  have wwm : 0 < L.dot vw vy := by
    have k := (basicRows S M.gram R).1
    simp only [Letters.dot, vw, vy]; linarith
  have c0 : 0 < L.c := by
    unfold Letters.c; linarith [mul_pos T.s0 r0, T.sp, T.p1]
  have Mw : 0 < L.dot L.uM vw := by
    have e : L.dot L.uM vw = L.dot vw L.vn + L.c * L.dot vw vw := by
      simp only [Letters.dot, Letters.uM, Letters.vn, Letters.c, vw]; ring
    rw [e]; exact add_pos_of_nonneg_of_pos Aw (mul_pos c0 ww)
  have Mwm : 0 < L.dot L.uM vy := by
    have e : L.dot L.uM vy = L.dot vy L.vn + L.c * L.dot vw vy := by
      simp only [Letters.dot, Letters.uM, Letters.vn, Letters.c, vw, vy]; ring
    rw [e]; exact add_pos_of_nonneg_of_pos Awm (mul_pos c0 wwm)
  have Mwl : 0 ≤ L.dot L.uM (-1, 0, 1) := by
    have e : L.dot L.uM (-1, 0, 1) = -L.dot L.uM (1, 0, -1) := by simp only [Letters.dot]; ring
    rw [e]; exact neg_nonneg.2 (chordRowHigh S M hN)
  have low := capRowLow S R
  have Mm : 0 ≤ L.dot L.uM (0, 1, 0) := by
    have e : L.d2 * L.dlt * L.dot L.uM (0, 1, 0) = L.dot L.uM (1, L.d2 * L.dlt, -(1 - L.dlt + L.d2 * L.dlt)) + L.dot L.uM (-1, 0, 1) +
        (L.d2 - 1) * L.dlt * L.dot L.uM vw := by
      simp only [Letters.dot, vw]; ring
    have h : 0 ≤ L.d2 * L.dlt * L.dot L.uM (0, 1, 0) := by
      rw [e]; linarith [apexM S R, mul_nonneg (mul_nonneg (sub_nonneg.2 S.d2) δ0.le) Mw.le]
    exact nonneg_of_mul_nonneg_right h (mul_pos S.pos.d2 δ0)
  refine ⟨low, ?_, chordRowLow S R, Mw, Mm, Mwl, Mwm, ?_, Aw, Awm, ww, wwm, edgeRow M S hN⟩
  · have e : L.dot L.uM (1, L.t - (1 - L.dlt), -L.t) = L.dot L.uM (1, -(1 - L.t), -L.t) + L.dlt * L.dot L.uM (0, 1, 0) := by
      simp only [Letters.dot]; ring
    rw [e]; exact add_nonneg low (mul_nonneg δ0.le Mm)
  · have e : L.dot L.uM L.vn = L.dot L.uM (1, -(1 - L.t), -L.t) + (L.s + L.t - 1) * L.dot L.uM vy := by
      simp only [Letters.dot, Letters.vn, vy]; ring
    rw [e]; exact add_nonneg low (mul_nonneg (by linarith [T.st]) Mwm.le)

/-- The third row is strict if `1 < d₂`. -/
theorem mid_pos (S : Shape L) (R : Rows30 L) (C : CapRows L) (d2 : 1 < L.d2) : 0 < L.dot L.uM (1, L.t - (1 - L.dlt), -L.t) := by
  have δ0 := dlt_pos S
  have e : L.d2 * L.dot L.uM (1, L.t - (1 - L.dlt), -L.t) = L.d2 * L.dot L.uM (1, -(1 - L.t), -L.t) +
      L.dot L.uM (1, L.d2 * L.dlt, -(1 - L.dlt + L.d2 * L.dlt)) + L.dot L.uM (-1, 0, 1) + (L.d2 - 1) * L.dlt * L.dot L.uM vw := by
    simp only [Letters.dot, vw]; ring
  have h : 0 < L.d2 * L.dot L.uM (1, L.t - (1 - L.dlt), -L.t) := by
    rw [e]; linarith [apexM S R, mul_pos (mul_pos (sub_pos.2 d2) δ0) C.Mw, mul_nonneg S.pos.d2.le C.low, C.Mwl]
  exact pos_of_mul_pos_right h S.pos.d2.le

/-! ### Five comparisons -/

/-- The view in the ratios: `l - s m + (r s + y) w`. -/
noncomputable def view (L : Letters) (y : ℝ) : ℝ × ℝ × ℝ := (1, -L.s, L.s * L.r + y)

theorem tau_le (S : Shape L) : 0 < L.tau ∧ L.tau ≤ L.t := by
  have t0 := S.ratios.t0
  exact ⟨div_pos t0 S.pos.d3, div_le_self t0.le S.d3.le⟩

/-- **Five comparisons of heights**, in the ratios. -/
theorem orders_ratios (S : Shape L) (C : CapRows L) {y : ℝ} (y0 : 0 ≤ y) :
    L.dot (0, 1, 0) (view L y) < L.dot vw (view L y) ∧ L.dot (0, 1, 0) (view L y) < L.dot (1, 0, 0) (view L y) ∧
      L.dot L.uL (view L y) < L.lam * L.dot vw (view L y) ∧ L.dot L.uW (view L y) < L.om * L.dot vw (view L y) ∧
      L.dot L.uW (view L y) < L.om * L.dot (1, 0, 0) (view L y) := by
  have T := S.ratios
  obtain ⟨j0, jt⟩ := tau_le S
  have δ0 := dlt_pos S
  have s1 : 0 < 1 - L.s := by linarith [T.sp, T.p1]
  have a0 : 0 < L.p - L.s := sub_pos.2 T.sp
  have t1 : L.t < 1 := T.tq.trans T.q1
  have k0 : 0 < L.k := by
    have h := T.hk
    exact pos_of_mul_pos_left (by rw [h]; exact T.t0) T.h0.le
  have kt : L.t < L.k := by
    have h := mul_lt_mul_of_pos_left (T.hr.trans T.r1) k0
    rw [T.hk, mul_one] at h; exact h
  have yww := mul_nonneg y0 C.ww.le
  have ywm := mul_nonneg y0 C.wwm.le
  have ywl := mul_nonneg y0 C.wwl
  have yA := mul_nonneg y0 C.Aw
  refine ⟨sub_pos.1 ?_, sub_pos.1 ?_, sub_pos.1 ?_, sub_pos.1 ?_, sub_pos.1 ?_⟩
  · have e : L.dot vw (view L y) - L.dot (0, 1, 0) (view L y) = L.dot L.uM vy + y * L.dot vw vy := by
      simp only [Letters.dot, view, Letters.uM, vw, vy]; ring
    rw [e]; linarith [C.Mwm]
  · have e : L.dot (1, 0, 0) (view L y) - L.dot (0, 1, 0) (view L y) = L.dot L.uM (1, -(1 - L.t), -L.t) + L.t * L.dot L.uM vy +
        (y * L.dot vw L.vn + (1 - L.s) * (y * L.dot vw vy)) := by
      simp only [Letters.dot, view, Letters.uM, Letters.vn, vw, vy]; ring
    rw [e]; linarith [C.low, mul_pos T.t0 C.Mwm, mul_nonneg s1.le ywm]
  · have e : L.lam * L.dot vw (view L y) - L.dot L.uL (view L y) = L.dot L.uM L.vn + (L.p - L.s) * L.dot L.uM vy + L.dlt * L.dot L.uM vw +
        (y * L.dot vw L.vn + (L.p - L.s) * (y * L.dot vw vy) + L.dlt * (y * L.dot vw vw)) := by
      rw [lam_eq S]
      simp only [Letters.dot, view, Letters.uM, Letters.uL, Letters.E, Letters.vn, vw, vy]; ring
    rw [e]; linarith [C.MA, mul_pos a0 C.Mwm, mul_pos δ0 C.Mw, mul_nonneg a0.le ywm, mul_nonneg δ0.le yww]
  · have e : L.om * L.dot vw (view L y) - L.dot L.uW (view L y) = L.dot L.uM (-1, 0, 1) + L.k * L.dot L.uM vy + L.tau * L.dot L.uM vw +
        (y * L.dot vw (-1, 0, 1) + L.k * (y * L.dot vw vy) + L.tau * (y * L.dot vw vw)) := by
      rw [om_tau S]
      simp only [Letters.dot, view, Letters.uM, Letters.uW, Letters.K, vw, vy]; ring
    rw [e]; linarith [C.Mwl, mul_pos k0 C.Mwm, mul_pos j0 C.Mw, mul_nonneg k0.le ywm, mul_nonneg j0.le yww]
  · have e : L.om * L.dot (1, 0, 0) (view L y) - L.dot L.uW (view L y) = L.k * L.dot L.uM (1, -(1 - L.t), -L.t) +
        L.k * (L.t * L.dot L.uM vy) + (L.t - L.tau) * L.dot L.uM (-1, 0, 1) + L.tau * L.dot L.uM vw +
        ((L.k - L.t + L.tau) * (y * L.dot vw L.vn) + (L.k * (1 - L.s) + L.s * (L.t - L.tau)) * (y * L.dot vw vy) +
          L.tau * (y * L.dot vw vw)) := by
      rw [om_tau S]
      simp only [Letters.dot, view, Letters.uM, Letters.uW, Letters.K, Letters.vn, vw, vy]; ring
    have c1 : 0 ≤ L.k * (1 - L.s) + L.s * (L.t - L.tau) := add_nonneg (mul_nonneg k0.le s1.le) (mul_nonneg T.s0.le (sub_nonneg.2 jt))
    rw [e]
    linarith [mul_nonneg k0.le C.low, mul_pos k0 (mul_pos T.t0 C.Mwm), mul_nonneg (sub_nonneg.2 jt) C.Mwl, mul_pos j0 C.Mw,
      mul_nonneg (show 0 ≤ L.k - L.t + L.tau by linarith) yA, mul_nonneg c1 ywm, mul_nonneg j0.le yww]

/-- `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁` in the ratios. -/
theorem gap_of_level (S : Shape L) (h : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) : 1 - L.q + L.k ≤ L.dlt := by
  have P := S.pos
  refine le_of_mul_le_mul_left ?_ (mul_pos P.d1 P.b31)
  have e1 : L.d1 * L.b31 * (1 - L.q + L.k) = L.d1 * L.b31 - L.b13 * L.b31 + L.d1 * L.b32 := by
    unfold Letters.q Letters.k
    have := P.d1.ne'
    have := P.b31.ne'
    field_simp
  have e2 : L.d1 * L.b31 * L.dlt = L.b31 := by linear_combination L.b31 * d1_dlt S
  rw [e1, e2]; linarith

/-- **The cap `5` is lower than the cap `4`** in the direction of the cap `6`, in the ratios. -/
theorem order_of_caps_ratios (S : Shape L) (C : CapRows L) (mid : 0 < L.dot L.uM (1, L.t - (1 - L.dlt), -L.t)) (h : 1 - L.q + L.k ≤ L.dlt) :
    L.om * L.dot L.uL L.uM < L.lam * L.dot L.uW L.uM := by
  have T := S.ratios
  obtain ⟨j0, jt⟩ := tau_le S
  have δ0 := dlt_pos S
  have t1 : L.t < 1 := T.tq.trans T.q1
  have k0 : 0 < L.k := pos_of_mul_pos_left (by rw [T.hk]; exact T.t0) T.h0.le
  have kt : L.t < L.k := by
    have h := mul_lt_mul_of_pos_left (T.hr.trans T.r1) k0
    rw [T.hk, mul_one] at h; exact h
  have E0 : 0 < L.E := by unfold Letters.E; linarith [T.st, T.sp, T.tq]
  have E1 : L.E < 1 := by unfold Letters.E; linarith [T.p1, T.q1]
  have Eg : 1 - L.dlt + L.k - L.t ≤ L.E := by unfold Letters.E; linarith [T.st, T.sp]
  have b2 : 0 < L.dlt * (1 + L.k - L.t) - L.tau * L.E := by
    have h1 : L.tau * L.E < L.tau := mul_lt_of_lt_one_right j0 E1
    have h2 := mul_pos δ0 (sub_pos.2 kt)
    linarith [T.q1]
  have b1 : 0 ≤ L.E * L.tau + L.dlt * (L.E - (1 - L.dlt + L.k - L.t)) :=
    add_nonneg (mul_nonneg E0.le j0.le) (mul_nonneg δ0.le (sub_nonneg.2 Eg))
  have e : L.dlt * (L.lam * L.dot L.uW L.uM - L.om * L.dot L.uL L.uM) =
      (L.E * L.tau + L.dlt * (L.E - (1 - L.dlt + L.k - L.t))) * L.dot L.uM (1, -(1 - L.t), -L.t) +
      (L.dlt * (1 + L.k - L.t) - L.tau * L.E) * L.dot L.uM (1, L.t - (1 - L.dlt), -L.t) +
      L.dlt * L.om * L.dot L.uM (1, -(1 - L.q), -L.q) := by
    rw [lam_eq S, om_tau S]
    simp only [Letters.dot, Letters.uM, Letters.uL, Letters.uW, Letters.E, Letters.K]; ring
  have k : 0 < L.dlt * (L.lam * L.dot L.uW L.uM - L.om * L.dot L.uL L.uM) := by
    rw [e]; linarith [mul_nonneg b1 C.low, mul_pos b2 mid, mul_nonneg (mul_pos δ0 S.pos.om).le C.high]
  exact sub_pos.1 (pos_of_mul_pos_right k δ0.le)

/-! ### The comparisons for the corners of the solid -/

theorem h_smul (L : Letters) (t a b c : ℝ) (i : Fin 7) : L.h (t * a) (t * b) (t * c) i = t * L.h a b c i := by
  fin_cases i <;> simp [Letters.h] <;> ring

theorem h_view (S : Shape L) (c : ℝ) (i : Fin 7) :
    L.h L.b21 (-L.d2) c i = L.b21 * L.h 1 (-L.s) (L.s * L.r + (c - L.b23) / L.b21) i := by
  have b := S.pos.b21.ne'
  have d := S.pos.d2.ne'
  rw [← h_smul]
  congr 1
  · ring
  · unfold Letters.s; field_simp
  · unfold Letters.s Letters.r; field_simp; ring

/-- **The order of the heights.** The solid is not locally Rupert. In all views `b₂₁ l - d₂ m + c w` with `c ≥ b₂₃`, the corner `2` is lower than
`3` and `1`, the cap `5` is lower than `3`, and the cap `4` is lower than `3` and `1`. -/
theorem orders (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) {c : ℝ} (hc : L.b23 ≤ c) :
    let u := U x L.b21 (-L.d2) c
    ⟪u, x 2⟫ < ⟪u, x 3⟫ ∧ ⟪u, x 2⟫ < ⟪u, x 1⟫ ∧ ⟪u, x 5⟫ < ⟪u, x 3⟫ ∧ ⟪u, x 4⟫ < ⟪u, x 3⟫ ∧ ⟪u, x 4⟫ < ⟪u, x 1⟫ := by
  intro u
  have P := S.pos
  obtain ⟨g1, g2, g3, g4, g5⟩ := orders_ratios S (capRows M S hN) (div_nonneg (sub_nonneg.2 hc) P.b21.le)
  simp only [u, M.lt_iff, h_view S c, mul_lt_mul_iff_right₀ P.b21, h_one, h_two, h_three, h_five P, h_four P, div_lt_iff₀ P.lam, div_lt_iff₀ P.om]
  exact ⟨g1, g2, by rw [mul_comm (L.dot vw _)]; exact g3, by rw [mul_comm (L.dot vw _)]; exact g4,
    by rw [mul_comm (L.dot (1, 0, 0) _)]; exact g5⟩

/-- **The cap `5` is lower than the cap `4`** in the direction from the hub to the cap `6`. -/
theorem cap_five_lt_cap_four (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) : ⟪U x L.b21 (-L.d2) L.b23, x 5⟫ < ⟪U x L.b21 (-L.d2) L.b23, x 4⟫ := by
  have P := S.pos
  have C := capRows M S hN
  have k := order_of_caps_ratios S C (mid_pos S (rows30 M hN) C d2) (gap_of_level S lev)
  simp only [M.lt_iff, h_view S, mul_lt_mul_iff_right₀ P.b21, h_five P, h_four P, sub_self, zero_div, add_zero]
  rw [div_lt_div_iff₀ P.lam P.om]
  unfold Letters.uM at k
  linarith

/-- The cap `6` is higher than the hub in the direction of the edge to the corner `2`, if `1 < d₂`. -/
theorem Mm_pos (S : Shape L) (R : Rows30 L) (C : CapRows L) (d2 : 1 < L.d2) : 0 < L.dot L.uM (0, 1, 0) := by
  have δ0 := dlt_pos S
  have e : L.d2 * L.dlt * L.dot L.uM (0, 1, 0) = L.dot L.uM (1, L.d2 * L.dlt, -(1 - L.dlt + L.d2 * L.dlt)) + L.dot L.uM (-1, 0, 1) +
      (L.d2 - 1) * L.dlt * L.dot L.uM vw := by
    simp only [Letters.dot, vw]; ring
  have h : 0 < L.d2 * L.dlt * L.dot L.uM (0, 1, 0) := by
    rw [e]; linarith [apexM S R, mul_pos (mul_pos (sub_pos.2 d2) δ0) C.Mw, C.Mwl]
  exact pos_of_mul_pos_right h (mul_pos S.pos.d2 δ0).le

/-- **The cap `5` is lower than the corner `2`** in the direction from the hub to the cap `6`. -/
theorem cap_five_lt_two (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ⟪U x L.b21 (-L.d2) L.b23, x 5⟫ < ⟪U x L.b21 (-L.d2) L.b23, x 2⟫ := by
  have P := S.pos
  have C := capRows M S hN
  have k : L.dot L.uL L.uM < L.lam * L.dot (0, 1, 0) L.uM := by
    have e : L.lam * L.dot (0, 1, 0) L.uM - L.dot L.uL L.uM = L.dot L.uM (1, -(1 - L.q), -L.q) + L.dlt * L.dot L.uM (0, 1, 0) := by
      rw [lam_eq S]
      simp only [Letters.dot, Letters.uM, Letters.uL, Letters.E]; ring
    refine sub_pos.1 ?_
    rw [e]; exact add_pos_of_nonneg_of_pos C.high (mul_pos (dlt_pos S) (Mm_pos S (rows30 M hN) C d2))
  simp only [M.lt_iff, h_view S, mul_lt_mul_iff_right₀ P.b21, h_five P, h_two, sub_self, zero_div, add_zero]
  rw [div_lt_iff₀ P.lam, mul_comm (L.dot (0, 1, 0) _)]
  exact k

/-! ### One comparison is wrong -/

/-- **Parallel sides.** The solid is not locally Rupert. In the view `b₂₁ l - d₂ m + c w`, let the sides `wL` and `Wl` of the shadow be parallel. Then
the cap `6` is not higher than all of `5`, `2`, `4`, or the corner `1` is not higher than `5`. -/
theorem comparison_of_parallel_sides (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) {c : ℝ}
    (hc : L.b23 < c) (o1 : L.b21 < L.d1 * (L.b21 - L.d2 + c)) (par : det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 4) = 0) :
    let u := U x L.b21 (-L.d2) c
    ⟪u, x 6⟫ ≤ max ⟪u, x 5⟫ (max ⟪u, x 2⟫ ⟪u, x 4⟫) ∨ ⟪u, x 1⟫ ≤ ⟪u, x 5⟫ := by
  intro u
  by_contra h
  rw [not_or, not_le, not_le, max_lt_iff, max_lt_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := orders M S hN hc.le
  obtain ⟨τ, t1, t2⟩ := exists_between (show max ⟪u, x 5⟫ (max ⟪u, x 2⟫ ⟪u, x 4⟫) < min ⟪u, x 1⟫ (min ⟪u, x 6⟫ ⟪u, x 3⟫) from
    max_lt (lt_min h4 (lt_min h1 g3)) (max_lt (lt_min g2 (lt_min h2 g1)) (lt_min g5 (lt_min h3 g4))))
  simp only [max_lt_iff, lt_min_iff] at t1 t2
  exact hN (isLocallyRupert_of_parallel_sides_cell M S.h12 S.d3.le hc o1 rfl par t1.1 t1.2.1 t1.2.2 t2.1 t2.2.1 t2.2.2)

/-- `d₃`-multiple of the difference of the distances of `W` and `l` from the line `wL`, in the view `b₂₁ l - d₂ m + c w`. -/
noncomputable def excess (L : Letters) (c : ℝ) : ℝ := L.D3 * (L.fW L.b21 (-L.d2) c - L.fl L.b21 (-L.d2) c)

theorem excess_add (S : Shape L) (c e : ℝ) : excess L (c + e) = excess L c + e * (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12) := by
  have D := (zero_lt_one.trans S.D3).ne'
  unfold excess Letters.fW
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ D, mul_div_cancel₀ _ D]
  unfold Letters.fl Letters.fm Letters.fH Letters.D3; ring

theorem slope_pos (S : Shape L) : 0 < L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12 :=
  add_pos_of_pos_of_nonneg (mul_pos S.pos.b32 (sub_pos.2 S.h12)) (mul_nonneg (by linarith [S.d3]) S.b120.le)

/-- **The farthest corner.** The solid is not locally Rupert. In the direction from the hub to the cap `6`, let `4` be not closer to the line `35` on
the screen than `1`. Then the cap `4` is not higher than `2`, or the cap `6` is not higher than `4`. -/
theorem comparison_of_farthest_corner (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x))
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + L.b23)) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) :
    let u := U x L.b21 (-L.d2) L.b23
    ⟪u, x 4⟫ ≤ ⟪u, x 2⟫ ∨ ⟪u, x 6⟫ ≤ ⟪u, x 4⟫ := by
  intro u
  by_contra h
  rw [not_or, not_le, not_le] at h
  obtain ⟨-, -, -, g4, g5⟩ := orders M S hN le_rfl
  exact hN (isLocallyRupert_of_two_levels_cell M S.h12 S.d3.le le_rfl o1 fl rfl (cap_five_lt_two M S d2 hN) h.1 g5 h.2 g4)

/-! ### The two cases -/

/-- If the view with the outline begins after the direction to the cap `6`, then there `W` is closer to the line `wL` than `l`. -/
theorem excess_neg (S : Shape L) (h : L.d1 * (L.b21 - L.d2 + L.b23) ≤ L.b21) : excess L (L.d2 - L.b21 + L.b21 / L.d1) < 0 := by
  have P := S.pos
  have T := S.ratios
  have δ0 := dlt_pos S
  have δ1 := dlt_le S
  have D := (zero_lt_one.trans S.D3).ne'
  obtain ⟨j0, jt⟩ := tau_le S
  have k0 : 0 < L.k := pos_of_mul_pos_left (by rw [T.hk]; exact T.t0) T.h0.le
  have s1 : L.s < 1 := T.sp.trans T.p1
  have h1 : 1 - L.s + L.s * L.r ≤ L.dlt := by
    refine le_of_mul_le_mul_left ?_ (mul_pos P.d1 P.b21)
    have e1 : L.d1 * L.b21 * (1 - L.s + L.s * L.r) = L.d1 * (L.b21 - L.d2 + L.b23) := by
      unfold Letters.s Letters.r
      have := P.d2.ne'
      have := P.b21.ne'
      field_simp
    have e2 : L.d1 * L.b21 * L.dlt = L.b21 := by linear_combination L.b21 * d1_dlt S
    rw [e1, e2]; exact h
  have hδ : L.η < L.dlt := by
    have := mul_pos (sub_pos.2 s1) (sub_pos.2 T.r1)
    linarith [T.hr]
  have h3 : 1 - L.dlt < 1 - L.η := by linarith
  have key : (1 - L.dlt) * L.tau < L.dlt * (L.k - L.t) := by
    have a1 : (1 - L.dlt) * L.tau ≤ (1 - L.dlt) * L.t := mul_le_mul_of_nonneg_left jt (by linarith)
    have a2 : 0 < L.k * (L.dlt - L.η) := mul_pos k0 (sub_pos.2 hδ)
    have e : L.dlt * (L.k - L.t) - (1 - L.dlt) * L.t = L.k * (L.dlt - L.η) := by rw [← T.hk]; ring
    linarith
  have e : excess L (L.d2 - L.b21 + L.b21 / L.d1) =
      -(L.b31 * L.b21 * L.d1 * (L.p - L.s) * (L.dlt * (L.k - L.t) - (1 - L.dlt) * L.tau)) := by
    unfold excess Letters.fW
    rw [mul_sub, mul_div_cancel₀ _ D]
    unfold Letters.fl Letters.fm Letters.fH Letters.D3 Letters.p Letters.s Letters.k Letters.t Letters.tau Letters.dlt Letters.t
    have := P.d1.ne'
    have := P.b21.ne'
    have := P.b31.ne'
    have := P.d3.ne'
    field_simp
    ring
  rw [e, neg_lt_zero]
  exact mul_pos (mul_pos (mul_pos (mul_pos P.b31 P.b21) P.d1) (sub_pos.2 T.sp)) (sub_pos.2 key)

/-- **One comparison is wrong.** Let the solid be a tetrahedron with three caps that is not locally Rupert, with the numbers of the caps as in
`Shape` and `1 < d₂`. Look along `b₂₁ l - d₂ m + c w`. One of these two cases occurs:

* The sides `wL` and `Wl` of the shadow are parallel for some `c > b₂₃`. In this view `M` is not higher than all of `L`, `m`, `W`, or `l` is not
  higher than `L`.
* `c = b₂₃`, and `W` is not closer to the line `wL` on the screen than `l`. Then `W` is not higher than `m`, or `M` is not higher than `W`. -/
theorem exists_wrong_comparison (M : Model x L) (S : Shape L) (d2 : 1 < L.d2)
    (hN : ¬ IsLocallyRupert (univ.image x)) :
    (∃ c, L.b23 < c ∧ L.b21 < L.d1 * (L.b21 - L.d2 + c) ∧ det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 4) = 0 ∧
      (⟪U x L.b21 (-L.d2) c, x 6⟫ ≤
          max ⟪U x L.b21 (-L.d2) c, x 5⟫ (max ⟪U x L.b21 (-L.d2) c, x 2⟫ ⟪U x L.b21 (-L.d2) c, x 4⟫) ∨
        ⟪U x L.b21 (-L.d2) c, x 1⟫ ≤ ⟪U x L.b21 (-L.d2) c, x 5⟫)) ∨
    (L.b21 < L.d1 * (L.b21 - L.d2 + L.b23) ∧ L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23 ∧
      (⟪U x L.b21 (-L.d2) L.b23, x 4⟫ ≤ ⟪U x L.b21 (-L.d2) L.b23, x 2⟫ ∨
        ⟪U x L.b21 (-L.d2) L.b23, x 6⟫ ≤ ⟪U x L.b21 (-L.d2) L.b23, x 4⟫)) := by
  have P := S.pos
  have D := zero_lt_one.trans S.D3
  have sl := slope_pos S
  -- a start `c₀` where the excess is negative gives the parallel sides
  have inner : ∀ c₀, L.b23 ≤ c₀ → L.b21 ≤ L.d1 * (L.b21 - L.d2 + c₀) → excess L c₀ < 0 → _ := fun c₀ h1 h2 h3 => by
    set e := -excess L c₀ / (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12) with he
    have e0 : 0 < e := div_pos (neg_pos.2 h3) sl
    have z : excess L (c₀ + e) = 0 := by rw [excess_add S, he, div_mul_cancel₀ _ sl.ne']; ring
    have o : L.b21 < L.d1 * (L.b21 - L.d2 + (c₀ + e)) := by linarith [mul_pos P.d1 e0]
    have par : det3 (U x L.b21 (-L.d2) (c₀ + e)) (x 3 - x 5) (x 1 - x 4) = 0 := by
      obtain ⟨v, v0, dist⟩ := distances M
      obtain ⟨e1, -, -, e4, -⟩ := dist L.b21 (-L.d2) (c₀ + e)
      have q : L.fW L.b21 (-L.d2) (c₀ + e) = L.fl L.b21 (-L.d2) (c₀ + e) :=
        sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left D.ne')
      have sub : det3 (U x L.b21 (-L.d2) (c₀ + e)) (x 3 - x 5) (x 1 - x 4) =
          det3 (U x L.b21 (-L.d2) (c₀ + e)) (x 3 - x 5) (x 1 - x 5) - det3 (U x L.b21 (-L.d2) (c₀ + e)) (x 3 - x 5) (x 4 - x 5) := by
        simp only [det3, PiLp.sub_apply]; ring
      rw [sub, e1, e4, q, sub_self]
    exact (⟨c₀ + e, by linarith, o, par, comparison_of_parallel_sides M S hN (by linarith) o par⟩ :
      ∃ c, L.b23 < c ∧ L.b21 < L.d1 * (L.b21 - L.d2 + c) ∧ det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 4) = 0 ∧
        (⟪U x L.b21 (-L.d2) c, x 6⟫ ≤
            max ⟪U x L.b21 (-L.d2) c, x 5⟫ (max ⟪U x L.b21 (-L.d2) c, x 2⟫ ⟪U x L.b21 (-L.d2) c, x 4⟫) ∨
          ⟪U x L.b21 (-L.d2) c, x 1⟫ ≤ ⟪U x L.b21 (-L.d2) c, x 5⟫))
  rcases le_or_gt (L.d1 * (L.b21 - L.d2 + L.b23)) L.b21 with h | h
  · have q : L.d1 * (L.b21 / L.d1) = L.b21 := mul_div_cancel₀ _ P.d1.ne'
    refine Or.inl (inner _ ?_ ?_ (excess_neg S h))
    · refine le_of_mul_le_mul_left ?_ P.d1
      linarith
    · refine le_of_eq ?_
      linear_combination -q
  · rcases lt_or_ge (excess L L.b23) 0 with g | g
    · exact Or.inl (inner _ le_rfl h.le g)
    · have fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23 := sub_nonneg.1 (nonneg_of_mul_nonneg_right g D)
      exact Or.inr ⟨h, fl, comparison_of_farthest_corner M S d2 hN h.le fl⟩

/-! ### Example: the conditions on the numbers can be satisfied -/

/-- The ratios are `p = 7/10`, `q = 19/20`, `r = 4/5`, `s = 1/2`, `t = 3/5`, `η = 3/4`, with `d₁ = 11/10` and `d₂ = d₃ = 2`. -/
example : let L : Letters := ⟨11 / 10, 77 / 100, 209 / 200, 2, 4, 8 / 5, 2, 10 / 3, 8 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ 1 < L.d2 ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3]

end MinimalityExtra.TricappedOrdersAtOneView
