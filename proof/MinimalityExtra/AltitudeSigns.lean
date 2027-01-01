module

public import MinimalityExtra.CloseView
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# The view along an altitude at the tip, from the signs of a few normals

The solid is an octahedron with a cap, as in `MinimalityExtra.TipPiercing`: The tip is `x 6`, and `q i l` are the coordinates of `x 3`, `x 4`, `x 5` in the basis of the three edges at the tip. Look along the altitude `u` from the tip in the face with the edges `0` and `1`, where
the edge `2` is perpendicular to this face. So `x 0` and `x 1` have the same depth, the tip and `x 2` have depth 0, and `x (3 + i)` has the depth `q i 0 + q i 1`, up to a factor. If `q 0 0 + q 0 1 < 1`, then a small tilt gives a unimodal view, if a few signs are right. No bound
for a single coordinate is needed.

- `rim_two`: an outline in which only two neighbors can be peaks.
- `pentagon_of_depths`: the outline `x 1`, `x 0`, `x 4`, `x 2`, `x 3` is unimodal if the depths of `x 2`, `x 3`, `x 1`, `x 0` increase. No angles are needed.
- `no_valley`: a corner of the outline at the hidden face `x 3`, `x 4`, `x 5` is not the lowest vertex of this face.
- `strict_aux`, `strict`: all outlines that can occur next to the altitude, for given strict signs.
- `altitude_signs`: the tilt.
- `three_below_first`: right angles at the tip, with three coordinates below one.
- `altitudeViewAtTheTipLocally`, `altitudeWithThreeCoordinatesBelowOne`: the statements.
- `exampleSigns`: a solid with three coordinates above one to which the first statement applies.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## Outlines -/

/-- **An outline in which only two neighbors can be peaks.** Every corner except `l m` and `l (m + 1)` is lower than one of its two neighbors. So the view is unimodal. -/
theorem rim_two_of {V : Finset ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (k : ℕ) (hk : 4 ≤ k) (l : ZMod k → Fin 7) (hl : Function.Injective l) (hV : HasPath x l V) (hs : ∀ i, Side x u v (l i) (l (i + 1))) (m : ZMod k)
    (hp : ∀ i, i ≠ m → i ≠ m + 1 → ⟪x (l i) - x 6, u⟫ < ⟪x (l (i - 1)) - x 6, u⟫ ∨ ⟪x (l i) - x 6, u⟫ < ⟪x (l (i + 1)) - x 6, u⟫) : IsLocallyRupert V := by
  have low : ∀ i, i ≠ m → i ≠ m + 1 → ⟪x (l (i - 1)), u⟫ ≤ ⟪x (l i), u⟫ → ⟪x (l (i + 1)), u⟫ ≤ ⟪x (l i), u⟫ → False := fun i h1 h2 k1 k2 =>
    (hp i h1 h2).elim (fun h => not_le.2 h ((heights _ _).1 k1)) fun h => not_le.2 h ((heights _ _).1 k2)
  refine rim_of (v := v) hx hu k hk l hl hV hs fun i j e1 e2 e3 k1 k2 k3 k4 => ?_
  by_cases a : i = m
  · exact low j (a ▸ e1) (a ▸ e2) k3 k4
  by_cases b : i = m + 1
  · exact low j (fun h => e3 (by rw [b, h])) (b ▸ e1) k3 k4
  · exact low i a b k1 k2

/-- `rim_two_of` for `k + 4` corners. The tip is not one of them. -/
theorem rim_two {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (k : ℕ) (l : Fin (k + 4) → Fin 7) (hl : Function.Injective l) (h6 : ∀ i, l i ≠ 6) (hs : ∀ i, Side x u v (l i) (l (i + 1))) (m : Fin (k + 4))
    (hp : ∀ i, i ≠ m → i ≠ m + 1 → ⟪x (l i) - x 6, u⟫ < ⟪x (l (i - 1)) - x 6, u⟫ ∨ ⟪x (l i) - x 6, u⟫ < ⟪x (l (i + 1)) - x 6, u⟫) : Opens x :=
  fun _ hV => rim_two_of hx hu (k + 4) (by omega) l hl (hV.path h6) hs m hp

/-- **The outline `x 0`, `x 1`, `x 3`, `x 2`, `x 4`.** Only the outline and the order of four depths are needed: There are no conditions for angles, for the depth of `x 4`, or for the signs of the depths. For example, right angles at the tip are not needed. -/
theorem pentagon_of_depths (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0)
    (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : Opens x := by
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := H.sides hD u 0
  exact fun V hV => rim5_of (v := 0) H.injective hu 0 1 3 2 4 (by decide) (hV.path (by decide)) (m1 (.inl f2) (.inl t2)) (m2 (.inl g1) (.inl f0)) (m3 (.inl g2) (.inl f0)) (m5 (.inl g2) (.inl f1)) (m6 (.inl g0) (.inl f1)) p1 p2 p3

/-- The side from `x 1` to `x 2`. -/
theorem side_one_two (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u v : ℝ³} (f0 : 0 < ⟪f 0, u⟫) (t0 : ⟪t 0, u⟫ < 0) : Side x u v 1 2 := by
  refine ⟨f 0, t 0, {1, 2, 3}, {1, 2, 6}, H.f0, H.t0, by decide, ?_, .inl f0, .inl t0⟩
  refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f0 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
  rw [show x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) by module, (det_comb _ _ _ _ _ _).2.2, H.nf0, H.nt0, H.tip.1.1]
  linarith

/-- The side from `x 5` to `x 0`. -/
theorem side_five_zero (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u v : ℝ³} (f2 : 0 < ⟪f 2, u⟫) (g0 : ⟪g 0, u⟫ < 0) : Side x u v 5 0 := by
  refine ⟨f 2, g 0, {0, 1, 5}, {0, 4, 5}, H.f2, H.g0, by decide, ?_, .inl f2, .inl g0⟩
  refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f2 (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
  have d : x 0 - x 5 = (1 - q 2 0) • (x 0 - x 6) + (-q 2 1) • (x 1 - x 6) + (-q 2 2) • (x 2 - x 6) := by
    rw [show x 0 - x 5 = (x 0 - x 6) - (x 5 - x 6) by abel, H.a2]; module
  have l := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  rw [d, (det_comb _ _ _ _ _ _).2.2, H.nf2, H.ng0, H.next.1.2.2]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos H.pos.2.2.2.2 hD])

/-! ## A corner at the hidden face -/

/-- **The corner `x 3` is not the lowest vertex of the hidden face.** Suppose that the face `x 3`, `x 4`, `x 5` is hidden, and the other two faces at its sides from `x 3` are not. If `x 2` is lower than `x 3`, then `x 4` or `x 5` is lower than `x 3`, too.

Why: Suppose not. Along the line from `x 3` to `x 2` in the picture, the plane of the hidden face goes up. But `x 2` is above this plane, so it would be higher than `x 3`. In the proof, `u` is written as a combination of the three normals. -/
theorem no_valley (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (h0 : ⟪h, u⟫ < 0) (g1 : 0 ≤ ⟪g 1, u⟫) (g2 : 0 ≤ ⟪g 2, u⟫) (p : ⟪x 2 - x 3, u⟫ < 0) (p4 : 0 ≤ ⟪x 4 - x 3, u⟫) (p5 : 0 ≤ ⟪x 5 - x 3, u⟫) : False := by
  have a4 : ⟪h, x 4 - x 3⟫ = 0 := inner_eq hh (by decide) (by decide)
  have a5 : ⟪h, x 5 - x 3⟫ = 0 := inner_eq hh (by decide) (by decide)
  have a2 : ⟪h, x 2 - x 3⟫ < 0 := inner_lt hh (by decide) (by decide)
  have b4 : ⟪g 1, x 4 - x 3⟫ < 0 := inner_lt H.g1 (by decide) (by decide)
  have b5 : ⟪g 1, x 5 - x 3⟫ = 0 := inner_eq H.g1 (by decide) (by decide)
  have b2 : ⟪g 1, x 2 - x 3⟫ < 0 := inner_lt H.g1 (by decide) (by decide)
  have c4 : ⟪g 2, x 4 - x 3⟫ = 0 := inner_eq H.g2 (by decide) (by decide)
  have c5 : ⟪g 2, x 5 - x 3⟫ < 0 := inner_lt H.g2 (by decide) (by decide)
  have c2 : ⟪g 2, x 2 - x 3⟫ = 0 := inner_eq H.g2 (by decide) (by decide)
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun k => by rw [k, inner_zero_right] at h0; exact lt_irrefl _ h0
  have D : det3 h (g 1) (g 2) ≠ 0 := fun k => by
    have := gram h (g 1) (g 2) (x 4 - x 3) (x 5 - x 3) u
    rw [k, a4, a5, b5, c4] at this
    have m := mul_pos (mul_pos_of_neg_of_neg b4 c5) (neg_pos.2 h0)
    linarith
  obtain ⟨α, β, γ, e⟩ : ∃ α β γ : ℝ, u = α • h + β • g 1 + γ • g 2 := by
    refine ⟨(det3 h (g 1) (g 2))⁻¹ * det3 u (g 1) (g 2), (det3 h (g 1) (g 2))⁻¹ * det3 h u (g 2), (det3 h (g 1) (g 2))⁻¹ * det3 h (g 1) u, ?_⟩
    have c := cramer h (g 1) (g 2) u
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← c, inv_smul_smul₀ D]
  have val : ∀ y : ℝ³, ⟪y, u⟫ = α * ⟪h, y⟫ + β * ⟪g 1, y⟫ + γ * ⟪g 2, y⟫ := fun y => by
    rw [real_inner_comm]; nth_rewrite 1 [e]; exact TipPiercing.comb' _ _ _ _ _ _ _
  rw [val, a4, c4] at p4
  rw [val, a5, b5] at p5
  rw [val, c2] at p
  rw [val] at uu
  have β0 : β ≤ 0 := by
    by_contra! k
    linarith [mul_pos k (neg_pos.2 b4)]
  have γ0 : γ ≤ 0 := by
    by_contra! k
    linarith [mul_pos k (neg_pos.2 c5)]
  have α0 : α < 0 := by
    by_contra! k
    linarith [mul_nonneg k (neg_pos.2 h0).le, mul_nonneg (neg_nonneg.2 β0) g1, mul_nonneg (neg_nonneg.2 γ0) g2]
  linarith [mul_pos_of_neg_of_neg α0 a2, mul_nonneg_of_nonpos_of_nonpos β0 b2.le]

/-! ## All outlines next to the altitude -/

/-- **The outlines next to the altitude.** The tip is hidden behind the edge from `x 0` to `x 1`, the depths of `x 2`, `x 3`, `x 1`, `x 0`, `x 5` increase, and the face `x 1`, `x 3`, `x 5` is visible. The last condition has three cases: The face `x 2`, `x 3`, `x 4` is visible, or
`x 2` is hidden and the face `x 3`, `x 4`, `x 5` is visible, or `x 4` is higher than `x 0`. There are ten outlines, with four to six corners. In each of them only two neighbors can be peaks. -/
theorem strict_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫)
    (g1 : 0 < ⟪g 1, u⟫) (F : ⟪f 0, u⟫ < 0 ∧ ⟪f 1, u⟫ < 0 ∨ ⟪f 0, u⟫ < 0 ∧ 0 < ⟪f 1, u⟫ ∨ 0 < ⟪f 0, u⟫ ∧ ⟪f 1, u⟫ < 0)
    (C : 0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ < 0 ∧ ⟪f 0, u⟫ < 0 ∧ ⟪f 1, u⟫ < 0 ∧ 0 < ⟪h, u⟫ ∨ ⟪g 2, u⟫ < 0 ∧ 0 < ⟪f 0, u⟫ ∧ ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (p4 : ⟪x 0 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : Opens x := by
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  have p5 := p3.trans p2
  have p6 := (p2.trans p1).trans p4
  have v0 : 0 < ⟪g 0, x 4 - x 6⟫ := by rw [(same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0]; exact one_pos
  have v1 : 0 < ⟪h, x 4 - x 6⟫ := by have := less hh (i := 4) (j := 6) (by decide) (by decide); simpa using this
  have neg0 : ∀ {m : ℝ³}, 0 < ⟪m, u⟫ → ⟪m, -u⟫ < 0 := fun {m} k => by rwa [inner_neg_right, neg_lt_zero]
  have pos0 : ∀ {m : ℝ³}, ⟪m, u⟫ < 0 → 0 < ⟪m, -u⟫ := fun {m} k => by rwa [inner_neg_right, neg_pos]
  have tie : ∀ {m : ℝ³}, 0 ≤ ⟪m, u⟫ → 0 < ⟪m, x 4 - x 6⟫ → 0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, x 4 - x 6⟫ := fun a b => a.lt_or_eq.imp id fun e => ⟨e.symm, b⟩
  have tie' : ∀ {m : ℝ³}, 0 ≤ ⟪m, u⟫ → 0 < ⟪m, x 4 - x 6⟫ → ⟪m, -u⟫ < 0 ∨ ⟪m, -u⟫ = 0 ∧ ⟪m, -(x 4 - x 6)⟫ < 0 := fun {m} a b => by
    rw [inner_neg_right, inner_neg_right, neg_lt_zero, neg_eq_zero, neg_lt_zero]; exact tie a b
  obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := H.sides hD u (x 4 - x 6)
  obtain ⟨-, -, n3, -⟩ := H.sides hD (-u) (-(x 4 - x 6))
  obtain ⟨-, -, c, d⟩ := H.top_sides hD hh u (x 4 - x 6)
  obtain ⟨-, b', c', d'⟩ := H.top_sides hD hh (-u) (-(x 4 - x 6))
  have s01 := m1 (.inl f2) (.inl t2)
  rcases C with g2 | ⟨g2, f0, f1, h0⟩ | ⟨g2, f0, p7⟩
  · rcases F with ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩
    · exact corners_aux H hD hh t2 f2 f0 f1 g1 g2 p1 p2 p3 p4
    · refine rim_two (v := x 4 - x 6) H.injective hu 0 ![0, 1, 3, 2] (by decide) (by decide) (fun i => ?_) 3 fun i => ?_
      · fin_cases i
        exacts [s01, m2 (.inl g1) (.inl f0), m3 (.inl g2) (.inl f0), m4 (.inl f1) (.inl t1)]
      · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p2
    · have s12 := side_one_two (v := x 4 - x 6) H hD f0 t0
      have s24 := m5 (.inl g2) (.inl f1)
      rcases le_or_gt 0 ⟪g 0, u⟫ with g0 | g0
      · refine rim_two (v := x 4 - x 6) H.injective hu 0 ![0, 1, 2, 4] (by decide) (by decide) (fun i => ?_) 3 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s24, m6 (tie g0 v0) (.inl f1)]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5
      have s50 := side_five_zero (v := x 4 - x 6) H hD f2 g0
      rcases le_or_gt 0 ⟪h, u⟫ with h0 | h0
      · refine rim_two (v := x 4 - x 6) H.injective hu 1 ![0, 1, 2, 4, 5] (by decide) (by decide) (fun i => ?_) 3 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s24, side_flip (c' (.inl (pos0 g0)) (tie' h0 v1)), s50]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p4 | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5
      have p8 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫ := by
        have e : ∀ m, ⟪x m - x 3, u⟫ = ⟪x m - x 6, u⟫ - ⟪x 3 - x 6, u⟫ := fun m => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
        by_contra! k
        exact no_valley H hh h0 g1.le g2.le (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith)
      refine rim_two (v := x 4 - x 6) H.injective hu 2 ![0, 1, 2, 4, 3, 5] (by decide) (by decide) (fun i => ?_) 4 fun i => ?_
      · fin_cases i
        exacts [s01, s12, s24, d (.inl g2) (.inl h0), side_flip (b' (.inl (pos0 h0)) (.inl (neg0 g1))), s50]
      · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p4 | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5 | exact fun _ _ => .inr p8
  · have s13 := m2 (.inl g1) (.inl f0)
    have s34 : Side x u (x 4 - x 6) 3 4 := side_flip (d' (.inl (pos0 g2)) (.inl (neg0 h0)))
    rcases le_or_gt 0 ⟪g 0, u⟫ with g0 | g0
    · refine rim_two (v := x 4 - x 6) H.injective hu 0 ![0, 1, 3, 4] (by decide) (by decide) (fun i => ?_) 3 fun i => ?_
      · fin_cases i
        exacts [s01, s13, s34, m6 (tie g0 v0) (.inl f1)]
      · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p2
    · refine rim_two (v := x 4 - x 6) H.injective hu 1 ![0, 1, 3, 4, 5] (by decide) (by decide) (fun i => ?_) 3 fun i => ?_
      · fin_cases i
        exacts [s01, s13, s34, side_flip (c' (.inl (pos0 g0)) (.inl (neg0 h0))), side_five_zero H hD f2 g0]
      · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p4 | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p2
  · have f1 : ⟪f 1, u⟫ < 0 := by
      rcases F with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩
      · exact absurd a f0.not_gt
      · exact absurd a f0.not_gt
      · exact a
    have p8 := (p2.trans p1).trans p7
    have s12 := side_one_two (v := x 4 - x 6) H hD f0 t0
    have s23 : Side x u (x 4 - x 6) 2 3 := side_flip (n3 (.inl (pos0 g2)) (.inl (neg0 f0)))
    rcases le_or_gt 0 ⟪h, u⟫ with h0 | h0
    · have s34 : Side x u (x 4 - x 6) 3 4 := side_flip (d' (.inl (pos0 g2)) (tie' h0 v1))
      rcases le_or_gt 0 ⟪g 0, u⟫ with g0 | g0
      · refine rim_two (v := x 4 - x 6) H.injective hu 1 ![0, 1, 2, 3, 4] (by decide) (by decide) (fun i => ?_) 4 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s23, s34, m6 (tie g0 v0) (.inl f1)]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5 | exact fun _ _ => .inr p8
      · refine rim_two (v := x 4 - x 6) H.injective hu 2 ![0, 1, 2, 3, 4, 5] (by decide) (by decide) (fun i => ?_) 4 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s23, s34, side_flip (c' (.inl (pos0 g0)) (tie' h0 v1)), side_five_zero H hD f2 g0]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p4 | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5 | exact fun _ _ => .inr p8
    · have s35 : Side x u (x 4 - x 6) 3 5 := side_flip (b' (.inl (pos0 h0)) (.inl (neg0 g1)))
      rcases le_or_gt 0 ⟪g 0, u⟫ with g0 | g0
      · refine rim_two (v := x 4 - x 6) H.injective hu 2 ![0, 1, 2, 3, 5, 4] (by decide) (by decide) (fun i => ?_) 4 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s23, s35, c (tie g0 v0) (.inl h0), m6 (tie g0 v0) (.inl f1)]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p7 | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5 | exact fun _ _ => .inr p6
      · refine rim_two (v := x 4 - x 6) H.injective hu 1 ![0, 1, 2, 3, 5] (by decide) (by decide) (fun i => ?_) 4 fun i => ?_
        · fin_cases i
          exacts [s01, s12, s23, s35, side_five_zero H hD f2 g0]
        · fin_cases i <;> first | exact fun a _ => absurd rfl a | exact fun _ a => absurd rfl a | exact fun _ _ => .inl p1 | exact fun _ _ => .inl p5 | exact fun _ _ => .inr p6

/-- `strict_aux` for both orientations. -/
theorem strict (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫)
    (g1 : 0 < ⟪g 1, u⟫) (F : ⟪f 0, u⟫ < 0 ∧ ⟪f 1, u⟫ < 0 ∨ ⟪f 0, u⟫ < 0 ∧ 0 < ⟪f 1, u⟫ ∨ 0 < ⟪f 0, u⟫ ∧ ⟪f 1, u⟫ < 0)
    (C : 0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ < 0 ∧ ⟪f 0, u⟫ < 0 ∧ ⟪f 1, u⟫ < 0 ∧ 0 < ⟪h, u⟫ ∨ ⟪g 2, u⟫ < 0 ∧ 0 < ⟪f 0, u⟫ ∧ ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (p4 : ⟪x 0 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (strict_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact strict_aux H hD hh t0 t1 t2 f2 g1 F C p1 p2 p3 p4

/-! ## The tilt -/

/-- The two faces at `x 2` next to the tip are not both visible along the altitude. Here `A` and `B` are the coordinates of the view, and `φ`, `ψ` are products with the two normals. -/
theorem not_both_visible {d a b p e z φ ψ A B : ℝ} (A0 : 0 < A) (B0 : 0 < B) (d0 : 0 < d) (e0 : 0 < e) (R : 0 < d + a + b - 1) (S : 0 < p + e + z - 1) (h : d * φ + a + b = 1) (k : p + e * ψ + z = 1)
    (two : d * (p + e + z - 1) + e * (d + a + b - 1) < (d + a + b - 1) * (p + e + z - 1)) (h1 : 0 ≤ A * φ + B) (h2 : 0 ≤ A + B * ψ) : False := by
  have a1 : A * (d + a + b - 1) ≤ d * (A + B) := by linarith [mul_nonneg d0.le h1, congrArg (A * ·) h]
  have a2 : B * (p + e + z - 1) ≤ e * (A + B) := by linarith [mul_nonneg e0.le h2, congrArg (B * ·) k]
  linarith [mul_le_mul_of_nonneg_right a1 S.le, mul_le_mul_of_nonneg_right a2 R.le, mul_lt_mul_of_pos_left two (add_pos A0 B0)]

/-- An instance of the hypotheses of `not_both_visible`, without the last one. -/
example : ¬ (0 : ℝ) ≤ 1 + 1 * (-2) := by
  refine fun h => not_both_visible (d := 2 / 7) (a := 11 / 14) (b := 11 / 14) (p := 11 / 14) (e := 2 / 7) (z := 11 / 14) (φ := -2) (ψ := -2) (A := 3) (B := 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) <;> norm_num

/-- **The view next to the altitude in the face with the edges `0` and `1`.** The edge `2` is perpendicular to this face, and the foot of the altitude is inside the edge from `x 0` to `x 1`. The altitude is `u`. -/
theorem altitude_signs (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ Opens x) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) {W₀ W₁ P : ℝ} (hW0 : ⟪x 0 - x 6, x 0 - x 6⟫ = W₀)
    (hW1 : ⟪x 1 - x 6, x 1 - x 6⟫ = W₁) (hP : ⟪x 0 - x 6, x 1 - x 6⟫ = P) (P0 : P < W₀) (P1 : P < W₁) {u : ℝ³} (hu : u = (W₁ - P) • (x 0 - x 6) + (W₀ - P) • (x 1 - x 6)) (g1 : 0 ≤ ⟪g 1, u⟫)
    (C : 0 ≤ ⟪g 2, u⟫ ∨ ⟪f 0, u⟫ < 0 ∧ ⟪f 1, u⟫ < 0 ∧ 0 < ⟪h, u⟫ ∨ 0 ≤ ⟪f 0, u⟫ ∧ 1 < q 1 0 + q 1 1) : 1 ≤ q 0 0 + q 0 1 := by
  by_contra! c
  have N := H.nums
  have hs := sum_le H.toCap hN
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨-, q11, -⟩, -⟩ := H.pos
  have one := N.one (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) hs
  have A0 := sub_pos.2 P1
  have B0 := sub_pos.2 P0
  have hu' : u = (W₁ - P) • (x 0 - x 6) + (W₀ - P) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by rw [hu, zero_smul, add_zero]
  have val : ∀ m : ℝ³, ⟪m, u⟫ = (W₁ - P) * ⟪m, x 0 - x 6⟫ + (W₀ - P) * ⟪m, x 1 - x 6⟫ := fun m => by rw [hu', TipPiercing.comb, zero_mul, add_zero]
  obtain ⟨v, hv⟩ : ∃ v, v = W₀ * W₁ - P * P := ⟨_, rfl⟩
  have v0 : ⟪x 0 - x 6, u⟫ = v := by rw [val, hW0, hP, hv]; ring
  have v1 : ⟪x 1 - x 6, u⟫ = v := by rw [val, hW1, real_inner_comm, hP, hv]; ring
  have v2 : ⟪x 2 - x 6, u⟫ = 0 := by rw [val, real_inner_comm (x 0 - x 6), h02, real_inner_comm (x 1 - x 6), h12]; ring
  have hv0 : 0 < v := by
    have : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun k => by
      have := val (t 0)
      rw [k, inner_zero_right, H.nt0, e1] at this; linarith
    have e : ⟪u, u⟫ = (W₁ - P + (W₀ - P)) * v := by nth_rewrite 1 [hu']; rw [TipPiercing.comb', v0, v1]; ring
    rw [e] at this
    exact pos_of_mul_pos_right this (by linarith)
  -- the size of the tilt toward `x 2`
  have b12 : ⟪g 1, u⟫ = 0 → 0 < ⟪g 1, x 2 - x 6⟫ ∧ ⟪g 1, x 0 - x 6⟫ < 0 := fun e => by
    rw [val, H.ng1] at e
    have b10 : ⟪g 1, x 0 - x 6⟫ < 0 := by
      by_contra! k
      linarith [mul_nonneg A0.le k]
    exact ⟨(N.not_both (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (by linarith)).resolve_left b10.not_gt, b10⟩
  obtain ⟨M, M0, M1, M2, M3⟩ : ∃ M : ℝ, 0 < M ∧ 0 < ⟪f 0, x 0 - x 6⟫ + M ∧ 0 < ⟪g 2, x 0 - x 6⟫ + M ∧ (⟪g 1, u⟫ = 0 → 0 < ⟪g 1, x 0 - x 6⟫ + M * ⟪g 1, x 2 - x 6⟫) := by
    have a1 := abs_nonneg ⟪f 0, x 0 - x 6⟫
    have a2 := abs_nonneg ⟪g 2, x 0 - x 6⟫
    have a3 := div_nonneg (abs_nonneg ⟪g 1, x 0 - x 6⟫) (abs_nonneg ⟪g 1, x 2 - x 6⟫)
    refine ⟨1 + |⟪f 0, x 0 - x 6⟫| + |⟪g 2, x 0 - x 6⟫| + |⟪g 1, x 0 - x 6⟫| / |⟪g 1, x 2 - x 6⟫|, by linarith, by linarith [neg_abs_le ⟪f 0, x 0 - x 6⟫], by linarith [neg_abs_le ⟪g 2, x 0 - x 6⟫], fun e => ?_⟩
    obtain ⟨b, -⟩ := b12 e
    have r : |⟪g 1, x 0 - x 6⟫| / |⟪g 1, x 2 - x 6⟫| * ⟪g 1, x 2 - x 6⟫ = |⟪g 1, x 0 - x 6⟫| := by nth_rewrite 2 [← abs_of_pos b]; exact div_mul_cancel₀ _ (abs_pos.2 b.ne').ne'
    rw [add_mul, r]
    linarith [neg_abs_le ⟪g 1, x 0 - x 6⟫, mul_pos (by linarith : 0 < 1 + |⟪f 0, x 0 - x 6⟫| + |⟪g 2, x 0 - x 6⟫|) b]
  obtain ⟨w, hw⟩ : ∃ w, w = (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + M • (x 2 - x 6) := ⟨_, rfl⟩
  have vw : ∀ m : ℝ³, ⟪m, w⟫ = ⟪m, x 0 - x 6⟫ + M * ⟪m, x 2 - x 6⟫ := fun m => by rw [hw, TipPiercing.comb]; ring
  have w0 : ⟪f 0, w⟫ = ⟪f 0, x 0 - x 6⟫ + M := by rw [vw, h1', mul_one]
  have w1 : ⟪f 1, w⟫ = 1 + M := by rw [vw, H.nf1, h2', mul_one]
  have w2 : ⟪g 2, w⟫ = ⟪g 2, x 0 - x 6⟫ + M := by rw [vw, H.ng2, mul_one]
  have w3 : ⟪x 1 - x 6, w⟫ < ⟪x 0 - x 6, w⟫ := by rw [vw, vw, h02, h12, hW0, real_inner_comm, hP]; linarith
  have z3 : ⟪x 3 - x 6, u⟫ = (q 0 0 + q 0 1) * v := by rw [H.a0, comb', v0, v1, v2]; ring
  have z4 : ⟪x 4 - x 6, u⟫ = (q 1 0 + q 1 1) * v := by rw [H.a1, comb', v0, v1, v2]; ring
  have z5 : ⟪x 5 - x 6, u⟫ = (q 2 0 + q 2 1) * v := by rw [H.a2, comb', v0, v1, v2]; ring
  -- a sign that is right along `u`, or zero there and right along `w`, is right after a small tilt
  have E : ∀ m : ℝ³, (0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, w⟫) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪m, u + ε • w⟫ := fun m k => (soon k).mono fun ε a => by rwa [inner_add_right, real_inner_smul_right]
  have E' : ∀ m : ℝ³, ⟪m, u⟫ < 0 → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪m, u + ε • w⟫ < 0 := fun m k => (E (-m) (.inl (by rwa [inner_neg_left, neg_pos]))).mono fun ε a => by rwa [inner_neg_left, neg_pos] at a
  have L : ∀ m n : Fin 7, (⟪x m - x 6, u⟫ < ⟪x n - x 6, u⟫ ∨ ⟪x m - x 6, u⟫ = ⟪x n - x 6, u⟫ ∧ ⟪x m - x 6, w⟫ < ⟪x n - x 6, w⟫) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪x m - x 6, u + ε • w⟫ < ⟪x n - x 6, u + ε • w⟫ := fun m n k =>
    (E ((x n - x 6) - (x m - x 6)) (k.imp (fun a => by rw [inner_sub_left (x n - x 6)]; exact sub_pos.2 a) fun a => by rw [inner_sub_left (x n - x 6), inner_sub_left (x n - x 6)]; exact ⟨sub_eq_zero.2 a.1.symm, sub_pos.2 a.2⟩)).mono fun ε a => by rwa [inner_sub_left, sub_pos] at a
  have ge : ∀ m : ℝ³, 0 ≤ ⟪m, u⟫ → 0 < ⟪m, w⟫ → 0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, w⟫ := fun m a b => a.lt_or_eq.imp id fun e => ⟨e.symm, b⟩
  have T0 : ⟪t 0, u⟫ < 0 := by rw [val, H.nt0, e1]; linarith
  have T1 : ⟪t 1, u⟫ < 0 := by rw [val, H.nt1, e3]; linarith
  have T2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪t 2, u + ε • w⟫ < 0 := (E (-t 2) (.inr ⟨by rw [inner_neg_left, val, e5, e6]; ring, by rw [inner_neg_left, vw, e5, H.nt2]; linarith⟩)).mono fun ε a => by rwa [inner_neg_left, neg_pos] at a
  have F2 : 0 < ⟪f 2, u⟫ := by rw [val, H.nf2, h3']; linarith
  have G1 : 0 < ⟪g 1, u⟫ ∨ ⟪g 1, u⟫ = 0 ∧ 0 < ⟪g 1, w⟫ := g1.lt_or_eq.imp id fun e => ⟨e.symm, by rw [vw]; exact M3 e.symm⟩
  have F : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪f 0, u + ε • w⟫ < 0 ∧ ⟪f 1, u + ε • w⟫ < 0 ∨ ⟪f 0, u + ε • w⟫ < 0 ∧ 0 < ⟪f 1, u + ε • w⟫ ∨ 0 < ⟪f 0, u + ε • w⟫ ∧ ⟪f 1, u + ε • w⟫ < 0 := by
    rcases lt_or_ge ⟪f 0, u⟫ 0 with a | a <;> rcases lt_or_ge ⟪f 1, u⟫ 0 with b | b
    · exact ((E' _ a).and (E' _ b)).mono fun _ => .inl
    · exact ((E' _ a).and (E _ (ge _ b (by rw [w1]; linarith)))).mono fun _ k => .inr (.inl k)
    · exact ((E _ (ge _ a (by rw [w0]; exact M1))).and (E' _ b)).mono fun _ k => .inr (.inr k)
    · exfalso
      rw [val, H.nf0, mul_one] at a
      rw [val, h2', mul_one] at b
      exact not_both_visible A0 B0 q00 q11 (N.height' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)) (by linarith [N.height' (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)]) d0 d1
        (N.two (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs) a b
  have C' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪g 2, u + ε • w⟫ ∨ ⟪g 2, u + ε • w⟫ < 0 ∧ ⟪f 0, u + ε • w⟫ < 0 ∧ ⟪f 1, u + ε • w⟫ < 0 ∧ 0 < ⟪h, u + ε • w⟫ ∨ ⟪g 2, u + ε • w⟫ < 0 ∧ 0 < ⟪f 0, u + ε • w⟫ ∧ ⟪x 0 - x 6, u + ε • w⟫ < ⟪x 4 - x 6, u + ε • w⟫ := by
    rcases le_or_gt 0 ⟪g 2, u⟫ with a | a
    · exact (E _ (ge _ a (by rw [w2]; exact M2))).mono fun _ => .inl
    rcases C with k | ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
    · exact absurd k a.not_ge
    · exact ((E' _ a).and ((E' _ k1).and ((E' _ k2).and (E _ (.inl k3))))).mono fun _ k => .inr (.inl k)
    · exact ((E' _ a).and ((E _ (ge _ k1 (by rw [w0]; exact M1))).and (L 0 4 (.inl (by rw [v0, z4]; exact lt_mul_of_one_lt_left hv0 k2))))).mono fun _ k => .inr (.inr k)
  obtain ⟨ε, ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6, a7⟩, ⟨a8, a9⟩, a10, a11⟩ := ((((E' _ T0).and (E' _ T1)).and (T2.and (E _ (.inl F2)))).and ((E _ G1).and (F.and C'))).and
    (((L 1 0 (.inr ⟨by rw [v0, v1], w3⟩)).and (L 3 1 (.inl (by rw [v1, z3]; exact mul_lt_of_lt_one_left hv0 c)))).and ((L 2 3 (.inl (by rw [v2, z3]; exact mul_pos (add_pos q00 q01) hv0))).and (L 0 5 (.inl (by rw [v0, z5]; exact lt_mul_of_one_lt_left hv0 one))))) |>.exists
  exact hN (strict H hh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)

/-! ## Right angles at the tip, with three coordinates below one -/

/-- The altitude in the face with the edges `0` and `1`, for right angles at the tip. Only the three coordinates `q 0 2`, `q 1 2`, `q 2 1` have to be below one. The view through the piercing points of `x 4` and `x 5` shows that the face `x 0`, `x 2`, `x 4` is hidden along the altitude. -/
theorem three_below_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ Opens x) (B02 : q 0 2 < 1) (B12 : q 1 2 < 1) (B21 : q 2 1 < 1) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0)
    (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) {W₀ W₁ : ℝ} (hW0 : ⟪x 0 - x 6, x 0 - x 6⟫ = W₀) (hW1 : ⟪x 1 - x 6, x 1 - x 6⟫ = W₁) (w0 : 0 < W₀) (w1 : 0 < W₁) (hg : 0 ≤ W₁ * ⟪g 1, x 0 - x 6⟫ + W₀) (S : 1 < q 1 0 + q 1 1) : 1 ≤ q 0 0 + q 0 1 := by
  by_contra! c
  have N := H.nums
  have hs := sum_le H.toCap hN
  obtain ⟨⟨h1', h2', -⟩, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨-, q11, -⟩, -, -, q22⟩ := H.pos
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  obtain ⟨a, ha⟩ : ∃ a, a = q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos q11 R1
  have b0 : 0 < b := hb ▸ div_pos q22 R2
  have r : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1) := by
    have k := H.sum_le' hN
    rw [← ha, ← hb] at k
    rw [← div_le_iff₀ R0]; linarith
  replace ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1 := by rw [ha]; exact div_mul_cancel₀ _ R1.ne'
  replace hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2 := by rw [hb]; exact div_mul_cancel₀ _ R2.ne'
  have k1 : 0 < a + (1 - a - b) * ⟪g 1, x 0 - x 6⟫ + b * ⟪g 1, x 2 - x 6⟫ :=
    N.side_pos (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (by linarith) B21 a0.le (by linarith) (by linarith)
  have k2 : 0 < b + (1 - b - a) * ⟪g 2, x 0 - x 6⟫ + a * ⟪g 2, x 1 - x 6⟫ :=
    N.side_pos (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) B02 B12 b0.le (by linarith) (by linarith)
  have L := two_of_products H hN ha hb (by rw [inner_comb, H.ng1]; linarith) (by rw [inner_comb, H.ng2]; linarith)
  rw [inner_comb, inner_comb, hW0, hW1, h01, h02, h12, real_inner_comm, h01] at L
  have L' : a * (W₀ + W₁) < W₀ := by linarith [mul_pos b0 w0]
  have f1 : W₁ + W₀ * ⟪f 1, x 1 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 1 1) ?_ q11.le
    linarith [mul_lt_mul_of_pos_right L' R1, congrArg (· * (W₀ + W₁)) ha, congrArg (· * W₀) d1]
  have e : ∀ m : ℝ³, ⟪m, (W₁ - 0) • (x 0 - x 6) + (W₀ - 0) • (x 1 - x 6)⟫ = W₁ * ⟪m, x 0 - x 6⟫ + W₀ * ⟪m, x 1 - x 6⟫ := fun m => by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, sub_zero, sub_zero]
  refine c.not_ge (altitude_signs H hh hN h02 h12 hW0 hW1 h01 w0 w1 rfl (by rw [e, H.ng1, mul_one]; exact hg) ?_)
  rw [e, e, e, H.nf0, h2', mul_one, mul_one]
  rcases lt_or_ge (W₁ * ⟪f 0, x 0 - x 6⟫ + W₀) 0 with k | k
  · refine .inl (N.top_pos (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) B02 B12 (N.two (by decide) (by decide) (by decide) hs) ?_ ?_).le
    · linarith [mul_pos q00 (neg_pos.2 k), congrArg (· * W₁) d0]
    · linarith [mul_pos q11 (neg_pos.2 f1), congrArg (· * W₀) d1]
  · exact .inr (.inr ⟨k, S⟩)

/-! ## The statements -/

/-- The normals `f` of the three faces that contain two vertices of the triangle. -/
theorem edge_normal (H : Solid x q t f g) (l : Fin 3) : IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] l) (f l) := by
  fin_cases l
  exacts [H.f0, H.f1, H.f2]

theorem _root_.MinimalityExtra.altitudeViewAtTheTipLocally : AltitudeViewAtTheTipLocally := by
  intro x q hF hq i j k hij hjk hik P u hP P0 P1 h02 h12 hu a hg C
  by_contra hN
  obtain ⟨h, hh⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  refine a.not_ge (altitude_signs (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (fun h => not_opens hN (opens_perm hij hjk hik h)) h02 h12 (real_inner_self_eq_norm_sq _) (real_inner_self_eq_norm_sq _) hP.symm P0 P1 hu (hg _ (face_normal H j)) ?_)
  exact C.imp (fun c => c _ (face_normal H k)) (Or.imp (fun c => ⟨c.1 _ (edge_normal H i), c.2.1 _ (edge_normal H j), c.2.2 _ hh⟩) fun c => ⟨c.1 _ (edge_normal H i), c.2⟩)

theorem _root_.MinimalityExtra.altitudeWithThreeCoordinatesBelowOne : AltitudeWithThreeCoordinatesBelowOne := by
  intro x q W hF hq hperp hW hN i j k hij hjk hik b1 b2 b3 hg
  obtain ⟨h, hh⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have g1 := hg _ (face_normal H j)
  have e : ⟪g j, ![x 0, x 1, x 2] j - x 6⟫ = 1 := H.nums.diag j
  rw [e, mul_one] at g1
  refine or_iff_not_imp_right.2 fun S => ?_
  exact three_below_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (fun h => not_opens hN (opens_perm hij hjk hik h)) b1 b2 b3 (hperp i j hij) (hperp i k hik) (hperp j k hjk) (W₀ := W i) (W₁ := W j) ((real_inner_self_eq_norm_sq _).trans (hW i).symm)
    ((real_inner_self_eq_norm_sq _).trans (hW j).symm) (length_pos H hW i) (length_pos H hW j) g1 (not_le.1 S)

/-! ## A solid with three coordinates above one -/

/-- A solid with right angles at the tip and with the coordinates `q 1 0 = q 1 2 = 11 / 10` and `q 2 1 = 6 / 5`. The altitude is in the face with the edges `0` and `1`, and `q 0 0 + q 0 1 = 9 / 10`. -/
noncomputable def exampleSigns : Fin 7 → ℝ³ := ![!₂[10, 0, 0], !₂[0, 10, 0], !₂[0, 0, 10], !₂[3, 6, 7], !₂[11, 5, 11], !₂[8, 12, 2], !₂[0, 0, 0]]

/-- The coordinates of `exampleSigns`. -/
noncomputable def exampleSignsCoordinates : Fin 3 → Fin 3 → ℝ := ![![3 / 10, 6 / 10, 7 / 10], ![11 / 10, 5 / 10, 11 / 10], ![8 / 10, 12 / 10, 2 / 10]]

local macro "values" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleSigns, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem exampleSigns_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleSigns s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[-1, 1, 1], TipPiercing.normal_of_values 10 (by values)⟩
  · exact ⟨!₂[5, -12, 5], TipPiercing.normal_of_values 50 (by values)⟩
  · exact ⟨!₂[1, 1, -5], TipPiercing.normal_of_values 10 (by values)⟩
  · exact ⟨!₂[61, 12, -11], TipPiercing.normal_of_values 610 (by values)⟩
  · exact ⟨!₂[-11, 25, 19], TipPiercing.normal_of_values 250 (by values)⟩
  · exact ⟨!₂[-7, 12, 17], TipPiercing.normal_of_values 170 (by values)⟩
  · exact ⟨!₂[-19, 60, 53], TipPiercing.normal_of_values 674 (by values)⟩

theorem exampleSigns_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleSigns) := by
  refine altitudeViewAtTheTipLocally _ exampleSignsCoordinates exampleSigns_faces (fun i => ?_) 0 1 2 (by decide) (by decide) (by decide) 0 _ ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun m hm => ?_) (.inl fun m hm => ?_)
  · ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleSigns, exampleSignsCoordinates]
  · simp [exampleSigns, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [exampleSigns, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  · simp [exampleSigns, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  · simp [exampleSigns, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [exampleSigns, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [exampleSignsCoordinates]; norm_num
  · have a := (hm 1 (by decide) 3).1 (by decide)
    have b := (hm 1 (by decide) 5).1 (by decide)
    have c := (hm 1 (by decide) 6).2 (by decide)
    simp [exampleSigns, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · have a := (hm 2 (by decide) 3).1 (by decide)
    have b := (hm 2 (by decide) 4).1 (by decide)
    have c := (hm 2 (by decide) 6).2 (by decide)
    simp [exampleSigns, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith

end MinimalityExtra.Below
