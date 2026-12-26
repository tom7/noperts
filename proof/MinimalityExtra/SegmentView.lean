module

public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.TipBelow
public import MinimalityExtra.EdgeViewLevelLine

/-!
# Views between two edges, for right angles at the tip and coordinates below one

The solid is an octahedron with a cap, as in `MinimalityExtra.Below`, with all ten faces and right angles at the tip `x 6`. Take an order `i`, `j`, `k` of the three indices. Suppose that the direction from `x k` to `x j` has positive products with the outer
normals of the face that contains only `x i` of the triangle `x 0`, `x 1`, `x 2` and of the face `x 3`, `x 4`, `x 5`. Look along this direction, or along a direction between it and the one from `x k` to `x (3 + i)`. The outline is the pentagon tip, `x i`,
`x (3 + j)`, `x (3 + i)`, `x j`.

- `pentagon`: the outline, from the signs of the products of the normals with the view.
- `exists_between`, `segment_first`: a view on the segment for which the outline has one hill, for the order `0`, `1`, `2`. This needs the inequality `1 ≤ q 0 0 + q 0 2` for an altitude.
- `shadow_signs`, `edge_view`: the conditions of `EdgeViewOfRightAngledTipIsLocallyRupert` from the two signs.
- `segment`: one of the two views works, for an arbitrary order and with the inequality for the altitude.
- `top_sign`: if the inequality for an altitude fails, then `segment` applies to another order, or a product with the normal of `x 3`, `x 4`, `x 5` has a sign.
- `crowded`: with this sign, the exceptional case for the altitude is not possible in `segment`. So the inequality for the altitude is not needed.
- `scale_top`, `twoSignsForCoordinatesBelowOne`, `altitudesForCoordinatesBelowOne`: the statements.
- `exampleSegment`: a solid with a negative product and a view on the segment.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The outline -/

/-- The same side, seen from the other direction. -/
theorem side_flip {u v : ℝ³} {m n : Fin 7} (h : Side x (-u) (-v) m n) : Side x u v n m := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, a, b⟩ := h
  simp only [inner_neg_right, neg_pos, neg_lt_zero, neg_eq_zero] at a b
  refine ⟨G, F, S', S, hG, hF, by rw [Finset.inter_comm, hS, Finset.pair_comm], hd.trans_eq ?_, b, a⟩
  simp only [det3, PiLp.sub_apply]; ring

theorem pentagon_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : 0 < ⟪t 2, u⟫)
    (f0 : ⟪f 0, u⟫ = 0) (f1 : ⟪f 1, u⟫ < 0) (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : ⟪g 2, u⟫ < 0) (h0 : 0 < ⟪h, u⟫)
    (p1 : 0 < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  obtain ⟨-, m2, -, -, -, m6, m7, -⟩ := H.sides hD u (-(x 1 - x 6))
  obtain ⟨-, -, -, n4⟩ := H.top_sides hD hh (-u) (- -(x 1 - x 6))
  obtain ⟨-, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have s06 : Side x u (-(x 1 - x 6)) 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl t2, .inl t1⟩
    refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    rw [e4, e6, H.nt1, H.nt2]
    refine hD.trans_eq ?_
    simp only [det3, PiLp.sub_apply]; ring
  exact rim5 (v := -(x 1 - x 6)) H.injective hu 3 4 0 6 1 (by decide) (side_flip (n4 (.inl (by rwa [inner_neg_right, neg_pos])) (.inl (by rwa [inner_neg_right, neg_lt_zero])))) (m6 (.inl g0) (.inl f1)) s06
    (m7 (.inl t2) (.inl t0)) (m2 (.inl g1) (.inr ⟨f0, by rw [inner_neg_right, H.nf0]; norm_num⟩)) p3 p2 (by rwa [sub_self, inner_zero_left])

/-- **The pentagon.** The view `u` is parallel to the face `x 1`, `x 2`, `x 3`. After a small tilt, the outline is the pentagon `x 6`, `x 0`, `x 4`, `x 3`, `x 1`, and the heights go up from `x 6` to `x 3`. -/
theorem pentagon (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : 0 < ⟪t 2, u⟫)
    (f0 : ⟪f 0, u⟫ = 0) (f1 : ⟪f 1, u⟫ < 0) (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : ⟪g 2, u⟫ < 0) (h0 : 0 < ⟪h, u⟫)
    (p1 : 0 < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (pentagon_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact pentagon_aux H hD hh t0 t1 t2 f0 f1 g0 g1 g2 h0 p1 p2 p3

/-! ## A view on the segment -/

/-- Two linear functions on the segment from 0 to 1. The first one goes from `-a` to `b`, the second one from `c` to `e`. There is a point at which the first one is positive, but smaller than the second one. -/
theorem exists_between {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (he : 0 < e) : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ 0 < (1 - l) * -a + l * b ∧ (1 - l) * -a + l * b < (1 - l) * c + l * e := by
  have s : 0 < a + b := add_pos ha hb
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℝ, 0 < d ∧ d < b ∧ d < a / (a + b) * e :=
    ⟨min b (a / (a + b) * e) / 2, by positivity, by linarith [min_le_left b (a / (a + b) * e), lt_min hb (by positivity : 0 < a / (a + b) * e)],
      by linarith [min_le_right b (a / (a + b) * e), lt_min hb (by positivity : 0 < a / (a + b) * e)]⟩
  have l1 : (a + d) / (a + b) < 1 := (div_lt_one s).2 (by linarith)
  have k : (1 - (a + d) / (a + b)) * -a + (a + d) / (a + b) * b = d := by field_simp; ring
  have m : a / (a + b) * e ≤ (a + d) / (a + b) * e := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) s.le) he.le
  exact ⟨(a + d) / (a + b), by positivity, l1, by rwa [k], by rw [k]; linarith [mul_nonneg (sub_nonneg.2 l1.le) hc]⟩

/-- **A view between two edges**, for the order `0`, `1`, `2`. It is on the segment from the direction `x 1 - x 2` to the direction `x 3 - x 2`. -/
theorem segment_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (y : q 0 2 < 1) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0)
    {W₀ W₁ W₂ : ℝ} (hW0 : ⟪x 0 - x 6, x 0 - x 6⟫ = W₀) (hW1 : ⟪x 1 - x 6, x 1 - x 6⟫ = W₁) (hW2 : ⟪x 2 - x 6, x 2 - x 6⟫ = W₂) (w0 : 0 < W₀)
    (b : ⟪g 0, x 2 - x 6⟫ < ⟪g 0, x 1 - x 6⟫) (b' : 0 < ⟪g 0, x 1 - x 6⟫) (hH : ⟪h, x 2 - x 6⟫ < ⟪h, x 1 - x 6⟫) (one : 1 < q 0 1 + q 0 2) (k0 : q 0 0 * (W₀ + W₂) < (q 0 0 + q 0 1 + q 0 2 - 1) * W₂) (k1 : W₁ * q 1 1 < W₂ * q 1 2)
    (alt : 1 ≤ q 0 0 + q 0 2) (X : W₂ * q 0 2 ≤ W₁ * q 0 1) (C : W₂ * (1 - q 0 2) * q 1 2 + W₀ * q 0 0 * (1 - q 1 0) < W₁ * q 0 1 * q 1 1) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨q00, q01, q02⟩, -, -⟩ := H.pos
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have top : 0 < W₀ * q 0 0 ^ 2 + W₁ * q 0 1 ^ 2 - W₂ * (1 - q 0 2) * q 0 2 - W₀ * q 0 0 := by
    have a1 := mul_le_mul_of_nonneg_right X q01.le
    have a2 : 0 < q 0 2 * (W₂ * (q 0 1 + q 0 2 - 1) - W₀ * q 0 0) := mul_pos q02 (by linarith)
    have a3 := mul_nonneg (mul_pos w0 q00).le (sub_nonneg.2 alt)
    linarith
  obtain ⟨l, l0, l1, a1, a2⟩ := exists_between (sub_pos.2 k1) (sub_pos.2 C) (sub_nonneg.2 X) top
  have m0 := sub_pos.2 l1
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - l) • (x 1 - x 2) + l • (x 3 - x 2) := ⟨_, rfl⟩
  have val : ∀ m : ℝ³, ⟪m, u⟫ = (1 - l) * ⟪m, x 1 - x 2⟫ + l * ⟪m, x 3 - x 2⟫ := fun m => by rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hu' : u = (l * q 0 0) • (x 0 - x 6) + (1 - l + l * q 0 1) • (x 1 - x 6) + (l * q 0 2 - 1) • (x 2 - x 6) := by
    rw [hu, show x 3 - x 2 = (x 3 - x 6) - (x 2 - x 6) by abel, show x 1 - x 2 = (x 1 - x 6) - (x 2 - x 6) by abel, H.a0]; module
  have v0 : ⟪x 0 - x 6, u⟫ = l * q 0 0 * W₀ := by rw [hu', TipPiercing.comb, hW0, h01, h02]; ring
  have v1 : ⟪x 1 - x 6, u⟫ = (1 - l + l * q 0 1) * W₁ := by rw [hu', TipPiercing.comb, hW1, real_inner_comm, h01, h12]; ring
  have v2 : ⟪x 2 - x 6, u⟫ = (l * q 0 2 - 1) * W₂ := by rw [hu', TipPiercing.comb, hW2, real_inner_comm (x 0 - x 6), h02, real_inner_comm (x 1 - x 6), h12]; ring
  have d : ∀ m : ℝ³, ⟪m, x 1 - x 2⟫ = ⟪m, x 1 - x 6⟫ - ⟪m, x 2 - x 6⟫ := fun m => by rw [← inner_sub_right]; congr 1; abel
  refine pentagon H hh (u := u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hu', TipPiercing.comb, H.nt0, e1, e2]; linarith [mul_pos l0 q00]
  · rw [hu', TipPiercing.comb, H.nt1, e3, e4]; linarith [mul_pos l0 q01]
  · rw [hu', TipPiercing.comb, H.nt2, e5, e6]; linarith [mul_pos l0 (sub_pos.2 y)]
  · rw [val, inner_eq H.f0 (by decide) (by decide), inner_eq H.f0 (by decide) (by decide)]; ring
  · rw [val]; linarith [mul_pos m0 (neg_pos.2 (inner_lt H.f1 (i := 2) (j := 1) (by decide) (by decide))), mul_pos l0 (neg_pos.2 (inner_lt H.f1 (i := 2) (j := 3) (by decide) (by decide)))]
  · have c : 0 < q 0 0 + q 0 1 * ⟪g 0, x 1 - x 6⟫ + (q 0 2 - 1) * ⟪g 0, x 2 - x 6⟫ := by
      rcases le_or_gt ⟪g 0, x 2 - x 6⟫ 0 with s | s
      · linarith [mul_pos q01 b', mul_nonneg (sub_pos.2 y).le (neg_nonneg.2 s)]
      · linarith [mul_pos q01 (sub_pos.2 b), mul_pos s (sub_pos.2 one)]
    rw [hu', TipPiercing.comb, H.ng0]; linarith [mul_pos l0 c, mul_pos m0 (sub_pos.2 b)]
  · have c := less H.g1 (i := 1) (j := 2) (by decide) (by decide)
    have c' : ⟪g 1, x 3 - x 2⟫ = ⟪g 1, x 1 - x 2⟫ := by rw [inner_sub_right, inner_sub_right, (H.g1 1 (by decide) 3).1 (by decide)]
    rw [val, c', d]; linarith
  · rw [val, inner_eq H.g2 (i := 2) (j := 3) (by decide) (by decide)]; linarith [mul_pos m0 (neg_pos.2 (inner_lt H.g2 (i := 2) (j := 1) (by decide) (by decide)))]
  · have c : 0 < ⟪h, x 3 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hh 3 (by decide) 2).2 (by decide))
    rw [val, d]; exact add_pos (mul_pos m0 (sub_pos.2 hH)) (mul_pos l0 c)
  · rw [v0]; positivity
  · rw [H.a1, comb', v0, v1, v2]; linarith
  · rw [H.a1, H.a0, comb', comb', v0, v1, v2]; linarith

/-! ## The numbers -/

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- The products with the normal of `x 3`, `x 4`, `x 5`, if it is scaled such that the value there is 1. -/
theorem top_values (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) :
    q i i * ⟪h, ![x 0, x 1, x 2] i - x 6⟫ + q i j * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ + q i k * ⟪h, ![x 0, x 1, x 2] k - x 6⟫ = 1 ∧ ⟪h, ![x 0, x 1, x 2] i - x 6⟫ < 1 := by
  have n' : ⟪h, ![x 3, x 4, x 5] i - x 6⟫ = 1 := by
    fin_cases i
    exacts [n, (same hh (by decide) (by decide)).trans n, (same hh (by decide) (by decide)).trans n]
  have hh' := top_perm hh i j k hij hjk hik
  refine ⟨?_, (less hh' (i := 3) (j := 0) (by decide) (by decide)).trans_eq n'⟩
  have a := (H.perm hij hjk hik).a0
  change ![x 3, x 4, x 5] i - x 6 = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + q i k • (![x 0, x 1, x 2] k - x 6) at a
  rw [a, TipPiercing.comb] at n'
  exact n'

/-- The determinant of the coordinates is positive, for each order. -/
theorem order_det (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) :
    0 < q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i) := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l m, l ≠ m → ![i, j, k] l ≠ ![i, j, k] m := by decide
  obtain ⟨m, hm, n⟩ := normal_top ⟨h, top_perm hh i j k hij hjk hik⟩ 3 (by decide) (by decide)
  exact ((H.perm hij hjk hik).numbers hm n (fun l m h => B _ _ (inj i j k hij hjk hik l m h)) (by rwa [image_perm hij hjk hik])).det_pos

/-- **The shadow conditions of the view along an edge.** Each of them is the sign of one product with the direction of the view. -/
theorem shadow_signs (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (b : prod x g i k < prod x g i j)
    (hH : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫) :
    (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) ∧ (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) := by
  have N := H.nums
  constructor
  · have m : q j j * q k k < q j k * q k j := by
      have := products_lt (N.height' hij.symm hik hjk) (N.height' hik.symm hij hjk.symm) (N.pos k k) (N.pos j j) (a := q k k) (b := q j k) (c := q k j) (d := q j j)
        (by linarith [N.pierce' hjk.symm hij.symm hik.symm]) (by linarith [N.pierce' hjk hik.symm hij.symm])
      linarith
    have e : (1 - q k i) * (q j j + q j k) - (1 - q j i) * (q k j + q k k) = (prod x g i j - prod x g i k) * (q j k * q k j - q j j * q k k) := by
      linear_combination (q k j + q k k) * N.row hij hjk hik - (q j j + q j k) * N.row' hij hjk hik
    linarith [mul_pos (sub_pos.2 b) (sub_pos.2 m)]
  · have d := order_det hij hjk hik H B hN hh
    have r1 := (top_values hij hjk hik H hh n).1
    have r2 := (top_values hij.symm hik hjk H hh n).1
    have r3 := (top_values hik.symm hij hjk.symm H hh n).1
    generalize ⟪h, ![x 0, x 1, x 2] i - x 6⟫ = a₀ at *
    generalize ⟪h, ![x 0, x 1, x 2] j - x 6⟫ = a₁ at *
    generalize ⟪h, ![x 0, x 1, x 2] k - x 6⟫ = a₂ at *
    have e : (q i i - q j i) * (q k j + q k k - q j j - q j k) - (q i j + q i k - q j j - q j k) * (q k i - q j i) =
        (a₁ - a₂) * (q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i)) := by
      linear_combination (q j i * (q k j + q k k) - (q j j + q j k) * q k i) * r1 - (q i i * (q k j + q k k) - (q i j + q i k) * q k i) * r2 + (q i i * (q j j + q j k) - (q i j + q i k) * q j i) * r3
    linarith [mul_pos (sub_pos.2 hH) d]

/-- The inequality for the lengths, without fractions. -/
theorem length_lt (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) :
    q i i * (W i + W j) < (q i i + q i j + q i k - 1) * W j ∧ W i * q i i < W j * q i j := by
  have a := (lengths_general H B (not_opens hN) (fun _ => rfl) hperp hW hij hjk hik).2
  rw [div_mul_eq_mul_div, div_lt_iff₀ (H.nums.height i), sum_three _ hij hjk hik, mul_comm (W j)] at a
  exact ⟨a, by linarith [mul_pos (length_pos H hW j) (sub_pos.2 (B i k hik))]⟩

end Order

/-! ## The two views -/

/-- **One of the two views works.** This is the statement with the inequality for the altitude as a condition. -/
theorem segment (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h9 : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ} (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2)
    {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : prod x g i k < prod x g i j)
    (hH : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫) (alt : W k * q i k ≤ W j * q i j → 1 ≤ q i i + q i k)
    (C : W j * q i j < W k * q i k ∨ W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j) : False := by
  have one := H.nums.one hij hjk hik (sum_le H.toCap (not_opens hN))
  have k1 := (length_lt hjk hik.symm hij.symm H hN B hperp hW).2
  rcases lt_or_ge (W j * q i j) (W k * q i k) with X | X
  · obtain ⟨s1, s2⟩ := shadow_signs hij hjk hik H B hN hh n b hH
    exact hN (edgeViewOfRightAngledTipIsLocallyRupert x q h9 hq hperp i j k hij hjk hik W hW (B j i hij.symm) one s1 s2 X k1)
  · have k0 := (length_lt hik hjk.symm hij H hN B hperp hW).1
    have b' : 0 < prod x g i j := (H.nums.not_both hij hjk hik (B j i hij.symm)).elim id fun h => h.trans b
    refine hN ?_
    rw [← image_perm hij hjk hik]
    exact segment_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (B i k hik) (hperp i j hij) (hperp i k hik) (hperp j k hjk) (W₀ := W i) (W₁ := W j) (W₂ := W k) ((real_inner_self_eq_norm_sq _).trans (hW i).symm)
      ((real_inner_self_eq_norm_sq _).trans (hW j).symm) ((real_inner_self_eq_norm_sq _).trans (hW k).symm) (length_pos H hW i) b b' hH one
      (k0.trans_eq (congrArg (· * W k) (by change _ = q i i + q i j + q i k - 1; ring))) k1 (alt X) X (C.resolve_left X.not_gt)

/-- **The sign in the exceptional case of the altitudes.** If the normal at `x i` has a negative product with the altitude in the face with the edges `i` and `k`, then `segment` applies, or the normal of `x 3`, `x 4`, `x 5` has at least the same product with the edge to
`x k` as with the edge to `x j`. -/
theorem top_sign (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h9 : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ} (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2)
    {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hg : W k + W i * prod x g i k < 0) :
    ⟪h, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪h, ![x 0, x 1, x 2] k - x 6⟫ := by
  by_contra! hH
  have N := H.nums
  have wi := length_pos H hW i
  have wk := length_pos H hW k
  have alt := (exception H hh (not_opens hN) B (fun _ => rfl) hperp hW hik.symm hij hjk.symm hg).1
  have b0 : prod x g i k < 0 := by
    by_contra! c
    linarith [mul_nonneg wi.le c]
  have b1 := (N.not_both hij hjk hik (B j i hij.symm)).resolve_right b0.not_gt
  refine segment H hN h9 hq B hperp hW hh n hij hjk hik (b0.trans b1) hH (fun _ => alt) (.inr ?_)
  have k1 := (length_lt hij hjk hik H hN B hperp hW).2
  have a1 := mul_nonneg (mul_pos wk (N.pos j k)).le (sub_nonneg.2 alt)
  have a2 := mul_pos (mul_pos (N.pos i i) (N.pos j k)) (neg_pos.2 hg)
  have a3 := mul_pos (mul_pos wi (N.pos i i)) (mul_pos (N.pos j j) (sub_pos.2 (N.below i j hij)))
  have a4 := mul_pos (N.pos j j) (sub_pos.2 k1)
  have r := congrArg (W i * q i i * ·) (N.row hij hjk hik)
  linarith

/-! ## The exceptional case -/

/-- The inequalities in the exceptional case contradict each other. The numbers `c` and `p` are the coordinates of the points in which the lines from the tip to `x 3` and `x 4` pierce the plane of `x 0`, `x 1`, `x 2`, up to a multiple. -/
theorem crowded_aux {c₀ c₁ p₁ p₂ r₀ r₂ W₀ W₁ W₂ : ℝ} (w0 : 0 < W₀) (w2 : 0 < W₂) (c0 : 0 < c₀) (c1 : 0 < c₁) (hc : c₀ + c₁ < 1) (p0 : 0 < p₁) (a : 1 - c₀ < p₂) (e : p₂ < r₂) (s : 1 - c₁ < r₀) (s' : 1 - c₁ < r₂)
    (X : W₂ * p₂ ≤ W₁ * p₁) (P : W₁ * c₁ ≤ W₂ * (1 - c₁ - c₀)) (P' : W₁ * c₁ < W₀ * (1 - c₁)) (A : W₀ * (p₁ * r₀ - c₀ * c₁) < W₂ * (p₁ * (1 - r₀) - c₁ * (1 - c₀)))
    (C : W₂ * (c₀ + p₁ - 1) * r₂ + W₀ * c₀ * (c₁ + r₂ - 1) < W₁ * p₁ * c₁) : False := by
  have b1 : p₂ * c₁ ≤ p₁ * (1 - c₀ - c₁) := by
    refine le_of_mul_le_mul_left ?_ w2
    linarith [mul_le_mul_of_nonneg_right X c1.le, mul_le_mul_of_nonneg_left P p0.le]
  have b2 : (1 - c₀) * c₁ < p₁ * (1 - c₀ - c₁) := (mul_lt_mul_of_pos_right a c1).trans_le b1
  have d : W₀ * (p₁ * (1 - c₁) - c₀ * c₁) < W₂ * (c₁ * (c₀ + p₁ - 1)) := by
    linarith [mul_pos (mul_pos w0 p0) (sub_pos.2 s), mul_pos (mul_pos w2 p0) (sub_pos.2 s)]
  have c : W₂ * (c₀ + p₁ - 1) * r₂ < W₀ * (p₁ * (1 - c₁)) := by
    linarith [mul_pos (mul_pos w0 c0) (sub_pos.2 s'), mul_lt_mul_of_pos_left P' p0]
  have e1 : (1 - c₀) * c₁ * c₀ < p₁ * (1 - c₁) * (1 - c₀ - c₁) := by
    have := mul_lt_mul_of_pos_right b2 (by linarith : 0 < 1 - c₁)
    have := mul_pos (mul_pos (by linarith : 0 < 1 - c₀) c1) (by linarith : 0 < 1 - c₁ - c₀)
    linarith
  have e2 : 0 < p₁ * (1 - c₁) - c₀ * c₁ := by
    refine pos_of_mul_pos_left (b := 1 - c₀ - c₁) ?_ (by linarith)
    linarith [mul_pos (mul_pos c0 c1) c1]
  have z : 0 < c₀ + p₁ - 1 := by
    have : 0 < W₂ * c₁ * (c₀ + p₁ - 1) := by linarith [mul_pos w0 e2]
    exact pos_of_mul_pos_right this (mul_pos w2 c1).le
  have e3 : c₁ * (p₁ * (1 - c₁)) < r₂ * (p₁ * (1 - c₁) - c₀ * c₁) := by
    linarith [mul_pos (sub_pos.2 (a.trans e)) e2]
  have f1 := mul_lt_mul_of_pos_right c e2
  have f2 := mul_lt_mul_of_pos_left d (mul_pos p0 (by linarith : 0 < 1 - c₁))
  have f3 := mul_lt_mul_of_pos_left e3 (mul_pos w2 z)
  linarith

/-- From `h 1 ≤ h 0`: The line from the tip to `x 4` pierces the plane of `x 0`, `x 1`, `x 2` farther from the line of `x 0`, `x 1` than the one to `x 3`. Here `a` and `b` are the coordinates of `x 3` and `x 4`, and `β` and `h` are the products of the edges with the normals of
the two faces at the edge from `x 3` to `x 4`. -/
theorem farther {a₀ a₁ a₂ b₀ b₁ b₂ β₀ β₁ h₀ h₁ h₂ : ℝ} (a0 : 0 < a₀) (a1 : 0 < a₁) (a2 : 0 < a₂) (y : a₂ < 1) (m : a₀ * b₁ < a₁ * b₀) (g0 : a₀ * β₀ + a₁ * β₁ + a₂ = 1) (g1 : b₀ * β₀ + b₁ * β₁ + b₂ = 1) (k0 : a₀ * h₀ + a₁ * h₁ + a₂ * h₂ = 1)
    (k1 : b₀ * h₀ + b₁ * h₁ + b₂ * h₂ = 1) (hβ : β₀ < 0) (l0 : h₀ < 1) (l2 : h₂ < 1) (hh : h₁ ≤ h₀) : a₂ * (b₀ + b₁ + b₂ - 1) < b₂ * (a₀ + a₁ + a₂ - 1) := by
  have hβ' : 0 < β₁ := by
    have : 0 < a₁ * β₁ := by linarith [mul_pos a0 (neg_pos.2 hβ)]
    exact pos_of_mul_pos_right this a1.le
  have h0 : 0 < h₀ := by
    by_contra! c
    linarith [mul_nonneg a0.le (neg_nonneg.2 c), mul_nonneg a1.le (neg_nonneg.2 (hh.trans c)), mul_pos a2 (sub_pos.2 l2)]
  have m' := sub_pos.2 m
  have l2' := sub_pos.2 l2
  have n0 : 0 < a₁ * b₂ - a₂ * b₁ := by
    have e : (1 - h₂) * (a₁ * b₂ - a₂ * b₁) = (h₀ - β₀) * (a₁ * b₀ - a₀ * b₁) := by linear_combination a₁ * (g1 - k1) - b₁ * (g0 - k0)
    exact pos_of_mul_pos_right (by rw [e]; exact mul_pos (by linarith) m') l2'.le
  have n1 : 0 < (a₁ * b₂ - a₂ * b₁) - (a₂ * b₀ - a₀ * b₂) := by
    have e : (1 - h₂) * ((a₁ * b₂ - a₂ * b₁) - (a₂ * b₀ - a₀ * b₂)) = (h₀ - β₀ - (h₁ - β₁)) * (a₁ * b₀ - a₀ * b₁) := by linear_combination (a₁ + a₀) * (g1 - k1) - (b₁ + b₀) * (g0 - k0)
    exact pos_of_mul_pos_right (by rw [e]; exact mul_pos (by linarith) m') l2'.le
  have e : b₂ * (a₀ + a₁ + a₂ - 1) - a₂ * (b₀ + b₁ + b₂ - 1) = (1 - h₁) * (a₁ * b₂ - a₂ * b₁) - (1 - h₀) * (a₂ * b₀ - a₀ * b₂) := by linear_combination b₂ * k0 - a₂ * k1
  linarith [mul_pos (sub_pos.2 l0) n1, mul_nonneg (sub_nonneg.2 hh) n0.le]

/-- The exceptional case for the altitude in the face with the edges `i` and `k` is not possible, if the view on the segment has the right heights at its ends. -/
theorem crowded (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ} (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0)
    (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hg : W i + W k * prod x g k i < 0)
    (hH : ⟪h, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪h, ![x 0, x 1, x 2] i - x 6⟫) (X : W k * q i k ≤ W j * q i j) (C : W k * (1 - q i k) * q j k + W i * q i i * (1 - q j i) < W j * q i j * q j j) : False := by
  have N := H.nums
  have wi := length_pos H hW i
  have wk := length_pos H hW k
  have b0 : prod x g k i < 0 := by
    by_contra! c
    linarith [mul_nonneg wk.le c]
  have R0 := N.height' hij hjk hik
  have R1 := N.height' hij.symm hik hjk
  have m : q i i * q j j < q i j * q j i := by
    have := products_lt R0 R1 (N.pos j j) (N.pos i i) (a := q j j) (b := q i j) (c := q j i) (d := q i i) (by linarith [N.pierce' hij.symm hik hjk]) (by linarith [N.pierce' hij hjk hik])
    linarith
  have g0 := N.row hik.symm hij hjk.symm
  have g1 := N.row' hik.symm hij hjk.symm
  have k0 := (top_values hij hjk hik H hh n).1
  have k1 := (top_values hij.symm hik hjk H hh n).1
  have E := farther (N.pos i i) (N.pos i j) (N.pos i k) (B i k hik) m (by linarith) (by linarith : q j i * prod x g k i + q j j * prod x g k j + q j k = 1) k0 (by linarith) b0 (top_values hij hjk hik H hh n).2
    (top_values hik.symm hij hjk.symm H hh n).2 hH
  have P := (lengths_general H B (not_opens hN) (fun _ => rfl) hperp hW hij.symm hik hjk).1
  have P' := (length_lt hij.symm hik hjk H hN B hperp hW).1
  have two := N.two hij hjk hik (sum_le H.toCap (not_opens hN))
  rw [sum_three _ hij hjk hik, sum_three _ hij hjk hik] at P
  have A : W i * (q i j * q j i - q i i * q j j) < W k * (q j j * (1 - q i k) - q i j * (1 - q j k)) := by
    have e : W k * (q j j * (1 - q i k) - q i j * (1 - q j k)) = -(W k * prod x g k i) * (q i j * q j i - q i i * q j j) := by linear_combination W k * q i j * g1 - W k * q j j * g0
    rw [e]; exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.2 m)
  -- the coordinates divided by the heights over the plane of the triangle
  obtain ⟨r, hr⟩ : ∃ r, r = q i i + q i j + q i k - 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = q j i + q j j + q j k - 1 := ⟨_, rfl⟩
  have hs' : q j j + q j i + q j k - 1 = s := by rw [hs]; ring
  rw [hs'] at R1 P'
  rw [← hr] at R0 E two P
  rw [← hs] at E two P
  have rs := mul_pos R0 R1
  have eq : ∀ a : ℝ, a / r * r = a := fun a => div_mul_cancel₀ a R0.ne'
  have eq' : ∀ a : ℝ, a / s * s = a := fun a => div_mul_cancel₀ a R1.ne'
  have u0 := eq (q i i)
  have u1 := eq (q i j)
  have u2 := eq (q i k)
  have v0 := eq' (q j i)
  have v1 := eq' (q j j)
  have v2 := eq' (q j k)
  have o0 : r * (q i i / r + q i j / r + q i k / r - 1) = 1 := by linear_combination u0 + u1 + u2 - hr
  have o1 : s * (q j i / s + q j j / s + q j k / s - 1) = 1 := by linear_combination v0 + v1 + v2 - hs
  have p1 := div_pos (N.pos i i) R0
  have p2 := div_pos (N.pos j j) R1
  have p3 := div_pos (N.pos i j) R0
  have big : ∀ {a b c : ℝ}, 0 < c → c - a < b → 1 - a / c < b / c := fun {a b c} hc h => by
    rw [lt_div_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne', one_mul]; exact h
  refine crowded_aux (c₀ := q i i / r) (c₁ := q j j / s) (p₁ := q i j / r) (p₂ := q i k / r) (r₀ := q j i / s) (r₂ := q j k / s) wi wk p1 p2 ?_ p3 (big R0 (by linarith [B i j hij])) ?_ (big R1 (by linarith [B j k hjk]))
    (big R1 (by linarith [B j i hij.symm])) (W₁ := W j) ?_ P ?_ ?_ ?_
  · rw [div_add_div _ _ R0.ne' R1.ne', div_lt_one rs]; linarith
  · rw [div_lt_div_iff₀ R0 R1]; exact E
  · rw [← mul_div_assoc, ← mul_div_assoc]; exact div_le_div_of_nonneg_right X R0.le
  · refine lt_of_mul_lt_mul_right (a := s) ?_ R1.le
    linarith [congrArg (W j * ·) v1, congrArg (W i * ·) v1]
  · generalize q i i / r = c₀ at *
    generalize q i j / r = p₁ at *
    generalize q i k / r = p₂ at *
    generalize q j i / s = r₀ at *
    generalize q j j / s = c₁ at *
    generalize q j k / s = r₂ at *
    rw [← u0, ← u1, ← u2, ← v0, ← v1, ← v2] at A
    refine lt_of_mul_lt_mul_right (a := r * s) ?_ rs.le
    have e : W k * (c₁ * s * (1 - p₂ * r) - p₁ * r * (1 - r₂ * s)) = W k * (p₁ * (1 - r₀) - c₁ * (1 - c₀)) * (r * s) := by linear_combination -W k * c₁ * s * o0 + W k * p₁ * r * o1
    linarith
  · generalize q i i / r = c₀ at *
    generalize q i j / r = p₁ at *
    generalize q i k / r = p₂ at *
    generalize q j i / s = r₀ at *
    generalize q j j / s = c₁ at *
    generalize q j k / s = r₂ at *
    rw [← u0, ← u1, ← u2, ← v0, ← v1, ← v2] at C
    refine lt_of_mul_lt_mul_right (a := r * s) ?_ rs.le
    have e : W k * (1 - p₂ * r) * (r₂ * s) + W i * (c₀ * r) * (1 - r₀ * s) = (W k * (c₀ + p₁ - 1) * r₂ + W i * c₀ * (c₁ + r₂ - 1)) * (r * s) := by linear_combination -W k * r₂ * s * o0 - W i * c₀ * r * o1
    linarith

/-! ## The statements -/

/-- A normal of the face `x 3`, `x 4`, `x 5` can be scaled. -/
theorem scale_top {n : ℝ³} (hn : IsOuterNormal x {3, 4, 5} n) : ∃ c : ℝ, 0 < c ∧ IsOuterNormal x {3, 4, 5} (c • n) ∧ ⟪c • n, x 3 - x 6⟫ = 1 := by
  have k : 0 < ⟪n, x 3 - x 6⟫ := by have := less hn (i := 3) (j := 6) (by decide) (by decide); simpa using this
  exact ⟨_, inv_pos.2 k, scale hn (inv_pos.2 k), by rw [real_inner_smul_left, inv_mul_cancel₀ k.ne']⟩

theorem _root_.MinimalityExtra.twoSignsForCoordinatesBelowOne : TwoSignsForCoordinatesBelowOne := by
  intro x q W h hq B hperp hW i j k hij hjk hik m n hm hn sm sn C
  by_contra hN
  have h9 := nine h
  obtain ⟨p, t, f, g, H, e⟩ := exists_solid_with h9 hq i hm
  obtain ⟨c, c0, hh, e'⟩ := scale_top hn
  have d : ∀ y : ℝ³, ⟪y, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ = ⟪y, ![x 0, x 1, x 2] j - x 6⟫ - ⟪y, ![x 0, x 1, x 2] k - x 6⟫ := fun y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [d] at sm sn
  have b : prod x g i k < prod x g i j := by
    rw [prod, prod, e, real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left (sub_pos.1 sm) (inv_pos.2 p)
  have hH : ⟪c • n, ![x 0, x 1, x 2] k - x 6⟫ < ⟪c • n, ![x 0, x 1, x 2] j - x 6⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left (sub_pos.1 sn) c0
  refine segment H hN h9 hq B hperp hW hh e' hij hjk hik b hH (fun X => altitude H hh (not_opens hN) B hperp hW hik hjk.symm hij ?_) C
  by_contra! hg
  exact crowded H hN B hperp hW hh e' hij hjk hik hg (top_sign H hN h9 hq B hperp hW hh e' hjk.symm hij.symm hik.symm hg) X (C.resolve_left X.not_gt)

theorem _root_.MinimalityExtra.altitudesForCoordinatesBelowOne : AltitudesForCoordinatesBelowOne := by
  intro x q R c W h hq hR hc B hperp hW hN i j k hij hjk hik
  have h9 := nine h
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  have hN' := not_opens hN
  have hc' : ∀ i, c i = q i i / (∑ j, q i j - 1) := fun i => by rw [hc, hR]
  rcases le_or_gt 1 (q i i + q i j) with a | a
  · exact .inl a
  obtain ⟨t, f, g, H⟩ := exists_solid h9 hq
  have hg : W i + W j * prod x g j i < 0 := by
    by_contra! k'
    exact a.not_ge (altitude H hn hN' B hperp hW hij hjk hik k')
  obtain ⟨e1, e2⟩ := exception H hn hN' B hc' hperp hW hij hjk hik hg
  refine .inr ⟨fun m hm => ?_, e1, e2, fun n' hn' => ?_⟩
  · obtain ⟨p, t, f, g, H, e⟩ := exists_solid_with h9 hq j hm
    by_contra! k'
    refine a.not_ge (altitude H hn hN' B hperp hW hij hjk hik ?_)
    rw [prod, e, real_inner_smul_left]
    refine nonneg_of_mul_nonneg_right (a := ⟪m, ![x 0, x 1, x 2] j - x 6⟫) (k'.trans_eq ?_) p
    field_simp; ring
  · obtain ⟨r, r0, hh, e⟩ := scale_top hn'
    have := top_sign H hN h9 hq B hperp hW hh e hjk hik.symm hij.symm hg
    rw [real_inner_smul_left, real_inner_smul_left] at this
    have := le_of_mul_le_mul_left this r0
    rwa [inner_sub_right, inner_sub_right, sub_le_sub_iff_right] at this

/-! ## A solid with a view on the segment -/

/-- A solid with the coordinates `exampleBelowCoordinates`. The lengths of the edges at the tip are 3000, 2000, 2000. -/
noncomputable def exampleSegment : Fin 7 → ℝ³ := ![!₂[3000, 0, 0], !₂[0, 2000, 0], !₂[0, 0, 2000], !₂[1962, 1834, 1450], !₂[2808, 130, 1904], !₂[2238, 1592, 662], !₂[0, 0, 0]]

/-- Checks the values of a normal at the seven points of the example. -/
local macro "values" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleSegment, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

/-- The normal of the face `x 1`, `x 3`, `x 5`. Its last coordinate is negative. -/
theorem exampleSegment_side : IsOuterNormal exampleSegment {1, 3, 5} !₂[120427 / 324376 / 3000, 1 / 2000, -35749 / 162188 / 2000] :=
  TipPiercing.normal_of_values 1 (by values)

theorem exampleSegment_top : IsOuterNormal exampleSegment {3, 4, 5} !₂[45394375 / 48828748 / 3000, 4124750 / 12207187 / 2000, 2766375 / 24414374 / 2000] :=
  TipPiercing.normal_of_values 1 (by values)

theorem exampleSegment_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleSegment t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[-107 / 109 / 3000, 1 / 2000, 1 / 2000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 3000, -888 / 65 / 2000, 1 / 2000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 3000, 1 / 2000, -542 / 331 / 2000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 3000, 220624 / 736277 / 2000, 34434 / 736277 / 2000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨_, exampleSegment_side⟩
  · exact ⟨!₂[26141 / 815802 / 3000, 37668 / 135967 / 2000, 1 / 2000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨_, exampleSegment_top⟩

/-- The order is `1`, `0`, `2`. The inequality `W j * q i j < W k * q i k` is false for this order, so the view is not along an edge. The product of the first normal with the edge to `x 2` is negative. -/
theorem exampleSegment_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleSegment) := by
  refine twoSignsForCoordinatesBelowOne _ exampleBelowCoordinates ![9000000, 4000000, 4000000] exampleSegment_faces (fun i => ?_) example_below (fun i j h => ?_) (fun l => ?_) 1 0 2 (by decide) (by decide) (by decide) _ _
    exampleSegment_side exampleSegment_top ?_ ?_ (.inr ?_)
  · ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleSegment, exampleBelowCoordinates] <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleSegment, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases l <;> simp [exampleSegment] <;> norm_num
  · simp [exampleSegment, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exampleSegment, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exampleBelowCoordinates]; norm_num

end MinimalityExtra.Below
