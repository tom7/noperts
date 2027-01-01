module

public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.TipBelow
public import MinimalityExtra.LevelLine
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# A view close to the direction of an edge

Proofs of `ViewCloseToAnEdgeLocally` and `ViewCloseToAnEdgeForCoordinatesBelowOne`. Let `T = x 6` be the tip, `B l = x l` and `A l = x (3 + l)`.

- `side_strict`: for a view that is not parallel to a face, a side of the outline has all other points on one side.
- `open_view`: a view `a (B 0 - T) + b (B 1 - T) + c (B 2 - T)` with `a < 0 < b` and `c < 0`. All conditions are strict. The outline is a unimodal quadrilateral, or a pentagon with a level line.
- `close_first`: the view `(B 1 - T) - s (B 2 - T)`, with a small tilt away from `B 0`. `close_view`: the other orders.
- `close_right`: right angles at the tip.
- `close_limit`: the conditions for `s` close to `1`.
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

/-- If the view is not parallel to the two faces at a side of the outline, then all other points are strictly on one side. -/
theorem side_strict {z : ℝ³} {m n : Fin 7} (h : Side x z 0 m n) (l : Fin 7) (h1 : l ≠ m) (h2 : l ≠ n) : 0 < det3 (x n - x m) (x l - x m) z := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, a, b⟩ := h
  have a : 0 < ⟪F, z⟫ := a.resolve_right fun k => by simp at k
  have b : ⟪G, z⟫ < 0 := b.resolve_right fun k => by simp at k
  have m1 := Finset.mem_inter.1 (show m ∈ S ∩ S' by rw [hS]; simp)
  have m2 := Finset.mem_inter.1 (show n ∈ S ∩ S' by rw [hS]; simp)
  have e0 : x n - x m ≠ 0 := fun e => by rw [e] at hd; simp [det3] at hd
  have k := gram F G (x n - x m) (x n - x m) (x l - x m) z
  rw [inner_eq hF m1.1 m2.1, inner_eq hG m1.2 m2.2, zero_mul, zero_mul, zero_mul, zero_sub, zero_sub, zero_sub] at k
  have c1 := inner_le hF m1.1 l
  have c2 := inner_le hG m1.2 l
  have c : 0 < ⟪F, x l - x m⟫ * ⟪G, z⟫ - ⟪G, x l - x m⟫ * ⟪F, z⟫ := by
    by_cases i1 : l ∈ S
    · by_cases i2 : l ∈ S'
      · have := Finset.mem_inter.2 ⟨i1, i2⟩
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at this
        exact absurd this (by tauto)
      · linarith [mul_nonneg_of_nonpos_of_nonpos c1 b.le, mul_pos (neg_pos.2 (inner_lt hG m1.2 i2)) a]
    · linarith [mul_pos_of_neg_of_neg (inner_lt hF m1.1 i1) b, mul_nonneg (neg_nonneg.2 c2) a.le]
  refine pos_of_mul_pos_right (a := det3 F G (x n - x m)) ?_ hd.le
  linarith [mul_pos (real_inner_self_pos.2 e0) c]

/-- The corners of the pentagon. -/
def corner5 : ℕ → Fin 7
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 0

theorem open_view_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {a b c : ℝ} {z : ℝ³} (hz : z = a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6))
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (f0 : 0 < ⟪f 0, z⟫) (f1 : ⟪f 1, z⟫ < 0) (g0 : 0 < ⟪g 0, z⟫) (p0 : ⟪x 0 - x 6, z⟫ < 0) (p1 : ⟪x 4 - x 6, z⟫ < ⟪x 0 - x 6, z⟫) (p2 : ⟪x 2 - x 6, z⟫ < ⟪x 0 - x 6, z⟫)
    (C : 0 < ⟪g 2, z⟫ ∨ ⟪g 2, z⟫ < 0 ∧ 0 < ⟪h, z⟫ ∧ ⟪x 3 - x 6, z⟫ < ⟪x 0 - x 6, z⟫ ∧ b * q 1 0 - a * q 1 1 ≤ b) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have t0 : 0 < ⟪t 0, z⟫ := by rw [hz, TipPiercing.comb, H.nt0, e1, e2]; linarith
  have t1 : ⟪t 1, z⟫ < 0 := by rw [hz, TipPiercing.comb, H.nt1, e3, e4]; linarith
  have t2 : 0 < ⟪t 2, z⟫ := by rw [hz, TipPiercing.comb, H.nt2, e5, e6]; linarith
  have hu : z ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  have flip : ∀ {m : ℝ³}, 0 < ⟪m, z⟫ → ⟪m, -z⟫ < 0 := fun k => by rwa [inner_neg_right, neg_lt_zero]
  have flip' : ∀ {m : ℝ³}, ⟪m, z⟫ < 0 → 0 < ⟪m, -z⟫ := fun k => by rwa [inner_neg_right, neg_pos]
  obtain ⟨-, -, -, -, m5, m6, -, -⟩ := H.sides hD z 0
  obtain ⟨-, -, n3, -, -, -, -, n8⟩ := H.sides hD (-z) (-0)
  obtain ⟨-, -, -, n4⟩ := H.top_sides hD hh (-z) (-0)
  have s06 : Side x z 0 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl t2, .inl t1⟩
    refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    rw [e4, e6, H.nt1, H.nt2]
    refine hD.trans_eq ?_
    simp only [det3, PiLp.sub_apply]; ring
  have s62 : Side x z 0 6 2 := side_flip (n8 (.inl (flip' t1)) (.inl (flip t0)))
  have s40 : Side x z 0 4 0 := m6 (.inl g0) (.inl f1)
  rcases C with g2 | ⟨g2, h0, p3, X⟩
  · refine rim4 (v := 0) H.injective hu 2 4 0 6 (by decide) (m5 (.inl g2) (.inl f1)) s40 s06 s62 (fun _ k _ _ => ?_) (fun _ k _ _ => absurd p1 k.not_gt)
    rw [sub_self, inner_zero_left] at k; linarith
  have s23 : Side x z 0 2 3 := side_flip (n3 (.inl (flip' g2)) (.inl (flip f0)))
  have s34 : Side x z 0 3 4 := side_flip (n4 (.inl (flip' g2)) (.inl (flip h0)))
  have dz : ∀ a' b' c' : ℝ, det3 (x 2 - x 6) (a' • (x 0 - x 6) + b' • (x 1 - x 6) + c' • (x 2 - x 6)) z = (a' * b - b' * a) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := fun a' b' c' => by
    rw [hz]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hz' : ∀ m n : Fin 7, ⟪z, x m - x n⟫ = ⟪x m - x 6, z⟫ - ⟪x n - x 6, z⟫ := fun m n => by rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_comm]
  have inj := H.injective
  refine levelLineOfRimLocally (Finset.univ.image x) z (-1) 5 1 (fun i => x (corner5 i)) le_rfl (by norm_num) rfl (fun i _ => Finset.mem_image_of_mem x (Finset.mem_univ _)) (fun i hi j hj k => ?_) (fun i hi v hv k1 k2 => ?_)
    (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) ?_ ?_
  · have k := inj k
    revert k
    interval_cases i <;> interval_cases j <;> simp [corner5]
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
    have key : Side x z 0 (corner5 i) (corner5 (i + 1)) := by
      interval_cases i
      exacts [s06, s62, s23, s34, s40]
    exact side_strict key l (fun e => k1 (by rw [e])) fun e => k2 (by rw [e])
  · obtain rfl : i = 1 := by omega
    change -1 * ⟪z, x 6 - x 0⟫ < 0
    rw [hz', sub_self, inner_zero_left]; linarith
  · rw [hz']
    interval_cases i
    · change 0 < -1 * (⟪x 2 - x 6, z⟫ - ⟪x 0 - x 6, z⟫); linarith
    · change 0 < -1 * (⟪x 3 - x 6, z⟫ - ⟪x 0 - x 6, z⟫); linarith
    · change 0 < -1 * (⟪x 4 - x 6, z⟫ - ⟪x 0 - x 6, z⟫); linarith
  · change det3 (x 2 - x 6) (x 6 - x 0) z ≤ 0
    rw [show x 6 - x 0 = (-1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) by module, dz]
    linarith [mul_pos hb hD]
  · change det3 (x 2 - x 6) (x 4 - x 0) z ≤ 0
    rw [show x 4 - x 0 = (q 1 0 - 1) • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6) by rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, H.a1]; module, dz]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hD.le

/-- **An open set of views.** Let `z` have a positive coordinate for the edge `1` at the tip, and negative ones for the edges `0` and `2`. If the product with `g 2` is positive, then the outline is the quadrilateral `x 6`, `x 0`, `x 4`, `x 2` and is unimodal. If it is negative, then the
outline is the pentagon `x 6`, `x 0`, `x 4`, `x 3`, `x 2`, and the level line is at `x 0`. -/
theorem open_view (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {a b c : ℝ} {z : ℝ³} (hz : z = a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6))
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (f0 : 0 < ⟪f 0, z⟫) (f1 : ⟪f 1, z⟫ < 0) (g0 : 0 < ⟪g 0, z⟫) (p0 : ⟪x 0 - x 6, z⟫ < 0) (p1 : ⟪x 4 - x 6, z⟫ < ⟪x 0 - x 6, z⟫) (p2 : ⟪x 2 - x 6, z⟫ < ⟪x 0 - x 6, z⟫)
    (C : 0 < ⟪g 2, z⟫ ∨ ⟪g 2, z⟫ < 0 ∧ 0 < ⟪h, z⟫ ∧ ⟪x 3 - x 6, z⟫ < ⟪x 0 - x 6, z⟫ ∧ b * q 1 0 - a * q 1 1 ≤ b) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (open_view_aux H.neg ?_ (neg_normal hh) (z := -z) (a := a) (b := b) (c := c) ?_ ha hb hc ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    · simp only [TipPiercing.neg_sub', hz]; module
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact open_view_aux H hD hh hz ha hb hc f0 f1 g0 p0 p1 p2 C

/-! ## The view in the plane of a face at the tip -/

/-- The view `u = (x 1 - x 6) - s (x 2 - x 6)`. The small tilt is `-(x 0 - x 6) - e (x 1 - x 6)`. The number `e` is only needed if `u` is parallel to the face `x 2`, `x 3`, `x 4`. -/
theorem close_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) {u : ℝ³} (hu : u = (x 1 - x 6) - s • (x 2 - x 6)) (two : 1 < q 1 0 + s * q 1 1 + q 1 2)
    (one : s = 1 → 1 < q 0 1 + q 0 2) (g0 : 0 < ⟪g 0, u⟫) (p0 : ⟪x 0 - x 6, u⟫ ≤ 0) (p1 : ⟪x 4 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 2 - x 6, u⟫ < ⟪x 0 - x 6, u⟫)
    (C : 0 < ⟪g 2, u⟫ ∨ q 1 0 < 1 ∧ ⟪x 3 - x 6, u⟫ < ⟪x 0 - x 6, u⟫ ∧ 0 < ⟪h, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨d0, d1, d2⟩, -⟩ := H.next
  obtain ⟨⟨q00, -, -⟩, ⟨-, q11, -⟩, -⟩ := H.pos
  have n0 : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.injective.ne (by decide)))
  have vu : ∀ m : ℝ³, ⟪m, u⟫ = ⟪m, x 1 - x 6⟫ - s * ⟪m, x 2 - x 6⟫ := fun m => by rw [hu, inner_sub_right, real_inner_smul_right]
  have φ : s = 1 → 0 < -⟪f 0, x 0 - x 6⟫ := fun e => by
    have : 0 < q 0 0 * -⟪f 0, x 0 - x 6⟫ := by linarith [one e]
    exact pos_of_mul_pos_right this q00.le
  have φ1 : ⟪f 1, x 1 - x 6⟫ < s := by
    refine lt_of_mul_lt_mul_left (a := q 1 1) ?_ q11.le
    linarith
  -- the direction of the tilt
  have E1 := soon (A := ⟪x 0 - x 6, x 0 - x 6⟫) (B := ⟪x 0 - x 6, x 1 - x 6⟫) (.inl n0)
  have E2 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), s = 1 → 0 < -⟪f 0, x 0 - x 6⟫ + e * -1 := by
    by_cases k : s = 1
    · exact (soon (.inl (φ k))).mono fun _ k _ => k
    · exact .of_forall fun _ k' => absurd k' k
  have E3 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪g 2, u⟫ = 0 → ⟪g 2, x 0 - x 6⟫ + e * ⟪g 2, x 1 - x 6⟫ ≠ 0 := by
    by_cases k : ⟪g 2, u⟫ = 0
    · have e : ⟪g 2, x 1 - x 6⟫ = s := by rw [vu, H.ng2] at k; linarith
      rw [e]
      rcases lt_trichotomy ⟪g 2, x 0 - x 6⟫ 0 with c | c | c
      · exact (soon (B := -s) (.inl (neg_pos.2 c))).mono fun e k _ => by intro k'; linarith
      · exact (soon (.inr ⟨c, s0⟩)).mono fun e k _ => k.ne'
      · exact (soon (B := s) (.inl c)).mono fun e k _ => k.ne'
    · exact .of_forall fun _ k' => absurd k' k
  obtain ⟨e, a1, a2, a3⟩ := (E1.and (E2.and E3)).exists
  obtain ⟨w, hw⟩ : ∃ w, w = -(x 0 - x 6) - e • (x 1 - x 6) := ⟨_, rfl⟩
  have vw : ∀ m : ℝ³, ⟪m, w⟫ = -⟪m, x 0 - x 6⟫ - e * ⟪m, x 1 - x 6⟫ := fun m => by rw [hw, inner_sub_right, inner_neg_right, real_inner_smul_right]
  have F0 := soon (A := ⟪f 0, u⟫) (B := ⟪f 0, w⟫) (by
    rw [vu, vw, h1, H.nf0]
    rcases s1.lt_or_eq with k | k
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith [a2 k]⟩)
  have F1 := soon (A := -⟪f 1, u⟫) (B := -⟪f 1, w⟫) (.inl (by rw [vu, H.nf1]; linarith))
  have G0 := soon (B := ⟪g 0, w⟫) (.inl g0)
  have P0 := soon (A := -⟪x 0 - x 6, u⟫) (B := -⟪x 0 - x 6, w⟫) (by
    refine (neg_nonneg.2 p0).lt_or_eq.imp id fun k => ⟨k.symm, ?_⟩
    rw [vw]; linarith)
  have P1 := soon (B := ⟪x 0 - x 6, w⟫ - ⟪x 4 - x 6, w⟫) (.inl (sub_pos.2 p1))
  have P2 := soon (B := ⟪x 0 - x 6, w⟫ - ⟪x 2 - x 6, w⟫) (.inl (sub_pos.2 p2))
  have B1 := soon (A := 1) (B := -e) (.inl one_pos)
  have G2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪g 2, u⟫ + ε * ⟪g 2, w⟫ ∨ 0 < -⟪g 2, u⟫ + ε * -⟪g 2, w⟫ ∧ 0 < ⟪h, u⟫ + ε * ⟪h, w⟫ ∧
      0 < (⟪x 0 - x 6, u⟫ - ⟪x 3 - x 6, u⟫) + ε * (⟪x 0 - x 6, w⟫ - ⟪x 3 - x 6, w⟫) ∧ 0 < (1 - q 1 0) + ε * (-e * (1 - q 1 0) - q 1 1) := by
    by_cases k : 0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ = 0 ∧ 0 < ⟪g 2, w⟫
    · exact (soon k).mono fun _ => .inl
    obtain ⟨k1, k2, k3⟩ := C.resolve_left fun c => k (.inl c)
    have k' : 0 < -⟪g 2, u⟫ ∨ -⟪g 2, u⟫ = 0 ∧ 0 < -⟪g 2, w⟫ := by
      rcases lt_trichotomy ⟪g 2, u⟫ 0 with c | c | c
      · exact .inl (neg_pos.2 c)
      · refine .inr ⟨by rw [c, neg_zero], neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun d => k (.inr ⟨c, d⟩)) fun d => a3 c ?_)⟩
        rw [vw] at d; linarith
      · exact absurd (.inl c) k
    filter_upwards [soon k', soon (B := ⟪h, w⟫) (.inl k3), soon (B := ⟪x 0 - x 6, w⟫ - ⟪x 3 - x 6, w⟫) (.inl (sub_pos.2 k2)), soon (B := -e * (1 - q 1 0) - q 1 1) (.inl (sub_pos.2 k1))] with ε c1 c2 c3 c4
    exact .inr ⟨c1, c2, c3, c4⟩
  obtain ⟨ε, ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5, b6⟩, ⟨b7, b8⟩, b9⟩ := ((((F0.and F1).and (G0.and P0)).and (P1.and P2)).and ((B1.and G2).and self_mem_nhdsWithin)).exists
  have vz : ∀ m : ℝ³, ⟪m, u + ε • w⟫ = ⟪m, u⟫ + ε * ⟪m, w⟫ := fun m => by rw [inner_add_right, real_inner_smul_right]
  refine open_view H hh (z := u + ε • w) (a := -ε) (b := 1 + ε * -e) (c := -s) (by rw [hu, hw]; module) (neg_neg_of_pos b9) b7 (neg_neg_of_pos s0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [vz]
  · rw [vz]; linarith
  · rwa [vz]
  · rw [vz]; linarith
  · rw [vz, vz]; linarith
  · rw [vz, vz]; linarith
  · rw [vz, vz, vz, vz]
    refine b8.imp id fun ⟨c1, c2, c3, c4⟩ => ⟨by linarith, c2, by linarith, by linarith⟩

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- The view for the order `i`, `j`, `k`. -/
theorem close_view (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) {u : ℝ³} (hu : u = (![x 0, x 1, x 2] j - x 6) - s • (![x 0, x 1, x 2] k - x 6))
    (two : 1 < q j i + s * q j j + q j k) (one : s = 1 → 1 < q i j + q i k) (g0 : 0 < ⟪g i, u⟫) (p0 : ⟪![x 0, x 1, x 2] i - x 6, u⟫ ≤ 0) (p1 : ⟪![x 3, x 4, x 5] j - x 6, u⟫ < ⟪![x 0, x 1, x 2] i - x 6, u⟫)
    (p2 : ⟪![x 0, x 1, x 2] k - x 6, u⟫ < ⟪![x 0, x 1, x 2] i - x 6, u⟫) (C : 0 < ⟪g k, u⟫ ∨ q j i < 1 ∧ ⟪![x 3, x 4, x 5] i - x 6, u⟫ < ⟪![x 0, x 1, x 2] i - x 6, u⟫ ∧ 0 < ⟪h, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  rw [← image_perm hij hjk hik]
  exact close_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) s0 s1 hu two one g0 p0 p1 p2 C

/-- The view for right angles at the tip. -/
theorem close_right (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1)
    (b : 0 < prod x g i j - s * prod x g i k) (d : W j * q j j < s * W k * q j k)
    (C : 0 < prod x g k j - s * prod x g k k ∨ W j * q i j < s * W k * q i k ∧ 0 < ⟪h, ![x 0, x 1, x 2] j - x 6⟫ - s * ⟪h, ![x 0, x 1, x 2] k - x 6⟫) : False := by
  have N := H.nums
  have hs := sum_le H.toCap (not_opens hN)
  obtain ⟨u, hu⟩ : ∃ u, u = (![x 0, x 1, x 2] j - x 6) - s • (![x 0, x 1, x 2] k - x 6) := ⟨_, rfl⟩
  have vu : ∀ m : ℝ³, ⟪m, u⟫ = ⟪m, ![x 0, x 1, x 2] j - x 6⟫ - s * ⟪m, ![x 0, x 1, x 2] k - x 6⟫ := fun m => by rw [hu, inner_sub_right, real_inner_smul_right]
  have self : ∀ l, ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ = W l := fun l => by rw [hW, real_inner_self_eq_norm_sq]
  have vi : ⟪![x 0, x 1, x 2] i - x 6, u⟫ = 0 := by rw [vu, hperp i j hij, hperp i k hik]; ring
  have vj : ⟪![x 0, x 1, x 2] j - x 6, u⟫ = W j := by rw [vu, hperp j k hjk, self]; ring
  have vk : ⟪![x 0, x 1, x 2] k - x 6, u⟫ = -(s * W k) := by rw [vu, hperp k j hjk.symm, self]; ring
  have a1 : ⟪![x 3, x 4, x 5] j - x 6, u⟫ = q j i * ⟪![x 0, x 1, x 2] i - x 6, u⟫ + q j j * ⟪![x 0, x 1, x 2] j - x 6, u⟫ + q j k * ⟪![x 0, x 1, x 2] k - x 6, u⟫ := (H.perm hij hjk hik).heights_eq u |>.2.1
  have a0 : ⟪![x 3, x 4, x 5] i - x 6, u⟫ = q i i * ⟪![x 0, x 1, x 2] i - x 6, u⟫ + q i j * ⟪![x 0, x 1, x 2] j - x 6, u⟫ + q i k * ⟪![x 0, x 1, x 2] k - x 6, u⟫ := (H.perm hij hjk hik).heights_eq u |>.1
  rw [vi, vj, vk] at a0 a1
  refine hN (close_view hij hjk hik H hh s0 s1 hu ?_ (fun _ => N.one hij hjk hik hs) ?_ vi.le ?_ ?_ ?_)
  · linarith [N.one hij.symm hik hjk hs, mul_pos s0 (N.pos j j)]
  · rw [vu]; exact b
  · rw [a1, vi]; linarith
  · rw [vk, vi]; linarith [mul_pos s0 (length_pos H hW k)]
  · refine C.imp (fun c => by rw [vu]; exact c) fun ⟨c1, c2⟩ => ⟨B j i hij.symm, ?_, by rw [vu]; exact c2⟩
    rw [a0, vi]; linarith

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

/-- The inequality for the lengths, without fractions. -/
theorem length_lt (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) :
    q i i * (W i + W j) < (q i i + q i j + q i k - 1) * W j ∧ W i * q i i < W j * q i j := by
  have a := (lengths_general H B (not_opens hN) (fun _ => rfl) hperp hW hij hjk hik).2
  rw [div_mul_eq_mul_div, div_lt_iff₀ (H.nums.height i), sum_three _ hij hjk hik, mul_comm (W j)] at a
  exact ⟨a, by linarith [mul_pos (length_pos H hW j) (sub_pos.2 (B i k hik))]⟩

/-- **The view along the edge from `x k` to `x j`**, or close to it. The two products with the normals may be equal. -/
theorem close_limit (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (b : prod x g i k ≤ prod x g i j)
    (hH : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ ≤ ⟪h, ![x 0, x 1, x 2] j - x 6⟫) (X : W j * q i j < W k * q i k) : False := by
  have N := H.nums
  have b0 : prod x g i j - prod x g i k = 0 → 0 < prod x g i k := fun e => (N.not_both hij hjk hik (B j i hij.symm)).elim (fun c => by linarith) id
  have h0 : ⟪h, ![x 0, x 1, x 2] j - x 6⟫ - ⟪h, ![x 0, x 1, x 2] k - x 6⟫ = 0 → 0 < ⟪h, ![x 0, x 1, x 2] k - x 6⟫ := fun e => by
    obtain ⟨k1, k2⟩ := top_values hij hjk hik H hh n
    have d1 := N.diag_lt_one hij hjk hik (sum_le H.toCap (not_opens hN)) (B j i hij.symm) (B k i hik.symm)
    rw [sub_eq_zero.1 e] at k1
    by_contra! c
    have c1 := mul_pos (N.pos i i) (sub_pos.2 k2)
    linarith [mul_nonneg (add_pos (N.pos i j) (N.pos i k)).le (neg_nonneg.2 c)]
  have E1 := soon (B := prod x g i k) ((sub_nonneg.2 b).lt_or_eq.imp id fun e => ⟨e.symm, b0 e.symm⟩)
  have E2 := soon (B := ⟪h, ![x 0, x 1, x 2] k - x 6⟫) ((sub_nonneg.2 hH).lt_or_eq.imp id fun e => ⟨e.symm, h0 e.symm⟩)
  have E3 := soon (B := -(W k * q i k)) (.inl (sub_pos.2 X))
  have E4 := soon (B := -(W k * q j k)) (.inl (sub_pos.2 (length_lt hjk hik.symm hij.symm H hN B hperp hW).2))
  have E5 := soon (A := 1) (B := -1) (.inl one_pos)
  obtain ⟨ε, ⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := (((E1.and E2).and (E3.and E4)).and (E5.and self_mem_nhdsWithin)).exists
  have a6 : 0 < ε := a6
  exact close_right hij hjk hik H hh hN B hperp hW (s := 1 - ε) (by linarith) (by linarith) (by linarith) (by linarith) (.inr ⟨by linarith, by linarith⟩)

end Order

/-! ## The statements -/

theorem _root_.MinimalityExtra.viewCloseToAnEdgeLocally : ViewCloseToAnEdgeLocally := by
  intro x q hF hq i j k hij hjk hik s v s0 s1 hv two one g0 p0 p1 p2 C
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have face : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l) := fun l => by
    fin_cases l
    exacts [H.g0, H.g1, H.g2]
  have e : ∀ a b : ℝ³, ⟪v, a - b⟫ < 0 → ⟪a - x 6, v⟫ < ⟪b - x 6, v⟫ := fun a b k => by
    rw [← sub_neg, ← inner_sub_left, sub_sub_sub_cancel_right, real_inner_comm]; exact k
  exact close_view hij hjk hik H hn s0 s1 hv two one (g0 _ (face i)) ((real_inner_comm _ _).trans_le p0) (e _ _ p1) (e _ _ p2) (C.imp (fun c => c _ (face k)) fun ⟨c1, c2, c3⟩ => ⟨c1, e _ _ c2, c3 n hn⟩)

theorem _root_.MinimalityExtra.viewCloseToAnEdgeForCoordinatesBelowOne : ViewCloseToAnEdgeForCoordinatesBelowOne := by
  intro x q W hF hq B hperp hW i j k hij hjk hik s v s0 s1 hv g0 d C
  by_contra hN
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have face : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l) := fun l => by
    fin_cases l
    exacts [H.g0, H.g1, H.g2]
  have e : ∀ m : ℝ³, ⟪m, v⟫ = ⟪m, ![x 0, x 1, x 2] j - x 6⟫ - s * ⟪m, ![x 0, x 1, x 2] k - x 6⟫ := fun m => by rw [hv, inner_sub_right, real_inner_smul_right]
  exact close_right hij hjk hik H hn hN B hperp hW s0 s1 ((g0 _ (face i)).trans_eq (e _)) d (C.imp (fun c => (c _ (face k)).trans_eq (e _)) fun ⟨c1, c2⟩ => ⟨c1, (c2 n hn).trans_eq (e _)⟩)

/-! ## A solid with a view next to an edge -/

/-- A solid for which a view with `t < 1` is needed. The lengths of the edges at the tip are 800, 1100, 500. The conditions of `TwoSignsForCoordinatesBelowOne` fail for all six orders. -/
noncomputable def exampleClose : Fin 7 → ℝ³ := ![!₂[800, 0, 0], !₂[0, 1100, 0], !₂[0, 0, 500], !₂[64, 1056, 460], !₂[768, 176, 460], !₂[544, 1012, 220], !₂[0, 0, 0]]

/-- The coordinates of `exampleClose`. -/
noncomputable def exampleCloseCoordinates : Fin 3 → Fin 3 → ℝ := ![![2 / 25, 24 / 25, 23 / 25], ![24 / 25, 4 / 25, 23 / 25], ![17 / 25, 23 / 25, 11 / 25]]

local macro "values" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleClose, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem exampleClose_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleClose s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1 / 800, 0, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, -1 / 1100, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, 0, -1 / 500], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[-11 / 800, 1 / 1100, 1 / 500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 800, -11 / 2200, 1 / 500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 800, 1 / 1100, -15 / 5500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 800, 173 / 533500, -9 / 242500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[35 / 295200, 1 / 1100, 13 / 184500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[5 / 56800, 11 / 156200, 1 / 500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[600 / 1056800, 660 / 1453100, 695 / 660500], TipPiercing.normal_of_values 1 (by values)⟩

theorem exampleClose_coordinates : Coordinates exampleClose exampleCloseCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleClose, exampleCloseCoordinates] <;> norm_num

theorem exampleClose_below : ∀ i l, i ≠ l → exampleCloseCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCloseCoordinates]; norm_num)

theorem exampleClose_perp : ∀ i j, i ≠ j → ⟪![exampleClose 0, exampleClose 1, exampleClose 2] i - exampleClose 6, ![exampleClose 0, exampleClose 1, exampleClose 2] j - exampleClose 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleClose, PiLp.inner_apply, Fin.sum_univ_three]

theorem exampleClose_lengths : ∀ l, (![640000, 1210000, 250000] : Fin 3 → ℝ) l = ‖![exampleClose 0, exampleClose 1, exampleClose 2] l - exampleClose 6‖ ^ 2 := by
  intro l
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases l <;> simp [exampleClose] <;> norm_num

/-- The product of the normal of `x 0`, `x 4`, `x 5` with the edge to `x 2` is negative. -/
theorem exampleClose_negative : ∃ m, IsOuterNormal exampleClose {0, 4, 5} m ∧ ⟪m, exampleClose 2 - exampleClose 6⟫ < 0 := by
  refine ⟨!₂[1 / 800, 173 / 533500, -9 / 242500], TipPiercing.normal_of_values 1 (by values), ?_⟩
  simp [exampleClose, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The order is `2`, `0`, `1`, and `t = 7 / 10`. For `t = 1` the product of the first normal with the view is negative. -/
theorem exampleClose_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleClose) := by
  refine viewCloseToAnEdgeForCoordinatesBelowOne _ _ _ exampleClose_faces exampleClose_coordinates exampleClose_below exampleClose_perp exampleClose_lengths 2 0 1 (by decide) (by decide) (by decide) (7 / 10) _ (by norm_num) (by norm_num) rfl
    ?_ ?_ (.inr ⟨?_, ?_⟩)
  · intro m hm
    have a := (hm 2 (by decide) 3).1 (by decide)
    have b := (hm 2 (by decide) 4).1 (by decide)
    have c := (hm 2 (by decide) 6).2 (by decide)
    simp [exampleClose, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · simp [exampleCloseCoordinates]; norm_num
  · simp [exampleCloseCoordinates]; norm_num
  · intro m hm
    have a := (hm 3 (by decide) 4).1 (by decide)
    have b := (hm 3 (by decide) 5).1 (by decide)
    have c := (hm 3 (by decide) 6).2 (by decide)
    simp [exampleClose, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith

end MinimalityExtra.Below
