module

public import MinimalityExtra.CloseView

/-!
# A view from a vertex to a point of a triangle

Proofs of `ViewFromAVertexIsLocallyRupert` and `ViewOnTwoSegmentsForCoordinatesBelowOne`. Let `T = x 6` be the tip, `B l = x l` and `A l = x (3 + l)`. For the order `0`, `1`, `2` the view is the direction from `B 2` to a point of the triangle `B 1`, `A 0`, `A 1`.

- `rising_pentagon`: unimodality for the outline `T`, `B 0`, `A 1`, `A 0`, `B 1`, from the signs of the products of the normals with the view.
- `inside_first`: a view for which all conditions are strict. Most of the signs follow from the position of the point in the triangle.
- `triangle_first`: some of the products may be zero. The view is moved a little.
- `viewFromAVertexIsLocallyRupert`, `viewOnTwoSegmentsForCoordinatesBelowOne`: the statements, for the six orders.
- `exampleView`, `exampleSecond`: two solids with a negative product of a normal and an edge at the tip, one for each segment.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The outline -/

theorem rising_pentagon_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : 0 < ⟪t 2, u⟫)
    (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : ⟪g 2, u⟫ < 0) (h0 : 0 < ⟪h, u⟫)
    (p1 : 0 < ⟪x 0 - x 6, u⟫ ∨ 0 < ⟪x 1 - x 6, u⟫) (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  obtain ⟨-, m2, -, -, -, m6, m7, -⟩ := H.sides hD u 0
  obtain ⟨-, -, -, -, -, -, -, n8⟩ := H.sides hD (-u) (-0)
  obtain ⟨-, -, -, n4⟩ := H.top_sides hD hh (-u) (-0)
  obtain ⟨-, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have s06 : Side x u 0 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl t2, .inl t1⟩
    refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    rw [e4, e6, H.nt1, H.nt2]
    refine hD.trans_eq ?_
    simp only [det3, PiLp.sub_apply]; ring
  have s34 : Side x u 0 3 4 := side_flip (n4 (.inl (by rwa [inner_neg_right, neg_pos])) (.inl (by rwa [inner_neg_right, neg_lt_zero])))
  have z : ⟪x 6 - x 6, u⟫ = 0 := by rw [sub_self, inner_zero_left]
  have q1 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 : ⟪x 6, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 1, u⟫ := p1.imp (fun p => lt_of_not_ge fun h => not_le.2 (z.trans_lt p) ((heights _ _).1 h)) fun p => lt_of_not_ge fun h => not_le.2 (z.trans_lt p) ((heights _ _).1 h)
  have inj : Function.Injective (![3, 4, 0, 6, 1] : Fin 5 → Fin 7) := by decide
  refine rim (v := 0) H.injective hu 5 (by norm_num) (![3, 4, 0, 6, 1] : Fin 5 → Fin 7) inj ?_ ?_
  · intro i; fin_cases i
    exacts [s34, m6 (.inl g0) (.inl f1), s06, m7 (.inl t2) (.inl t0), m2 (.inl g1) (.inl f0)]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k3
    | exact fun k1 k2 k3 k4 => q3.elim (fun q => not_le.2 q k1) fun q => not_le.2 q k2
    | exact fun k1 k2 k3 k4 => q3.elim (fun q => not_le.2 q k3) fun q => not_le.2 q k4

/-- **The pentagon.** The outline is `x 6`, `x 0`, `x 4`, `x 3`, `x 1`. The heights go up from `x 0` to `x 3`, and the tip `x 6` is lower than one of its neighbors. -/
theorem rising_pentagon (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t0 : ⟪t 0, u⟫ < 0) (t1 : ⟪t 1, u⟫ < 0) (t2 : 0 < ⟪t 2, u⟫)
    (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : ⟪g 2, u⟫ < 0) (h0 : 0 < ⟪h, u⟫)
    (p1 : 0 < ⟪x 0 - x 6, u⟫ ∨ 0 < ⟪x 1 - x 6, u⟫) (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (rising_pentagon_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact rising_pentagon_aux H hD hh t0 t1 t2 f0 f1 g0 g1 g2 h0 p1 p2 p3

/-! ## A view inside the triangle -/

/-- The view from `x 2` to a point inside the triangle `x 1`, `x 3`, `x 4`, or on the side from `x 1` to `x 4`, if all conditions are strict. -/
theorem inside_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) {v : ℝ³} (hv : v = a • (x 1 - x 2) + b • (x 3 - x 2) + c • (x 4 - x 2))
    (y : b * q 0 2 + c * q 1 2 < a + b + c) (g0 : 0 < ⟪g 0, v⟫) (g1 : 0 < ⟪g 1, v⟫) (h0 : 0 < ⟪h, v⟫)
    (p1 : 0 < ⟪x 0 - x 6, v⟫ ∨ 0 < ⟪x 1 - x 6, v⟫) (p2 : 0 < ⟪x 4 - x 0, v⟫) (p3 : 0 < ⟪x 3 - x 4, v⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, -⟩ := H.pos
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have d : ∀ m n : Fin 7, ⟪x m - x n, v⟫ = ⟪x m - x 6, v⟫ - ⟪x n - x 6, v⟫ := fun m n => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hv' : v = (b * q 0 0 + c * q 1 0) • (x 0 - x 6) + (a + b * q 0 1 + c * q 1 1) • (x 1 - x 6) + (b * q 0 2 + c * q 1 2 - (a + b + c)) • (x 2 - x 6) := by
    rw [hv, show x 3 - x 2 = (x 3 - x 6) - (x 2 - x 6) by abel, show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, show x 1 - x 2 = (x 1 - x 6) - (x 2 - x 6) by abel, H.a0, H.a1]; module
  rw [d] at p2 p3
  refine rising_pentagon H hh (u := v) ?_ ?_ ?_ ?_ ?_ g0 g1 ?_ h0 p1 (sub_pos.1 p2) (sub_pos.1 p3)
  · rw [hv', TipPiercing.comb, H.nt0, e1, e2]; linarith [mul_nonneg hb q00.le, mul_pos hc q10]
  · rw [hv', TipPiercing.comb, H.nt1, e3, e4]; linarith [mul_nonneg hb q01.le, mul_pos hc q11]
  · rw [hv', TipPiercing.comb, H.nt2, e5, e6]; linarith
  · rw [hv, TipPiercing.comb, inner_eq H.f0 (by decide) (by decide), inner_eq H.f0 (by decide) (by decide)]; linarith [mul_pos hc (neg_pos.2 (inner_lt H.f0 (i := 2) (j := 4) (by decide) (by decide)))]
  · rw [hv, TipPiercing.comb, inner_eq H.f1 (i := 2) (j := 4) (by decide) (by decide)]
    linarith [mul_pos ha (neg_pos.2 (inner_lt H.f1 (i := 2) (j := 1) (by decide) (by decide))), mul_nonneg hb (neg_pos.2 (inner_lt H.f1 (i := 2) (j := 3) (by decide) (by decide))).le]
  · rw [hv, TipPiercing.comb, inner_eq H.g2 (i := 2) (j := 3) (by decide) (by decide), inner_eq H.g2 (i := 2) (j := 4) (by decide) (by decide)]
    linarith [mul_pos ha (neg_pos.2 (inner_lt H.g2 (i := 2) (j := 1) (by decide) (by decide)))]

/-- A small multiple does not change the sign. -/
theorem small {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + e * b := by
  have k : Filter.Tendsto (fun e : ℝ => a + e * b) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a + 0 * b)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact k.eventually (lt_mem_nhds (by rwa [zero_mul, add_zero]))

/-- **A view from a vertex to a point of a triangle**, for the order `0`, `1`, `2`. -/
theorem triangle_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : a + b + c = 1) {v : ℝ³} (hv : v = a • (x 1 - x 2) + b • (x 3 - x 2) + c • (x 4 - x 2))
    (y : b * q 0 2 + c * q 1 2 < 1) (g0 : 0 ≤ ⟪g 0, v⟫) (h0 : 0 ≤ ⟪h, v⟫) (g1 : c = 0 ∨ 0 < ⟪g 1, v⟫)
    (p1 : 0 < ⟪x 0 - x 6, v⟫ ∨ 0 < ⟪x 1 - x 6, v⟫) (p2 : 0 < ⟪x 4 - x 0, v⟫) (p3 : 0 < ⟪x 3 - x 4, v⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have g1 : 0 < ⟪g 1, v⟫ := by
    refine g1.elim (fun c0 => ?_) id
    have c1 : ⟪g 1, x 3 - x 2⟫ = ⟪g 1, x 1 - x 2⟫ := by rw [inner_sub_right, inner_sub_right, (H.g1 1 (by decide) 3).1 (by decide)]
    have c2 : 0 < ⟪g 1, x 1 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((H.g1 1 (by decide) 2).2 (by decide))
    rw [hv, TipPiercing.comb, c1, c0]
    exact c2.trans_eq (by linear_combination ⟪g 1, x 1 - x 2⟫ * (c0 - s))
  have r1 : 0 < ⟪g 0, x 4 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((H.g0 4 (by decide) 2).2 (by decide))
  have r2 : 0 < ⟪h, x 4 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hh 4 (by decide) 2).2 (by decide))
  -- the direction of the change
  obtain ⟨d, ⟨d1, d2⟩, d0⟩ := (((small r1 ⟪g 0, x 1 - x 2⟫).and (small r2 ⟪h, x 1 - x 2⟫)).and self_mem_nhdsWithin).exists
  obtain ⟨w, hw⟩ : ∃ w, w = (x 4 - x 2) + d • (x 1 - x 2) := ⟨_, rfl⟩
  have val : ∀ m : ℝ³, ⟪m, w⟫ = ⟪m, x 4 - x 2⟫ + d * ⟪m, x 1 - x 2⟫ := fun m => by rw [hw, inner_add_right, real_inner_smul_right]
  rw [← val] at d1 d2
  have p1' : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ⟪x 0 - x 6, v⟫ + e * ⟪x 0 - x 6, w⟫ ∨ 0 < ⟪x 1 - x 6, v⟫ + e * ⟪x 1 - x 6, w⟫ :=
    p1.elim (fun p => (small p _).mono fun _ => .inl) fun p => (small p _).mono fun _ => .inr
  obtain ⟨e, ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e0⟩⟩ := (((((small g1 ⟪g 1, w⟫).and (small p2 ⟪x 4 - x 0, w⟫)).and (small p3 ⟪x 3 - x 4, w⟫)).and p1').and (small (sub_pos.2 y) (1 + d - q 1 2))).and self_mem_nhdsWithin |>.exists
  have e0 : 0 < e := e0
  have d0 : 0 < d := d0
  have val' : ∀ m : ℝ³, ⟪m, v + e • w⟫ = ⟪m, v⟫ + e * ⟪m, w⟫ := fun m => by rw [inner_add_right, real_inner_smul_right]
  refine inside_first H hh (a := a + e * d) (b := b) (c := c + e) (v := v + e • w) (by positivity) hb (by positivity) (by rw [hv, hw]; module) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [val']; exact add_pos_of_nonneg_of_pos g0 (mul_pos e0 d1)
  · rwa [val']
  · rw [val']; exact add_pos_of_nonneg_of_pos h0 (mul_pos e0 d2)
  · rwa [val', val']
  · rwa [val']
  · rwa [val']

/-! ## The statements -/

/-- The three normals in `Solid`. -/
theorem side_normal (H : Solid x q t f g) (i : Fin 3) : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (g i) := by
  fin_cases i
  exacts [H.g0, H.g1, H.g2]

theorem _root_.MinimalityExtra.viewFromAVertexIsLocallyRupert : ViewFromAVertexIsLocallyRupert := by
  intro x q hF hq i j k hij hjk hik a b c v ha hb hc s hv y g0 h0 g1 p1 p2 p3
  obtain ⟨h, hh⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  rw [← image_perm hij hjk hik]
  rw [real_inner_comm] at p2 p3
  rw [real_inner_comm, real_inner_comm (![x 0, x 1, x 2] j - x 6)] at p1
  exact triangle_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) ha hb hc s hv y (g0 _ (side_normal H i)) (h0 _ hh) (g1.imp_right fun g1 => g1 _ (side_normal H j)) p1 p2 p3

/-- The products of a view with the edges at a right-angled tip. -/
theorem right_products {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (a b c : ℝ) :
    ⟪a • (![x 0, x 1, x 2] i - x 6) + b • (![x 0, x 1, x 2] j - x 6) + c • (![x 0, x 1, x 2] k - x 6), ![x 0, x 1, x 2] j - x 6⟫ = b * ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ := by
  rw [TipPiercing.comb', hperp i j hij, hperp k j hjk.symm]; ring

theorem _root_.MinimalityExtra.viewOnTwoSegmentsForCoordinatesBelowOne : ViewOnTwoSegmentsForCoordinatesBelowOne := by
  intro x q hF hq B hperp i j k hij hjk hik l v l0 l1 C g0 p2 p3
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have N := H.nums
  have S := H.perm hij hjk hik
  have sq : 0 < ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ := real_inner_self_pos.2 fun e => (by decide : ∀ j : Fin 3, ![(0 : Fin 7), 1, 2] j ≠ 6) j (H.injective (by
    have e' : ![x 0, x 1, x 2] j = x (![0, 1, 2] j) := by fin_cases j <;> rfl
    rw [← e']; exact sub_eq_zero.1 e))
  have high : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → v = a • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + b • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + c • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) →
      0 < ⟪v, ![x 0, x 1, x 2] j - x 6⟫ := fun a b c ha hb hc s hv => by
    have a0 : ![x 3, x 4, x 5] i - x 6 = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + q i k • (![x 0, x 1, x 2] k - x 6) := S.a0
    have a1 : ![x 3, x 4, x 5] j - x 6 = q j i • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6) := S.a1
    have hv' : v = (b * q i i + c * q j i) • (![x 0, x 1, x 2] i - x 6) + (a + b * q i j + c * q j j) • (![x 0, x 1, x 2] j - x 6) + (b * q i k + c * q j k - (a + b + c)) • (![x 0, x 1, x 2] k - x 6) := by
      rw [hv, ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] j) _ (x 6), ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) _ (x 6), ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) _ (x 6), a0, a1]; module
    rw [hv', right_products hij hjk hperp]
    refine mul_pos ?_ sq
    have p := N.pos i j
    have p' := N.pos j j
    rcases ha.lt_or_eq with h | h
    · positivity
    rcases hb.lt_or_eq with h' | h'
    · positivity
    have : 0 < c := by linarith
    positivity
  have m0 := sub_nonneg.2 l1
  rcases C with ⟨hv, h0⟩ | ⟨hv, g1⟩
  · have hv : v = (1 - l) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + l • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + (0 : ℝ) • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) := by rw [hv]; module
    exact viewFromAVertexIsLocallyRupert x q hF hq i j k hij hjk hik (1 - l) l 0 v m0 l0 le_rfl (by ring) hv (by linarith [mul_le_of_le_one_left (N.pos i k).le l1, B i k hik]) g0 h0 (.inl rfl) (.inr (high _ _ _ m0 l0 le_rfl (by ring) hv)) p2 p3
  · have hv' : v = (0 : ℝ) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + (1 - l) • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + l • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) := by rw [hv]; module
    refine viewFromAVertexIsLocallyRupert x q hF hq i j k hij hjk hik 0 (1 - l) l v le_rfl m0 l0 (by ring) hv' ?_ g0 (fun n hn => ?_) (.inr g1) (.inr (high _ _ _ le_rfl m0 l0 (by ring) hv')) p2 p3
    · linarith [mul_le_mul_of_nonneg_left (le_max_left (q i k) (q j k)) m0, mul_le_mul_of_nonneg_left (le_max_right (q i k) (q j k)) l0, max_lt (B i k hik) (B j k hjk)]
    · have top : IsOuterNormal (perm x i j k) {3, 4, 5} n := top_perm hn i j k hij hjk hik
      have c1 : 0 < ⟪n, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((top 3 (by decide) 2).2 (by decide))
      have c2 : 0 < ⟪n, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((top 4 (by decide) 2).2 (by decide))
      rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      positivity

/-! ## A solid with a view on the first segment -/

/-- A solid for which a view between the ends of the first segment is needed. The lengths of the edges at the tip are 142500, 66000, 64500. The conditions of `TwoSignsForCoordinatesBelowOne`, `ViewCloseToAnEdgeForCoordinatesBelowOne` and `OppositeEdgesAtAnAcuteAngleAreLocallyRupert` fail for all six orders.`SixTestsForCoordinatesBelowOne` applies to it, with the order `0`, `1`, `2` and `r = 1 / 2`. -/
noncomputable def exampleView : Fin 7 → ℝ³ := ![!₂[142500, 0, 0], !₂[0, 66000, 0], !₂[0, 0, 64500], !₂[12540, 60896, 59426], !₂[139080, 29304, 37668], !₂[142405, 35508, 29842], !₂[0, 0, 0]]

/-- The coordinates of `exampleView`. -/
noncomputable def exampleViewCoordinates : Fin 3 → Fin 3 → ℝ := ![![132 / 1500, 1384 / 1500, 1382 / 1500], ![1464 / 1500, 666 / 1500, 876 / 1500], ![1499 / 1500, 807 / 1500, 694 / 1500]]

local macro "values" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem exampleView_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleView s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1 / 142500, 0, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, -1 / 66000, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, 0, -1 / 64500], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[-211 / 3135000, 1 / 66000, 1 / 64500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 142500, -7 / 366300, 1 / 64500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 142500, 1 / 66000, -403 / 22381500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 142500, -2009 / 1346004000, 1577 / 876942000], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[438611 / 141075712500, 1 / 66000, 10301 / 15963830625], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[65419 / 23016885000, 1883 / 2665113000, 1 / 64500], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[101011 / 30017953890, 112357 / 13903052328, 106471 / 13587073866], TipPiercing.normal_of_values 1 (by values)⟩

/-- The product of the normal of `x 0`, `x 4`, `x 5` with the edge to `x 1` is negative. -/
theorem exampleView_negative : ∃ m, IsOuterNormal exampleView {0, 4, 5} m ∧ ⟪m, exampleView 1 - exampleView 6⟫ < 0 := by
  refine ⟨!₂[1 / 142500, -2009 / 1346004000, 1577 / 876942000], TipPiercing.normal_of_values 1 (by values), ?_⟩
  simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The order is `0`, `2`, `1`, and `l = 1 / 2` on the first segment. For `l = 0` the product with the normal of `x 3`, `x 4`, `x 5` is negative, and for `l = 1` the vertex `x 3` is lower than `x 5`. -/
theorem exampleView_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleView) := by
  refine viewOnTwoSegmentsForCoordinatesBelowOne _ exampleViewCoordinates exampleView_faces (fun i => ?_) (fun i l h => ?_) (fun i j h => ?_) 0 2 1 (by decide) (by decide) (by decide) (1 / 2) _ (by norm_num) (by norm_num) (.inl ⟨rfl, fun m hm => ?_⟩) (fun m hm => ?_) ?_ ?_
  · ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleView, exampleViewCoordinates] <;> norm_num
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleViewCoordinates]; norm_num)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three]
  · have a := (hm 3 (by decide) 4).1 (by decide)
    have b := (hm 3 (by decide) 5).1 (by decide)
    have c := (hm 3 (by decide) 6).2 (by decide)
    simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · have a := (hm 0 (by decide) 4).1 (by decide)
    have b := (hm 0 (by decide) 5).1 (by decide)
    have c := (hm 0 (by decide) 6).2 (by decide)
    simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exampleView, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-! ## A solid with a view on the second segment -/

/-- A solid for which the first segment cannot be used with the order `0`, `1`, `2`. The lengths of the edges at the tip are 50, 70, 50. -/
noncomputable def exampleSecond : Fin 7 → ℝ³ := ![!₂[50, 0, 0], !₂[0, 70, 0], !₂[0, 0, 50], !₂[15, 63, 20], !₂[35, 35, 35], !₂[45, 21, 15], !₂[0, 0, 0]]

/-- The coordinates of `exampleSecond`. -/
noncomputable def exampleSecondCoordinates : Fin 3 → Fin 3 → ℝ := ![![3 / 10, 9 / 10, 4 / 10], ![7 / 10, 5 / 10, 7 / 10], ![9 / 10, 3 / 10, 3 / 10]]

local macro "values'" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem exampleSecond_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleSecond s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1 / 50, 0, 0], TipPiercing.normal_of_values 0 (by values')⟩
  · exact ⟨!₂[0, -1 / 70, 0], TipPiercing.normal_of_values 0 (by values')⟩
  · exact ⟨!₂[0, 0, -1 / 50], TipPiercing.normal_of_values 0 (by values')⟩
  · exact ⟨!₂[-1 / 50, 1 / 70, 1 / 50], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[1 / 50, -2 / 175, 1 / 50], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[1 / 50, 1 / 70, -1 / 75], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[1 / 50, -1 / 210, 1 / 75], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[1 / 54, 1 / 70, -2 / 225], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[-1 / 800, 11 / 1120, 1 / 50], TipPiercing.normal_of_values 1 (by values')⟩
  · exact ⟨!₂[1 / 60, 1 / 84, 0], TipPiercing.normal_of_values 1 (by values')⟩

/-- The order is `0`, `1`, `2`, and `l = 6 / 11` on the second segment. There the product with the normal of `x 0`, `x 4`, `x 5` is zero. On the whole first segment it is negative. -/
theorem exampleSecond_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleSecond) := by
  refine viewOnTwoSegmentsForCoordinatesBelowOne _ exampleSecondCoordinates exampleSecond_faces (fun i => ?_) (fun i l h => ?_) (fun i j h => ?_) 0 1 2 (by decide) (by decide) (by decide) (6 / 11) _ (by norm_num) (by norm_num) (.inr ⟨rfl, fun m hm => ?_⟩) (fun m hm => ?_) ?_ ?_
  · ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleSecond, exampleSecondCoordinates] <;> norm_num
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleSecondCoordinates]; norm_num)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three]
  · have a := (hm 1 (by decide) 3).1 (by decide)
    have b := (hm 1 (by decide) 5).1 (by decide)
    have c := (hm 1 (by decide) 6).2 (by decide)
    simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · have a := (hm 0 (by decide) 4).1 (by decide)
    have b := (hm 0 (by decide) 5).1 (by decide)
    have c := (hm 0 (by decide) 6).2 (by decide)
    simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  · simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exampleSecond, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.Below
