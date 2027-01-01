module

public import MinimalityExtra.OneWrongSignNearTests

/-!
# One wrong sign for the type of the Septopert: one tilted view

Letters as in `OneWrongSignNearTests`: `P x l = x l - x 6`, `Q x a = x (3 + a) - x 6`. The view is `P x i + s • P x j`, tilted a little toward `x k`.
Its outline is `x i, x j, x (3 + i), x k, x (3 + j)` for `s < (q i j + q i k - 1) / q i i`, and `x i, x j, x k, x (3 + j)` at that end.

* `locally_of_tilted_view`: the test in the metric at a number `s` of the interval.
* `locally_of_clipped_view`: the same at the number next to the height crossing, with the product row as a hypothesis.
* `locally_of_product_row`: the test in the shape alone, `(1 - q i j) * (1 - q j i) > q i i * q j j`.
* `locally_near_side`: one wrong sign and the near side of the cap.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignNearTests

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignShapeBound OneWrongSignFourRows

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {t f g : Fin 3 → ℝ³} {i j k : Fin 3}

/-! ## The view -/

/-- The edge from `x 1` to `x 2` of the quadrilateral at the end of the interval. -/
theorem side_one_two (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u v : ℝ³} (F0 : ⟪f 0, u⟫ = 0) (F1 : 0 < ⟪f 0, v⟫)
    (T : ⟪t 0, u⟫ < 0) : Side x u v 1 2 := by
  refine ⟨f 0, t 0, {1, 2, 3}, {1, 2, 6}, H.f0, H.t0, by decide, ?_, .inr ⟨F0, F1⟩, .inl T⟩
  refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f0 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
  have d : det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 1) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
    rw [show x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) by module, (det_comb _ _ _ _ _ _).2.2, one_mul]
  have h0 : ⟪t 0, x 1 - x 6⟫ = 0 := H.tip.1.1
  rw [d, h0, H.nt0, H.nf0]
  exact mul_pos (by norm_num) hD

theorem view_pos (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {s : ℝ} (s0 : 0 < s) (zs : q 1 1 < s * (q 1 0 + q 1 2 - 1))
    (h0 : 0 < 1 + s * ⟪g 0, x 1 - x 6⟫) (h1 : 0 < ⟪g 1, x 0 - x 6⟫ + s) (h2 : 0 < ⟪g 2, x 0 - x 6⟫ + s * ⟪g 2, x 1 - x 6⟫) {u : ℝ³}
    (hu : u = (x 0 - x 6) + s • (x 1 - x 6)) (Y : ⟪x 4 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (K : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (br : s * q 0 0 < q 0 1 + q 0 2 - 1 ∧ ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ s * q 0 0 = q 0 1 + q 0 2 - 1) : Opens x := by
  have U : ∀ m : ℝ³, ⟪m, u⟫ = ⟪m, x 0 - x 6⟫ + s * ⟪m, x 1 - x 6⟫ := fun m => by rw [hu, inner_add_right, real_inner_smul_right]
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨n1, n2, n3⟩, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨q00, -, -⟩, ⟨-, q11, -⟩, -⟩ := H.pos
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := H.sides hD u (x 2 - x 6)
  have T2 : ⟪t 2, u⟫ = 0 := by rw [U, e5, e6, mul_zero, add_zero]
  have F2 : 0 < ⟪f 2, u⟫ := by rw [U, H.nf2, n3]; linarith only [s0]
  have G0 : 0 < ⟪g 0, u⟫ := by rw [U, H.ng0]; exact h0
  have G1 : 0 < ⟪g 1, u⟫ := by rw [U, H.ng1, mul_one]; exact h1
  have G2 : 0 < ⟪g 2, u⟫ := by rw [U]; exact h2
  have F1 : ⟪f 1, u⟫ < 0 := by
    rw [U, n2]
    refine neg_of_mul_neg_right (a := q 1 1) ?_ q11.le
    have e : q 1 1 * (1 + s * ⟪f 1, x 1 - x 6⟫) = q 1 1 - s * (q 1 0 + q 1 2 - 1) := by linear_combination s * d1
    rw [e]; exact sub_neg.2 zs
  have F0 : q 0 0 * ⟪f 0, u⟫ = s * q 0 0 - (q 0 1 + q 0 2 - 1) := by rw [U, H.nf0]; linear_combination d0
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at F2; exact lt_irrefl _ F2
  have s01 : Side x u (x 2 - x 6) 0 1 := m1 (.inl F2) (.inr ⟨T2, by rw [H.nt2]; norm_num⟩)
  have s24 : Side x u (x 2 - x 6) 2 4 := m5 (.inl G2) (.inl F1)
  have s40 : Side x u (x 2 - x 6) 4 0 := m6 (.inl G0) (.inl F1)
  rcases br with ⟨sr, X⟩ | sr
  · have F0' : ⟪f 0, u⟫ < 0 := neg_of_mul_neg_right (a := q 0 0) (by rw [F0]; exact sub_neg.2 sr) q00.le
    have s13 : Side x u (x 2 - x 6) 1 3 := m2 (.inl G1) (.inl F0')
    have s32 : Side x u (x 2 - x 6) 3 2 := m3 (.inl G2) (.inl F0')
    refine fun V hV => rim_of (v := x 2 - x 6) H.injective hu0 5 (by norm_num) (![3, 2, 4, 0, 1] : Fin 5 → Fin 7)
      (by decide : Function.Injective (![3, 2, 4, 0, 1] : Fin 5 → Fin 7))
      (hV.path (by decide : ∀ a : Fin 5, (![3, 2, 4, 0, 1] : Fin 5 → Fin 7) a ≠ 6)) ?_ ?_
    · intro a; fin_cases a
      exacts [s32, s24, s40, s01, s13]
    · have q1 := lt_of_not_ge fun h => not_le.2 X ((heights _ _).1 h)
      have q2 := lt_of_not_ge fun h => not_le.2 K ((heights _ _).1 h)
      have q3 := lt_of_not_ge fun h => not_le.2 Y ((heights _ _).1 h)
      intro a b c1 c2 c3
      fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl c1
      | exact absurd rfl c2
      | exact absurd rfl c3
      | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
      | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
      | exact fun k1 k2 k3 k4 => not_le.2 q2 k2
      | exact fun k1 k2 k3 k4 => not_le.2 q2 k4
      | exact fun k1 k2 k3 k4 => not_le.2 q3 k2
      | exact fun k1 k2 k3 k4 => not_le.2 q3 k4
  · have F00 : ⟪f 0, u⟫ = 0 := (mul_eq_zero.1 (F0.trans (sub_eq_zero.2 sr))).resolve_left q00.ne'
    have s12 : Side x u (x 2 - x 6) 1 2 := by
      have a : ⟪f 0, x 2 - x 6⟫ = 1 := n1
      refine side_one_two H hD F00 (by rw [a]; exact one_pos) ?_
      rw [U, H.nt0, e1, mul_zero, add_zero]; norm_num
    exact fun V hV => rim4_of (v := x 2 - x 6) H.injective hu0 0 1 2 4 (by decide) (hV.path (by decide)) s01 s12 s24 s40
      (fun _ _ h3 h4 => by linarith only [h3, h4, K]) (fun _ _ h3 h4 => by linarith only [h3, Y])

theorem view (H : Solid x q t f g) {s : ℝ} (s0 : 0 < s) (zs : q 1 1 < s * (q 1 0 + q 1 2 - 1))
    (h0 : 0 < 1 + s * ⟪g 0, x 1 - x 6⟫) (h1 : 0 < ⟪g 1, x 0 - x 6⟫ + s) (h2 : 0 < ⟪g 2, x 0 - x 6⟫ + s * ⟪g 2, x 1 - x 6⟫) {u : ℝ³}
    (hu : u = (x 0 - x 6) + s • (x 1 - x 6)) (Y : ⟪x 4 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (K : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (br : s * q 0 0 < q 0 1 + q 0 2 - 1 ∧ ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ s * q 0 0 = q 0 1 + q 0 2 - 1) : Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (view_pos H.neg (u := -u) ?_ s0 zs ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
    · simpa only [TipPiercing.neg_sub', inner_neg_neg] using h0
    · simpa only [TipPiercing.neg_sub', inner_neg_neg] using h1
    · simpa only [TipPiercing.neg_sub', inner_neg_neg] using h2
    · rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact view_pos H hD s0 zs h0 h1 h2 hu Y K br

/-! ## The shape and the tip -/

/-- The signs of the tip products, the two ends of the interval of `s`, and `A_s > 0` at the upper end. -/
theorem tip_facts (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nki : 0 ≤ ⟪G k, P x i⟫) :
    0 < q i j + q i k - 1 ∧ 0 < q j i + q j k - 1 ∧ q j j * q i i < (q i j + q i k - 1) * (q j i + q j k - 1) ∧
      -⟪P x i, P x j⟫ * (q i j + q i k - 1) < q i i * ⟪P x i, P x i⟫ := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have hs := sum_le H (not_opens hN)
  have Si : 0 < q i j + q i k - 1 := sub_pos.2 (N.one hij hjk hik hs)
  have Sj : 0 < q j i + q j k - 1 := sub_pos.2 (N.one hij.symm hik hjk hs)
  have qii := N.pos i i
  have qjj := N.pos j j
  have qij := N.pos i j
  have II : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have zr : q j j * q i i < (q i j + q i k - 1) * (q j i + q j k - 1) := by
    have Ri : 0 < q i i + q i j + q i k - 1 := by linarith only [Si, qii]
    have Rj : 0 < q j i + q j j + q j k - 1 := by linarith only [Sj, qjj]
    have c : piercingNumber q i + piercingNumber q j < 1 := by linarith only [csum, cpos k]
    unfold piercingNumber at c
    rw [sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, div_add_div _ _ Ri.ne' Rj.ne', div_lt_one (mul_pos Ri Rj)] at c
    linear_combination c
  refine ⟨Si, Sj, zr, ?_⟩
  have two : 1 ≤ q i i + q i k := by
    by_contra c
    exact hN (locallyForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below i k j hik hjk.symm hij (not_le.1 c) (G k) (S.normal k)
      (.inl nki))
  obtain ⟨T, hT⟩ : ∃ T, q i i + q i k - 1 = T * q i j := ⟨(q i i + q i k - 1) / q i j, (div_mul_cancel₀ _ qij.ne').symm⟩
  have T0 : 0 ≤ T := by
    refine nonneg_of_mul_nonneg_left ?_ qij
    rw [← hT]; linarith only [two]
  have R := rowR S hN (a := k) (b := i) (d := j) hik.symm hij hjk.symm (g := T) (.inr ⟨nki, hT⟩)
  have a0 : 0 ≤ altitudeNumber q k j T := le_max_of_le_left (div_nonneg (cpos k).le (by linarith only [csum, cpos i, cpos j, cpos k]))
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (P x j) (P x k),
    real_inner_comm (P x i) (P x k)] at R
  have aT : -⟪P x i, P x j⟫ ≤ T * ⟪P x i, P x i⟫ := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos a0 (S.acute hN j k hjk)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0 T0) (S.acute hN i k hik)
    linarith only [R, h1, h2]
  have TS : T * (q i j + q i k - 1) < q i i := by
    refine lt_of_mul_lt_mul_right (a := q i j) ?_ qij.le
    have e : q i i * q i j - T * (q i j + q i k - 1) * q i j = (1 - q i k) * (q i i + q i j + q i k - 1) := by
      linear_combination (q i j + q i k - 1) * hT
    have p : 0 < (1 - q i k) * (q i i + q i j + q i k - 1) := mul_pos (sub_pos.2 (S.below i k hik)) (by linarith only [Si, qii])
    linarith only [e, p]
  calc -⟪P x i, P x j⟫ * (q i j + q i k - 1) ≤ T * ⟪P x i, P x i⟫ * (q i j + q i k - 1) := mul_le_mul_of_nonneg_right aT Si.le
    _ = T * (q i j + q i k - 1) * ⟪P x i, P x i⟫ := by ring
    _ < q i i * ⟪P x i, P x i⟫ := mul_lt_mul_of_pos_right TS II

/-- The height of the view at `x i` is positive on the whole interval. -/
theorem height_first (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nki : 0 ≤ ⟪G k, P x i⟫) {s : ℝ} (sr : s * q i i ≤ q i j + q i k - 1) : 0 < ⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫ := by
  obtain ⟨Si, -, -, a⟩ := tip_facts S hN hij hjk hik nki
  have a0 : 0 ≤ -⟪P x i, P x j⟫ := neg_nonneg.2 (S.acute hN i j hij)
  have h1 := mul_le_mul_of_nonneg_right sr a0
  have h2 : s * -⟪P x i, P x j⟫ * q i i < ⟪P x i, P x i⟫ * q i i := by linarith only [h1, a]
  have := lt_of_mul_lt_mul_right h2 ((S.nums).pos i i).le
  linarith only [this]

/-- The view sees `x k` below `x (3 + j)`. -/
theorem below_middle (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nki : 0 ≤ ⟪G k, P x i⟫) {s : ℝ} (s0 : 0 ≤ s) (sr : s * q i i ≤ q i j + q i k - 1) :
    ⟪P x k, P x i + s • P x j⟫ < ⟪Q x j, P x i + s • P x j⟫ := by
  obtain ⟨Si, Sj, zr, a⟩ := tip_facts S hN hij hjk hik nki
  have N := S.nums
  have A0 := height_first S hN hij hjk hik nki sr
  have II : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have qii := N.pos i i
  have qji := N.pos j i
  have qjj := N.pos j j
  have yk : q j k < 1 := S.below j k hjk
  have ab : -⟪P x i, P x j⟫ * q j j < q j i * ⟪P x i, P x i⟫ := by
    refine lt_of_mul_lt_mul_right (a := q i j + q i k - 1) ?_ Si.le
    have h1 := mul_lt_mul_of_pos_left a qjj
    have h2 : q j j * q i i < (q i j + q i k - 1) * q j i :=
      zr.trans_le (mul_le_mul_of_nonneg_left (by linarith only [yk]) Si.le)
    have h3 := mul_lt_mul_of_pos_right h2 II
    linarith only [h1, h3]
  have CS := real_inner_mul_inner_self_le (P x i) (P x j)
  have B : 0 ≤ ⟪P x i, P x i⟫ * (q j i * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) + q j j * (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫))
      - (q j i * ⟪P x i, P x i⟫ + q j j * ⟪P x i, P x j⟫) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) := by
    have e : ⟪P x i, P x i⟫ * (q j i * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) + q j j * (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫))
        - (q j i * ⟪P x i, P x i⟫ + q j j * ⟪P x i, P x j⟫) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫)
        = q j j * s * (⟪P x i, P x i⟫ * ⟪P x j, P x j⟫ - ⟪P x i, P x j⟫ * ⟪P x i, P x j⟫) := by ring
    rw [e]; exact mul_nonneg (mul_nonneg qjj.le s0) (sub_nonneg.2 CS)
  have AB : 0 < q j i * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) + q j j * (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫) := by
    have p : 0 < (q j i * ⟪P x i, P x i⟫ + q j j * ⟪P x i, P x j⟫) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) :=
      mul_pos (by linarith only [ab]) A0
    exact pos_of_mul_pos_right (by linarith only [B, p]) II.le
  have F : 0 ≤ -(⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫) := by
    have h1 := S.acute hN i k hik
    have h2 := mul_nonpos_of_nonneg_of_nonpos s0 (S.acute hN j k hjk)
    linarith only [h1, h2]
  have last : 0 ≤ (1 - q j k) * -(⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫) := mul_nonneg (sub_nonneg.2 yk.le) F
  rw [Q_expand S j hij hjk hik]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (P x i) (P x j),
    real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at AB last ⊢
  linarith only [AB, last]

/-! ## The test in the metric -/

/-- **One view, in the metric.** `s` is any number of the interval `[q j j / (q j i + q j k - 1), (q i j + q i k - 1) / q i i]`, and at the
view `P x i + s • P x j` the vertex `x (3 + i)` is not above `x j` (unless `s` is the upper end) and `x (3 + j)` is below `x i`. -/
theorem locally_of_tilted_view (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {s : ℝ}
    (zs : q j j ≤ s * (q j i + q j k - 1)) (sr : s * q i i ≤ q i j + q i k - 1)
    (nki : 0 ≤ ⟪G k, P x i⟫) (gi : 0 < 1 + s * ⟪G i, P x j⟫) (gj : 0 < ⟪G j, P x i⟫ + s) (gk : 0 < ⟪G k, P x i⟫ + s * ⟪G k, P x j⟫)
    (X : s * q i i = q i j + q i k - 1 ∨ ⟪Q x i - P x j, P x i + s • P x j⟫ ≤ 0)
    (W : ⟪Q x j, P x i + s • P x j⟫ < ⟪P x i, P x i + s • P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨Si, Sj, zr, -⟩ := tip_facts S hN hij hjk hik nki
  have qii := (S.nums).pos i i
  have qjj := (S.nums).pos j j
  have s0 : 0 < s := pos_of_mul_pos_left (qjj.trans_le zs) Sj.le
  obtain ⟨t, f, H⟩ := solid_of S.faces S.coord S.normal S.one
  have H' := H.perm hij hjk hik
  have K := below_middle S hN hij hjk hik nki s0.le sr
  have done : ∀ s' : ℝ, 0 < s' → q j j < s' * (q j i + q j k - 1) → 0 < 1 + s' * ⟪G i, P x j⟫ → 0 < ⟪G j, P x i⟫ + s' →
      0 < ⟪G k, P x i⟫ + s' * ⟪G k, P x j⟫ → ⟪Q x j, P x i + s' • P x j⟫ < ⟪P x i, P x i + s' • P x j⟫ →
      ⟪P x k, P x i + s' • P x j⟫ < ⟪Q x j, P x i + s' • P x j⟫ →
      (s' * q i i < q i j + q i k - 1 ∧ ⟪Q x i, P x i + s' • P x j⟫ < ⟪P x j, P x i + s' • P x j⟫ ∨ s' * q i i = q i j + q i k - 1) → False := by
    intro s' a b c d e W' K' br
    exact hN ((opens_perm hij hjk hik (view H' (s := s') a b c d e rfl W' K' br)).self)
  rcases sr.lt_or_eq with lt | eq
  swap
  · refine done s s0 ?_ gi gj gk W K (.inr eq)
    refine lt_of_mul_lt_mul_right (a := q i i) ?_ qii.le
    have e : s * (q j i + q j k - 1) * q i i = (q i j + q i k - 1) * (q j i + q j k - 1) := by rw [← eq]; ring
    rwa [e]
  have X' : ⟪Q x i - P x j, P x i + s • P x j⟫ ≤ 0 := X.resolve_left lt.ne
  have p : ⟪Q x i - P x j, P x j⟫ < 0 := by
    have JJ : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
    have a := mul_nonpos_of_nonneg_of_nonpos qii.le (S.acute hN i j hij)
    have b := mul_nonpos_of_nonneg_of_nonpos ((S.nums).pos i k).le ((real_inner_comm _ _).trans_le (S.acute hN j k hjk))
    have c := mul_pos (sub_pos.2 (S.below i j hij)) JJ
    rw [Q_expand S i hij hjk hik]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    linarith only [a, b, c]
  -- all conditions are open, so `s` can be increased a little
  have at' : ∀ (v : ℝ³) (e : ℝ), ⟪v, P x i + (s + e) • P x j⟫ = ⟪v, P x i + s • P x j⟫ + e * ⟪v, P x j⟫ := by
    intro v e
    simp only [inner_add_right, real_inner_smul_right]; ring
  have E1 := soon (A := ⟪P x i, P x i + s • P x j⟫ - ⟪Q x j, P x i + s • P x j⟫) (B := ⟪P x i, P x j⟫ - ⟪Q x j, P x j⟫) (.inl (sub_pos.2 W))
  have E2 := soon (A := ⟪Q x j, P x i + s • P x j⟫ - ⟪P x k, P x i + s • P x j⟫) (B := ⟪Q x j, P x j⟫ - ⟪P x k, P x j⟫) (.inl (sub_pos.2 K))
  have E3 := soon (A := 1 + s * ⟪G i, P x j⟫) (B := ⟪G i, P x j⟫) (.inl gi)
  have E4 := soon (A := ⟪G k, P x i⟫ + s * ⟪G k, P x j⟫) (B := ⟪G k, P x j⟫) (.inl gk)
  have E5 := soon (A := q i j + q i k - 1 - s * q i i) (B := -q i i) (.inl (sub_pos.2 lt))
  obtain ⟨e, h1, h2, h3, h4, h5, e0⟩ := (E1.and (E2.and (E3.and (E4.and (E5.and self_mem_nhdsWithin))))).exists
  replace e0 : 0 < e := e0
  have zs' : q j j < (s + e) * (q j i + q j k - 1) := by
    have := mul_pos e0 Sj
    linarith only [zs, this]
  refine done (s + e) (by linarith only [s0, e0]) zs' (by linarith only [h3]) (by linarith only [gj, e0]) (by linarith only [h4])
    (by rw [at', at']; linarith only [h1]) (by rw [at', at']; linarith only [h2]) (.inl ⟨by linarith only [h5], ?_⟩)
  rw [← sub_neg, ← inner_sub_left, at']
  have := mul_neg_of_pos_of_neg e0 p
  linarith only [X', this]

/-- The number next to the height crossing of `x (3 + i)` and `x j`, clipped to the interval. -/
noncomputable def clipped (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  max (q j j / (q j i + q j k - 1))
    (min (⟪Q x i - P x j, P x i⟫ / -⟪Q x i - P x j, P x j⟫) ((q i j + q i k - 1) / q i i))

/-- The clipped number is in the interval, `x (3 + i)` is not below `x j` there unless the number is the lower end, and the face at `x i`
is visible. The product row (`0 ≤ (P i - Q k) · (Q i - P j)`) is used only for the last part. -/
theorem clipped_good (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nki : 0 ≤ ⟪G k, P x i⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) :
    q j j ≤ clipped x q i j k * (q j i + q j k - 1) ∧ clipped x q i j k * q i i ≤ q i j + q i k - 1 ∧
      (clipped x q i j k * q i i = q i j + q i k - 1 ∨ ⟪Q x i - P x j, P x i + clipped x q i j k • P x j⟫ ≤ 0) ∧
      (⟪Q x i - P x j, P x i + clipped x q i j k • P x j⟫ < 0 → clipped x q i j k * (q j i + q j k - 1) = q j j) ∧
      0 < 1 + clipped x q i j k * ⟪G i, P x j⟫ := by
  obtain ⟨Si, Sj, zr, a⟩ := tip_facts S hN hij hjk hik nki
  have N := S.nums
  have qii := N.pos i i
  have qjj := N.pos j j
  have xj : q i j < 1 := S.below i j hij
  have IJ := S.acute hN i j hij
  have IK := S.acute hN i k hik
  have JK := S.acute hN j k hjk
  have II : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have JJ : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
  -- `p` is positive
  have p0 : 0 < -⟪Q x i - P x j, P x j⟫ := by
    have a := mul_nonpos_of_nonneg_of_nonpos qii.le IJ
    have b := mul_nonpos_of_nonneg_of_nonpos (N.pos i k).le ((real_inner_comm _ _).trans_le JK)
    have c := mul_pos (sub_pos.2 xj) JJ
    rw [Q_expand S i hij hjk hik]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    linarith only [a, b, c]
  have U : ∀ s : ℝ, ⟪Q x i - P x j, P x i + s • P x j⟫ = ⟪Q x i - P x j, P x i⟫ - s * -⟪Q x i - P x j, P x j⟫ := by
    intro s; rw [inner_add_right, real_inner_smul_right]; ring
  obtain ⟨p, hp⟩ : ∃ p, p = -⟪Q x i - P x j, P x j⟫ := ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = ⟪Q x i - P x j, P x i⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = q j j / (q j i + q j k - 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (q i j + q i k - 1) / q i i := ⟨_, rfl⟩
  have zS : z * (q j i + q j k - 1) = q j j := by rw [hz, div_mul_cancel₀ _ Sj.ne']
  have rq : r * q i i = q i j + q i k - 1 := by rw [hr, div_mul_cancel₀ _ qii.ne']
  have z0 : 0 < z := hz ▸ div_pos qjj Sj
  have zr' : z ≤ r := by
    rw [hz, hr, div_le_div_iff₀ Sj qii]
    exact zr.le
  have e : clipped x q i j k = max z (min (i0 / p) r) := by rw [hz, hi0, hr, hp]; rfl
  obtain ⟨s, hs⟩ : ∃ s, s = clipped x q i j k := ⟨_, rfl⟩
  rw [← hs]
  rw [← hs] at e
  have zs : z ≤ s := e ▸ le_max_left _ _
  have sr : s ≤ r := e ▸ max_le zr' (min_le_right _ _)
  have s0 : 0 < s := z0.trans_le zs
  rw [← hp] at p0
  have above : z < s → s * p ≤ i0 := by
    intro h
    have : s ≤ i0 / p := by
      rcases max_choice z (min (i0 / p) r) with m | m
      · exact absurd (e.trans m) h.ne'
      · exact (e.trans m).le.trans (min_le_left _ _)
    exact (le_div_iff₀ p0).1 this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← zS]; exact mul_le_mul_of_nonneg_right zs Sj.le
  · rw [← rq]; exact mul_le_mul_of_nonneg_right sr qii.le
  · rcases sr.lt_or_eq with h | h
    swap
    · exact .inl (by rw [h, rq])
    refine .inr ?_
    rw [U, ← hp, ← hi0, sub_nonpos]
    refine (div_le_iff₀ p0).1 ?_
    have m : min (i0 / p) r ≤ s := e ▸ le_max_right _ _
    rcases min_choice (i0 / p) r with c | c
    · exact c ▸ m
    · exact absurd (c ▸ m) (not_le.2 h)
  · intro h
    rw [U, ← hp, ← hi0, sub_neg] at h
    rcases zs.lt_or_eq with c | c
    · exact absurd (above c) (not_le.2 h)
    · rw [← c, zS]
  -- the guard
  rcases zs.lt_or_eq with c | c
  swap
  · rw [← c]
    have face := N.face i j hij
    rw [sum_three' _ hij hjk hik, N.diag] at face
    have nik : ⟪G i, P x k⟫ < 1 := N.below i k hik
    have h1 := mul_lt_mul_of_pos_left nik (N.pos j k)
    have h2 : 0 < (q j i + q j k - 1) + q j j * ⟪G i, P x j⟫ := by
      change q j i * 1 + q j j * ⟪G i, P x j⟫ + q j k * ⟪G i, P x k⟫ = 1 at face
      linarith only [face, h1]
    have h3 := mul_pos z0 h2
    have e2 : z * ((q j i + q j k - 1) + q j j * ⟪G i, P x j⟫) = q j j * (1 + z * ⟪G i, P x j⟫) := by linear_combination zS
    exact pos_of_mul_pos_right (e2 ▸ h3) qjj.le
  rcases le_or_gt 0 ⟪G i, P x j⟫ with n | n
  · have := mul_nonneg s0.le n
    linarith only [this]
  have spi := above c
  have i00 : 0 < i0 := (mul_pos s0 p0).trans_le spi
  -- `x k` is at least as high as `x i` above `x j`
  have kap : i0 ≤ ⟪Q x i - P x j, P x k⟫ := by
    have PV := rowPV S hN (a := i) (b := j) (d := k) hij hjk hik
    obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
      piercing S hN hij hjk hik
    have Ri : 0 < q i i + q i j + q i k - 1 := by linarith only [Si, qii]
    have al : piercingNumber q i * (q i i + q i j + q i k - 1) = q i i := by
      unfold piercingNumber
      rw [sum_three' _ hij hjk hik, div_mul_cancel₀ _ Ri.ne']
    obtain ⟨be, hbe⟩ : ∃ be, be = piercingNumber q j := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = piercingNumber q i := ⟨_, rfl⟩
    rw [← hc1] at al
    rw [← hbe, ← hc1] at PV
    have be0 : 0 < be := hbe ▸ cpos j
    have C0 : 0 < 1 - c1 - be := by
      have := cpos k
      rw [hbe, hc1]; linarith only [csum, this]
    have xk : 0 < q i k := N.pos i k
    have m0 : 0 < 1 - q i j := sub_pos.2 xj
    have Lam : 0 < q i k * be + (1 - q i j) * (1 - c1 - be) := add_pos (mul_pos xk be0) (mul_pos m0 C0)
    obtain ⟨rho, hrho⟩ : ∃ rho, rho = q i i / (q i j + q i k - 1) := ⟨_, rfl⟩
    have rhoS : rho * (q i j + q i k - 1) = q i i := by rw [hrho, div_mul_cancel₀ _ Si.ne']
    have key : q i k * c1 - q i i * (1 - c1 - be) = rho * (q i k * be + (1 - q i j) * (1 - c1 - be)) := by
      refine mul_left_cancel₀ Si.ne' ?_
      linear_combination q i k * al - (q i k * be + (1 - q i j) * (1 - c1 - be)) * rhoS
    have ab : -⟪P x i, P x j⟫ < rho * ⟪P x i, P x i⟫ := by
      refine lt_of_mul_lt_mul_right (a := q i j + q i k - 1) ?_ Si.le
      have e : rho * ⟪P x i, P x i⟫ * (q i j + q i k - 1) = q i i * ⟪P x i, P x i⟫ := by linear_combination ⟪P x i, P x i⟫ * rhoS
      rw [e]; exact a
    have T : (1 - c1 - be) * (⟪Q x i - P x j, P x k⟫ - ⟪Q x i - P x j, P x i⟫)
        = q i k * ⟪P x k - P x i, c1 • P x i + be • P x j + (1 - c1 - be) • P x k⟫
          + (q i k * be + (1 - q i j) * (1 - c1 - be)) * (rho * ⟪P x i, P x i⟫ + ⟪P x i, P x j⟫ - ⟪P x j, P x k⟫)
          + rho * (q i k * be + (1 - q i j) * (1 - c1 - be)) * -⟪P x i, P x k⟫ := by
      rw [Q_expand S i hij hjk hik]
      simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
      linear_combination (⟪P x i, P x i⟫ - ⟪P x i, P x k⟫) * key
    have rho0 : 0 < rho := hrho ▸ div_pos qii Si
    have h1 := mul_nonneg xk.le PV
    have h2 : 0 ≤ (q i k * be + (1 - q i j) * (1 - c1 - be)) * (rho * ⟪P x i, P x i⟫ + ⟪P x i, P x j⟫ - ⟪P x j, P x k⟫) :=
      mul_nonneg Lam.le (by linarith only [ab, JK])
    have h3 : 0 ≤ rho * (q i k * be + (1 - q i j) * (1 - c1 - be)) * -⟪P x i, P x k⟫ :=
      mul_nonneg (mul_nonneg rho0.le Lam.le) (neg_nonneg.2 IK)
    have := nonneg_of_mul_nonneg_right (T ▸ add_nonneg (add_nonneg h1 h2) h3) C0
    rw [hi0]; exact sub_nonneg.1 this
  have face := N.face i k hik
  rw [sum_three' _ hij hjk hik, N.diag] at face
  change q k i * 1 + q k j * ⟪G i, P x j⟫ + q k k * ⟪G i, P x k⟫ = 1 at face
  have nik : ⟪G i, P x k⟫ < 1 := N.below i k hik
  have h1 := mul_lt_mul_of_pos_left nik (N.pos k k)
  have h2 : q k j * -⟪G i, P x j⟫ < q k i + q k k - 1 := by linarith only [face, h1]
  have N0' : 0 ≤ (1 - q k i) * i0 + q k j * p - q k k * ⟪Q x i - P x j, P x k⟫ := by
    have e2 : ⟪P x i - Q x k, Q x i - P x j⟫ = (1 - q k i) * i0 + q k j * p - q k k * ⟪Q x i - P x j, P x k⟫ := by
      rw [real_inner_comm, Q_expand S k hij hjk hik, hi0, hp]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
      ring
    exact e2 ▸ N0
  have h3 := mul_le_mul_of_nonneg_left kap (N.pos k k).le
  have h4 : (q k i + q k k - 1) * i0 ≤ q k j * p := by linarith only [N0', h3]
  have h5 := mul_lt_mul_of_pos_right h2 i00
  have h6 : -⟪G i, P x j⟫ * i0 < p := lt_of_mul_lt_mul_left (by linarith only [h4, h5]) (N.pos k j).le
  have h7 : s * -⟪G i, P x j⟫ * p < 1 * p := by
    have := mul_le_mul_of_nonneg_left spi (neg_nonneg.2 n.le)
    linarith only [this, h6]
  have := lt_of_mul_lt_mul_right h7 p0.le
  linarith only [this]

/-- **The metric test next to the height crossing.** With the product row, the view at `clipped x q i j k` is a test. -/
theorem locally_of_clipped_view (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nji : 0 ≤ ⟪G j, P x i⟫) (nki : 0 ≤ ⟪G k, P x i⟫) (nkj : 0 < ⟪G k, P x j⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫)
    (W : ⟪Q x j, P x i + clipped x q i j k • P x j⟫ < ⟪P x i, P x i + clipped x q i j k • P x j⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨zs, sr, X, -, gi⟩ := clipped_good S hN hij hjk hik nki N0
  obtain ⟨-, Sj, -, -⟩ := tip_facts S hN hij hjk hik nki
  have s0 : 0 < clipped x q i j k := pos_of_mul_pos_left (((S.nums).pos j j).trans_le zs) Sj.le
  exact hN (locally_of_tilted_view S hij hjk hik zs sr nki gi (by linarith only [nji, s0])
    (add_pos_of_nonneg_of_pos nki (mul_pos s0 nkj)) X W)

/-- **One view, in the shape.** The product row and `(1 - q i j) * (1 - q j i) > q i i * q j j`. -/
theorem locally_of_product_row (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nji : 0 ≤ ⟪G j, P x i⟫) (nki : 0 ≤ ⟪G k, P x i⟫) (nkj : 0 < ⟪G k, P x j⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫)
    (shape : q i i * q j j < (1 - q i j) * (1 - q j i)) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  refine hN (locally_of_clipped_view S hij hjk hik nji nki nkj N0 ?_)
  obtain ⟨zs, sr, -, low, -⟩ := clipped_good S hN hij hjk hik nki N0
  obtain ⟨Si, Sj, -, -⟩ := tip_facts S hN hij hjk hik nki
  have N := S.nums
  have qii := N.pos i i
  have qjj := N.pos j j
  have qik := N.pos i k
  have qjk := N.pos j k
  have xj : q i j < 1 := S.below i j hij
  have A0 := height_first S hN hij hjk hik nki sr
  obtain ⟨s, hs⟩ : ∃ s, s = clipped x q i j k := ⟨_, rfl⟩
  rw [← hs] at zs sr low A0 ⊢
  have s0 : 0 < s := pos_of_mul_pos_left (qjj.trans_le zs) Sj.le
  have F : 0 ≤ -(⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫) := by
    have h1 := S.acute hN i k hik
    have h2 := mul_nonpos_of_nonneg_of_nonpos s0.le (S.acute hN j k hjk)
    linarith only [h1, h2]
  rcases le_or_gt 0 ⟪Q x i - P x j, P x i + s • P x j⟫ with X | X
  · -- `x (3 + i)` is not below `x j`
    have m : 0 < 1 - q i j := sub_pos.2 xj
    have p1 : 0 < ((1 - q i j) * (1 - q j i) - q i i * q j j) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) :=
      mul_pos (sub_pos.2 shape) A0
    have p2 : 0 ≤ (q j j * q i k + (1 - q i j) * q j k) * -(⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫) :=
      mul_nonneg (add_nonneg (mul_nonneg qjj.le qik.le) (mul_nonneg m.le qjk.le)) F
    have p3 := mul_nonneg qjj.le X
    rw [Q_expand S j hij hjk hik]
    rw [Q_expand S i hij hjk hik] at p3
    simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at p1 p2 p3 ⊢
    refine sub_pos.1 (pos_of_mul_pos_right (a := 1 - q i j) ?_ m.le)
    linarith only [p1, p2, p3]
  -- the lower end
  have sz := low X
  have two : 1 ≤ q i i + q i j := by
    by_contra c
    exact hN (locallyForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below i j k hij hjk hik (not_le.1 c) (G j) (S.normal j)
      (.inl nji))
  have Y : q j i + q j j < 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 - q i j ≤ q i i by linarith only [two]) qjj.le
    have : (1 - q i j) * q j j < (1 - q i j) * (1 - q j i) := h.trans_lt shape
    have := lt_of_mul_lt_mul_left this (sub_pos.2 xj).le
    linarith only [this]
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have PV := rowPV S hN (a := j) (b := k) (d := i) hjk hik.symm hij.symm
  have Rj : 0 < q j i + q j j + q j k - 1 := by linarith only [Sj, qjj]
  have Rk := N.height k
  have pierce := N.pierce k j hjk.symm
  have be : piercingNumber q j * (q j i + q j j + q j k - 1) = q j j := by
    unfold piercingNumber
    rw [sum_three' _ hij hjk hik, div_mul_cancel₀ _ Rj.ne']
  have ga' : piercingNumber q k * (∑ m, q k m - 1) = q k k := by
    unfold piercingNumber
    rw [div_mul_cancel₀ _ Rk.ne']
  obtain ⟨cj, hcj⟩ : ∃ c, c = piercingNumber q j := ⟨_, rfl⟩
  obtain ⟨ck, hck⟩ : ∃ c, c = piercingNumber q k := ⟨_, rfl⟩
  rw [← hcj] at be
  rw [← hck] at ga'
  rw [← hcj, ← hck] at PV
  have cj0 : 0 < cj := hcj ▸ cpos j
  have ck0 : 0 < ck := hck ▸ cpos k
  have cj1 : 0 < 1 - cj := by
    have := cpos i
    have := cpos k
    rw [hcj]; linarith only [csum, cpos i, cpos k]
  have zc : s * (1 - cj) = cj := by
    refine mul_right_cancel₀ Sj.ne' ?_
    linear_combination (1 - cj) * sz - be
  have gk : ck * (q j i + q j j + q j k - 1) < q j k := by
    refine lt_of_mul_lt_mul_right (a := ∑ m, q k m - 1) ?_ Rk.le
    rw [sum_three' (fun m => q j m) hij hjk hik] at pierce
    have e : ck * (q j i + q j j + q j k - 1) * (∑ m, q k m - 1) = q k k * (q j i + q j j + q j k - 1) := by
      linear_combination (q j i + q j j + q j k - 1) * ga'
    rw [e]; exact pierce
  have last : 0 ≤ q j k * cj - q j j * ck := by
    refine nonneg_of_mul_nonneg_left (b := q j i + q j j + q j k - 1) ?_ Rj
    have e : (q j k * cj - q j j * ck) * (q j i + q j j + q j k - 1) = q j j * (q j k - ck * (q j i + q j j + q j k - 1)) := by
      linear_combination q j k * be
    rw [e]; exact mul_nonneg qjj.le (sub_nonneg.2 gk.le)
  -- `B ≤ A + ck d / (1 - cj)`
  have IJ := S.acute hN i j hij
  have IK := S.acute hN i k hik
  have JK := S.acute hN j k hjk
  have II : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have BA : 0 ≤ (1 - cj) * ((⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) - (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫))
      + ck * -⟪P x j, P x k⟫ := by
    have e : (1 - cj) * ((⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) - (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫))
        + ck * -⟪P x j, P x k⟫
        = ⟪P x i - P x j, cj • P x j + ck • P x k + (1 - cj - ck) • P x i⟫
          + ck * (⟪P x i, P x i⟫ + -⟪P x i, P x j⟫ + -⟪P x i, P x k⟫) := by
      simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_comm (P x i) (P x j)]
      linear_combination (⟪P x i, P x j⟫ - ⟪P x j, P x j⟫) * zc
    rw [e]
    exact add_nonneg PV (mul_nonneg ck0.le (by linarith only [II, IJ, IK]))
  have p1 : 0 < (1 - q j i - q j j) * (1 - cj) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) :=
    mul_pos (mul_pos (by linarith only [Y]) cj1) A0
  have p2 : 0 ≤ q j k * (1 - cj) * -⟪P x i, P x k⟫ := mul_nonneg (mul_nonneg qjk.le cj1.le) (neg_nonneg.2 IK)
  have p3 := mul_nonneg last (neg_nonneg.2 JK)
  have p4 := mul_nonneg qjj.le BA
  have p5 : 0 < (1 - cj) * ((1 - q j i) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) - q j j * (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫)
      - q j k * (⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫)) := by
    have e : (1 - cj) * ((1 - q j i) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) - q j j * (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫)
        - q j k * (⟪P x i, P x k⟫ + s * ⟪P x j, P x k⟫))
        = (1 - q j i - q j j) * (1 - cj) * (⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) + q j k * (1 - cj) * -⟪P x i, P x k⟫
          + (q j k * cj - q j j * ck) * -⟪P x j, P x k⟫
          + q j j * ((1 - cj) * ((⟪P x i, P x i⟫ + s * ⟪P x i, P x j⟫) - (⟪P x i, P x j⟫ + s * ⟪P x j, P x j⟫))
            + ck * -⟪P x j, P x k⟫) := by
      linear_combination (-q j k * ⟪P x j, P x k⟫) * zc
    rw [e]; linarith only [p1, p2, p3, p4]
  have p6 := pos_of_mul_pos_right p5 cj1.le
  rw [Q_expand S j hij hjk hik]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at p6 ⊢
  linarith only [p6]

/-- **One wrong sign, near side.** `n i j ≤ 0`, the other five signs positive, `x j` not above `x k` for the normal `h` of the face
`x 3`, `x 4`, `x 5`, and `(1 - q i j) * (1 - q j i) > q i i * q j j`. -/
theorem locally_near_side (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nij : ⟪G i, P x j⟫ ≤ 0) (nik : 0 < ⟪G i, P x k⟫) (nji : 0 < ⟪G j, P x i⟫) (njk : 0 < ⟪G j, P x k⟫) (nki : 0 < ⟪G k, P x i⟫)
    (nkj : 0 < ⟪G k, P x j⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫)
    (shape : q i i * q j j < (1 - q i j) * (1 - q j i)) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  exact hN (locally_of_product_row S hij hjk hik nji.le nki.le nkj
    (rowN S hN hij hjk hik nij nik nji njk nki nkj hh near) shape)

/-! ## Examples -/

private noncomputable def shapeExq : Fin 3 → Fin 3 → ℝ := ![![1/5, 4/5, 9/10], ![1/2, 1/10, 9/10], ![9/10, 4/5, 3/5]]

private noncomputable def shapeEx : Fin 7 → ℝ³ := ![!₂[2, 0, 0], !₂[0, 2, 0], !₂[0, 0, 1], !₂[2/5, 8/5, 9/10], !₂[1, 1/5, 9/10], !₂[9/5, 8/5, 3/5], !₂[0, 0, 0]]

private noncomputable def shapeExG : Fin 3 → ℝ³ := ![!₂[1/2, -7/44, 13/22], !₂[1/23, 1/2, 14/69], !₂[7/76, 3/76, 1]]

set_option maxHeartbeats 2000000 in
-- seventy vertex-face comparisons
private theorem shapeEx_normals : Normals shapeEx shapeExq shapeExG where
  faces := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[-7/4, 1/2, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1/2, -2, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1/2, 1/2, -7/6], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1/2, -7/44, 13/22], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1/23, 1/2, 14/69], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[7/76, 3/76, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[7/37, 3/37, 98/111], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
  coord a := by
    ext l
    fin_cases a <;> fin_cases l <;> norm_num [Q, P, shapeEx, shapeExq, Fin.sum_univ_three]
  below a b h := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [shapeExq]
  normal l := by
    intro a ha b
    fin_cases l <;> fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, shapeExG, PiLp.inner_apply, Fin.sum_univ_three]
  one l := by
    fin_cases l <;> norm_num [P, shapeEx, shapeExG, PiLp.inner_apply, Fin.sum_univ_three]

example : IsLocallyRupert (Finset.univ.image shapeEx) := by
  have hh : IsOuterNormal shapeEx {3, 4, 5} !₂[7/37, 3/37, 98/111] := by
    intro a ha b
    fin_cases ha <;> fin_cases b <;> norm_num [shapeEx, PiLp.inner_apply, Fin.sum_univ_three]
  refine locally_near_side (i := 0) (j := 1) (k := 2) shapeEx_normals (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ hh ?_
    (by norm_num [shapeExq])
  all_goals norm_num [P, shapeEx, shapeExG, PiLp.inner_apply, Fin.sum_univ_three]

private noncomputable def metricExq : Fin 3 → Fin 3 → ℝ := ![![1/5, 9/10, 7/20], ![4/5, 2/5, 3/5], ![17/20, 3/10, 7/20]]

private noncomputable def metricEx : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1/4, 0], !₂[0, 0, 1/4], !₂[1/5, 9/40, 7/80], !₂[4/5, 1/10, 3/20], !₂[17/20, 3/40, 7/80], !₂[0, 0, 0]]

private noncomputable def metricExG : Fin 3 → ℝ³ := ![!₂[1, 2, 0], !₂[12/13, 4, -88/91], !₂[5/32, 11/4, 4]]

set_option maxHeartbeats 2000000 in
-- seventy vertex-face comparisons
private theorem metricEx_normals : Normals metricEx metricExq metricExG where
  faces := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[-5/4, 4, 4], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, -4, 4], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, 4, -12/7], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, 2, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[12/13, 4, -88/91], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[5/32, 11/4, 4], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[75/82, 325/82, -35/41], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [metricEx, PiLp.inner_apply, Fin.sum_univ_three]
  coord a := by
    ext l
    fin_cases a <;> fin_cases l <;> norm_num [Q, P, metricEx, metricExq, Fin.sum_univ_three]
  below a b h := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [metricExq]
  normal l := by
    intro a ha b
    fin_cases l <;> fin_cases ha <;> fin_cases b <;> norm_num [metricEx, metricExG, PiLp.inner_apply, Fin.sum_univ_three]
  one l := by
    fin_cases l <;> norm_num [P, metricEx, metricExG, PiLp.inner_apply, Fin.sum_univ_three]

/-- The shape test does not apply here, the test in the metric does, at the upper end `s = 5/4`. -/
example : IsLocallyRupert (Finset.univ.image metricEx) ∧
    (1 - metricExq 0 1) * (1 - metricExq 1 0) < metricExq 0 0 * metricExq 1 1 := by
  refine ⟨?_, by norm_num [metricExq]⟩
  refine locally_of_tilted_view (i := 0) (j := 1) (k := 2) (s := 5/4) metricEx_normals (by decide) (by decide) (by decide)
    (by norm_num [metricExq]) (by norm_num [metricExq]) ?_ ?_ ?_ ?_ (.inl (by norm_num [metricExq])) ?_
  all_goals norm_num [P, Q, metricEx, metricExG, PiLp.inner_apply, Fin.sum_univ_three]

end OneWrongSignNearTests

theorem oneTiltedViewAtATipLocally : OneTiltedViewAtATipLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    s zs sr nki gi gj gk X W
  exact OneWrongSignNearTests.locally_of_tilted_view ⟨hf, hc, hb, hn, h1⟩ hij hjk hik zs sr nki gi gj gk X W

theorem clippedTiltedViewLocally : ClippedTiltedViewLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik s
    nji nki nkj N0 W
  exact OneWrongSignNearTests.locally_of_clipped_view ⟨hf, hc, hb, hn, h1⟩ hij hjk hik nji nki nkj N0 W

theorem tiltedViewWithProductRowLocally : TiltedViewWithProductRowLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    nji nki nkj N0 shape
  exact OneWrongSignNearTests.locally_of_product_row ⟨hf, hc, hb, hn, h1⟩ hij hjk hik nji nki nkj N0 shape

theorem oneWrongSignNearSideOfCapLocally : OneWrongSignNearSideOfCapLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    h nij nik nji njk nki nkj hh near shape
  exact OneWrongSignNearTests.locally_near_side ⟨hf, hc, hb, hn, h1⟩ hij hjk hik nij nik nji njk nki nkj hh near shape

end MinimalityExtra
