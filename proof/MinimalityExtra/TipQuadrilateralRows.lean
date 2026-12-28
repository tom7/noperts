module

public import MinimalityExtra.AcuteBase

@[expose] public section

/-!
# Rows from quadrilaterals next to the tip

- `TipRows.strict`, `TipRows.closed`: the views `p 0 - a • p 1 - b • p 2` with `a, b ≥ 0` and a shadow with four corners, and their limits.
- `quadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert`: the same for all labelings, with the products `n` computed from `q` (`TipRows.face_products`).
- `locallyRupertForThreeQuadrilateralRowsAtTheTip`: three such rows and the two altitudes give a contradiction (`TipRows.three_rows`).
-/

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipRows

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

theorem le_zero_of_segment {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) * a + ε * b ≤ 0) : a ≤ 0 := by
  by_contra! ha
  have p : 0 < 2 * (a + |b|) := by positivity
  have e0 : 0 < a / (2 * (a + |b|)) := div_pos ha p
  have e1 : a / (2 * (a + |b|)) ≤ 1 := by rw [div_le_one p]; linarith [abs_nonneg b]
  have h' := h _ e0 e1
  have k : a / (2 * (a + |b|)) * (a + |b|) = a / 2 := by
    have : a + |b| ≠ 0 := by linarith
    field_simp
  have l := mul_le_mul_of_nonneg_left (neg_abs_le b) e0.le
  linarith

/-- The inside of the quadrilateral cell, for one orientation. -/
theorem strict_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) {w : ℝ³}
    (hw : w = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-b) • (x 2 - x 6)) (h1 : 0 < ⟪g 1, w⟫) (h2 : 0 < ⟪g 2, w⟫) :
    ⟪x 1 - x 6, w⟫ ≤ 0 ∧ ⟪x 2 - x 6, w⟫ ≤ 0 ∧ ⟪x 1 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ ∧ ⟪x 2 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨k1, -, -⟩, ⟨d0, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, -⟩ := H.pos
  obtain ⟨⟨R0, -, -⟩, -⟩ := H.excess
  have T0 : ⟪t 0, w⟫ = -1 := by rw [hw, comb, H.nt0, e1, e2]; ring
  have T1 : ⟪t 1, w⟫ = a := by rw [hw, comb, H.nt1, e3, e4]; ring
  have T2 : ⟪t 2, w⟫ = b := by rw [hw, comb, H.nt2, e5, e6]; ring
  have c1 : q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) < 1 := by
    have s := Below.sum_le H.toCap (not_opens hN)
    obtain ⟨⟨-, -, -⟩, ⟨-, p11, -⟩, -, -, p22⟩ := H.pos
    obtain ⟨⟨-, R1, R2⟩, -⟩ := H.excess
    simp only [Fin.sum_univ_three] at s
    linarith [div_pos p11 R1, div_pos p22 R2]
  have F : ⟪f 0, w⟫ < 0 := by
    have φ : ⟪f 0, x 0 - x 6⟫ < 0 := by
      rw [div_lt_one R0] at c1
      refine neg_of_mul_neg_right (a := q 0 0) ?_ p00.le
      linarith
    rw [hw, comb, H.nf0, k1]; linarith
  have w0 : w ≠ 0 := fun k => by rw [k, inner_zero_right] at T0; norm_num at T0
  obtain ⟨-, m2, m3, -, -, -, m7, m8⟩ := H.sides hD w 0
  have z : ⟪x 6 - x 6, w⟫ = 0 := by rw [sub_self, inner_zero_left]
  have e3' : x 3 - x 6 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + q 0 2 • (x 2 - x 6) := H.a0
  -- the diagonal from the tip to `x 3` is in front of the diagonal from `x 1` to `x 2`
  have front : 0 ≤ ⟪x 1 - x 6, w⟫ → ⟪x 3 - x 6, w⟫ ≤ ⟪x 1 - x 6, w⟫ → 0 ≤ ⟪x 2 - x 6, w⟫ → ⟪x 3 - x 6, w⟫ ≤ ⟪x 2 - x 6, w⟫ → False := fun t1 u1 t2 u2 => by
    have W : 0 < ⟪w, w⟫ := real_inner_self_pos.2 w0
    have v : x 3 - x 6 = (q 0 1 + q 0 0 * a) • (x 1 - x 6) + (q 0 2 + q 0 0 * b) • (x 2 - x 6) + q 0 0 • w := by
      rw [e3', hw]; module
    have e : ⟪x 3 - x 6, w⟫ = (q 0 1 + q 0 0 * a) * ⟪x 1 - x 6, w⟫ + (q 0 2 + q 0 0 * b) * ⟪x 2 - x 6, w⟫ + q 0 0 * ⟪w, w⟫ := by
      nth_rewrite 1 [v]
      simp only [inner_add_left, real_inner_smul_left]
    have S : 1 ≤ (q 0 1 + q 0 0 * a) + (q 0 2 + q 0 0 * b) := by
      rw [div_lt_one R0] at c1
      linarith only [mul_le_mul_of_nonneg_left (show 1 - a - b ≤ 1 by linarith only [a0, b0]) p00.le, c1, mul_pos p00 a0, mul_pos p00 b0]
    have M0 : 0 ≤ max 0 ⟪x 3 - x 6, w⟫ := le_max_left _ _
    have M1 : max 0 ⟪x 3 - x 6, w⟫ ≤ ⟪x 1 - x 6, w⟫ := max_le t1 u1
    have M2 : max 0 ⟪x 3 - x 6, w⟫ ≤ ⟪x 2 - x 6, w⟫ := max_le t2 u2
    linarith only [e, mul_pos p00 W, mul_le_mul_of_nonneg_left M1 (add_pos p01 (mul_pos p00 a0)).le,
      mul_le_mul_of_nonneg_left M2 (add_pos p02 (mul_pos p00 b0)).le, mul_le_mul_of_nonneg_right S M0, le_max_right 0 ⟪x 3 - x 6, w⟫]
  have key : ¬ IsLocallyRupert (Finset.univ.image x) := hN
  have P : ⟪x 1 - x 6, w⟫ ≤ ⟪x 6 - x 6, w⟫ ∧ ⟪x 2 - x 6, w⟫ ≤ ⟪x 6 - x 6, w⟫ ∧ ⟪x 1 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ ∧ ⟪x 2 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ := by
    by_contra c
    refine key (rim4 (v := 0) H.injective w0 6 1 3 2 (by decide) (m7 (.inl (by linarith only [b0, T2])) (.inl (by linarith only [T0])))
      (m2 (.inl h1) (.inl F)) (m3 (.inl h2) (.inl F)) (m8 (.inl (by linarith only [a0, T1])) (.inl (by linarith only [T0])))
      (fun u1 u2 u3 u4 => c ⟨u1, u2, u3, u4⟩) (fun u1 u2 u3 u4 => front (z ▸ u1) u2 (z ▸ u3) u4))
  rwa [z] at P

/-- The inside of the quadrilateral cell. -/
theorem strict (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) {w : ℝ³}
    (hw : w = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-b) • (x 2 - x 6)) (h1 : 0 < ⟪g 1, w⟫) (h2 : 0 < ⟪g 2, w⟫) :
    ⟪x 1 - x 6, w⟫ ≤ 0 ∧ ⟪x 2 - x 6, w⟫ ≤ 0 ∧ ⟪x 1 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ ∧ ⟪x 2 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have := strict_aux H.neg (by simp only [TipPiercing.neg_sub', det_neg]; linarith) (fun k => hN (of_neg k)) a0 b0 (w := -w)
      (by simp only [TipPiercing.neg_sub']; rw [hw]; module) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
    simpa only [TipPiercing.neg_sub', inner_neg_neg] using this
  · exact strict_aux H hD hN a0 b0 hw h1 h2

/-- The closed quadrilateral cell. -/
theorem closed (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (g1 : 0 < ⟪g 1, x 0 - x 6⟫) (g2 : 0 < ⟪g 2, x 0 - x 6⟫) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {w : ℝ³}
    (hw : w = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-b) • (x 2 - x 6)) (h1 : 0 ≤ ⟪g 1, w⟫) (h2 : 0 ≤ ⟪g 2, w⟫) :
    ⟪x 1 - x 6, w⟫ ≤ 0 ∧ ⟪x 2 - x 6, w⟫ ≤ 0 ∧ ⟪x 1 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ ∧ ⟪x 2 - x 6, w⟫ ≤ ⟪x 3 - x 6, w⟫ := by
  -- a point inside the cell
  obtain ⟨d, d0, m1, m2⟩ : ∃ d : ℝ, 0 < d ∧ d * (1 + |⟪g 1, x 2 - x 6⟫|) < ⟪g 1, x 0 - x 6⟫ ∧ d * (1 + |⟪g 2, x 1 - x 6⟫|) < ⟪g 2, x 0 - x 6⟫ := by
    have small : ∀ {c M : ℝ}, 0 < c → 0 < M → ∀ d, d ≤ c / (2 * M) → d * M < c := fun {c M} hc hM d hd => by
      rw [le_div_iff₀ (by positivity)] at hd; linarith
    have P : 0 < 1 + |⟪g 1, x 2 - x 6⟫| := by positivity
    have Q : 0 < 1 + |⟪g 2, x 1 - x 6⟫| := by positivity
    refine ⟨min (⟪g 1, x 0 - x 6⟫ / (2 * (1 + |⟪g 1, x 2 - x 6⟫|))) (⟪g 2, x 0 - x 6⟫ / (2 * (1 + |⟪g 2, x 1 - x 6⟫|))),
      lt_min (by positivity) (by positivity), small g1 P _ (min_le_left _ _), small g2 Q _ (min_le_right _ _)⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 : ℝ) • (x 0 - x 6) + (-d) • (x 1 - x 6) + (-d) • (x 2 - x 6) := ⟨_, rfl⟩
  have n11 : ⟪g 1, x 1 - x 6⟫ = 1 := H.ng1
  have n22 : ⟪g 2, x 2 - x 6⟫ = 1 := H.ng2
  have v1 : 0 < ⟪g 1, v⟫ := by
    rw [hv, comb, n11]; linarith only [m1, mul_le_mul_of_nonneg_left (le_abs_self ⟪g 1, x 2 - x 6⟫) d0.le]
  have v2 : 0 < ⟪g 2, v⟫ := by
    rw [hv, comb, n22]; linarith only [m2, mul_le_mul_of_nonneg_left (le_abs_self ⟪g 2, x 1 - x 6⟫) d0.le]
  have seg : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : ℝ³, ⟪y, (1 - ε) • w + ε • v⟫ = (1 - ε) * ⟪y, w⟫ + ε * ⟪y, v⟫ := fun ε _ _ y => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have all : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → _ := fun ε e0 e1 => by
    have e' : 0 ≤ 1 - ε := sub_nonneg.2 e1
    refine strict H hN (a := (1 - ε) * a + ε * d) (b := (1 - ε) * b + ε * d) (w := (1 - ε) • w + ε • v) ?_ ?_ ?_ ?_ ?_
    · linarith only [mul_nonneg e' a0, mul_pos e0 d0]
    · linarith only [mul_nonneg e' b0, mul_pos e0 d0]
    · rw [hw, hv]; module
    · rw [seg ε e0 e1]; linarith only [mul_nonneg e' h1, mul_pos e0 v1]
    · rw [seg ε e0 e1]; linarith only [mul_nonneg e' h2, mul_pos e0 v2]
  refine ⟨le_zero_of_segment (b := ⟪x 1 - x 6, v⟫) fun ε e0 e1 => ?_, le_zero_of_segment (b := ⟪x 2 - x 6, v⟫) fun ε e0 e1 => ?_,
    sub_nonpos.1 (le_zero_of_segment (b := ⟪x 1 - x 6, v⟫ - ⟪x 3 - x 6, v⟫) fun ε e0 e1 => ?_),
    sub_nonpos.1 (le_zero_of_segment (b := ⟪x 2 - x 6, v⟫ - ⟪x 3 - x 6, v⟫) fun ε e0 e1 => ?_)⟩
  all_goals
    have A := all ε e0 e1
    simp only [seg ε e0 e1] at A
    linarith only [A.1, A.2.1, A.2.2.1, A.2.2.2]

/-- An altitude gives a bound for a mixed product of the edges. -/
theorem mixed_bound {N k D0 D2 M01 M02 M12 : ℝ} (k0 : 0 < k) (D : 0 < D0) (E : 0 < D2) (G01 : M01 ≤ 0) (G02 : M02 ≤ 0) (G12 : M12 ≤ 0) (G : 0 < D0 * D2 - M02 ^ 2)
    (h : 0 ≤ N * (D0 * D2 - M02 ^ 2) + k * ((D2 - M02) * M01 + (D0 - M02) * M12)) : k * -M01 ≤ N * D0 := by
  have a : 0 < D2 - M02 := by linarith only [E, G02]
  have b : 0 ≤ D0 - M02 := by linarith only [D, G02]
  have l : k * -M01 * (D2 - M02) ≤ N * (D0 * D2 - M02 ^ 2) := by
    linarith only [h, mul_nonneg k0.le (mul_nonneg b (neg_nonneg.2 G12))]
  have N0 : 0 ≤ N := by
    by_contra! c
    linarith only [l, mul_neg_of_neg_of_pos c G, mul_nonneg (mul_nonneg k0.le (neg_nonneg.2 G01)) a.le]
  refine le_of_mul_le_mul_right (l.trans ?_) a
  linarith only [mul_nonneg N0 (mul_nonneg b (neg_nonneg.2 G02))]

/-- The three rows and the two bounds from the altitudes, as inequalities of numbers. -/
theorem three_rows {c q01 v q21 s h b d e z A Δ l D0 D2 M01 M02 M12 : ℝ}
    (hv : 0 < v) (h21 : 0 < q21) (h01 : 0 < q01) (b0 : 0 < b) (d0 : 0 < d) (d1 : d < 1) (z1 : z < 1) (h0 : 0 < h) (det : c * h < s * v)
    (i1 : c * b + q01 + v * e = 1) (i2 : s * b + q21 + h * e = 1) (hA : A = h / (v * d)) (hΔ : Δ = s * z - c * A) (hl : l = (1 - q21) * z - (1 - q01) * A)
    (R1 : 0 ≤ c * D0 - (1 - q01) * M01 + v * M02 - d * (c * M02 - (1 - q01) * M12 + v * D2))
    (R2 : 0 ≤ s * M02 - (1 - q21) * M12 + h * D2 - z * (s * D0 - (1 - q21) * M01 + h * M02))
    (R3 : 0 ≤ -(M02 - b * M12)) (G01 : M01 ≤ 0) (G12 : M12 ≤ 0) (D : 0 < D0)
    (A1 : q01 * -M01 ≤ (c + v - 1) * D0) (A2 : q21 * -M01 ≤ (s + h - 1) * D0)
    (hyp : max 0 (-l) * min ((c + v - 1) / q01) ((s + h - 1) / q21) < Δ) : False := by
  obtain ⟨k, hk⟩ : ∃ k, k = d⁻¹ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v⁻¹ := ⟨_, rfl⟩
  have dk : d * k = 1 := by rw [hk]; exact mul_inv_cancel₀ d0.ne'
  have vw : v * w = 1 := by rw [hw]; exact mul_inv_cancel₀ hv.ne'
  have A' : A = h * k * w := by rw [hA, hk, hw, div_eq_mul_inv, mul_inv]; ring
  have k1 : 1 < k := by rw [hk]; exact one_lt_inv_iff₀.2 ⟨d0, d1⟩
  have k0 : 0 < k := one_pos.trans k1
  have w0 : 0 < w := by rw [hw]; exact inv_pos.2 hv
  have A0 : 0 ≤ A := by rw [A']; positivity
  have P0 : 0 ≤ s - c * h * w + h * (k - z) := by
    have : c * h * w < s := by
      have := mul_lt_mul_of_pos_right det w0
      rwa [mul_assoc s, vw, mul_one] at this
    linarith only [this, mul_pos h0 (show 0 < k - z by linarith only [k1, z1])]
  have key : A * (c * D0 - (1 - q01) * M01 + v * M02 - d * (c * M02 - (1 - q01) * M12 + v * D2)) +
      (s * M02 - (1 - q21) * M12 + h * D2 - z * (s * D0 - (1 - q21) * M01 + h * M02)) + (s - c * h * w + h * (k - z)) * -(M02 - b * M12) =
      -Δ * D0 + l * M01 + b * h * (k - z) * M12 := by
    rw [hΔ, hl, A']
    linear_combination M12 * i2 - (M12 * h * w) * i1 + (-(c * h * w * M02) - D2 * h * v * w + M12 * h * w * (1 - q01)) * dk +
      (h * k * M02 - h * D2 + M12 * h * e) * vw
  have main : Δ * D0 ≤ l * M01 := by
    linarith only [key, mul_nonneg A0 R1, R2, mul_nonneg P0 R3, mul_nonneg (mul_nonneg (mul_nonneg b0.le h0.le) (show 0 ≤ k - z by linarith only [k1, z1])) (neg_nonneg.2 G12)]
  have Q : -M01 ≤ min ((c + v - 1) / q01) ((s + h - 1) / q21) * D0 := by
    rcases min_choice ((c + v - 1) / q01) ((s + h - 1) / q21) with e | e <;> rw [e, div_mul_eq_mul_div, le_div_iff₀ ‹_›]
    · linarith only [A1]
    · linarith only [A2]
  have Q0 : 0 ≤ min ((c + v - 1) / q01) ((s + h - 1) / q21) :=
    nonneg_of_mul_nonneg_left ((neg_nonneg.2 G01).trans Q) D
  have l1 : l * M01 ≤ max 0 (-l) * -M01 := by
    linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 (-l)) (neg_nonneg.2 G01)]
  have l2 := mul_le_mul_of_nonneg_left Q (le_max_left 0 (-l))
  have l3 := mul_lt_mul_of_pos_right hyp D
  linarith only [main, l1, l2, l3]

theorem two_by_two {a b c d v w : ℝ} (h : a * d < b * c) (e1 : a * v + b * w = 0) (e2 : c * v + d * w = 0) : v = 0 ∧ w = 0 := by
  have n : a * d - b * c ≠ 0 := (sub_neg.2 h).ne
  have hv : (a * d - b * c) * v = 0 := by linear_combination d * e1 - b * e2
  have hw : (a * d - b * c) * w = 0 := by linear_combination a * e2 - c * e1
  exact ⟨(mul_eq_zero.1 hv).resolve_left n, (mul_eq_zero.1 hw).resolve_left n⟩

/-- The determinants of the three pairs of rows. -/
theorem Cap.cross (H : Cap x q t f) : q 0 0 * q 1 1 < q 0 1 * q 1 0 ∧ q 0 0 * q 2 2 < q 0 2 * q 2 0 ∧ q 1 1 * q 2 2 < q 1 2 * q 2 1 := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨a, b⟩, ⟨c, d⟩, e, f'⟩ := H.excess
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  have key : ∀ {R S u v w z : ℝ}, 0 < R → 0 < S → 0 < u → 0 < z → R * u < v * S → S * w < z * R → w * u < v * z := fun {R S u v w z} r s hu hz h1 h2 => by
    rcases le_or_gt w 0 with hw | hw
    · have v0 : 0 < v := pos_of_mul_pos_left ((mul_pos r hu).trans h1) s.le
      linarith only [mul_nonpos_of_nonpos_of_nonneg hw hu.le, mul_pos v0 hz]
    refine lt_of_mul_lt_mul_right (a := R * S) ?_ (mul_pos r s).le
    have := mul_lt_mul'' h1 h2 (mul_pos r hu).le (mul_pos s hw).le
    linarith only [this]
  exact ⟨key R0 R1 p11 p10 a c, key R0 R2 p22 p20 b e, key R1 R2 p22 p21 d f'⟩

/-- The numbers `n` are the products of the normals `g` with the edges. -/
theorem face_products (H : Solid x q t f g) {n : Fin 3 → Fin 3 → ℝ} (nd : ∀ l, n l l = 1) (nq : ∀ l j, j ≠ l → ∑ m, q j m * n l m = 1) :
    ∀ l m, ⟪g l, ![x 0, x 1, x 2] m - x 6⟫ = n l m := by
  obtain ⟨C01, C02, C12⟩ := Cap.cross H.toCap
  have A01 : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
  have A02 : ⟪g 0, x 5 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
  have A10 : ⟪g 1, x 3 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  have A12 : ⟪g 1, x 5 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  have A20 : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
  have A21 : ⟪g 2, x 4 - x 6⟫ = 1 := (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
  have B0 := nq 0 1 (by decide)
  have C0 := nq 0 2 (by decide)
  have B1 := nq 1 0 (by decide)
  have C1 := nq 1 2 (by decide)
  have B2 := nq 2 0 (by decide)
  have C2 := nq 2 1 (by decide)
  simp only [Fin.sum_univ_three, nd] at B0 C0 B1 C1 B2 C2
  rw [H.a0, comb] at A10 A20
  rw [H.a1, comb] at A01 A21
  rw [H.a2, comb] at A02 A12
  rw [H.ng0] at A01 A02
  rw [H.ng1] at A10 A12
  rw [H.ng2] at A20 A21
  have V0 := two_by_two (v := ⟪g 0, x 1 - x 6⟫ - n 0 1) (w := ⟪g 0, x 2 - x 6⟫ - n 0 2) (a := q 1 1) (b := q 1 2) (c := q 2 1) (d := q 2 2) C12
    (by linear_combination A01 - B0) (by linear_combination A02 - C0)
  have V1 := two_by_two (v := ⟪g 1, x 0 - x 6⟫ - n 1 0) (w := ⟪g 1, x 2 - x 6⟫ - n 1 2) (a := q 0 0) (b := q 0 2) (c := q 2 0) (d := q 2 2) C02
    (by linear_combination A10 - B1) (by linear_combination A12 - C1)
  have V2 := two_by_two (v := ⟪g 2, x 0 - x 6⟫ - n 2 0) (w := ⟪g 2, x 1 - x 6⟫ - n 2 1) (a := q 0 0) (b := q 0 1) (c := q 1 0) (d := q 1 1) C01
    (by linear_combination A20 - B2) (by linear_combination A21 - C2)
  intro l m
  fin_cases l <;> fin_cases m
  exacts [H.ng0.trans (nd 0).symm, sub_eq_zero.1 V0.1, sub_eq_zero.1 V0.2, sub_eq_zero.1 V1.1, H.ng1.trans (nd 1).symm, sub_eq_zero.1 V1.2,
    sub_eq_zero.1 V2.1, sub_eq_zero.1 V2.2, H.ng2.trans (nd 2).symm]

theorem _root_.MinimalityExtra.quadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert : QuadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert := by
  intro x q n h hq nd nq hN i j k hij hjk hik nji nki s t w s0 t0 c1 c2 hw
  obtain ⟨t', f, g, H⟩ := exists_solid h hq
  have V := face_products H nd nq
  have V' : ∀ l m, ⟪(g ∘ ![i, j, k]) l, perm x i j k (![0, 1, 2] m) - perm x i j k 6⟫ = n (![i, j, k] l) (![i, j, k] m) := fun l m => by
    refine Eq.trans ?_ (V (![i, j, k] l) (![i, j, k] m))
    fin_cases m <;> rfl
  have hw' : w = (1 : ℝ) • (perm x i j k 0 - perm x i j k 6) + (-s) • (perm x i j k 1 - perm x i j k 6) + (-t) • (perm x i j k 2 - perm x i j k 6) := by
    change w = (1 : ℝ) • (![x 0, x 1, x 2] i - x 6) + (-s) • (![x 0, x 1, x 2] j - x 6) + (-t) • (![x 0, x 1, x 2] k - x 6)
    rw [hw]; module
  have E : ∀ l, ⟪(g ∘ ![i, j, k]) l, w⟫ = n (![i, j, k] l) i - s * n (![i, j, k] l) j - t * n (![i, j, k] l) k := fun l => by
    have a := V' l 0
    have b := V' l 1
    have c := V' l 2
    change ⟪(g ∘ ![i, j, k]) l, perm x i j k 0 - perm x i j k 6⟫ = n (![i, j, k] l) i at a
    change ⟪(g ∘ ![i, j, k]) l, perm x i j k 1 - perm x i j k 6⟫ = n (![i, j, k] l) j at b
    change ⟪(g ∘ ![i, j, k]) l, perm x i j k 2 - perm x i j k 6⟫ = n (![i, j, k] l) k at c
    rw [hw', comb, a, b, c]; ring
  have E1 : ⟪(g ∘ ![i, j, k]) 1, w⟫ = n j i - s - t * n j k := (E 1).trans (by change n j i - s * n j j - t * n j k = _; rw [nd]; ring)
  have E2 : ⟪(g ∘ ![i, j, k]) 2, w⟫ = n k i - s * n k j - t := (E 2).trans (by change n k i - s * n k j - t * n k k = _; rw [nd]; ring)
  have R := closed (H.perm hij hjk hik) (not_perm hij hjk hik hN) (by rw [show ⟪(g ∘ ![i, j, k]) 1, perm x i j k 0 - perm x i j k 6⟫ = n j i from V' 1 0]; exact nji)
    (by rw [show ⟪(g ∘ ![i, j, k]) 2, perm x i j k 0 - perm x i j k 6⟫ = n k i from V' 2 0]; exact nki) s0 t0 hw' (by rw [E1]; exact c1) (by rw [E2]; exact c2)
  exact ⟨R.1, R.2.2.1⟩

theorem _root_.MinimalityExtra.locallyRupertForThreeQuadrilateralRowsAtTheTip : LocallyRupertForThreeQuadrilateralRowsAtTheTip := by
  intro x q n h hq B nd nq i j k hij hjk hik nji nki njk nik be dg z A Δ l hz hA hΔ hl hyp
  by_contra hN
  have C := MinimalityExtra.quadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert x q n (nine_of_ten h) hq nd nq hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  obtain ⟨m, hm⟩ := h {3, 4, 5} (by decide)
  have V := face_products H nd nq
  have H' := H.perm hij hjk hik
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  simp only [e'] at C V
  have a0 : ![x 3, x 4, x 5] i - x 6 = q i i • p i + q i j • p j + q i k • p k := by rw [← e', ← e', ← e']; exact H'.a0
  have a2 : ![x 3, x 4, x 5] k - x 6 = q k i • p i + q k j • p j + q k k • p k := by rw [← e', ← e', ← e']; exact H'.a2
  have d1 : n k i < 1 := by
    have : ⟪g k, p i⟫ < 1 := by
      rw [← e']; exact (less H'.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H'.ng2
    rwa [V] at this
  have L1 : n i k < 1 := by
    have : ⟪g i, p k⟫ < 1 := by
      rw [← e']; exact (less H'.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H'.ng0
    rwa [V] at this
  have z1 : z < 1 := by rw [hz]; exact (min_le_left _ _).trans_lt L1
  have z0 : 0 ≤ z := by rw [hz]; exact le_min nik.le (div_pos njk nji).le
  have zL : z ≤ n i k := by rw [hz]; exact min_le_left _ _
  have ze : z * n j i ≤ n j k := by rw [← le_div_iff₀ nji, hz]; exact min_le_right _ _
  -- the three rows
  have R1 := (C i j k hij hjk hik nji nki 0 (n k i) _ le_rfl nki.le (by linarith only [be]) (by linarith only) rfl).2
  have R3 := (C i k j hik hjk.symm hij nki nji 0 (n j i) _ le_rfl nji.le (by linarith only [dg]) (by linarith only) rfl).1
  have R2 := (C k j i hjk.symm hij.symm hik.symm njk nik 0 z _ le_rfl z0 (by linarith only [ze]) (by linarith only [zL]) rfl).2
  -- the lengths and angles
  have G : ∀ {a b c : Fin 3}, a ≠ b → b ≠ c → a ≠ c → ⟪p a, p b⟫ ≤ 0 := fun hab hbc hac => by
    rw [← e', ← e']; exact no_acute_perm hab hbc hac H hm hN B
  have G1 : ⟪p i, p j⟫ ≤ 0 := G hij hjk hik
  have G2 : ⟪p i, p k⟫ ≤ 0 := G hik hjk.symm hij
  have G3 : ⟪p j, p k⟫ ≤ 0 := G hjk hik.symm hij.symm
  have W : ∀ a, 0 < ⟪p a, p a⟫ := fun a => by
    rw [hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases a <;> exact H.injective.ne (by decide)))
  obtain ⟨⟨q00, q01, q02⟩, -, q20, q21, q22⟩ := H'.pos
  change 0 < q i i at q00
  change 0 < q i j at q01
  change 0 < q i k at q02
  change 0 < q k j at q21
  change 0 < q k k at q22
  have det : q i i * q k k < q k i * q i k := by
    have := (Cap.cross H'.toCap).2.1
    change q i i * q k k < q i k * q k i at this
    linarith only [this]
  have gik : ⟪g k, p i⟫ = n k i := V k i
  have gki : ⟪g i, p k⟫ = n i k := V i k
  -- the two altitudes
  have T1 := altitude_any H hm hN B hp hik hjk.symm hij rfl rfl (by
    rw [gik]; linarith only [mul_nonneg (show 0 ≤ ⟪p k, p k⟫ - ⟪p i, p k⟫ by linarith only [W k, G2]) nki.le, W i, G2])
  have T2 := altitude_any H hm hN B hp hik.symm hij hjk.symm rfl rfl (by
    rw [gki, real_inner_comm (p i) (p k)]
    linarith only [mul_nonneg (show 0 ≤ ⟪p i, p i⟫ - ⟪p i, p k⟫ by linarith only [W i, G2]) nik.le, W k, G2])
  obtain ⟨Gr, T1⟩ := T1
  replace T2 := T2.2
  rw [real_inner_comm (p j) (p k)] at T1
  rw [real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at T2
  have A1 := mixed_bound (N := q i i + q i k - 1) (k := q i j) q01 (W i) (W k) G1 G2 G3 Gr
    T1
  have A2 := mixed_bound (N := q k i + q k k - 1) (k := q k j) q21 (W i) (W k) G1 G2 G3 Gr (by
    linear_combination T2)
  -- the equations for the normals
  have I1 := nq j i hij
  have I2 := nq j k hjk.symm
  rw [RightAngledTipBounds.sum_three _ hij hjk hik, nd] at I1 I2
  have e1 : ![x 3, x 4, x 5] i - x 6 - p j = q i i • p i + (q i j - 1) • p j + q i k • p k := by rw [a0]; module
  have e3 : ![x 3, x 4, x 5] k - x 6 - p j = q k i • p i + (q k j - 1) • p j + q k k • p k := by rw [a2]; module
  rw [← sub_nonneg, ← inner_sub_left, e1] at R1
  rw [← sub_nonneg, ← inner_sub_left, e3] at R2
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, zero_smul, sub_zero] at R1 R2 R3
  simp only [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at R1 R2 R3
  refine three_rows (e := n j k) (M01 := ⟪p i, p j⟫) (M02 := ⟪p i, p k⟫) (M12 := ⟪p j, p k⟫) (D0 := ⟪p i, p i⟫) (D2 := ⟪p k, p k⟫) q02 q21 q01 nji nki d1 z1 q22 det (by linarith only [I1]) (by linarith only [I2]) hA hΔ hl
    (by linarith only [R1]) (by linarith only [R2]) (by linarith only [R3]) G1 G3 (W i) A1 A2 hyp

end MinimalityExtra.TipRows
