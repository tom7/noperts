module

public import MinimalityExtra.ParallelTrianglesPassages

/-!
# Solids with two parallel triangles near the family of the Septopert: Rupert or symmetric

The coefficients are in a box around those of the Septopert. The basis `a`, `b`, `c` is arbitrary.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.ParallelTriangles

variable {a b c : ℝ³} {h₀ h₁ h₂ m t : ℝ}

/-! ## Inequalities between numbers -/

/-- The gain of the turn about `c`. -/
theorem gain {x D u v y y₀ E κ : ℝ} (hD : 0 < D) (hD' : D ≤ 34 / 1000) (hx : 253 / 1000 ≤ x - D) (hE : 808 / 1000 + x ≤ E) (hv : v * (808 / 1000 + x) = 192 / 1000 + D)
    (hu : (x - D) * u = x * v - D) (hy : y * (x - D) = 616 / 1000) (hy1 : y ≤ 5 / 2) (hy0 : 1 ≤ y₀) (hyy : y₀ ≤ y) (hκ0 : 0 ≤ κ)
    (hκ : κ * E ^ 2 ≤ (1 + y₀) * (384 / 1000 - (y₀ - 1) * (34 / 1000))) : κ * D ≤ v ^ 2 - u ^ 2 := by
  have hE0 : 0 < 808 / 1000 + x := by linarith
  have hz : 0 < x - D := by linarith
  have k1 : (v - u) * (808 / 1000 + x) = D * (1 + y) := by
    refine mul_left_cancel₀ hz.ne' ?_
    linear_combination (-(808 / 1000 + x)) * hu - D * hv - D * hy
  have k2 : (v + u) * (808 / 1000 + x) = 384 / 1000 + D - y * D := by linear_combination 2 * hv - k1
  have k3 : (v ^ 2 - u ^ 2) * (808 / 1000 + x) ^ 2 = D * ((1 + y) * (384 / 1000 + D - y * D)) := by
    linear_combination (v + u) * (808 / 1000 + x) * k1 + D * (1 + y) * k2
  have k4 : (1 + y₀) * (384 / 1000 - (y₀ - 1) * (34 / 1000)) ≤ (1 + y) * (384 / 1000 + D - y * D) := by
    have p1 : (y + y₀) * D ≤ 5 * (34 / 1000) := mul_le_mul (by linarith) hD' hD.le (by norm_num)
    have p2 := mul_nonneg (sub_nonneg.2 hyy) (show 0 ≤ 384 / 1000 - (y + y₀) * D by linarith)
    have p3 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + y₀ by linarith) (sub_nonneg.2 hy0)) (sub_nonneg.2 hD')
    linarith
  have k5 : κ * (808 / 1000 + x) ^ 2 ≤ κ * E ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0.le hE 2) hκ0
  refine le_of_mul_le_mul_right ?_ (pow_pos hE0 2)
  rw [k3]
  have := mul_le_mul_of_nonneg_left (k5.trans (hκ.trans k4)) hD.le
  linarith

/-- The upper bound for the number `L`. -/
theorem upper {x D P e δ τ g R κ : ℝ} (hP : x + (253 / 1000) ≤ P) (hP' : 2 * x - D ≤ P) (hD : D ≤ 34 / 1000) (hx : 253 / 1000 ≤ x) (hx' : x ≤ 305 / 1000)
    (he : e ≤ 616 / 1000 - x) (hδ1 : δ < 1) (hδ : κ / 2 * R ≤ δ) (hR : 548 / 1000 + x ≤ R) (hR' : 801 / 1000 ≤ R) (hτ : τ ≤ 517 / 1000 * (x - 192 / 1000)) (hg : 483 / 1000 ≤ g)
    (hκ : κ = 95 / 100 ∧ x ≤ 27 / 100 ∨ κ = 84 / 100 ∧ 27 / 100 ≤ x) : e * (1 - δ) + δ * τ < P * g := by
  have hP0 : 0 < P := by linarith
  have s0 : 0 < δ := by rcases hκ with ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;> linarith
  have s1 : e * (1 - δ) ≤ (616 / 1000 - x) * (1 - δ) := mul_le_mul_of_nonneg_right he (by linarith)
  have s2 : δ * τ ≤ δ * (517 / 1000 * (x - 192 / 1000)) := mul_le_mul_of_nonneg_left hτ s0.le
  have s3 : P * (483 / 1000) ≤ P * g := mul_le_mul_of_nonneg_left hg hP0.le
  have hgap : 0 ≤ 616 / 1000 - x - 517 / 1000 * (x - 192 / 1000) := by linarith
  rcases hκ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h
  · have := mul_nonneg (show 0 ≤ δ - 38 / 100 by linarith) hgap
    linarith
  · have := mul_nonneg (show 0 ≤ δ - 34 / 100 by linarith) hgap
    linarith

/-! ## The ordered case -/

set_option maxHeartbeats 2000000 in
/-- `a` is the shortest and `b` the longest of the three vectors, and the coefficients have the opposite order. -/
theorem box_core (hdet : det3 a b c ≠ 0) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hm : 1 / 2 ≤ m)
    (l0 : 774 / 1000 ≤ h₀) (l1 : 774 / 1000 ≤ h₁) (l2 : 774 / 1000 ≤ h₂) (u0 : h₀ ≤ 808 / 1000) (u2 : h₂ ≤ 808 / 1000)
    (lz1 : 253 / 1000 ≤ h₁ - m) (uz0 : h₀ - m ≤ 305 / 1000) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀) (h10 : h₁ < h₀)
    (n02 : ‖a‖ ≤ ‖c‖) (n21 : ‖c‖ ≤ ‖b‖) (n01 : ‖a‖ < ‖b‖)
    (hS : (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2) < (h₀ - h₁) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t))
    (hK : t * (h₀ + h₁ + h₂ - m - 1) * ((‖c‖ ^ 2 + t) + (‖b‖ ^ 2 + t)) ≤ (h₂ + h₁ - m - 1) * ((‖c‖ ^ 2 + t) * (‖b‖ ^ 2 + t))) :
    IsRupert (solid a b c h₀ h₁ h₂ m) := by
  have hb0 : 0 < ‖b‖ ^ 2 := by have : 0 < ‖b‖ := (norm_nonneg a).trans_lt n01; positivity
  have ha0 : 0 < ‖a‖ ^ 2 := by have := sq_lt hdet hab; by_contra! h; linarith [sq_nonneg t, mul_nonneg (neg_nonneg.2 h) hb0.le]
  have q02 : ‖a‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n02 2
  have q21 : ‖c‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n21 2
  have q01 : ‖a‖ ^ 2 < ‖b‖ ^ 2 := pow_lt_pow_left₀ n01 (norm_nonneg _) two_ne_zero
  obtain ⟨W₀, hW₀⟩ : ∃ W, W = ‖a‖ ^ 2 + t := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W, W = ‖b‖ ^ 2 + t := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ‖c‖ ^ 2 + t := ⟨_, rfl⟩
  rw [← hW, ← hW₁] at hK
  obtain ⟨R, hR⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  rw [← hR] at hK
  have w0 : 0 < W₀ := by linarith
  have w02 : W₀ ≤ W := by linarith
  have w21 : W ≤ W₁ := by linarith
  have w01 : W₀ < W₁ := by linarith
  have w : 0 < W := by linarith
  have w1 : 0 < W₁ := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = (W₁ - W₀) / (W₁ + W₀) := ⟨_, rfl⟩
  have hds : d * (W₁ + W₀) = W₁ - W₀ := by rw [hd]; exact div_mul_cancel₀ _ (by linarith)
  have hd0 : 0 < d := by rw [hd]; exact div_pos (by linarith) (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = h₀ - h₁ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = h₀ - m := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  have D1 : D ≤ 34 / 1000 := by linarith
  have hdS : (h₀ + h₁ - m) * d < D := by
    refine lt_of_mul_lt_mul_right (a := W₁ + W₀) ?_ (by linarith)
    rw [mul_assoc, hds, hD, hW₀, hW₁]; linarith
  have d1 : d < 34 / 1000 := by linarith [mul_nonneg hd0.le (show 0 ≤ h₀ + h₁ - m - 1 by linarith)]
  have hR1 : 801 / 1000 ≤ R := by linarith
  have hR2 : 548 / 1000 + x ≤ R := by linarith
  -- the row for `c` and `b`
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = R * t / W := ⟨_, rfl⟩
  have hτW : τ * W = R * t := by rw [hτ]; exact div_mul_cancel₀ _ w.ne'
  have τ0 : 0 ≤ τ := by rw [hτ]; exact div_nonneg (mul_nonneg (by linarith) ht) w.le
  have hK1 : τ * (W + W₁) ≤ (h₂ + h₁ - m - 1) * W₁ := by
    refine le_of_mul_le_mul_left ?_ w
    linear_combination hK + (W + W₁) * hτW
  have hz2 : 0 < h₂ + h₁ - m - 1 := by linarith
  have hτ1 : τ ≤ 517 / 1000 * (h₂ + h₁ - m - 1) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < W + W₁ by linarith)
    have k1 : W₁ ≤ 517 / 1000 * (W₀ + W₁) := by linarith [mul_lt_mul_of_pos_right d1 (show 0 < W₁ + W₀ by linarith)]
    have k2 := mul_le_mul_of_nonneg_left (show W₁ ≤ 517 / 1000 * (W + W₁) by linarith) hz2.le
    linarith
  have hτ2 : τ ≤ 517 / 1000 * (x - 192 / 1000) := by linarith
  -- the turn
  obtain ⟨v, hv⟩ : ∃ v, v = (192 / 1000 + D) / (808 / 1000 + x) := ⟨_, rfl⟩
  have hv' : v * (808 / 1000 + x) = 192 / 1000 + D := by rw [hv]; exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = (x * v - D) / (x - D) := ⟨_, rfl⟩
  have hu' : (x - D) * u = x * v - D := by rw [hu]; exact mul_div_cancel₀ _ (by linarith)
  have hv0 : 0 < v := by rw [hv]; exact div_pos (by linarith) (by linarith)
  have hv1 : v < 1 := by rw [hv, div_lt_one (by linarith)]; linarith
  have huv : u < v := by
    refine lt_of_mul_lt_mul_left (a := x - D) ?_ (by linarith)
    rw [hu']; linarith [mul_pos D0 (sub_pos.2 hv1)]
  have hu0 : 0 ≤ u := by
    rw [hu]; refine div_nonneg ?_ (by linarith)
    refine le_of_mul_le_mul_right (a := 808 / 1000 + x) ?_ (by linarith)
    rw [zero_mul, sub_mul, mul_assoc, hv']; linarith
  by_cases hN : W₁ * (1 - v ^ 2) < W₀ * (1 - u ^ 2)
  · have hHτ : h₂ - t * R / W = h₂ - τ := by rw [hτ, mul_comm]
    refine isRupert_of_turn (H := h₂ - τ) (u := u) (v := v) hdet ht hab hbc hac n01.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [← hR, ← hW, hHτ]) (by linarith) hu0 huv hv1 ?_ ?_ (turn_test ht huv (by linarith) (lt_of_lt_of_le ha0 q02) (by rw [← hW₀, ← hW₁]; exact hN))
    · rw [← hx]
      have := mul_le_mul_of_nonneg_right (show h₂ - τ ≤ 808 / 1000 by linarith) hv0.le
      linarith
    · rw [← hx, show h₁ - m = x - D by linarith, hu']; linarith
  -- the chord
  · have hd2 : v ^ 2 - u ^ 2 ≤ 2 * d := by
      have k1 : (v ^ 2 - u ^ 2) * (W₁ + W₀) ≤ d * (2 - u ^ 2 - v ^ 2) * (W₁ + W₀) := by
        rw [mul_right_comm, hds]; linarith
      have k2 := le_of_mul_le_mul_right k1 (by linarith)
      linarith [mul_nonneg hd0.le (sq_nonneg u), mul_nonneg hd0.le (sq_nonneg v)]
    obtain ⟨y, hy⟩ : ∃ y, y = 616 / 1000 / (x - D) := ⟨_, rfl⟩
    have hy' : y * (x - D) = 616 / 1000 := by rw [hy]; exact div_mul_cancel₀ _ (by linarith)
    have hy1 : y ≤ 5 / 2 := by rw [hy, div_le_iff₀ (by linarith)]; linarith
    obtain ⟨κ, hκ, hκD⟩ : ∃ κ : ℝ, (κ = 95 / 100 ∧ x ≤ 27 / 100 ∨ κ = 84 / 100 ∧ 27 / 100 ≤ x) ∧ κ * D ≤ v ^ 2 - u ^ 2 := by
      rcases le_total x (27 / 100) with h | h
      · refine ⟨_, .inl ⟨rfl, h⟩, gain (y := y) (y₀ := 228 / 100) (E := 1078 / 1000) D0 D1 (by linarith) (by linarith) hv' hu' hy' hy1 (by norm_num) ?_ (by norm_num) (by norm_num)⟩
        rw [hy, le_div_iff₀ (by linarith)]; linarith
      · refine ⟨_, .inr ⟨rfl, h⟩, gain (y := y) (y₀ := 2) (E := 1113 / 1000) D0 D1 (by linarith) (by linarith) hv' hu' hy' hy1 (by norm_num) ?_ (by norm_num) (by norm_num)⟩
        rw [hy, le_div_iff₀ (by linarith)]; linarith
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = d * R / D := ⟨_, rfl⟩
    have hδD : δ * D = d * R := by rw [hδ]; exact div_mul_cancel₀ _ D0.ne'
    have hδ1 : δ < 83 / 100 := by
      refine lt_of_mul_lt_mul_right (a := D) ?_ D0.le
      rw [hδD]
      have : R ≤ 83 / 100 * (h₀ + h₁ - m) := by linarith
      linarith [mul_le_mul_of_nonneg_left this hd0.le]
    have hδ0 : κ / 2 * R ≤ δ := by
      refine le_of_mul_le_mul_right (a := D) ?_ D0
      rw [hδD]
      linarith [mul_le_mul_of_nonneg_right (hκD.trans hd2) (show 0 ≤ R by linarith)]
    obtain ⟨U, hU⟩ : ∃ U, U = (W₀ + W₁) / 4 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = U * (1 - d ^ 2) / W := ⟨_, rfl⟩
    have hgW : g * W = U * (1 - d ^ 2) := by rw [hg]; exact div_mul_cancel₀ _ w.ne'
    have hU0 : 0 < U := by linarith
    have hg1 : 483 / 1000 ≤ g := by
      refine le_of_mul_le_mul_right (a := W) ?_ w
      rw [hgW]
      have k1 : W₁ = 2 * U * (1 + d) := by rw [hU]; linarith
      have k2 : 0 < U * (1 + d) := by positivity
      linarith [mul_pos k2 (sub_pos.2 d1)]
    have hg2 : g ≤ 52 / 100 := by
      refine le_of_mul_le_mul_right (a := W) ?_ w
      rw [hgW]
      have k1 : W₀ = 2 * U * (1 - d) := by rw [hU]; linarith
      linarith [mul_pos (mul_pos hU0 (show 0 < 1 - d by linarith)) (sub_pos.2 d1)]
    have hQ : 0 < 1 + g - δ := by linarith
    obtain ⟨L, hL⟩ : ∃ L, L = (R * (1 - δ) + δ * τ) / (1 + g - δ) := ⟨_, rfl⟩
    have hLQ : L * (1 + g - δ) = R * (1 - δ) + δ * τ := by rw [hL]; exact div_mul_cancel₀ _ hQ.ne'
    have hδ00 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (mul_nonneg hd0.le (by linarith)) D0.le
    refine isRupert_of_long_chord (U := U) (d := d) (L := L) hdet hab hbc hac hm (by linarith) (by linarith) h10.le (by rw [hU, hW₀, hW₁]; ring)
      (by rw [hU]; linarith) (mul_pos hU0 hd0).ne' ?_ ?_ ?_
    · rw [← hR, ← hW, ← hD, show ‖c‖ ^ 2 = W - t by linarith]
      linear_combination D * W * hLQ - L * D * hgW + (L * W - R * W + R * t) * hδD + D * δ * hτW
    · rw [← hD, hL, lt_div_iff₀ hQ]
      linarith [mul_nonneg hδ00 τ0, mul_le_mul_of_nonneg_right D1 hQ.le, mul_le_mul_of_nonneg_right hR1 (show 0 ≤ 1 - δ by linarith)]
    · have := upper (P := h₀ + h₁ - 2 * m) (e := h₂ + m - 1) (x := x) (D := D) (by linarith) (by linarith) D1 (by linarith) (by linarith) (by linarith) (by linarith) hδ0 hR2 hR1 hτ2 hg1 hκ
      rw [hL, div_lt_iff₀ hQ, show R = h₀ + h₁ - 2 * m + (h₂ + m - 1) by linarith]
      linarith

/-! ## Together -/

theorem solid_reverse (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : solid c b a h₂ h₁ h₀ m = solid a b c h₀ h₁ h₂ m := by
  rw [solid_rotate a c b, ← solid_swap, solid_rotate, solid_rotate]

/-- **No one hill: the products are equal and not positive, and `m ≥ 1 / 2`.** -/
theorem equal_products (hdet : det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hR : 1 < h₀ + h₁ + h₂ - m) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    1 / 2 ≤ m ∧ ∃ t : ℝ, 0 ≤ t ∧ ⟪a, b⟫ = -t ∧ ⟪b, c⟫ = -t ∧ ⟪a, c⟫ = -t := by
  have M : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → Minimality.det3 a b c ≠ 0 := fun h h' => h (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith)
  have hm2 : 1 / 2 ≤ m := by by_contra! h; exact hN (isRupert_of_small hdet hm h h0 h1 h2)
  have A : ∀ {a b c : ℝ³} {h₀ h₁ h₂ : ℝ}, det3 a b c ≠ 0 → m < h₀ → m < h₁ → m < h₂ → h₀ < 1 → h₂ < 1 → ¬ IsRupert (solid a b c h₀ h₁ h₂ m) → ⟪a, b⟫ ≤ 0 := by
    intro a b c h₀ h₁ h₂ hd h0 h1 h2 h0' h2' hN
    by_contra! h
    exact hN (isLocallyRupert_of_acute (M hd) hm h0 h1 h2 h0' h2' (by linarith) h).isRupert
  have hbc := det3_rotate hdet
  have hca := det3_rotate hbc
  have N1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have N2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have a1 := A hdet h0 h1 h2 h0' h2' hN
  have a2 := A hbc h1 h2 h0 h1' h0' N1
  have a3 := A hca h2 h0 h1 h2' h1' N2
  have B : ∀ {a b c : ℝ³} {h₀ h₁ h₂ : ℝ}, det3 a b c ≠ 0 → m < h₀ → m < h₁ → m < h₂ → h₂ < 1 → ⟪a, b⟫ ≤ 0 → ¬ IsRupert (solid a b c h₀ h₁ h₂ m) →
      ⟪b, c⟫ ≤ ⟪a, c⟫ := by
    intro a b c h₀ h₁ h₂ hd h0 h1 h2 h2' hp hN
    by_contra! h
    have ha : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun h => hd (by rw [h]; simp [det3])
    refine hN (isLocallyRupert_of_not_perp (M hd) hm h0 h1 h2 h2' (by linarith) (by rw [inner_sub_right]; linarith) ?_).isRupert
    rw [inner_sub_right, real_inner_comm, real_inner_comm b c]; linarith
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm b c
  have s3 := real_inner_comm a c
  have b1 := B hdet h0 h1 h2 h2' a1 hN
  have b2 := B hbc h1 h2 h0 h0' a2 N1
  have b3 := B hca h2 h0 h1 h1' a3 N2
  exact ⟨hm2, -⟪a, b⟫, by linarith, by linarith, by linarith, by linarith⟩

/-- Without a passage by a reflection, the longer vector has the smaller coefficient. -/
theorem order_of_not_isRupert (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂)
    (h0' : h₀ < 1) (h2' : h₂ < 1) (hR : 1 < h₀ + h₁ + h₂ - m) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) (hab : ‖a‖ ≤ ‖b‖) (hne : ‖a‖ ≠ ‖b‖ ∨ h₀ ≠ h₁) :
    (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2) < (h₀ - h₁) * ‖b - a‖ ^ 2 := by
  by_contra! h
  exact hN (isRupert_of_reflection hdet hc hab hm h0 h1 h2 h0' h2' hR h hne)

set_option maxHeartbeats 2000000 in
theorem box_ordered (hdet : det3 a b c ≠ 0) (hm : 0 < m) (l0 : 774 / 1000 ≤ h₀) (l1 : 774 / 1000 ≤ h₁) (l2 : 774 / 1000 ≤ h₂)
    (u0 : h₀ ≤ 808 / 1000) (u1 : h₁ ≤ 808 / 1000) (u2 : h₂ ≤ 808 / 1000) (lz1 : 253 / 1000 ≤ h₁ - m) (uz0 : h₀ - m ≤ 305 / 1000) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀)
    (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) : (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  obtain ⟨hm2, t, ht, hab, hbc, hac⟩ := equal_products hdet hm (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hN
  have ord : ∀ {a b c : ℝ³} {h₀ h₁ h₂ : ℝ}, det3 a b c ≠ 0 → m < h₀ → m < h₁ → m < h₂ → h₀ < 1 → h₂ < 1 → 1 < h₀ + h₁ + h₂ - m → ⟪a, c⟫ = ⟪b, c⟫ → ¬ IsRupert (solid a b c h₀ h₁ h₂ m) →
      h₀ ≤ h₁ → ‖b‖ ≤ ‖a‖ := by
    intro a b c h₀ h₁ h₂ hd h0 h1 h2 h0' h2' hR hc hN h
    by_contra! hlt
    have := order_of_not_isRupert hd hc hm h0 h1 h2 h0' h2' hR hN hlt.le (.inl hlt.ne)
    have k1 : 0 < ‖b‖ ^ 2 - ‖a‖ ^ 2 := by have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero; linarith
    linarith [mul_pos (show 0 < h₀ + h₁ - m by linarith) k1, mul_nonneg (sub_nonneg.2 h) (sq_nonneg ‖b - a‖)]
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  have d1 := det3_rotate hdet
  have d2 := det3_rotate d1
  have N1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have N2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have n21 : ‖c‖ ≤ ‖b‖ := ord d1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [ba, ca]) N1 h12
  have n02 : ‖a‖ ≤ ‖c‖ := ord d2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [cb, hab]) N2 h20
  rcases (h12.trans h20).eq_or_lt with h | h
  · have hb : ‖b‖ ≤ ‖a‖ := ord hdet (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [hac, hbc]) hN h.ge
    exact ⟨⟨h.symm, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [hab, hbc], by rw [hbc, hac]⟩
  · refine absurd ?_ hN
    have hba : ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t := by rw [norm_sub_sq_real, ba]; ring
    have hS := order_of_not_isRupert hdet (by rw [hac, hbc]) hm (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hN (n02.trans n21) (.inr h.ne')
    rw [hba] at hS
    have n01 : ‖a‖ < ‖b‖ := by
      refine (n02.trans n21).lt_of_ne fun he => ?_
      have := order_of_not_isRupert (det3_swap hdet) (h₀ := h₁) (h₁ := h₀) (h₂ := h₂) (by rw [hac, hbc]) hm (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rwa [solid_swap]) he.ge (.inr h.ne)
      rw [he] at this
      linarith [mul_nonneg (sub_nonneg.2 h.le) (sq_nonneg ‖a - b‖)]
    refine box_core hdet ht hab hbc hac hm2 l0 l1 l2 u0 u2 lz1 uz0 h12 h20 h n02 n21 n01 hS ?_
    by_contra! hK
    refine hN ?_
    rw [← solid_reverse]
    have dd : Minimality.det3 c b a ≠ 0 := fun h' => hdet (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith)
    have qc := sq_nonneg ‖c‖
    have ha0 : 0 < ‖a‖ ^ 2 := by have := sq_lt hdet hab; by_contra! h; linarith [sq_nonneg t, mul_nonneg (neg_nonneg.2 h) (sq_nonneg ‖b‖)]
    have q02 : ‖a‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n02 2
    have q21 : ‖c‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n21 2
    have near : ‖b‖ ^ 2 + t ≤ 11 / 10 * (‖c‖ ^ 2 + t) := by
      have k1 : (h₀ - h₁) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t) ≤ 34 / 1000 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have k2 : 1 * (‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    refine (isLocallyRupert_of_tie dd hm (by linarith) (by linarith) (by linarith) (by linarith) ht cb ba ca rfl rfl ?_ ?_ (by linarith)).isRupert
    · linarith [mul_le_mul_of_nonneg_right (show h₂ - m ≤ 305 / 1000 by linarith) (show 0 ≤ ‖b‖ ^ 2 + t + (‖c‖ ^ 2 + t) by linarith),
        mul_le_mul_of_nonneg_right (show 801 / 1000 ≤ h₂ + h₁ + h₀ - m - 1 by linarith) (show 0 ≤ ‖b‖ ^ 2 + t by linarith)]
    · linarith [mul_le_mul_of_nonneg_right (show h₁ - m ≤ 305 / 1000 by linarith) (show 0 ≤ ‖b‖ ^ 2 + t + (‖c‖ ^ 2 + t) by linarith),
        mul_le_mul_of_nonneg_right (show 801 / 1000 ≤ h₂ + h₁ + h₀ - m - 1 by linarith) (show 0 ≤ ‖c‖ ^ 2 + t by linarith)]

set_option maxHeartbeats 2000000 in
/-- **The box.** -/
theorem box (hdet : det3 a b c ≠ 0) (l0 : 774 / 1000 ≤ h₀) (l1 : 774 / 1000 ≤ h₁) (l2 : 774 / 1000 ≤ h₂)
    (u0 : h₀ ≤ 808 / 1000) (u1 : h₁ ≤ 808 / 1000) (u2 : h₂ ≤ 808 / 1000) (lz0 : 253 / 1000 ≤ h₀ - m) (lz1 : 253 / 1000 ≤ h₁ - m) (lz2 : 253 / 1000 ≤ h₂ - m)
    (uz0 : h₀ - m ≤ 305 / 1000) (uz1 : h₁ - m ≤ 305 / 1000) (uz2 : h₂ - m ≤ 305 / 1000)
    (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) : (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  have hm : 0 < m := by linarith
  have d1 := det3_rotate hdet
  have d2 := det3_rotate d1
  have N1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have N2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm b c
  have s3 := real_inner_comm a c
  have fin : ∀ {p q r x y z : ℝ}, p = q → q = r → (p = q ∧ q = r) := fun h h' => ⟨h, h'⟩
  rcases le_total h₀ h₁ with k1 | k1 <;> rcases le_total h₁ h₂ with k2 | k2 <;> rcases le_total h₀ h₂ with k3 | k3
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered d2 hm l2 l0 l1 u2 u0 u1 lz0 uz2 k1 k2 N2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered d2 hm l2 l0 l1 u2 u0 u1 lz0 uz2 k1 k2 N2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered (det3_swap hdet) hm l1 l0 l2 u1 u0 u2 lz0 uz1 k3 k2 (by rwa [solid_swap])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered d1 hm l1 l2 l0 u1 u2 u0 lz2 uz1 k3 k1 N1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered (det3_swap d1) hm l2 l1 l0 u2 u1 u0 lz1 uz2 k1 k3 (by rwa [solid_reverse])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered hdet hm l0 l1 l2 u0 u1 u2 lz1 uz0 k2 k3 hN
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered (det3_swap d2) hm l0 l2 l1 u0 u2 u1 lz2 uz0 k2 k1 (by rwa [solid_swap, solid_rotate, solid_rotate])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := box_ordered (det3_swap d2) hm l0 l2 l1 u0 u2 u1 lz2 uz0 k2 k1 (by rwa [solid_swap, solid_rotate, solid_rotate])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end MinimalityExtra.ParallelTriangles

end
