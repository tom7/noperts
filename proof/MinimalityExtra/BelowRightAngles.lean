module

public import MinimalityExtra.Below
public import MinimalityExtra.TipLengths

/-!
# A right-angled tip, if the coordinates are below one

The statements about the type of the Septopert that suppose `q i l < 1` for `i ≠ l` instead of positive products of the outer normals with the edges at the tip. The facts about the numbers are in `MinimalityExtra.Below`.

- `two_of_products`, `viewThroughTwoPiercingPointsForCoordinatesBelowOne`, `piercingNumbersAndLengthsForCoordinatesBelowOne`: the view through two piercing points. Only two products with the direction of the view are used.
- `fourth_pos`, `corners`, `altitude_first`, `altitudesForCoordinatesBelowOne`: the view next to an altitude. The outline has five or six corners.
- `inside`, `six_first`, `oneTestForCoordinatesBelowOne`, `sixTestsForCoordinatesBelowOne`: the six tests.
- `old_view`, `old_lengths`, `old_tests`: the statements for positive products follow.
- `exampleBelow`: a solid with a negative product to which all this applies.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open ThreefoldEdge (comb)
open RightAngledTipBounds
open TipPiercing hiding comb

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## Two piercing points -/

/-- The view along the point `U` with the coordinates `1 - a - b`, `a`, `b`, where `a` and `b` are the piercing numbers of `x 4` and `x 5`. The only products of the normals `g` that matter are the two with `U`. -/
theorem two_of_products_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {a b : ℝ} (ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1) (hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2)
    (hs : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1)) (g1 : 0 < ⟪g 1, comb (edges x) ![1 - a - b, a, b]⟫) (g2 : 0 < ⟪g 2, comb (edges x) ![1 - a - b, a, b]⟫)
    (h : ⟪x 0 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ < ⟪x 1 - x 6, comb (edges x) ![1 - a - b, a, b]⟫) : Opens x := by
  obtain ⟨U, hU⟩ : ∃ U, U = comb (edges x) ![1 - a - b, a, b] := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = comb (edges x) ![2, -1, -1] := ⟨_, rfl⟩
  rw [← hU] at h g1 g2
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨⟨R0, R1, R2⟩, ⟨x01, x02⟩, -⟩ := H.excess
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; exact p11) R1.le
  have b0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; exact p22) R2.le
  have uu : 0 < ⟪U, U⟫ := by
    refine real_inner_self_pos.2 fun k => ?_
    rw [k, inner_zero_right] at g1; exact lt_irrefl _ g1
  obtain ⟨m1, m2, m3, m4, -⟩ := H.sides hD U V
  have f0 : ⟪f 0, U⟫ < 0 ∨ ⟪f 0, U⟫ = 0 ∧ ⟪f 0, V⟫ < 0 := by
    have k : ⟪f 0, U⟫ ≤ 0 := by
      refine nonpos_of_mul_nonpos_right (a := q 0 0) ?_ p00
      rw [hU, inner_comb, H.nf0, h1']; linarith [congrArg (· * (1 - a - b)) d0]
    refine k.lt_or_eq.imp id fun k => ⟨k, ?_⟩
    rw [hV, inner_comb, H.nf0, h1']; linarith
  have f1 : ⟪f 1, U⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : q 1 1 * ⟪f 1, U⟫ = 0)).resolve_left p11.ne'
    rw [hU, inner_comb, H.nf1, h2']; linear_combination a * d1 - ha
  have f2 : ⟪f 2, U⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : q 2 2 * ⟪f 2, U⟫ = 0)).resolve_left p22.ne'
    rw [hU, inner_comb, H.nf2, h3']; linear_combination b * d2 - hb
  refine fun S hS => rim4_of (u := U) (v := V) H.injective (fun k => by rw [k, inner_zero_left] at uu; exact lt_irrefl _ uu) 0 1 3 2 (by decide) (hS.path (by decide)) (m1 (.inr ⟨f2, ?_⟩) (.inl ?_)) (m2 (.inl g1) f0)
    (m3 (.inl g2) f0) (m4 (.inr ⟨f1, ?_⟩) (.inl ?_)) (fun k _ _ _ => absurd h k.not_gt) ?_
  · rw [hV, inner_comb, H.nf2, h3']; linarith
  · rw [hU, inner_comb, H.nt2, e5, e6]; linarith
  · rw [hV, inner_comb, H.nf1, h2']; linarith
  · rw [hU, inner_comb, H.nt1, e3, e4]; linarith
  · -- the diagonal from `x 0` to `x 3` is in front of the diagonal from `x 1` to `x 2`
    intro k1 k2 k3 k4
    have e : ⟪U, U⟫ = (1 - a - b) * ⟪x 0 - x 6, U⟫ + a * ⟪x 1 - x 6, U⟫ + b * ⟪x 2 - x 6, U⟫ := by
      nth_rewrite 1 [hU]; exact comb_inner _ _ _ _
    have c3 : ⟪x 3 - x 6, U⟫ = q 0 0 * ⟪x 0 - x 6, U⟫ + q 0 1 * ⟪x 1 - x 6, U⟫ + q 0 2 * ⟪x 2 - x 6, U⟫ := by rw [H.a0, comb']
    have g1 : 0 < q 0 1 - (q 0 0 + q 0 1 + q 0 2 - 1) * a := by
      refine (mul_pos_iff_of_pos_left R1).1 ?_
      linarith [congrArg (· * (q 0 0 + q 0 1 + q 0 2 - 1)) ha]
    have g2 : 0 < q 0 2 - (q 0 0 + q 0 1 + q 0 2 - 1) * b := by
      refine (mul_pos_iff_of_pos_left R2).1 ?_
      linarith [congrArg (· * (q 0 0 + q 0 1 + q 0 2 - 1)) hb]
    have r := mul_pos R0 uu
    rw [e] at r
    generalize ⟪x 0 - x 6, U⟫ = I at *
    generalize ⟪x 1 - x 6, U⟫ = J at *
    generalize ⟪x 2 - x 6, U⟫ = Z at *
    generalize ⟪x 3 - x 6, U⟫ = Y at *
    have hs' := sub_nonneg.2 hs
    rcases le_total J Z with c | c
    · linarith [mul_nonneg hs' (sub_nonneg.2 k1), mul_nonneg g2.le (sub_nonneg.2 c)]
    · linarith [mul_nonneg hs' (sub_nonneg.2 k3), mul_nonneg g1.le (sub_nonneg.2 c)]

/-- **Two piercing numbers.** This contains `RightAngledTipBounds.two`. -/
theorem two_of_products (H : Solid x q t f g) (hN : ¬ Opens x) {a b : ℝ} (ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1) (hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2)
    (g1 : 0 < ⟪g 1, comb (edges x) ![1 - a - b, a, b]⟫) (g2 : 0 < ⟪g 2, comb (edges x) ![1 - a - b, a, b]⟫) :
    ⟪x 1 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ ≤ ⟪x 0 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ := by
  by_contra! h
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  have hs : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1) := by
    have k := H.sum_le' hN
    rw [(div_eq_iff R1.ne').2 ha.symm, (div_eq_iff R2.ne').2 hb.symm] at k
    rw [← div_le_iff₀ R0]; linarith
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have e : comb (edges fun i => -x i) ![1 - a - b, a, b] = -comb (edges x) ![1 - a - b, a, b] := by
      have : ∀ l, edges (fun i => -x i) l = -edges x l := fun l => by fin_cases l <;> exact TipPiercing.neg_sub' _
      simp only [comb, this]; module
    refine hN (Opens.of_neg (two_of_products_aux H.neg ?_ ha hb hs ?_ ?_ ?_))
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    · simpa only [e, inner_neg_neg] using g1
    · simpa only [e, inner_neg_neg] using g2
    · simpa only [e, TipPiercing.neg_sub', inner_neg_neg] using h
  · exact hN (two_of_products_aux H hD ha hb hs g1 g2 h)

theorem two_first (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ Opens x) {a b : ℝ} (ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1) (hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2) :
    ⟪x 1 - x 6, a • (x 1 - x 6) + b • (x 2 - x 6) + (1 - a - b) • (x 0 - x 6)⟫ ≤ ⟪x 0 - x 6, a • (x 1 - x 6) + b • (x 2 - x 6) + (1 - a - b) • (x 0 - x 6)⟫ := by
  have N := H.nums
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  obtain ⟨-, ⟨-, p11, -⟩, -, -, p22⟩ := H.pos
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; exact p11) R1.le
  have b0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; exact p22) R2.le
  have hs : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1) := by
    have k := H.sum_le' hN
    rw [(div_eq_iff R1.ne').2 ha.symm, (div_eq_iff R2.ne').2 hb.symm] at k
    rw [← div_le_iff₀ R0]; linarith
  have k1 : 0 < a + (1 - a - b) * ⟪g 1, x 0 - x 6⟫ + b * ⟪g 1, x 2 - x 6⟫ :=
    N.side_pos (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (B 0 1 (by decide)) (B 2 1 (by decide)) a0.le (by linarith) (by linarith)
  have k2 : 0 < b + (1 - b - a) * ⟪g 2, x 0 - x 6⟫ + a * ⟪g 2, x 1 - x 6⟫ :=
    N.side_pos (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (B 0 2 (by decide)) (B 1 2 (by decide)) b0.le (by linarith) (by linarith)
  have := two_of_products H hN ha hb (by rw [inner_comb, H.ng1]; linarith) (by rw [inner_comb, H.ng2]; linarith)
  rw [inner_comb, inner_comb] at this
  rw [TipPiercing.comb, TipPiercing.comb]
  linarith

theorem two_general (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ Opens x) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {c : Fin 3 → ℝ} (hc : ∀ i, c i = q i i / (∑ j, q i j - 1)) :
    ⟪![x 0, x 1, x 2] i - x 6, c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6)⟫ ≤
      ⟪![x 0, x 1, x 2] k - x 6, c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6)⟫ := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l m, l ≠ m → ![i, j, k] l ≠ ![i, j, k] m := by decide
  have R := H.nums.height
  refine two_first (H.perm hik.symm hij hjk.symm) (fun l m h => B _ _ (inj k i j hik.symm hij hjk.symm l m h)) (fun h => hN (opens_perm hik.symm hij hjk.symm h)) (a := c i) (b := c j) ?_ ?_
  · change c i * (q i k + q i i + q i j - 1) = q i i
    rw [hc, ← sum_three _ hik.symm hij hjk.symm]; exact div_mul_cancel₀ _ (R i).ne'
  · change c j * (q j k + q j i + q j j - 1) = q j j
    rw [hc, ← sum_three _ hik.symm hij hjk.symm]; exact div_mul_cancel₀ _ (R j).ne'

theorem _root_.MinimalityExtra.viewThroughTwoPiercingPointsForCoordinatesBelowOne : ViewThroughTwoPiercingPointsForCoordinatesBelowOne := by
  intro x q R c h hq hR hc B hN i j k hij hjk hik u hu
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  subst hu
  exact two_general H B (not_opens hN) hij hjk hik fun i => by rw [hc, hR]

/-- The piercing numbers are positive, and their sum is at most one. -/
theorem piercing (H : Solid x q t f g) (hN : ¬ Opens x) {c : Fin 3 → ℝ} (hc : ∀ i, c i = q i i / (∑ j, q i j - 1)) : (∀ i, 0 < c i) ∧ ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c i + c j + c k ≤ 1 := by
  refine ⟨fun i => by rw [hc]; exact div_pos (H.nums.pos i i) (H.nums.height i), fun i j k hij hjk hik => ?_⟩
  have := sum_le H.toCap hN
  simp only [← hc] at this
  rwa [sum_three _ hij hjk hik] at this

theorem length_pos (H : Solid x q t f g) {W : Fin 3 → ℝ} (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (l : Fin 3) : 0 < W l := by
  rw [hW]
  refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
  fin_cases l <;> exact H.injective.ne (by decide)

theorem lengths_general (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ Opens x) {c W : Fin 3 → ℝ} (hc : ∀ i, c i = q i i / (∑ j, q i j - 1))
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    W i * c i ≤ W k * (1 - c i - c j) ∧ c i * (W i + W j) < W j := by
  have a := two_general H B hN hij hjk hik hc
  have b := two_general H B hN hik hjk.symm hij hc
  simp only [TipPiercing.comb, real_inner_self_eq_norm_sq, ← hW] at a b
  rw [hperp i j hij, hperp i k hik, hperp k i hik.symm, hperp k j hjk.symm] at a
  rw [hperp i j hij, hperp i k hik, hperp j i hij.symm, hperp j k hjk] at b
  exact ⟨by linarith, by linarith [mul_pos (length_pos H hW j) ((piercing H hN hc).1 k)]⟩

theorem _root_.MinimalityExtra.piercingNumbersAndLengthsForCoordinatesBelowOne : PiercingNumbersAndLengthsForCoordinatesBelowOne := by
  intro x q R c W h hq hR hc B hperp hW hN i j k hij hjk hik
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  exact lengths_general H B (not_opens hN) (fun i => by rw [hc, hR]) hperp hW hij hjk hik

/-- The statement for positive products. -/
theorem old_view : ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert := by
  intro x q R c h hq hR hc hp
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  exact viewThroughTwoPiercingPointsForCoordinatesBelowOne x q R c h hq hR hc fun i l _ => (TipLengths.all_coordinates H (H.positive hp) i l).2

/-- The statement for positive products. -/
theorem old_lengths : PiercingNumbersAndLengthsAtARightAngledTip := by
  intro x q R c W h hq hR hc hp
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  exact piercingNumbersAndLengthsForCoordinatesBelowOne x q R c W h hq hR hc fun i l _ => (TipLengths.all_coordinates H (H.positive hp) i l).2

/-! ## The view next to an altitude -/

/-- **Four faces at a vertex.** `A₀` is on four planes, with the normals `F`, `G₁`, `G₂`, `K` in the order `F`, `G₁`, `K`, `G₂` around the vertex. If the products of `u` with `G₁` and `G₂` are positive and the one with `F` is negative, then the one with the
opposite normal `K` is positive. The points `A₁`, `A₂` and `s` are the other ends of three of the four edges. -/
theorem fourth_pos {A₀ A₁ A₂ F G₁ G₂ K s u : ℝ³} {η : ℝ} (hη : 0 < η) (f0 : ⟪F, A₀⟫ = 1) (f1 : ⟪F, A₁⟫ < 1) (f2 : ⟪F, A₂⟫ < 1) (g0 : ⟪G₁, A₀⟫ = 1) (g1 : ⟪G₁, A₁⟫ < 1) (g2 : ⟪G₁, A₂⟫ = 1)
    (k0 : ⟪G₂, A₀⟫ = 1) (k1 : ⟪G₂, A₁⟫ = 1) (k2 : ⟪G₂, A₂⟫ < 1) (h0 : ⟪K, A₀⟫ = η) (h1 : ⟪K, A₁⟫ = η) (h2 : ⟪K, A₂⟫ = η) (sF : ⟪F, s⟫ = 1) (s1 : ⟪G₁, s⟫ < 1) (s2 : ⟪G₂, s⟫ = 1) (sK : ⟪K, s⟫ < η)
    (uF : ⟪F, u⟫ < 0) (u1 : 0 < ⟪G₁, u⟫) (u2 : 0 < ⟪G₂, u⟫) : 0 < ⟪K, u⟫ := by
  have a := sub_pos.2 g1
  have b := sub_pos.2 k2
  have p := sub_pos.2 f1
  have r := sub_pos.2 f2
  have D : det3 A₀ A₁ A₂ ≠ 0 := fun h => by
    have := gram G₁ G₂ K A₀ A₁ A₂
    rw [h, g0, g2, k0, k1, h0, h1, h2] at this
    linarith [mul_pos hη (mul_pos a b)]
  -- a linear relation between the four normals
  have key : ∀ v : ℝ³, η * (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫) * ⟪F, v⟫ = η * (1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) * ⟪G₁, v⟫ + η * (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) * ⟪G₂, v⟫ -
      ((1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) + (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) - (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫)) * ⟪K, v⟫ := fun v => by
    have c := cramer A₀ A₁ A₂ v
    have e : ∀ m : ℝ³, det3 A₀ A₁ A₂ * ⟪m, v⟫ = det3 v A₁ A₂ * ⟪m, A₀⟫ + det3 A₀ v A₂ * ⟪m, A₁⟫ + det3 A₀ A₁ v * ⟪m, A₂⟫ := fun m => by
      rw [← real_inner_smul_right, c, TipPiercing.comb]
    have eF := e F
    have e1 := e G₁
    have e2 := e G₂
    have eK := e K
    rw [f0] at eF
    rw [g0, g2] at e1
    rw [k0, k1] at e2
    rw [h0, h1, h2] at eK
    refine mul_left_cancel₀ D ?_
    linear_combination η * (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫) * eF - η * (1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) * e1 - η * (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) * e2 +
      ((1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) + (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) - (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫)) * eK
  have ks := key s
  have ku := key u
  rw [sF, s2] at ks
  generalize (1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) + (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) - (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫) = γ at *
  have m1 := mul_pos (mul_pos hη p) b
  have m2 := mul_pos (mul_pos hη r) a
  have m3 := mul_pos (mul_pos hη a) b
  have hγ : γ = (1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) + (1 - ⟪F, A₂⟫) * (1 - ⟪G₁, A₁⟫) - (1 - ⟪G₁, A₁⟫) * (1 - ⟪G₂, A₂⟫) := by
    refine mul_left_cancel₀ hη.ne' ?_
    have := key A₀
    rw [f0, g0, k0, h0] at this
    linarith
  have g : 0 < γ * (η - ⟪K, s⟫) := by
    have : γ * (η - ⟪K, s⟫) = η * (1 - ⟪F, A₁⟫) * (1 - ⟪G₂, A₂⟫) * (1 - ⟪G₁, s⟫) := by linear_combination η * hγ - ks
    rw [this]; exact mul_pos m1 (sub_pos.2 s1)
  have g' := pos_of_mul_pos_left g (sub_pos.2 sK).le
  refine pos_of_mul_pos_right (a := γ) ?_ g'.le
  linarith [mul_pos m1 u1, mul_pos m2 u2, mul_pos m3 (neg_pos.2 uF)]

theorem rim6_of {V : Finset ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e e' : Fin 7) (hn : Function.Injective ![a, b, c, d, e, e']) (hV : HasPath x ![a, b, c, d, e, e'] V)
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e e') (h6 : Side x u v e' a)
    (p1 : ⟪x b - x 6, u⟫ < ⟪x a - x 6, u⟫) (p2 : ⟪x c - x 6, u⟫ < ⟪x b - x 6, u⟫) (p3 : ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫) (p4 : ⟪x a - x 6, u⟫ < ⟪x e' - x 6, u⟫) : IsLocallyRupert V := by
  have q1 := lt_of_not_ge fun h => not_le.2 p1 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  have q4 := lt_of_not_ge fun h => not_le.2 p4 ((heights _ _).1 h)
  refine rim_of (v := v) hx hu 6 (by norm_num) (![a, b, c, d, e, e'] : Fin 6 → Fin 7) hn hV ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5, h6]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q4 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q4 k3

/-- **The outline with five or six corners.** The corners are `x 0`, `x 1`, `x 3`, `x 2`, `x 4`, and `x 5` if the product with `g 0` is negative. -/
theorem corners_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0)
    (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (p4 : ⟪x 0 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : Opens x := by
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := H.sides hD u (x 0 - x 6)
  rcases lt_or_ge ⟪g 0, u⟫ 0 with s | s
  swap
  · exact fun V hV => rim5_of (v := x 0 - x 6) H.injective hu0 0 1 3 2 4 (by decide) (hV.path (by decide)) (m1 (.inl f2) (.inl t2)) (m2 (.inl g1) (.inl f0)) (m3 (.inl g2) (.inl f0)) (m5 (.inl g2) (.inl f1))
      (m6 (s.lt_or_eq.imp id fun e => ⟨e.symm, by rw [H.ng0]; norm_num⟩) (.inl f1)) p1 p2 p3
  obtain ⟨-, ⟨q10, q11, q12⟩, q20, q21, q22⟩ := H.pos
  obtain ⟨⟨-, R1, R2⟩, -, ⟨-, x12⟩, -, x21⟩ := H.excess
  have M1 : 0 < q 1 2 * q 2 1 - q 1 1 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R1 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos q12 R2) (sub_pos.2 x21)) (mul_pos (mul_pos R2 q11) (sub_pos.2 x12))) ?_); ring
  -- the face `x 3`, `x 4`, `x 5`
  have η : 0 < ⟪h, x 3 - x 6⟫ := by have := less hh (i := 3) (j := 6) (by decide) (by decide); simpa using this
  have h4 : ⟪h, x 4 - x 6⟫ = ⟪h, x 3 - x 6⟫ := same hh (by decide) (by decide)
  have K : 0 < ⟪h, u⟫ := by
    refine fourth_pos (A₀ := x 3 - x 6) (A₁ := x 4 - x 6) (A₂ := x 5 - x 6) (F := f 0) (G₁ := g 1) (G₂ := g 2) (s := x 2 - x 6) η ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl h4 (same hh (by decide) (by decide)) H.next.1.1 ?_ H.ng2 (less hh (by decide) (by decide)) f0 g1 g2
    · exact (same H.f0 (i := 1) (by decide) (by decide)).trans H.nf0
    · exact (less H.f0 (i := 1) (by decide) (by decide)).trans_eq H.nf0
    · exact (less H.f0 (i := 1) (by decide) (by decide)).trans_eq H.nf0
    · exact (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
    · exact (less H.g1 (i := 1) (by decide) (by decide)).trans_eq H.ng1
    · exact (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
    · exact (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
    · exact (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
    · exact (less H.g2 (i := 2) (by decide) (by decide)).trans_eq H.ng2
    · exact (less H.g1 (i := 1) (by decide) (by decide)).trans_eq H.ng1
  have s45 : Side x u (x 0 - x 6) 4 5 := by
    refine ⟨h, g 0, {3, 4, 5}, {0, 4, 5}, hh, H.g0, by decide, ?_, .inl K, .inl s⟩
    refine orient (p := x 4 - x 6) (q := x 0 - x 6) (inner_eq hh (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have d : det3 (x 4 - x 6) (x 0 - x 6) (x 5 - x 4) = (q 1 2 * q 2 1 - q 1 1 * q 2 2) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, H.a2, H.a1]
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
    have l := less hh (i := 4) (j := 0) (by decide) (by decide)
    rw [d, e, H.ng0]
    exact mul_pos (by linarith) (mul_pos M1 hD)
  have s50 : Side x u (x 0 - x 6) 5 0 := by
    refine ⟨f 2, g 0, {0, 1, 5}, {0, 4, 5}, H.f2, H.g0, by decide, ?_, .inl f2, .inl s⟩
    refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f2 (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have d : x 0 - x 5 = (1 - q 2 0) • (x 0 - x 6) + (-q 2 1) • (x 1 - x 6) + (-q 2 2) • (x 2 - x 6) := by
      rw [show x 0 - x 5 = (x 0 - x 6) - (x 5 - x 6) by abel, H.a2]; module
    have l := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
    rw [d, (det_comb _ _ _ _ _ _).2.2, H.nf2, H.ng0, H.next.1.2.2]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos q22 hD])
  exact fun V hV => rim6_of (v := x 0 - x 6) H.injective hu0 0 1 3 2 4 5 (by decide) (hV.path (by decide)) (m1 (.inl f2) (.inl t2)) (m2 (.inl g1) (.inl f0)) (m3 (.inl g2) (.inl f0)) (m5 (.inl g2) (.inl f1)) s45 s50 p1 p2 p3 p4

theorem corners (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫)
    (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (p4 : ⟪x 0 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (corners_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact corners_aux H hD hh t2 f2 f0 f1 g1 g2 p1 p2 p3 p4

/-- A linear function that is positive at zero, or zero there and increasing, is positive at small positive numbers. -/
theorem soon {A B : ℝ} (h : 0 < A ∨ A = 0 ∧ 0 < B) : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < A + ε * B := by
  rcases h with h | ⟨rfl, h⟩
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have : Continuous fun ε : ℝ => A + ε * B := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (by simpa using h))
  · filter_upwards [self_mem_nhdsWithin] with ε e
    rw [zero_add]; exact mul_pos e h

/-- **The altitude in the face with the edges `0` and `1`**, for right angles. The conditions `k0` and `k1` say that `x 3` and `x 4` are corners of the outline. -/
theorem altitude_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ Opens x) (B : ∀ i l, i ≠ l → q i l < 1) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0)
    (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) {W₀ W₁ : ℝ} (hW0 : ⟪x 0 - x 6, x 0 - x 6⟫ = W₀) (hW1 : ⟪x 1 - x 6, x 1 - x 6⟫ = W₁) (w0 : 0 < W₀) (w1 : 0 < W₁)
    (k0 : q 0 0 * (W₀ + W₁) < (q 0 0 + q 0 1 + q 0 2 - 1) * W₁) (k1 : q 1 1 * (W₀ + W₁) < (q 1 0 + q 1 1 + q 1 2 - 1) * W₀) (hg : 0 ≤ W₀ + W₁ * ⟪g 1, x 0 - x 6⟫) : 1 ≤ q 0 0 + q 0 1 := by
  by_contra! c
  have N := H.nums
  have hs := sum_le H.toCap hN
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, d2⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, q20, q21, q22⟩ := H.pos
  have one := N.one (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) hs
  have w := mul_pos w0 w1
  have top : 0 < W₁ * ⟪g 2, x 0 - x 6⟫ + W₀ * ⟪g 2, x 1 - x 6⟫ :=
    N.top_pos (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (B 0 2 (by decide)) (B 1 2 (by decide)) (N.two (by decide) (by decide) (by decide) hs) (by linarith) (by linarith)
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 < M ∧ (0 < W₀ + W₁ * ⟪g 1, x 0 - x 6⟫ ∨ W₀ + W₁ * ⟪g 1, x 0 - x 6⟫ = 0 ∧ 0 < ⟪g 1, x 0 - x 6⟫ + M * ⟪g 1, x 2 - x 6⟫) := by
    rcases hg.lt_or_eq with k | k
    · exact ⟨1, one_pos, .inl k⟩
    have b10 : ⟪g 1, x 0 - x 6⟫ < 0 := by
      by_contra! k'
      linarith [mul_nonneg w1.le k']
    have b12 : 0 < ⟪g 1, x 2 - x 6⟫ := (N.not_both (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (B 0 1 (by decide))).resolve_left b10.not_gt
    refine ⟨(1 - ⟪g 1, x 0 - x 6⟫) / ⟪g 1, x 2 - x 6⟫, div_pos (by linarith) b12, .inr ⟨k.symm, ?_⟩⟩
    rw [div_mul_cancel₀ _ b12.ne']; linarith
  obtain ⟨W₂, hW2⟩ : ∃ W₂, ⟪x 2 - x 6, x 2 - x 6⟫ = W₂ := ⟨_, rfl⟩
  obtain ⟨ε, e0, E1, E2, E3, E4, E5, E6, E7, E8⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((soon (A := W₀ * W₁ * (1 - q 0 0 - q 0 1)) (B := -(q 0 0 * W₀ + q 0 2 * M * W₂)) (.inl (mul_pos w (by linarith)))).and
    ((soon (A := W₀ * W₁ * (q 0 0 + q 0 1)) (B := q 0 0 * W₀ + q 0 2 * M * W₂ - M * W₂) (.inl (mul_pos w (by linarith)))).and
    ((soon (A := W₀ * W₁ * (q 2 0 + q 2 1 - 1)) (B := q 2 0 * W₀ + q 2 2 * M * W₂ - W₀) (.inl (mul_pos w (by linarith)))).and
    ((soon (A := (q 0 1 + q 0 2 - 1) * W₁ - q 0 0 * W₀) (B := (q 0 1 + q 0 2 - 1) - q 0 0 * M) (.inl (by linarith))).and
    ((soon (A := (q 1 0 + q 1 2 - 1) * W₀ - q 1 1 * W₁) (B := -q 1 1 - q 1 1 * M) (.inl (by linarith))).and
    ((soon (A := W₁ * ⟪g 2, x 0 - x 6⟫ + W₀ * ⟪g 2, x 1 - x 6⟫) (B := ⟪g 2, x 0 - x 6⟫ + M) (.inl top)).and
    ((soon hM).and (soon (A := W₀ + W₁) (B := 1 + M * ⟪f 2, x 2 - x 6⟫) (.inl (by linarith))))))))))).exists
  have e0 : 0 < ε := e0
  obtain ⟨u, hu⟩ : ∃ u, u = (W₁ + ε) • (x 0 - x 6) + W₀ • (x 1 - x 6) + (ε * M) • (x 2 - x 6) := ⟨_, rfl⟩
  have v0 : ⟪x 0 - x 6, u⟫ = (W₁ + ε) * W₀ := by rw [hu, TipPiercing.comb, hW0, h01, h02]; ring
  have v1 : ⟪x 1 - x 6, u⟫ = W₀ * W₁ := by rw [hu, TipPiercing.comb, hW1, real_inner_comm, h01, h12]; ring
  have v2 : ⟪x 2 - x 6, u⟫ = ε * M * W₂ := by rw [hu, TipPiercing.comb, hW2, real_inner_comm (x 0 - x 6), h02, real_inner_comm (x 1 - x 6), h12]; ring
  refine hN (corners H hh (u := u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hu, TipPiercing.comb, H.nt2, e5, e6]; linarith [mul_pos e0 M0]
  · rw [hu, TipPiercing.comb, H.nf2, h3']; linarith
  · refine neg_of_mul_neg_right (a := q 0 0) ?_ q00.le
    rw [hu, TipPiercing.comb, H.nf0, h1']; linarith [congrArg (· * (W₁ + ε)) d0]
  · refine neg_of_mul_neg_right (a := q 1 1) ?_ q11.le
    rw [hu, TipPiercing.comb, H.nf1, h2']; linarith [congrArg (· * W₀) d1]
  · rw [hu, TipPiercing.comb, H.ng1]; linarith
  · rw [hu, TipPiercing.comb, H.ng2]; linarith
  · rw [v0, v1]; linarith [mul_pos e0 w0]
  · rw [H.a0, comb', v0, v1, v2]; linarith
  · rw [H.a0, comb', v0, v1, v2]; linarith
  · rw [H.a2, comb', v0, v1, v2]; linarith

/-- The altitude in the face with the edges `i` and `j`. -/
theorem altitude (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ Opens x) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hg : 0 ≤ W i + W j * prod x g j i) : 1 ≤ q i i + q i j := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l m, l ≠ m → ![i, j, k] l ≠ ![i, j, k] m := by decide
  have L := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => (lengths_general H B hN (fun _ => rfl) hperp hW hij hjk hik).2
  have R := H.nums.height
  have a := L hij hjk hik
  have b := L hij.symm hik hjk
  rw [div_mul_eq_mul_div, div_lt_iff₀ (R _)] at a b
  rw [sum_three _ hij hjk hik] at a b
  exact altitude_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (fun h => hN (opens_perm hij hjk hik h)) (fun l m h => B _ _ (inj i j k hij hjk hik l m h)) (hperp i j hij) (hperp i k hik) (hperp j k hjk)
    (W₀ := W i) (W₁ := W j) ((real_inner_self_eq_norm_sq _).trans (hW i).symm) ((real_inner_self_eq_norm_sq _).trans (hW j).symm) (length_pos H hW i) (length_pos H hW j) (a.trans_eq (mul_comm _ _))
    (lt_of_eq_of_lt (congrArg _ (add_comm _ _)) (b.trans_eq (mul_comm _ _))) hg

/-- The exceptional case. -/
theorem exception (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ Opens x) (B : ∀ i l, i ≠ l → q i l < 1) {c W : Fin 3 → ℝ} (hc : ∀ i, c i = q i i / (∑ j, q i j - 1))
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hg : W i + W j * prod x g j i < 0) : 1 ≤ q j j + q j i ∧ c j < c k * (1 - c k) := by
  have N := H.nums
  have hs := sum_le H.toCap hN
  have wi := length_pos H hW i
  have wj := length_pos H hW j
  have b0 : prod x g j i < 0 := by
    by_contra! k
    linarith [mul_nonneg wj.le k]
  constructor
  · refine altitude H hh hN B hperp hW hij.symm hik hjk ?_
    by_contra! k'
    have b1 : prod x g i j < 0 := by
      by_contra! k
      linarith [mul_nonneg wi.le k]
    have p := N.product_lt_one hij hjk hik (N.diag_lt_one hik.symm hij hjk.symm hs (B i k hik) (B j k hjk)) b1.le
    -- `W i < W j * r` and `W j < W i * s` with `r * s < 1`
    linarith [mul_pos (neg_pos.2 b1) (neg_pos.2 hg), mul_pos wj (sub_pos.2 p)]
  · obtain ⟨cp, cs⟩ := piercing H hN hc
    have two := (lengths_general H B hN hc hperp hW hjk hik.symm hij.symm).1
    have r := N.row' hij.symm hik hjk
    have Rk := N.height k
    have ck : c k * (∑ m, q k m - 1) = q k k := by rw [hc]; exact div_mul_cancel₀ _ Rk.ne'
    rw [sum_three _ hij hjk hik] at ck Rk
    have s1 : -prod x g j i * q k i < q k k := by linarith [mul_pos (N.pos k k) (sub_pos.2 (N.below j k hjk)), B k j hjk.symm]
    have s2 : (1 - c k) * (q k i + q k j + q k k - 1) < q k i := by linarith [B k j hjk.symm]
    have s3 : W i * (1 - c k) < W j * c k := by
      refine lt_of_mul_lt_mul_right (a := q k i + q k j + q k k - 1) ?_ Rk.le
      have a1 := mul_lt_mul_of_pos_left s2 wi
      have a2 := mul_lt_mul_of_pos_left s1 wj
      have a3 := mul_pos (N.pos k i) (neg_pos.2 hg)
      rw [← ck] at a2
      linarith
    have s := cs i j k hij hjk hik
    have i0 := cp i
    have k0 := cp k
    have j0 := cp j
    have a1 := mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ 1 - c k)
    have a2 := mul_lt_mul_of_pos_right s3 (by linarith : 0 < 1 - c j - c k)
    have : W j * c j < W j * (c k * (1 - c k)) := by linarith
    exact lt_of_mul_lt_mul_left this wj.le

/-- The outer normal of one of the three faces can be chosen. -/
theorem exists_solid_with (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) (j : Fin 3) {m : ℝ³}
    (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m) : 0 < ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ∧ ∃ t f g, Solid x q t f g ∧ g j = (⟪m, ![x 0, x 1, x 2] j - x 6⟫)⁻¹ • m := by
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have key : ∀ (i : Fin 7) (s : Finset (Fin 7)), IsOuterNormal x s m → i ∈ s → 6 ∉ s → 0 < ⟪m, x i - x 6⟫ ∧ IsOuterNormal x s ((⟪m, x i - x 6⟫)⁻¹ • m) ∧ ⟪(⟪m, x i - x 6⟫)⁻¹ • m, x i - x 6⟫ = 1 := fun i s hm hi h6 => by
    have k : 0 < ⟪m, x i - x 6⟫ := by have := less hm hi h6; simpa using this
    exact ⟨k, scale hm (inv_pos.2 k), by rw [real_inner_smul_left, inv_mul_cancel₀ k.ne']⟩
  fin_cases j
  · obtain ⟨a, b, c⟩ := key 0 {0, 4, 5} hm (by decide) (by decide)
    exact ⟨a, t, f, ![_, g 1, g 2], ⟨H.toCap, b, H.g1, H.g2, c, H.ng1, H.ng2⟩, rfl⟩
  · obtain ⟨a, b, c⟩ := key 1 {1, 3, 5} hm (by decide) (by decide)
    exact ⟨a, t, f, ![g 0, _, g 2], ⟨H.toCap, H.g0, b, H.g2, H.ng0, c, H.ng2⟩, rfl⟩
  · obtain ⟨a, b, c⟩ := key 2 {2, 3, 4} hm (by decide) (by decide)
    exact ⟨a, t, f, ![g 0, g 1, _], ⟨H.toCap, H.g0, H.g1, b, H.ng0, H.ng1, c⟩, rfl⟩

theorem _root_.MinimalityExtra.altitudesForCoordinatesBelowOne : AltitudesForCoordinatesBelowOne := by
  intro x q R c W h hq hR hc B hperp hW hN i j k hij hjk hik
  have h9 := nine h
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  have hN' := not_opens hN
  have hc' : ∀ i, c i = q i i / (∑ j, q i j - 1) := fun i => by rw [hc, hR]
  rcases le_or_gt 1 (q i i + q i j) with a | a
  · exact .inl a
  refine .inr ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨p, t, f, g, H, e⟩ := exists_solid_with h9 hq j hm
    by_contra! k'
    refine a.not_ge (altitude H hn hN' B hperp hW hij hjk hik ?_)
    rw [prod, e, real_inner_smul_left]
    refine nonneg_of_mul_nonneg_right (a := ⟪m, ![x 0, x 1, x 2] j - x 6⟫) (k'.trans_eq ?_) p
    field_simp; ring
  · obtain ⟨t, f, g, H⟩ := exists_solid h9 hq
    refine exception H hn hN' B hc' hperp hW hij hjk hik ?_
    by_contra! k'
    exact a.not_ge (altitude H hn hN' B hperp hW hij hjk hik k')

/-! ## The six tests -/

/-- The shadow along `x 0 + s x 1` is a pentagon, and `x 5` is inside. This is `RightAngledTip.inside`, where only the products with this direction are used. -/
theorem inside (H : Solid x q t f g) {s : ℝ} (hs : 0 < s) (y1 : q 0 2 < 1) (z1 : q 1 2 < 1) (p0 : 0 < 1 + s * ⟪g 0, x 1 - x 6⟫) (p1 : 0 < ⟪g 1, x 0 - x 6⟫ + s) (p2 : 0 < ⟪g 2, x 0 - x 6⟫ + s * ⟪g 2, x 1 - x 6⟫)
    (hC : 1 - q 0 2 < q 0 1 - s * q 0 0) (hE : s * (1 - q 1 2) < s * q 1 0 - q 1 1) : RightAngledTip.Pentagon q s := by
  obtain ⟨⟨a0, a1, y0⟩, ⟨b0, b1, z0⟩, c0, c1, c2⟩ := H.pos
  obtain ⟨-, ⟨d0, d1, -⟩, -, ⟨-, k0⟩, ⟨-, k1⟩, -⟩ := H.next
  obtain ⟨⟨R0, R1, R2⟩, ⟨-, x02⟩, ⟨-, x12⟩, x20, x21⟩ := H.excess
  have g13 := (same H.g1 (i := 1) (j := 3) (by decide) (by decide)).trans H.ng1
  have g15 := (same H.g1 (i := 1) (j := 5) (by decide) (by decide)).trans H.ng1
  have g04 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
  have g05 := (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans H.ng0
  have g23 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
  have g24 := (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans H.ng2
  have g25 := (less H.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.ng2
  have m1 := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
  have n1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  rw [H.a0, TipPiercing.comb, H.ng1] at g13
  rw [H.a2, TipPiercing.comb, H.ng1] at g15
  rw [H.a1, TipPiercing.comb, H.ng0] at g04
  rw [H.a2, TipPiercing.comb, H.ng0] at g05
  rw [H.a0, TipPiercing.comb, H.ng2] at g23
  rw [H.a1, TipPiercing.comb, H.ng2] at g24
  rw [H.a2, TipPiercing.comb, H.ng2] at g25
  -- the minors
  have M0 : 0 < q 0 2 * q 2 0 - q 0 0 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R0 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos y0 R2) (sub_pos.2 x20)) (mul_pos (mul_pos R2 a0) (sub_pos.2 x02))) ?_); ring
  have M1 : 0 < q 1 2 * q 2 1 - q 1 1 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R1 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos z0 R2) (sub_pos.2 x21)) (mul_pos (mul_pos R2 b1) (sub_pos.2 x12))) ?_); ring
  refine ⟨hs, y0, y1, z0, z1, hC, hE, c2, ?_, ?_, ?_, ?_⟩
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos p1 M0) ?_)
    linear_combination q 0 2 * g15 - q 2 2 * g13
  · exact RightAngledTip.line32 (φ := ⟪f 0, x 0 - x 6⟫) (m := ⟪g 2, x 0 - x 6⟫) (n := ⟪g 2, x 1 - x 6⟫) (by linarith) (by linarith) n1 a0 hC p2 k0 (by linarith)
  · -- the same with the first two coordinates exchanged, and `1 / s`
    have i := inv_mul_cancel₀ hs.ne'
    have it := inv_pos.2 hs
    have hE' : 1 - q 1 2 < q 1 0 - s⁻¹ * q 1 1 := by
      have := mul_lt_mul_of_pos_left hE it
      linear_combination this + (q 1 0 - (1 - q 1 2)) * i
    have p2' : 0 < ⟪g 2, x 1 - x 6⟫ + s⁻¹ * ⟪g 2, x 0 - x 6⟫ := by
      refine (mul_pos it p2).trans_eq ?_
      linear_combination ⟪g 2, x 1 - x 6⟫ * i
    have h := RightAngledTip.line32 (t := s⁻¹) (φ := ⟪f 1, x 1 - x 6⟫) (m := ⟪g 2, x 1 - x 6⟫) (n := ⟪g 2, x 0 - x 6⟫) (a := q 1 1) (b := q 1 0) (y := q 1 2) (X := q 2 1) (Y := q 2 0) (Z := q 2 2)
      (by linarith) (by linarith) m1 b1 hE' p2' (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_left h hs
    linear_combination this + ((1 - q 1 2) * q 2 1 - q 1 1 * (1 - q 2 2)) * i
  · refine lt_of_lt_of_eq (mul_pos p0 M1) ?_
    linear_combination s * q 1 2 * g05 - s * q 2 2 * g04

theorem six_first (H : Solid x q t f g) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) {s r : ℝ} (r0 : 0 < r) (r1 : r < 1) (hs : s = r * ‖x 0 - x 6‖ ^ 2 / ‖x 1 - x 6‖ ^ 2)
    (y1 : q 0 2 < 1) (z1 : q 1 2 < 1) (p0 : 0 < 1 + s * ⟪g 0, x 1 - x 6⟫) (p1 : 0 < ⟪g 1, x 0 - x 6⟫ + s) (a0 : 1 ≤ q 0 0 + q 0 1) (a1 : 1 ≤ q 1 1 + q 1 0)
    (hC : 1 - q 0 2 < q 0 1 - s * q 0 0) (hE : s * (1 - q 1 2) < s * q 1 0 - q 1 1)
    (two : ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < ‖x 1 - x 6‖ ^ 2 * (s * q 1 0 - q 1 1) * q 1 0)
    (three : ‖x 1 - x 6‖ ^ 2 * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * ((q 0 1 - s * q 0 0) * (1 - q 1 2) + (s * q 1 0 - q 1 1) * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (‖x 1 - x 6‖ ^ 2 * (s * q 1 0 - q 1 1) * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
        ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1)))) : Opens x := by
  by_contra hN
  have N := H.nums
  have inj := H.injective
  have n (i : Fin 7) (hi : i ≠ 6) : 0 < ‖x i - x 6‖ := norm_pos_iff.2 (sub_ne_zero.2 (inj.ne hi))
  have s0 : 0 < s := by rw [hs]; exact div_pos (mul_pos r0 (pow_pos (n 0 (by decide)) 2)) (pow_pos (n 1 (by decide)) 2)
  have hsum := sum_le H.toCap hN
  have p2 : 0 < 1 * ⟪g 2, x 0 - x 6⟫ + s * ⟪g 2, x 1 - x 6⟫ :=
    N.top_pos (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) y1 z1 (N.two (by decide) (by decide) (by decide) hsum) (by linarith) (by linarith)
  have I := inside H s0 y1 z1 p0 p1 (by linarith) hC hE
  have g2 := N.one (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) hsum
  have hq : Coordinates x q := fun l => by
    rw [Fin.sum_univ_three]
    fin_cases l
    exacts [H.a0, H.a1, H.a2]
  refine hN (RightAngledTip.opens_of_pentagon hq h01 h02 h12 (inj.ne (by decide)) r0 r1 (inj.ne (by decide)) ?_ I H.pos.1.1 H.pos.2.1.2.1 a0 a1 g2.le two three)
  rw [hs, div_mul_cancel₀ _ (pow_pos (n 1 (by decide)) 2).ne']

theorem face_normal (H : Solid x q t f g) (l : Fin 3) : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l) := by
  fin_cases l
  exacts [H.g0, H.g1, H.g2]

theorem _root_.MinimalityExtra.oneTestForCoordinatesBelowOne : OneTestForCoordinatesBelowOne := by
  intro x q h hq hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE y1 z1 hv a0 a1 c e two three
  obtain ⟨τ, f, g, H⟩ := exists_solid h hq
  subst hC hE
  simp only [hW] at ht two three
  have v0 := hv i (by simp) _ (face_normal H i)
  have v1 := hv j (by simp) _ (face_normal H j)
  rw [inner_add_right, real_inner_smul_right] at v0 v1
  have d0 : ⟪g i, ![x 0, x 1, x 2] i - x 6⟫ = 1 := H.nums.diag i
  have d1 : ⟪g j, ![x 0, x 1, x 2] j - x 6⟫ = 1 := H.nums.diag j
  rw [d0] at v0
  rw [d1, mul_one] at v1
  exact (opens_perm hij hjk hik (six_first (H.perm hij hjk hik) (hperp i j hij) (hperp i k hik) (hperp j k hjk) r0 r1 ht y1 z1 v0 v1 a0 a1 c e two three)).self

theorem _root_.MinimalityExtra.sixTestsForCoordinatesBelowOne : SixTestsForCoordinatesBelowOne := by
  intro x q h hq B hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE hv a1 c e two three
  by_contra hN
  refine hN (oneTestForCoordinatesBelowOne x q (nine h) hq hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE (B i k hik) (B j k hjk) hv ?_ a1 c e two three)
  obtain ⟨τ, f, g, H⟩ := exists_solid (nine h) hq
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  refine altitude H hn (not_opens hN) B hperp hW hij hjk hik ?_
  have v1 := hv j (by simp) _ (face_normal H j)
  have d1 : ⟪g j, ![x 0, x 1, x 2] j - x 6⟫ = 1 := H.nums.diag j
  rw [inner_add_right, real_inner_smul_right, d1, mul_one] at v1
  have wi := length_pos H hW i
  have wj := length_pos H hW j
  have e : W j * t = r * W i := by rw [ht]; field_simp
  have := mul_pos wj v1
  rw [prod]
  linarith [mul_pos wi (sub_pos.2 r1)]

/-- The statement for positive products. -/
theorem old_tests : SixTestsForRightAnglesAtTheTip := by
  intro x q h hq hp hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE c e two three
  by_contra hN
  obtain ⟨τ, f, g, H⟩ := exists_solid h hq
  have Q := TipLengths.all_coordinates H (H.positive hp)
  have A := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) =>
    six (C := fun _ q => 1 ≤ q 0 0 + q 0 1) (fun H P hN => H.coordinates P hN) H (H.positive hp) hN i j k hij hjk hik
  have t0 : 0 < t := by rw [ht]; exact div_pos (mul_pos r0 (length_pos H hW i)) (length_pos H hW j)
  refine hN (oneTestForCoordinatesBelowOne x q h hq hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE (Q i k).2 (Q j k).2 (fun l _ m hm => ?_) (A hij hjk hik) (A hij.symm hik hjk) c e two three)
  have pos : ∀ n, 0 < ⟪m, ![x 0, x 1, x 2] n - x 6⟫ := fun n => by
    have k := hp _ (by fin_cases l <;> decide) m hm
    fin_cases n
    exacts [k 0 (by decide), k 1 (by decide), k 2 (by decide)]
  rw [inner_add_right, real_inner_smul_right]
  exact add_pos (pos i) (mul_pos t0 (pos j))

/-! ## A solid with a negative product -/

/-- A solid with right angles at the tip. The lengths of the edges there are 9000, 20000, 10000. -/
noncomputable def exampleBelow : Fin 7 → ℝ³ := ![!₂[9000, 0, 0], !₂[0, 20000, 0], !₂[0, 0, 10000], !₂[5886, 18340, 7250], !₂[8424, 1300, 9520], !₂[6714, 15920, 3310], !₂[0, 0, 0]]

noncomputable def exampleBelowCoordinates : Fin 3 → Fin 3 → ℝ := ![![654 / 1000, 917 / 1000, 725 / 1000], ![936 / 1000, 65 / 1000, 952 / 1000], ![746 / 1000, 796 / 1000, 331 / 1000]]

theorem example_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleBelow t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine normal_of_values (-1) 0 0 0 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three]
  · refine normal_of_values 0 (-1) 0 0 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three]
  · refine normal_of_values 0 0 (-1) 0 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three]
  · refine normal_of_values (-107 / 109 / 9000) (1 / 20000) (1 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (1 / 9000) (-888 / 65 / 20000) (1 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (1 / 9000) (1 / 20000) (-542 / 331 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (1 / 9000) (220624 / 736277 / 20000) (34434 / 736277 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (120427 / 324376 / 9000) (1 / 20000) (-35749 / 162188 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (26141 / 815802 / 9000) (37668 / 135967 / 20000) (1 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine normal_of_values (45394375 / 48828748 / 9000) (4124750 / 12207187 / 20000) (2766375 / 24414374 / 10000) 1 ?_
    intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem example_hq : Coordinates exampleBelow exampleBelowCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleBelow, exampleBelowCoordinates] <;> norm_num

theorem example_below : ∀ i l, i ≠ l → exampleBelowCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleBelowCoordinates]; norm_num)

theorem example_perp : ∀ i j, i ≠ j → ⟪![exampleBelow 0, exampleBelow 1, exampleBelow 2] i - exampleBelow 6, ![exampleBelow 0, exampleBelow 1, exampleBelow 2] j - exampleBelow 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three]

/-- The product of the normal of `x 1`, `x 3`, `x 5` with the edge to `x 2` is negative. So the statements for positive products do not apply. -/
theorem example_negative : ∃ m, IsOuterNormal exampleBelow {1, 3, 5} m ∧ ⟪m, exampleBelow 2 - exampleBelow 6⟫ < 0 := by
  refine ⟨!₂[120427 / 324376 / 9000, 1 / 20000, -35749 / 162188 / 10000], fun i hi j => ?_, ?_⟩
  · have k : ∀ j, (j ∈ ({1, 3, 5} : Finset (Fin 7)) → ⟪!₂[120427 / 324376 / 9000, 1 / 20000, -35749 / 162188 / 10000], exampleBelow j⟫ = 1) ∧
        (j ∉ ({1, 3, 5} : Finset (Fin 7)) → ⟪!₂[120427 / 324376 / 9000, 1 / 20000, -35749 / 162188 / 10000], exampleBelow j⟫ < 1) := by
      intro j; fin_cases j <;> simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    exact ⟨fun hj => ((k j).1 hj).trans ((k i).1 hi).symm, fun hj => ((k j).2 hj).trans_eq ((k i).1 hi).symm⟩
  · simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The test succeeds for the order `1`, `0`, `2` and `r = 1 / 2`. -/
theorem exampleBelow_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleBelow) := by
  refine sixTestsForCoordinatesBelowOne _ _ example_faces example_hq example_below example_perp 1 0 2 (by decide) (by decide) (by decide) ![81000000, 400000000, 100000000] (200 / 81) (1 / 2) _ _ ?_ (by norm_num) (by norm_num) ?_ rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro l
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases l <;> simp [exampleBelow] <;> norm_num
  · simp; norm_num
  · intro l hl m hm
    have hl' : l = 1 ∨ l = 0 := by simpa using hl
    rcases hl' with rfl | rfl
    · have a := (hm 1 (by decide) 3).1 (by decide)
      have b := (hm 1 (by decide) 5).1 (by decide)
      have c := (hm 1 (by decide) 6).2 (by decide)
      simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
      linarith
    · have a := (hm 0 (by decide) 4).1 (by decide)
      have b := (hm 0 (by decide) 5).1 (by decide)
      have c := (hm 0 (by decide) 6).2 (by decide)
      simp [exampleBelow, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
      linarith
  all_goals simp [exampleBelowCoordinates]; norm_num

end MinimalityExtra.Below
