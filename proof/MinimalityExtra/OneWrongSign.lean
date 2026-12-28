module

public import MinimalityExtra.AcuteBase

/-!
# One split for the type of the Septopert, if the coordinates are below one

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`. The indices `i`, `j`, `k` are different. The view is along `p j - τ • p i + μ • p k`.

- `side_flip`: an edge of the outline, for the opposite view.
- `view_aux`, `view`: the solid is locally Rupert if the view shows the pentagon with the corners `x j`, `x (3 + k)`, `x (3 + j)`, `x k`, `x 6` with decreasing heights.
- `edge_view`: the same for the view along the edge from `x i` to `x (3 + k)`.
- `quad_aux`, `quad`, `row`: the two heights in a quadrilateral view, and their limit: `(x (3 + a) - x b) · (p a - s • p c) ≥ 0`.
- `row_altitude`, `row_altitude_short`: the row from an altitude in a face at the tip.
- `height_pos`: the height of `x j` over the tip is positive.
- `certificate`: the linear combination of the rows.
- `oneSplit`, `oneSplit_edge`: the theorem with one split.
- an example.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneWrongSign

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- An edge of the outline for the view `-u` is an edge for the view `u`, in the other direction. -/
theorem side_flip {u w : ℝ³} {m n : Fin 7} (h : Side x (-u) (-w) m n) : Side x u w n m := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, hv, hh⟩ := h
  refine ⟨G, F, S', S, hG, hF, by rw [Finset.inter_comm, hS, Finset.pair_comm], ?_, ?_, ?_⟩
  · have e : det3 G F (x m - x n) = det3 F G (x n - x m) := by simp only [det3, PiLp.sub_apply]; ring
    rwa [e]
  · simpa only [inner_neg_right, neg_neg_iff_pos, neg_eq_zero] using hh
  · simpa only [inner_neg_right, neg_pos, neg_eq_zero] using hv

/-! ## The view -/

/-- **The view, for `i = 0`, `j = 1`, `k = 2` and positive orientation.** -/
theorem view_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 2 0 < 1) {τ μ : ℝ} (τ0 : 1 - q 2 0 ≤ τ * q 2 1) (τ1 : τ ≤ 1) (hμ : μ * (q 2 0 + q 2 1 - 1) = q 2 2 * (1 - τ)) {u : ℝ³} (hu : u = (-τ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + μ • (x 2 - x 6))
    (n0 : ⟪g 0, u⟫ ≤ 0) (n1 : 0 < ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) (nh : 0 < ⟪h, u⟫)
    (J : 0 < ⟪x 1 - x 6, u⟫) (KE : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (EF : ⟪x 4 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : False := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, ⟨d0, d1, d2⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨-, -, -, -, P12⟩ := H.excess
  have O0 : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
  have O1 : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
    linarith only [this]
  have O2 : 1 < q 2 0 + q 2 1 := Cap.one (H.perm (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
  have tau : 0 < τ := pos_of_mul_pos_left (lt_of_lt_of_le (sub_pos.2 b) τ0) p21.le
  have mu : 0 ≤ μ := by
    refine nonneg_of_mul_nonneg_left (b := q 2 0 + q 2 1 - 1) ?_ (by linarith only [O2])
    rw [hμ]; exact mul_nonneg p22.le (sub_nonneg.2 τ1)
  have φ0 : ⟪f 0, x 0 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 0 0) ?_ p00.le
    linarith only [d0, O0]
  have φ1 : ⟪f 1, x 1 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 1 1) ?_ p11.le
    linarith only [d1, O1]
  have low : ⟪f 1, x 1 - x 6⟫ - τ + μ < 0 := by
    have m : μ * q 2 1 ≤ q 2 2 := by
      refine le_of_mul_le_mul_right (a := q 2 0 + q 2 1 - 1) ?_ (by linarith only [O2])
      have e : μ * q 2 1 * (q 2 0 + q 2 1 - 1) = q 2 2 * ((1 - τ) * q 2 1) := by linear_combination q 2 1 * hμ
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith only [τ0]) p22.le
    refine neg_of_mul_neg_right (a := q 1 1 * q 2 1) ?_ (mul_pos p11 p21).le
    have a := mul_le_mul_of_nonneg_left m p11.le
    have c := mul_le_mul_of_nonneg_left τ0 p11.le
    have d : q 2 1 * (q 1 0 + q 1 1 * ⟪f 1, x 1 - x 6⟫ + q 1 2) = q 2 1 * 1 := by rw [d1]
    linarith only [a, c, d, P12]
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  obtain ⟨w, hw⟩ : ∃ w, w = (-1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have ut0 : ⟪t 0, u⟫ = τ := by rw [hu, T, H.nt0, e1, e2]; ring
  have ut1 : ⟪t 1, u⟫ = -1 := by rw [hu, T, H.nt1, e3, e4]; ring
  have ut2 : ⟪t 2, u⟫ = -μ := by rw [hu, T, H.nt2, e5, e6]; ring
  have wt2 : ⟪t 2, w⟫ = -1 := by rw [hw, T, H.nt2, e5, e6]; ring
  have uf1 : ⟪f 1, u⟫ = -τ + ⟪f 1, x 1 - x 6⟫ + μ := by rw [hu, T, h2, H.nf1]; ring
  have uf2 : ⟪f 2, u⟫ = -τ + 1 + μ * ⟪f 2, x 2 - x 6⟫ := by rw [hu, T, H.nf2, h3]; ring
  have wf2 : ⟪f 2, w⟫ = ⟪f 2, x 2 - x 6⟫ - 1 := by rw [hw, T, H.nf2, h3]; ring
  have z2 : ⟪f 2, u⟫ = 0 := by
    rw [uf2]
    refine (mul_eq_zero.1 (?_ : q 2 2 * (-τ + 1 + μ * ⟪f 2, x 2 - x 6⟫) = 0)).resolve_left p22.ne'
    linear_combination μ * d2 - hμ
  have n2f : ⟪f 2, w⟫ < 0 := by
    rw [wf2]
    have := (less H.f2 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.nf2
    linarith only [this]
  have wg0 : ⟪g 0, w⟫ < 0 := by
    have e : ⟪g 0, w⟫ = ⟪g 0, x 2 - x 6⟫ - 1 := by rw [hw, T, H.ng0]; ring
    have := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
    linarith only [e, this]
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at J; exact lt_irrefl _ J
  have S := H.sides hD (-u) (-w)
  obtain ⟨-, -, -, -, m5, -⟩ := H.sides hD u w
  have s62 : Side x u w 6 2 := side_flip (S.2.2.2.2.2.2.2 (.inl (by rw [inner_neg_right, ut1]; norm_num)) (.inl (by rw [inner_neg_right, ut0]; linarith only [tau])))
  have s16 : Side x u w 1 6 := by
    refine side_flip (S.2.2.2.2.2.2.1 ?_ (.inl (by rw [inner_neg_right, ut0]; linarith only [tau])))
    rw [inner_neg_right, inner_neg_right, ut2, wt2]
    rcases mu.eq_or_lt with m | m
    · exact .inr ⟨by rw [← m]; norm_num, by norm_num⟩
    · exact .inl (by rw [neg_neg]; exact m)
  have s24 : Side x u w 2 4 := by
    refine m5 (.inl n2) (.inl ?_)
    rw [uf1]; linarith only [low]
  have s45 : Side x u w 4 5 := by
    refine ⟨h, g 0, {3, 4, 5}, {0, 4, 5}, hh, H.g0, by decide, ?_, .inl nh, n0.lt_or_eq.imp id fun z => ⟨z, wg0⟩⟩
    have a1 : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
    refine orient (p := x 0 - x 6) (q := x 4 - x 6) (inner_eq hh (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have a2 : ⟪h, x 0 - x 6⟫ < ⟪h, x 4 - x 6⟫ := less hh (i := 4) (j := 0) (by decide) (by decide)
    have e : det3 (x 0 - x 6) (x 4 - x 6) (x 5 - x 4) = -((q 1 2 * q 2 1 - q 1 1 * q 2 2) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) := by
      rw [show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, H.a1, H.a2]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have det : 0 < q 1 2 * q 2 1 - q 1 1 * q 2 2 := by
      have R1 := H.excess.1.2.1
      have R2 := H.excess.1.2.2
      obtain ⟨-, -, ⟨-, A⟩, -, B⟩ := H.excess
      have := mul_lt_mul'' A B (mul_nonneg R1.le p22.le) (mul_nonneg R2.le p11.le)
      refine sub_pos.2 (lt_of_mul_lt_mul_left (a := (q 1 0 + q 1 1 + q 1 2 - 1) * (q 2 0 + q 2 1 + q 2 2 - 1)) ?_ (mul_pos R1 R2).le)
      linarith only [this]
    rw [a1, e, H.ng0]
    exact mul_pos_of_neg_of_neg (by linarith only [a1, a2]) (neg_lt_zero.2 (mul_pos det hD))
  have s51 : Side x u w 5 1 := by
    refine ⟨g 1, f 2, {1, 3, 5}, {0, 1, 5}, H.g1, H.f2, by decide, ?_, .inl n1, .inr ⟨z2, n2f⟩⟩
    refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.g1 (by decide) (by decide)) (inner_eq H.f2 (by decide) (by decide)) ?_
    have e : det3 (x 0 - x 6) (x 1 - x 6) (x 1 - x 5) = -(q 2 2 * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) := by
      rw [show x 1 - x 5 = (x 1 - x 6) - (x 5 - x 6) by abel, H.a2]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have a := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
    rw [e, H.ng1, H.nf2, h3]
    exact mul_pos_of_neg_of_neg (by linarith only [a]) (neg_lt_zero.2 (mul_pos p22 hD))
  refine hN (rim5' (u := u) (v := w) H.injective hu0 6 2 4 5 1 (by decide) s62 s24 s45 s51 s16 ?_ KE EF)
  rw [sub_self, inner_zero_left]; exact J

/-- **The view, for `i = 0`, `j = 1`, `k = 2`.** -/
theorem view_solid (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 2 0 < 1) {τ μ : ℝ} (τ0 : 1 - q 2 0 ≤ τ * q 2 1) (τ1 : τ ≤ 1) (hμ : μ * (q 2 0 + q 2 1 - 1) = q 2 2 * (1 - τ)) {u : ℝ³} (hu : u = (-τ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + μ • (x 2 - x 6))
    (n0 : ⟪g 0, u⟫ ≤ 0) (n1 : 0 < ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) (nh : 0 < ⟪h, u⟫)
    (J : 0 < ⟪x 1 - x 6, u⟫) (KE : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) (EF : ⟪x 4 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : False := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine view_aux H.neg ?_ (neg_normal hh) (fun k => hN (TipPiercing.of_neg k)) b τ0 τ1 hμ (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
    · rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact view_aux H hD hh hN b τ0 τ1 hμ hu n0 n1 n2 nh J KE EF

/-! ## Normals of the faces with one vertex next to the tip -/

/-- Any outer normals of the three faces can be used in `Solid`, after dividing by their product with the edge at the tip. -/
theorem normalize (H : Solid x q t f g) {G : Fin 3 → ℝ³} (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) :
    (∀ l, 0 < ⟪G l, ![x 0, x 1, x 2] l - x 6⟫) ∧ Solid x q t f (fun l => (⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G l) := by
  have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
  have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
  have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
  have a : 0 < ⟪G 0, x 0 - x 6⟫ := by simpa using less h0 (i := 0) (j := 6) (by decide) (by decide)
  have b : 0 < ⟪G 1, x 1 - x 6⟫ := by simpa using less h1 (i := 1) (j := 6) (by decide) (by decide)
  have c : 0 < ⟪G 2, x 2 - x 6⟫ := by simpa using less h2 (i := 2) (j := 6) (by decide) (by decide)
  refine ⟨fun l => by fin_cases l; exacts [a, b, c], H.toCap, scale h0 (inv_pos.2 a), scale h1 (inv_pos.2 b), scale h2 (inv_pos.2 c), ?_, ?_, ?_⟩
  · change ⟪(⟪G 0, x 0 - x 6⟫)⁻¹ • G 0, x 0 - x 6⟫ = 1
    rw [real_inner_smul_left, inv_mul_cancel₀ a.ne']
  · change ⟪(⟪G 1, x 1 - x 6⟫)⁻¹ • G 1, x 1 - x 6⟫ = 1
    rw [real_inner_smul_left, inv_mul_cancel₀ b.ne']
  · change ⟪(⟪G 2, x 2 - x 6⟫)⁻¹ • G 2, x 2 - x 6⟫ = 1
    rw [real_inner_smul_left, inv_mul_cancel₀ c.ne']

/-- The ten faces and the coordinates give a `Solid` with the given normals, if these have the product `1` with the edge at the tip. -/
theorem solid_of (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) {G : Fin 3 → ℝ³} (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) (one : ∀ l, ⟪G l, ![x 0, x 1, x 2] l - x 6⟫ = 1) : ∃ t f, Solid x q t f G := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  have K := (normalize H hG).2
  have e : (fun l => (⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G l) = G := funext fun l => by rw [one l, inv_one, one_smul]
  exact ⟨t, f, e ▸ K⟩

/-- **The view.** If the view along `p j - τ • p i + μ • p k` shows the faces at the tip and next to it as stated, and the heights `J > 0` of `x j` and `K < E < F` of `x k`, `x (3 + j)`, `x (3 + k)`, then the solid is locally Rupert. -/
theorem view (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q k i < 1) (τ μ : ℝ) (τ0 : 1 - q k i ≤ τ * q k j) (τ1 : τ ≤ 1) (hμ : μ * (q k i + q k j - 1) = q k k * (1 - τ))
    (u : ℝ³) (hu : u = (![x 0, x 1, x 2] j - x 6) - τ • (![x 0, x 1, x 2] i - x 6) + μ • (![x 0, x 1, x 2] k - x 6))
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h)
    (ni : ⟪G i, u⟫ ≤ 0) (nj : 0 < ⟪G j, u⟫) (nk : 0 < ⟪G k, u⟫) (nh : 0 < ⟪h, u⟫)
    (J : 0 < ⟪![x 0, x 1, x 2] j - x 6, u⟫) (KE : ⟪![x 0, x 1, x 2] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫)
    (EF : ⟪![x 3, x 4, x 5] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨pos, H⟩ := normalize H0 hG
  have sc : ∀ l, ⟪(⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G l, u⟫ = (⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ * ⟪G l, u⟫ := fun l => real_inner_smul_left _ _ _
  refine view_solid (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (not_perm hij hjk hik hN) (u := u) b τ0 τ1 hμ ?_ ?_ ?_ ?_ nh J KE EF
  · rw [hu]; change _ = (-τ) • (![x 0, x 1, x 2] i - x 6) + (1 : ℝ) • (![x 0, x 1, x 2] j - x 6) + μ • (![x 0, x 1, x 2] k - x 6); module
  · change ⟪(⟪G i, ![x 0, x 1, x 2] i - x 6⟫)⁻¹ • G i, u⟫ ≤ 0
    rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (pos i)).le ni
  · change 0 < ⟪(⟪G j, ![x 0, x 1, x 2] j - x 6⟫)⁻¹ • G j, u⟫
    rw [sc]; exact mul_pos (inv_pos.2 (pos j)) nj
  · change 0 < ⟪(⟪G k, ![x 0, x 1, x 2] k - x 6⟫)⁻¹ • G k, u⟫
    rw [sc]; exact mul_pos (inv_pos.2 (pos k)) nk

/-! ## The quadrilateral -/

/-- **A quadrilateral view, for positive orientation.** Along `p 0 - a • p 1 - b • p 2` the outline is `x 6`, `x 1`, `x 3`, `x 2`, so `x 1` and `x 2` are lower than `x 3` and the tip. -/
theorem quad_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) {u : ℝ³} (hu : u = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-b) • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) : ⟪x 1 - x 6, u⟫ ≤ ⟪x 3 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ ≤ 0 := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, ⟨d0, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, -, -⟩, -⟩ := H.pos
  have O0 : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
  have φ0 : ⟪f 0, x 0 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 0 0) ?_ p00.le
    linarith only [d0, O0]
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  have ut0 : ⟪t 0, u⟫ = -1 := by rw [hu, T, H.nt0, e1, e2]; ring
  have ut1 : ⟪t 1, u⟫ = a := by rw [hu, T, H.nt1, e3, e4]; ring
  have ut2 : ⟪t 2, u⟫ = b := by rw [hu, T, H.nt2, e5, e6]; ring
  have uf0 : ⟪f 0, u⟫ < 0 := by
    have e : ⟪f 0, u⟫ = ⟪f 0, x 0 - x 6⟫ - a - b := by rw [hu, T, H.nf0, h1]; ring
    linarith only [e, φ0, a0, b0]
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at ut0; norm_num at ut0
  obtain ⟨-, m2, m3, -, -, -, m7, m8⟩ := H.sides hD u 0
  have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  have U' : ⟪u, u⟫ = ⟪x 0 - x 6, u⟫ - a * ⟪x 1 - x 6, u⟫ - b * ⟪x 2 - x 6, u⟫ := by
    nth_rewrite 1 [hu]; rw [TipPiercing.comb']; ring
  have c3 : ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ + q 0 1 * ⟪x 1 - x 6, u⟫ + q 0 2 * ⟪x 2 - x 6, u⟫ := by rw [H.a0, TipPiercing.comb']
  by_contra hc
  refine hN (rim4 (u := u) (v := 0) H.injective hu0 6 1 3 2 (by decide) (m7 (.inl (by rw [ut2]; exact b0)) (.inl (by rw [ut0]; norm_num))) (m2 (.inl n1) (.inl uf0))
    (m3 (.inl n2) (.inl uf0)) (m8 (.inl (by rw [ut1]; exact a0)) (.inl (by rw [ut0]; norm_num))) ?_ ?_)
  · intro k1 _ k3 _
    rw [sub_self, inner_zero_left] at k1
    exact hc ⟨k3, k1⟩
  · intro k1 k2 k3 k4
    rw [sub_self, inner_zero_left] at k1 k3
    rw [c3] at k2 k4
    rw [U'] at U
    generalize ⟪x 0 - x 6, u⟫ = I at *
    generalize ⟪x 1 - x 6, u⟫ = J at *
    generalize ⟪x 2 - x 6, u⟫ = K at *
    have I0 : 0 < I := by linarith only [U, mul_nonneg a0.le k1, mul_nonneg b0.le k3]
    have P := mul_pos p00 I0
    obtain ⟨-, ⟨-, q01, q02⟩, -⟩ : True ∧ (True ∧ 0 < q 0 1 ∧ 0 < q 0 2) ∧ True := ⟨trivial, ⟨trivial, H.pos.1.2.1, H.pos.1.2.2⟩, trivial⟩
    rcases le_total J K with c | c
    · linarith only [P, k2, mul_nonneg q02.le (sub_nonneg.2 c), mul_nonneg (show 0 ≤ q 0 1 + q 0 2 - 1 by linarith only [O0]) k1]
    · linarith only [P, k4, mul_nonneg q01.le (sub_nonneg.2 c), mul_nonneg (show 0 ≤ q 0 1 + q 0 2 - 1 by linarith only [O0]) k3]

/-- **A quadrilateral view.** -/
theorem quad (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) {u : ℝ³} (hu : u = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-b) • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) : ⟪x 1 - x 6, u⟫ ≤ ⟪x 3 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ ≤ 0 := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have k := quad_aux H.neg (by simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]) (fun k => hN (TipPiercing.of_neg k)) a0 b0 (u := -u)
      (by rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
    simpa only [TipPiercing.neg_sub', inner_neg_neg] using k
  · exact quad_aux H hD hN a0 b0 hu n1 n2

/-- **The limit of the quadrilateral views, for `a = 0`, `b = 1`, `c = 2`.** -/
theorem row_solid (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {s : ℝ} (s0 : 0 < s)
    (p1 : 0 < ⟪g 1, x 0 - x 6⟫) (p2 : 0 < ⟪g 2, x 0 - x 6⟫) {u : ℝ³} (hu : u = (x 0 - x 6) - s • (x 2 - x 6))
    (n1 : 0 ≤ ⟪g 1, u⟫) (n2 : 0 ≤ ⟪g 2, u⟫) : ⟪x 1 - x 6, u⟫ ≤ ⟪x 3 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ ≤ 0 := by
  obtain ⟨η, η0, a1, a2, -⟩ := TipPiercing.small (A₁ := ⟪g 1, x 0 - x 6⟫) (B₁ := -1) (A₂ := ⟪g 2, x 0 - x 6⟫) (B₂ := -⟪g 2, x 1 - x 6⟫) (A₃ := 1) (B₃ := 0) p1 p2 one_pos
  -- the view next to `u`
  have near : ∀ e : ℝ, 0 < e → e < 1 → ∀ v, v = u + e • (s • (x 2 - x 6) - η • (x 1 - x 6)) → ⟪x 1 - x 6, v⟫ ≤ ⟪x 3 - x 6, v⟫ ∧ ⟪x 1 - x 6, v⟫ ≤ 0 := by
    intro e e0 e1 v hv
    have m : ∀ m : ℝ³, ⟪m, v⟫ = (1 - e) * ⟪m, u⟫ + e * (⟪m, x 0 - x 6⟫ - η * ⟪m, x 1 - x 6⟫) := fun m => by
      rw [hv, hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    refine quad H hN (a := e * η) (b := (1 - e) * s) (mul_pos e0 η0) (mul_pos (sub_pos.2 e1) s0) (by rw [hv, hu]; module) ?_ ?_
    · rw [m, H.ng1]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 e1.le) n1) (mul_pos e0 (by linarith only [a1]))
    · rw [m]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 e1.le) n2) (mul_pos e0 (by linarith only [a2]))
  have lim : ∀ A B : ℝ, (∀ e : ℝ, 0 < e → e < 1 → 0 ≤ A + e * B) → 0 ≤ A := by
    intro A B h
    by_contra! k
    obtain ⟨e, e0, b1, b2, -⟩ := TipPiercing.small (A₁ := -A) (B₁ := -B) (A₂ := 1) (B₂ := -1) (A₃ := 1) (B₃ := 0) (neg_pos.2 k) one_pos one_pos
    linarith only [h e e0 (by linarith only [b2]), b1]
  obtain ⟨d, hd⟩ : ∃ d, d = s • (x 2 - x 6) - η • (x 1 - x 6) := ⟨_, rfl⟩
  constructor
  · refine sub_nonneg.1 (lim _ (⟪x 3 - x 6, d⟫ - ⟪x 1 - x 6, d⟫) fun e e0 e1 => ?_)
    have k := (near e e0 e1 (u + e • d) (by rw [hd])).1
    simp only [inner_add_right, real_inner_smul_right] at k
    linarith only [k]
  · refine neg_nonneg.1 (lim _ (-⟪x 1 - x 6, d⟫) fun e e0 e1 => ?_)
    have k := (near e e0 e1 (u + e • d) (by rw [hd])).2
    simp only [inner_add_right, real_inner_smul_right] at k
    linarith only [k]

/-- **The row of a quadrilateral.** The solid is not locally Rupert, and `a`, `b`, `c` are different. Let `u = p a - s • p c` with `0 < s`. If the normals of the faces with only `x b` and only `x c` have a positive product with `p a` and a nonnegative
product with `u`, then in the direction `u` the vertex `x b` is not higher than `x (3 + a)`, and not higher than the tip. -/
theorem row (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (s : ℝ) (s0 : 0 < s)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l))
    (p1 : 0 < ⟪G b, ![x 0, x 1, x 2] a - x 6⟫) (p2 : 0 < ⟪G c, ![x 0, x 1, x 2] a - x 6⟫)
    (u : ℝ³) (hu : u = (![x 0, x 1, x 2] a - x 6) - s • (![x 0, x 1, x 2] c - x 6)) (n1 : 0 ≤ ⟪G b, u⟫) (n2 : 0 ≤ ⟪G c, u⟫) :
    ⟪![x 0, x 1, x 2] b - x 6, u⟫ ≤ ⟪![x 3, x 4, x 5] a - x 6, u⟫ ∧ ⟪![x 0, x 1, x 2] b - x 6, u⟫ ≤ 0 := by
  obtain ⟨t, f, g, H0⟩ := exists_solid faces hq
  obtain ⟨pos, H⟩ := normalize H0 hG
  have sc : ∀ l v, ⟪(⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G l, v⟫ = (⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ * ⟪G l, v⟫ := fun l v => real_inner_smul_left _ _ _
  refine row_solid (H.perm hab hbc hac) (not_perm hab hbc hac hN) s0 (u := u) ?_ ?_ hu ?_ ?_
  · change 0 < ⟪(⟪G b, ![x 0, x 1, x 2] b - x 6⟫)⁻¹ • G b, ![x 0, x 1, x 2] a - x 6⟫
    rw [sc]; exact mul_pos (inv_pos.2 (pos b)) p1
  · change 0 < ⟪(⟪G c, ![x 0, x 1, x 2] c - x 6⟫)⁻¹ • G c, ![x 0, x 1, x 2] a - x 6⟫
    rw [sc]; exact mul_pos (inv_pos.2 (pos c)) p2
  · change 0 ≤ ⟪(⟪G b, ![x 0, x 1, x 2] b - x 6⟫)⁻¹ • G b, u⟫
    rw [sc]; exact mul_nonneg (inv_pos.2 (pos b)).le n1
  · change 0 ≤ ⟪(⟪G c, ![x 0, x 1, x 2] c - x 6⟫)⁻¹ • G c, u⟫
    rw [sc]; exact mul_nonneg (inv_pos.2 (pos c)).le n2

/-! ## The rows from altitudes, and the height `J` -/

theorem sum_three' {M : Type*} [AddCommMonoid M] (F : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ l, F l = F i + F j + F k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hij) <;> (try exact absurd rfl hjk) <;> (try exact absurd rfl hik) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> abel

/-- **The rows of an altitude.** For the altitude from the tip in the face with the edges to `x i` and `x j`, if the normal of the face with only `x j` does not have a negative product with `p i`. -/
theorem row_altitude (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (G : ℝ³) (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G) (n : 0 ≤ ⟪G, p i⟫)
    (X Y U V W : ℝ) (hX : X = ⟪p i, p i⟫) (hY : Y = ⟪p j, p j⟫) (hU : U = -⟪p i, p j⟫) (hV : V = -⟪p i, p k⟫) (hW : W = -⟪p j, p k⟫) :
    0 ≤ (q i i + q i j - 1) * (X * Y - U ^ 2) - q i k * ((Y + U) * V + (X + U) * W) ∧ 0 < X * Y - U ^ 2 ∧ 0 < X ∧ 0 < Y ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  have X0 : 0 < X := by
    rw [hX, hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases i <;> exact H.injective.ne (by decide)))
  have Y0 : 0 < Y := by
    rw [hY, hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases j <;> exact H.injective.ne (by decide)))
  have U0 : 0 ≤ U := by rw [hU, hp, hp, neg_nonneg]; exact no_acute_perm hij hjk hik H hh hN B
  have V0 : 0 ≤ V := by rw [hV, hp, hp, neg_nonneg]; exact no_acute_perm hik hjk.symm hij H hh hN B
  have W0 : 0 ≤ W := by rw [hW, hp, hp, neg_nonneg]; exact no_acute_perm hjk hik.symm hij.symm H hh hN B
  have Gj : 0 < ⟪G, p j⟫ := by
    have := (MinimalityExtra.Below.exists_solid_with (nine_of_ten faces) hq j hG).1
    rwa [hp]
  obtain ⟨u, hu⟩ : ∃ u, u = (Y + U) • p i + (X + U) • p j := ⟨_, rfl⟩
  have Gu : 0 < ⟪G, u⟫ := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg Y0.le U0) n) (mul_pos (add_pos_of_pos_of_nonneg X0 U0) Gj)
  have A := MinimalityExtra.altitudeForCoordinatesBelowOneAtAnyMetric x q faces hq B hN i j hij u G (by
    rw [hu, hY, hX, hU]
    have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp, hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
    simp only [e2, ← hp, inner_sub_right, real_inner_comm (p i) (p j)]
    module) hG Gu
  have cij : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, hU, neg_neg]
  have cki : ⟪p k, p i⟫ = -V := by rw [real_inner_comm, hV, neg_neg]
  have ckj : ⟪p k, p j⟫ = -W := by rw [real_inner_comm, hW, neg_neg]
  have cij' : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have ui : ⟪p i, u⟫ = X * Y - U ^ 2 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hX, cij']; ring
  have uj : ⟪p j, u⟫ = X * Y - U ^ 2 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hY, cij]; ring
  have uk : ⟪p k, u⟫ = -((Y + U) * V + (X + U) * W) := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, cki, ckj]; ring
  have D : 0 < X * Y - U ^ 2 := by
    have s : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun z => by rw [z, inner_zero_right] at Gu; exact lt_irrefl _ Gu
    have e : ⟪u, u⟫ = (Y + U + (X + U)) * (X * Y - U ^ 2) := by
      nth_rewrite 1 [hu]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ui, uj]; ring
    exact pos_of_mul_pos_right (e ▸ s) (by linarith only [X0, Y0, U0])
  have c := hq i
  rw [sum_three' _ hij hjk hik] at c
  simp only [← hp] at c
  have e : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i = q i i • p i + q i j • p j + q i k • p k - p i := by
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) (![x 0, x 1, x 2] i) (x 6), ← hp i, c]
  rw [e, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ui, uj, uk] at A
  exact ⟨by linarith only [A], D, X0, Y0, U0, V0, W0⟩

/-- **The short row of an altitude**, `q i j * U ≤ (q i i + q i j - 1) * Y` in the letters of `row_altitude` with other indices: for the altitude in the face with the edges to `x k` and `x j`. -/
theorem row_altitude_short {l s t Y Z U V W : ℝ} (l0 : 0 < l) (Y0 : 0 < Y) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (W0 : 0 ≤ W) (Z0 : 0 < Z) (D : 0 < Z * Y - W ^ 2)
    (A : 0 ≤ (t + s - 1) * (Z * Y - W ^ 2) - l * ((Y + W) * V + (Z + W) * U)) : l * U ≤ (t + s - 1) * Y := by
  have c : 0 ≤ t + s - 1 := by
    refine nonneg_of_mul_nonneg_left (b := Z * Y - W ^ 2) ?_ D
    have := mul_nonneg l0.le (add_nonneg (mul_nonneg (add_nonneg Y0.le W0) V0) (mul_nonneg (add_nonneg Z0.le W0) U0))
    linarith only [A, this]
  refine le_of_mul_le_mul_right (a := Z + W) ?_ (add_pos_of_pos_of_nonneg Z0 W0)
  have a := mul_nonneg c (add_nonneg (mul_nonneg Y0.le W0) (sq_nonneg W))
  have b := mul_nonneg l0.le (mul_nonneg (add_nonneg Y0.le W0) V0)
  linarith only [A, a, b]

/-- **The height of `x j` is positive.** The view is along `p j - τ • p i + μ • p k` with `0 ≤ τ` and `0 ≤ μ ≤ c k / (1 - c k)`. -/
theorem height_pos (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (G : ℝ³) (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G) (n : 0 ≤ ⟪G, p j⟫)
    (τ μ : ℝ) (τ0 : 0 ≤ τ) (μ0 : 0 ≤ μ) (μ1 : μ * (q k i + q k j - 1) ≤ q k k) :
    0 < ⟪p j, p j - τ • p i + μ • p k⟫ := by
  obtain ⟨A, D, Y0, X0, U0, W0, V0⟩ := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp G hG n _ _ _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten faces) hq
  have N := H.nums
  have Rj := N.height j
  have Rk := N.height k
  have S := MinimalityExtra.Below.sum_le H.toCap (not_opens hN)
  rw [RightAngledTipBounds.sum_three (fun l => q l l / (∑ m, q l m - 1)) hij hjk hik] at S
  have Ri := N.height i
  have ci : 0 < q i i / (∑ m, q i m - 1) := div_pos (N.pos i i) Ri
  have S' : q j j / (∑ m, q j m - 1) + q k k / (∑ m, q k m - 1) ≤ 1 := by linarith only [S, ci]
  rw [div_add_div _ _ Rj.ne' Rk.ne', div_le_one (mul_pos Rj Rk),
    RightAngledTipBounds.sum_three _ hij.symm hik hjk, RightAngledTipBounds.sum_three _ hik.symm hij hjk.symm] at S'
  rw [RightAngledTipBounds.sum_three _ hij.symm hik hjk] at Rj
  rw [RightAngledTipBounds.sum_three _ hik.symm hij hjk.symm] at Rk
  have e : ⟪p j, p j - τ • p i + μ • p k⟫ = ⟪p j, p j⟫ + τ * -⟪p j, p i⟫ - μ * -⟪p j, p k⟫ := by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [e]
  have r1 := B j i hij.symm
  have d0 := N.pos j j
  have r0 := N.pos j i
  have e0 := N.pos j k
  have t0 := N.pos k k
  generalize ⟪p j, p j⟫ = Y at *
  generalize ⟪p i, p i⟫ = X at *
  generalize -⟪p j, p i⟫ = U at *
  generalize -⟪p i, p k⟫ = V at *
  generalize -⟪p j, p k⟫ = W at *
  generalize q j j = d at *
  generalize q j i = r at *
  generalize q j k = e at *
  generalize q k k = t at *
  generalize q k i = l at *
  generalize q k j = s at *
  have md : μ * d ≤ r + e - 1 := by
    have Rm : 0 < l + s - 1 := by
      have : d * (t + l + s - 1) ≤ (d + r + e - 1) * (l + s - 1) - t * 0 - (t * (d + r + e - 1) - t * (d + r + e - 1)) := by
        nlinarith only [S', mul_pos t0 (show 0 < d + r + e - 1 from Rj)]
      refine pos_of_mul_pos_right (a := d + r + e - 1) ?_ Rj.le
      nlinarith only [S', mul_pos d0 Rk, mul_pos t0 Rj]
    have a : d * (t + l + s - 1) ≤ (d + r + e - 1) * (l + s - 1) := by linarith only [S']
    have b : t * (d + r + e - 1) ≤ (t + l + s - 1) * (r + e - 1) := by linarith only [S']
    have c : μ * d * (t + l + s - 1) ≤ (r + e - 1) * (t + l + s - 1) := by
      have c1 := mul_le_mul_of_nonneg_left a μ0
      have c2 := mul_le_mul_of_nonneg_right μ1 Rj.le
      linarith only [c1, c2, b]
    exact le_of_mul_le_mul_right c Rk
  have W1 : e * W ≤ max (d + r - 1) 0 * Y := by
    refine le_of_mul_le_mul_right (a := X + U) ?_ (add_pos_of_pos_of_nonneg X0 U0)
    have a1 := mul_le_mul_of_nonneg_right (le_max_left (d + r - 1) 0) D.le
    have a2 := mul_nonneg (le_max_right (d + r - 1) 0) (add_nonneg (mul_nonneg Y0.le U0) (sq_nonneg U))
    have a3 := mul_nonneg e0.le (mul_nonneg (add_nonneg Y0.le U0) V0)
    linarith only [A, a1, a2, a3]
  have key : μ * W < Y := by
    refine lt_of_mul_lt_mul_left (a := e) ?_ e0.le
    have m : μ * max (d + r - 1) 0 < e := by
      rcases le_total (d + r - 1) 0 with c | c
      · rw [max_eq_right c, mul_zero]; exact e0
      · rw [max_eq_left c]
        refine lt_of_mul_lt_mul_left (a := d) ?_ d0.le
        have a := mul_le_mul_of_nonneg_right md c
        have b := mul_pos (sub_pos.2 r1) (show 0 < d + r + e - 1 from Rj)
        linarith only [a, b]
    have a := mul_le_mul_of_nonneg_left W1 μ0
    have b := mul_lt_mul_of_pos_right m Y0
    linarith only [a, b]
  linarith only [key, mul_nonneg τ0 U0]

/-! ## The certificate -/

/-- The inequalities for one of the two multipliers `B` and one triple `(α, β, γ)`. The letters are `r = q j i`, `d = q j j`, `e = q j k`, `l = q k i`, `s = q k j`, `t = q k k`, and `C = (t + s - 1) / l`. -/
def Test (r d e l s t τ μ L b α β γ B : ℝ) : Prop :=
  let A := (γ * μ + B * t) / (L * e)
  let N := -α + β * τ + B * b * (1 - s) - A * (1 - r)
  0 ≤ B ∧ 0 ≤ A ∧ α * τ ≤ b * l * B ∧ 0 ≤ -α * μ - γ * τ + B * (l - b * t) + A * (1 - r) * L ∧ 0 ≤ γ - β * μ - B * (1 - s) + A * (e - L * d) ∧
    0 < β - A * d ∧ 0 < β - A * d + (t + s - 1) / l * N

/-- **The certificate.** The rows `Q₁`, `Q₂` of the two quadrilaterals and `Q₃` of the altitude give `α * I + β * J - γ * K > 0`. -/
theorem certificate {r d e l s t τ μ L b α β γ B X Y Z U V W : ℝ} (T : Test r d e l s t τ μ L b α β γ B) (Le : L * e ≠ 0) (l0 : 0 < l)
    (X0 : 0 < X) (Y0 : 0 < Y) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (W0 : 0 ≤ W)
    (Q1 : 0 ≤ d * Y - L * e * Z + (1 - r) * U - (1 - r) * L * V + (L * d - e) * W)
    (Q2 : 0 ≤ t * Z - b * l * X - b * (1 - s) * U + (b * t - l) * V + (1 - s) * W)
    (Q3 : l * U ≤ (t + s - 1) * Y) :
    0 < α * (-τ * X - U - μ * V) + β * (Y + τ * U - μ * W) - γ * (μ * Z + τ * V - W) := by
  obtain ⟨B0, A0, hX, hP, hQ, hY, hN⟩ := T
  obtain ⟨A, hA⟩ : ∃ A, A = (γ * μ + B * t) / (L * e) := ⟨_, rfl⟩
  rw [← hA] at A0 hP hQ hY hN
  have hAL : A * (L * e) = γ * μ + B * t := by rw [hA, div_mul_cancel₀ _ Le]
  obtain ⟨C, hC⟩ : ∃ C, C = (t + s - 1) / l := ⟨_, rfl⟩
  rw [← hC] at hN
  have UC : U ≤ C * Y := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ l0, mul_comm U]; exact Q3
  obtain ⟨N, eN⟩ : ∃ N, N = -α + β * τ + B * b * (1 - s) - A * (1 - r) := ⟨_, rfl⟩
  rw [← eN] at hN
  have id : α * (-τ * X - U - μ * V) + β * (Y + τ * U - μ * W) - γ * (μ * Z + τ * V - W) =
      (b * l * B - α * τ) * X + ((β - A * d) * Y + N * U) + (-α * μ - γ * τ + B * (l - b * t) + A * (1 - r) * L) * V + (γ - β * μ - B * (1 - s) + A * (e - L * d)) * W
        + A * (d * Y - L * e * Z + (1 - r) * U - (1 - r) * L * V + (L * d - e) * W) + B * (t * Z - b * l * X - b * (1 - s) * U + (b * t - l) * V + (1 - s) * W) := by
    rw [eN]; linear_combination Z * hAL
  have main : 0 < (β - A * d) * Y + N * U := by
    rcases le_total 0 N with n | n
    · exact add_pos_of_pos_of_nonneg (mul_pos hY Y0) (mul_nonneg n U0)
    · have a := mul_le_mul_of_nonpos_left UC n
      have c := mul_pos hN Y0
      linarith only [a, c]
  rw [id]
  have a := mul_nonneg (sub_nonneg.2 hX) X0.le
  have c := mul_nonneg hP V0
  have d' := mul_nonneg hQ W0
  have e1 := mul_nonneg A0 Q1
  have e2 := mul_nonneg B0 Q2
  linarith only [main, a, c, d', e1, e2]

/-! ## The theorem -/

/-- **One split.** The view is along `u = p j - τ • p i + μ • p k`, and `h` is an outer normal of the face away from the tip with a positive product with `u`. -/
theorem oneSplit (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) (n : Fin 3 → Fin 3 → ℝ) (hn : ∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) (one : ∀ l, n l l = 1)
    (nki : n k i ≤ 0) (njk : 0 < n j k) (L b : ℝ) (L0 : 0 < L) (L1 : L ≤ n k j) (L2 : L * n i k ≤ n i j) (b0 : 0 < b) (b1 : b ≤ n i k) (b2 : b * n j i ≤ n j k)
    (τ μ : ℝ) (τ0 : 1 - q k i ≤ τ * q k j) (τ1 : τ ≤ 1) (hμ : μ * (q k i + q k j - 1) = q k k * (1 - τ))
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (nh : 0 < ⟪h, (![x 0, x 1, x 2] j - x 6) - τ • (![x 0, x 1, x 2] i - x 6) + μ • (![x 0, x 1, x 2] k - x 6)⟫)
    (B₁ B₂ : ℝ) (T1 : Test (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) τ μ L b (q j i) (q j j) (1 - q j k) B₁)
    (T2 : Test (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) τ μ L b (q k i - q j i) (q k j - q j j) (q j k - q k k) B₂) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hn]; exact one l)
  have N := H.nums
  have pos : ∀ l m, 0 < q l m := N.pos
  have nlt : ∀ l m, l ≠ m → n l m < 1 := fun l m h => by rw [hn]; exact N.below l m h
  have Rk : 0 < q k i + q k j - 1 := by
    have := Cap.one (H.perm hik.symm hij hjk.symm).toCap (not_perm hik.symm hij hjk.symm hN)
    exact sub_pos.2 this
  have x0 : 0 < 1 - q k i := sub_pos.2 (B k i hik.symm)
  have tau : 0 < τ := pos_of_mul_pos_left (x0.trans_le τ0) (pos k j).le
  have mu : 0 ≤ μ := by
    refine nonneg_of_mul_nonneg_left (b := q k i + q k j - 1) ?_ Rk
    rw [hμ]; exact mul_nonneg (pos k k).le (sub_nonneg.2 τ1)
  have nij : 0 < n i j := (mul_pos L0 (b0.trans_le b1)).trans_le L2
  obtain ⟨u, hu⟩ : ∃ u, u = p j - τ • p i + μ • p k := ⟨_, rfl⟩
  rw [← hp, ← hp, ← hp, ← hu] at nh
  have inn : ∀ l m, ⟪G l, p m⟫ = n l m := fun l m => by rw [hp, hn]
  have gu : ∀ l, ⟪G l, u⟫ = n l j - τ * n l i + μ * n l k := fun l => by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inn]
  -- the rows
  have J := height_pos x q faces hq B hN i j k hij hjk hik p hp (G i) (hG i) (by rw [inn]; exact nij.le) τ μ tau.le mu
    (by rw [hμ]; exact mul_le_of_le_one_right (pos k k).le (by linarith only [tau]))
  rw [← hu] at J
  have R1 := (row x q (nine_of_ten faces) hq hN j i k hij.symm hik hjk L L0 G hG
    (by rw [← hp, inn]; exact nij) (by rw [← hp, inn]; exact L0.trans_le L1) (p j - L • p k) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [L2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [L1])).1
  have R2 := (row x q (nine_of_ten faces) hq hN k j i hjk.symm hij.symm hik.symm b b0 G hG
    (by rw [← hp, inn]; exact njk) (by rw [← hp, inn]; exact b0.trans_le b1) (p k - b • p i) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [b2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [b1])).1
  obtain ⟨A, D, Z0, Y0, W0, -, -⟩ := row_altitude x q faces hq B hN k j i hjk.symm hij.symm hik.symm p hp (G j) (hG j) (by rw [inn]; exact njk.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨-, -, -, X0, V0, -, U0⟩ := row_altitude x q faces hq B hN k i j hik.symm hij hjk.symm p hp (G i) (hG i)
    (by rw [inn]; exact b0.le.trans b1) _ _ _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = -⟪p j, p k⟫ := ⟨_, rfl⟩
  have eji : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, hU, neg_neg]
  have eki : ⟪p k, p i⟫ = -V := by rw [real_inner_comm, hV, neg_neg]
  have ekj : ⟪p k, p j⟫ = -W := by rw [real_inner_comm, hW, neg_neg]
  have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have eik : ⟪p i, p k⟫ = -V := by rw [hV, neg_neg]
  have ejk : ⟪p j, p k⟫ = -W := by rw [hW, neg_neg]
  simp only [eji, eki, ekj, ← hX, ← hY, ← hZ, ← hU, neg_neg] at A D Z0 Y0 W0 X0 U0 V0
  have Aj : ![x 3, x 4, x 5] j - x 6 = q j i • p i + q j j • p j + q j k • p k := by
    rw [hq j, sum_three' _ hij.symm hik hjk]; simp only [hp]; abel
  have Ak : ![x 3, x 4, x 5] k - x 6 = q k i • p i + q k j • p j + q k k • p k := by
    rw [hq k, sum_three' _ hik.symm hij hjk.symm]; simp only [hp]; abel
  have Q3 := row_altitude_short (pos k i) Y0 U0 V0 W0 Z0 D A
  have Q1 : 0 ≤ q j j * Y - L * q j k * Z + (1 - q j i) * U - (1 - q j i) * L * V + (L * q j j - q j k) * W := by
    rw [← hp, Aj] at R1
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eij, eik, ejk, ekj, ← hY, ← hZ] at R1
    linarith only [R1]
  have Q2 : 0 ≤ q k k * Z - b * q k i * X - b * (1 - q k j) * U + (b * q k k - q k i) * V + (1 - q k j) * W := by
    rw [← hp, Ak] at R2
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eji, eki, ejk, eik, ← hX, ← hZ] at R2
    linarith only [R2]
  have Le : L * q j k ≠ 0 := (mul_pos L0 (pos j k)).ne'
  have EK := certificate T1 Le (pos k i) X0 Y0 U0 V0 W0 Q1 Q2 Q3
  have FE := certificate T2 Le (pos k i) X0 Y0 U0 V0 W0 Q1 Q2 Q3
  have hI : ⟪p i, u⟫ = -τ * X - U - μ * V := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hX, eij, eik]; ring
  have hJ : ⟪p j, u⟫ = Y + τ * U - μ * W := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hY, eji, ejk]; ring
  have hK : ⟪p k, u⟫ = μ * Z + τ * V - W := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hZ, eki, ekj]; ring
  have hE : ⟪![x 3, x 4, x 5] j - x 6, u⟫ = q j i * ⟪p i, u⟫ + q j j * ⟪p j, u⟫ + q j k * ⟪p k, u⟫ := by rw [Aj, TipPiercing.comb']
  have hF : ⟪![x 3, x 4, x 5] k - x 6, u⟫ = q k i * ⟪p i, u⟫ + q k j * ⟪p j, u⟫ + q k k * ⟪p k, u⟫ := by rw [Ak, TipPiercing.comb']
  have nkj : 0 < n k j := L0.trans_le L1
  have lki := mul_nonpos_of_nonneg_of_nonpos tau.le nki
  refine hN (view x q faces hq i j k hij hjk hik (B k i hik.symm) τ μ τ0 τ1 hμ u (by rw [hu, hp, hp, hp]) G hG h hh ?_ ?_ ?_ nh (by rwa [← hp]) ?_ ?_)
  · rw [gu, one, mul_one]
    have F : q k i + q k j * n i j + q k k * n i k = 1 := by
      have := Cap.excess H.toCap
      have c : ⟪G i, ![x 3, x 4, x 5] k - x 6⟫ = 1 := by
        rw [← one i, hn]
        have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
        have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
        have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
        fin_cases i <;> fin_cases k <;> first
          | exact absurd rfl hik
          | exact same h0 (by decide) (by decide)
          | exact same h1 (by decide) (by decide)
          | exact same h2 (by decide) (by decide)
      rw [hq k, sum_three' _ hik.symm hij hjk.symm] at c
      simp only [← hp, inner_add_right, real_inner_smul_right, inn, one, mul_one] at c
      linear_combination c
    have id : q k j * (q k i + q k j - 1) * (n i j - τ + μ * n i k) = (1 - q k i - τ * q k j) * (q k i + q k j - 1 + q k k * n i k) := by
      linear_combination (q k i + q k j - 1) * F + q k j * n i k * hμ
    refine nonpos_of_mul_nonpos_right (a := q k j * (q k i + q k j - 1)) ?_ (mul_pos (pos k j) Rk)
    rw [id]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [τ0]) (add_nonneg Rk.le (mul_nonneg (pos k k).le (b0.le.trans b1)))
  · rw [gu, one]
    have a := mul_le_mul_of_nonneg_right τ1 (pos k j).le
    have c : τ * n j i < 1 := by
      rcases le_total 0 (n j i) with m | m
      · exact (mul_le_of_le_one_left m τ1).trans_lt (nlt j i hij.symm)
      · exact (mul_nonpos_of_nonneg_of_nonpos tau.le m).trans_lt one_pos
    linarith only [c, mul_nonneg mu njk.le]
  · rw [gu, one]; linarith only [lki, nkj, mu]
  · rw [← hp, hE, hI, hJ, hK]; linarith only [EK]
  · rw [hE, hF, hI, hJ, hK]; linarith only [FE]

/-! ## The view along an edge -/

/-- The end `τ = (1 - q k i) / q k j` of the interval is the direction of the edge from `x i` to `x (3 + k)`. -/
theorem edge_direction (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s0 : q k j ≠ 0) :
    ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i = q k j • ((![x 0, x 1, x 2] j - x 6) - ((1 - q k i) / q k j) • (![x 0, x 1, x 2] i - x 6) + (q k k / q k j) • (![x 0, x 1, x 2] k - x 6)) := by
  rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] k) (![x 0, x 1, x 2] i) (x 6), hq k, sum_three' _ hik.symm hij hjk.symm]
  generalize ![x 0, x 1, x 2] i - x 6 = a
  generalize ![x 0, x 1, x 2] j - x 6 = c
  generalize ![x 0, x 1, x 2] k - x 6 = d
  simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ s0]
  module

/-- **The view along an edge from the base to the cap.** Let `u = x (3 + k) - x i`. If the normal of the face with only `x k` does not have a positive product with `p i`, and the heights in the direction `u` satisfy `J > 0` for `x j` and `K < E < F` for `x k`,
`x (3 + j)`, `x (3 + k)`, then the solid is locally Rupert. -/
theorem edge_view (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q k i < 1) (bj : q j k < 1)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m) (nki : ⟪m, ![x 0, x 1, x 2] i - x 6⟫ ≤ 0)
    (u : ℝ³) (hu : u = ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i)
    (J : 0 < ⟪![x 0, x 1, x 2] j - x 6, u⟫) (KE : ⟪![x 0, x 1, x 2] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫)
    (EF : ⟪![x 3, x 4, x 5] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  have N := H0.nums
  have s0 : 0 < q k j := N.pos k j
  have Rk : 0 < q k i + q k j - 1 := by
    have := Cap.one (H0.perm hik.symm hij hjk.symm).toCap (not_perm hik.symm hij hjk.symm hN)
    exact sub_pos.2 this
  -- the normals of the faces
  have hG : ∀ l : Fin 3, ∃ G : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) G ∧ (l = k → G = m) := fun l => by
    by_cases e : l = k
    · exact ⟨m, e ▸ hm, fun _ => rfl⟩
    · obtain ⟨G, a⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (by fin_cases l <;> decide)
      exact ⟨G, a, fun c => absurd c e⟩
  choose G hG hGm using hG
  have Gk : G k = m := hGm k rfl
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  -- a vertex away from the tip has the same product as `x l` with the normal of a face that contains it
  have on : ∀ l a : Fin 3, l ≠ a → ⟪G l, ![x 3, x 4, x 5] a - x 6⟫ = ⟪G l, ![x 0, x 1, x 2] l - x 6⟫ := fun l a la => by
    have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
    have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
    have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
    fin_cases l <;> fin_cases a <;> first
      | exact absurd rfl la
      | exact same h0 (by decide) (by decide)
      | exact same h1 (by decide) (by decide)
      | exact same h2 (by decide) (by decide)
  have below : ∀ l a : Fin 3, l ≠ a → ⟪G l, ![x 0, x 1, x 2] a - x 6⟫ < ⟪G l, ![x 0, x 1, x 2] l - x 6⟫ := fun l a la => by
    have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
    have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
    have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
    fin_cases l <;> fin_cases a <;> first
      | exact absurd rfl la
      | exact less h0 (by decide) (by decide)
      | exact less h1 (by decide) (by decide)
      | exact less h2 (by decide) (by decide)
  have pos := (normalize H0 hG).1
  have top : ⟪h, ![x 0, x 1, x 2] i - x 6⟫ < ⟪h, ![x 3, x 4, x 5] k - x 6⟫ := by
    fin_cases i <;> fin_cases k <;> exact less hh (by decide) (by decide)
  have hu' : u = (![x 3, x 4, x 5] k - x 6) - (![x 0, x 1, x 2] i - x 6) := by rw [hu]; abel
  have nk : 0 < ⟪G k, u⟫ := by
    have c := on k j hjk.symm
    rw [hq j, sum_three' _ hij.symm hik hjk] at c
    simp only [inner_add_right, real_inner_smul_right] at c
    have d := on k k
    rw [hu', inner_sub_right, hq k, sum_three' _ hik.symm hij hjk.symm]
    simp only [inner_add_right, real_inner_smul_right]
    have ni : ⟪G k, ![x 0, x 1, x 2] i - x 6⟫ ≤ 0 := by rw [Gk]; exact nki
    have pk := pos k
    have nj : 0 < ⟪G k, ![x 0, x 1, x 2] j - x 6⟫ := by
      refine pos_of_mul_pos_right (a := q j j) ?_ (N.pos j j).le
      linarith only [c, mul_nonpos_of_nonneg_of_nonpos (N.pos j i).le ni, mul_pos (sub_pos.2 bj) pk]
    linarith only [mul_pos s0 nj, mul_pos (N.pos k k) pk, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b.le) ni, mul_pos (sub_pos.2 b) (N.pos k i), show 0 ≤ -((1 - q k i) * ⟪G k, ![x 0, x 1, x 2] i - x 6⟫) from neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b.le) ni)]
  have e := edge_direction x q hq i j k hij hjk hik s0.ne'
  rw [← hu] at e
  obtain ⟨v, hv⟩ : ∃ v, v = (![x 0, x 1, x 2] j - x 6) - ((1 - q k i) / q k j) • (![x 0, x 1, x 2] i - x 6) + (q k k / q k j) • (![x 0, x 1, x 2] k - x 6) := ⟨_, rfl⟩
  rw [← hv] at e
  have down : ∀ w : ℝ³, 0 < ⟪w, u⟫ → 0 < ⟪w, v⟫ := fun w a => by
    rw [e, real_inner_smul_right] at a; exact pos_of_mul_pos_right a s0.le
  have down' : ∀ a c : ℝ³, ⟪a, u⟫ < ⟪c, u⟫ → ⟪a, v⟫ < ⟪c, v⟫ := fun a c h => by
    rw [e, real_inner_smul_right, real_inner_smul_right] at h; exact lt_of_mul_lt_mul_left h s0.le
  refine hN (view x q faces hq i j k hij hjk hik b ((1 - q k i) / q k j) (q k k / q k j) (by rw [div_mul_cancel₀ _ s0.ne'])
    (by rw [div_le_one s0]; linarith only [Rk]) (by field_simp; ring) v hv G hG h hh ?_ (down _ ?_) (down _ nk) (down _ ?_) (down _ J) (down' _ _ KE) (down' _ _ EF))
  · have a : ⟪G i, u⟫ = 0 := by rw [hu', inner_sub_right, on i k hik, sub_self]
    rw [e, real_inner_smul_right] at a
    rw [(mul_eq_zero.1 a).resolve_left s0.ne']
  · rw [hu', inner_sub_right]
    have a : ⟪G j, ![x 3, x 4, x 5] k - x 6⟫ = ⟪G j, ![x 0, x 1, x 2] j - x 6⟫ := on j k hjk
    linarith only [a, below j i hij.symm]
  · rw [hu', inner_sub_right]; exact sub_pos.2 top

/-- **One split, for the view along an edge.** As `oneSplit` with `τ = (1 - q k i) / q k j`, without a condition on the face away from the tip. -/
theorem oneSplit_edge (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) (n : Fin 3 → Fin 3 → ℝ) (hn : ∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) (one : ∀ l, n l l = 1)
    (nki : n k i ≤ 0) (njk : 0 < n j k) (L b : ℝ) (L0 : 0 < L) (L1 : L ≤ n k j) (L2 : L * n i k ≤ n i j) (b0 : 0 < b) (b1 : b ≤ n i k) (b2 : b * n j i ≤ n j k)
    (B₁ B₂ : ℝ) (T1 : Test (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) ((1 - q k i) / q k j) (q k k / q k j) L b (q j i) (q j j) (1 - q j k) B₁)
    (T2 : Test (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) ((1 - q k i) / q k j) (q k k / q k j) L b (q k i - q j i) (q k j - q j j) (q j k - q k k) B₂) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hn]; exact one l)
  have s0 : 0 < q k j := H.nums.pos k j
  have Rk : 0 < q k i + q k j - 1 := by
    have := Cap.one (H.perm hik.symm hij hjk.symm).toCap (not_perm hik.symm hij hjk.symm hN)
    exact sub_pos.2 this
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  have top : ⟪h, ![x 0, x 1, x 2] i - x 6⟫ < ⟪h, ![x 3, x 4, x 5] k - x 6⟫ := by
    fin_cases i <;> fin_cases k <;> exact less hh (by decide) (by decide)
  refine hN (oneSplit x q faces hq B i j k hij hjk hik G hG n hn one nki njk L b L0 L1 L2 b0 b1 b2 ((1 - q k i) / q k j) (q k k / q k j) (by rw [div_mul_cancel₀ _ s0.ne'])
    (by rw [div_le_one s0]; linarith only [Rk]) (by field_simp; ring) h hh ?_ B₁ B₂ T1 T2)
  refine pos_of_mul_pos_right (a := q k j) ?_ s0.le
  rw [← real_inner_smul_right, ← edge_direction x q hq i j k hij hjk hik s0.ne',
    ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] k) (![x 0, x 1, x 2] i) (x 6), inner_sub_right]
  exact sub_pos.2 top

/-! ## An example -/

/-- The solid with the tip at the origin, right angles at the tip, unit edges there, and the rows `(.70, .91, .96)`, `(.85, .15, .92)`, `(.99, .98, .03)`. -/
noncomputable def example34 : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[70/100, 91/100, 96/100], !₂[85/100, 15/100, 92/100], !₂[99/100, 98/100, 3/100], !₂[0, 0, 0]]

/-- The coordinates of `x 3`, `x 4`, `x 5` of `example34`. -/
noncomputable def example34q : Fin 3 → Fin 3 → ℝ := ![![70/100, 91/100, 96/100], ![85/100, 15/100, 92/100], ![99/100, 98/100, 3/100]]

/-- The outer normals of the faces next to the tip of `example34`. -/
noncomputable def example34G : Fin 3 → ℝ³ := ![!₂[1, 47/8971, 1455/8971], !₂[55/3098, 1, 751/9294], !₂[668/6685, -44/1337, 1]]

/-- Their products with the edges at the tip. -/
noncomputable def example34n : Fin 3 → Fin 3 → ℝ := ![![1, 47/8971, 1455/8971], ![55/3098, 1, 751/9294], ![668/6685, -44/1337, 1]]

theorem example34_normals (l : Fin 3) : IsOuterNormal example34 (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (example34G l) := by
  intro i hi j
  fin_cases l <;> fin_cases hi <;> fin_cases j <;> simp [example34, example34G, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem example34_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal example34 t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1, 0, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -1, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-87/70, 1, 1], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1, -77/15, 1], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1, 1, -97/3], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact ⟨_, example34_normals 0⟩
  · exact ⟨_, example34_normals 1⟩
  · exact ⟨_, example34_normals 2⟩
  · refine ⟨!₂[709600/834773, 127900/834773, 230900/834773], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem example34_coordinates (i : Fin 3) : ![example34 3, example34 4, example34 5] i - example34 6 = ∑ j, example34q i j • (![example34 0, example34 1, example34 2] j - example34 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [example34, example34q, Fin.sum_univ_three]

theorem example34_products (l m : Fin 3) : example34n l m = ⟪example34G l, ![example34 0, example34 1, example34 2] m - example34 6⟫ := by
  fin_cases l <;> fin_cases m <;> simp [example34, example34G, example34n, PiLp.inner_apply, Fin.sum_univ_three]

/-- One normal has a negative product with an edge at the tip. The theorem with one split applies with `i = 1`, `j = 0`, `k = 2`, `B₁ = .24`, `B₂ = .02`. -/
theorem example34_isLocallyRupert : IsLocallyRupert (Finset.univ.image example34) := by
  have B : ∀ i l : Fin 3, i ≠ l → example34q i l < 1 := fun i l h => by
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [example34q]; norm_num)
  have one : ∀ l, example34n l l = 1 := fun l => by fin_cases l <;> simp [example34n]
  refine oneSplit_edge example34 example34q example34_faces example34_coordinates B 1 0 2 (by decide) (by decide) (by decide) example34G example34_normals example34n example34_products one
    ?_ ?_ (668/6685) (751/9294) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (24/100) (2/100) ?_ ?_
  all_goals simp only [Test, example34q, example34n, Matrix.cons_val]
  all_goals norm_num

end MinimalityExtra.OneWrongSign
