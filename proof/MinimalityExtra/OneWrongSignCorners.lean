module

public import MinimalityExtra.OneWrongSign

/-!
# Two more views along an edge for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`. The indices `i`, `j`, `k`
are different. `OneWrongSign.edge_view` treats the view along `x (3 + k) - x i`. Here are the views along `x (3 + j) - x k` and `x (3 + j) - x i`.

- `rim5_down`: a pentagon outline with one hill, with the heights in the other direction than in `rim5'`.
- `second_corner_aux`, `second_corner`: the view along `x (3 + j) - x k`.
- `third_corner_aux`, `third_corner`: the view along `x (3 + j) - x i`.
- `secondCorner`, `thirdCorner`: with the signs of one product of a normal and an edge at the tip.
- `threeCorners`: one of the three views.
- an example for each of the two new views.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneWrongSign

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- A pentagon outline `a b c d e` has one hill if `e` is lower than `a` and the heights decrease from `b` over `c` to `d`. -/
theorem rim5_down {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x e - x 6, u⟫ < ⟪x a - x 6, u⟫) (p2 : ⟪x c - x 6, u⟫ < ⟪x b - x 6, u⟫) (p3 : ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have q1 := lt_of_not_ge fun h => not_le.2 p1 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  refine rim (v := v) hx hu 5 (by norm_num) (![a, b, c, d, e] : Fin 5 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k2
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k4
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k3

/-! ## The view along `x (3 + j) - x k` -/

/-- **The view along `x 4 - x 2`, for positive orientation.** The outline is `x 6`, `x 1`, `x 3`, `x 4`, `x 0`. -/
theorem second_corner_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 1 2 < 1) {u : ℝ³} (hu : u = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (I : 0 < ⟪x 0 - x 6, u⟫) (JD : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (DE : ⟪x 3 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) : False := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, -, -⟩, ⟨-, d1, -⟩, -⟩ := H.next
  obtain ⟨-, ⟨p10, p11, -⟩, -⟩ := H.pos
  have O1 : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
    linarith only [this]
  have φ1 : ⟪f 1, x 1 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 1 1) ?_ p11.le
    linarith only [d1, O1]
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  have u4 : u = (x 4 - x 6) - (x 2 - x 6) := by rw [hu, H.a1]; module
  obtain ⟨w, hw⟩ : ∃ w, w = (0 : ℝ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have ut0 : ⟪t 0, u⟫ = -q 1 0 := by rw [hu, T, H.nt0, e1, e2]; ring
  have ut1 : ⟪t 1, u⟫ = -q 1 1 := by rw [hu, T, H.nt1, e3, e4]; ring
  have ut2 : ⟪t 2, u⟫ = 1 - q 1 2 := by rw [hu, T, H.nt2, e5, e6]; ring
  have uf0 : ⟪f 0, u⟫ < 0 := by
    have a := (less H.f0 (i := 1) (j := 4) (by decide) (by decide)).trans_eq H.nf0
    rw [u4, inner_sub_right, h1]; linarith only [a]
  have uf1 : ⟪f 1, u⟫ = 0 := by
    rw [u4, inner_sub_right, same H.f1 (i := 2) (j := 4) (by decide) (by decide), sub_self]
  have wf1 : ⟪f 1, w⟫ < 0 := by
    have e : ⟪f 1, w⟫ = ⟪f 1, x 1 - x 6⟫ - 1 := by rw [hw, T, H.nf1]; ring
    linarith only [e, φ1]
  have ug0 : 0 < ⟪g 0, u⟫ := by
    have a := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
    rw [u4, inner_sub_right, same H.g0 (i := 0) (j := 4) (by decide) (by decide), H.ng0]; linarith only [a]
  have ug2 : ⟪g 2, u⟫ = 0 := by
    rw [u4, inner_sub_right, same H.g2 (i := 2) (j := 4) (by decide) (by decide), sub_self]
  have wg2 : ⟪g 2, w⟫ < 0 := by
    have e : ⟪g 2, w⟫ = ⟪g 2, x 1 - x 6⟫ - 1 := by rw [hw, T, H.ng2]; ring
    have a := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
    linarith only [e, a]
  have uh : 0 < ⟪h, u⟫ := by
    have a : ⟪h, x 2 - x 6⟫ < ⟪h, x 4 - x 6⟫ := less hh (i := 4) (j := 2) (by decide) (by decide)
    rw [u4, inner_sub_right]; exact sub_pos.2 a
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at I; exact lt_irrefl _ I
  obtain ⟨-, m2, -, -, -, m6, m7, -⟩ := H.sides hD u w
  have s61 : Side x u w 6 1 := m7 (.inl (by rw [ut2]; exact sub_pos.2 b)) (.inl (by rw [ut0]; linarith only [p10]))
  have s13 : Side x u w 1 3 := m2 (.inl n1) (.inl uf0)
  have s40 : Side x u w 4 0 := m6 (.inl ug0) (.inr ⟨uf1, wf1⟩)
  have s34 : Side x u w 3 4 := by
    refine ⟨h, g 2, {3, 4, 5}, {2, 3, 4}, hh, H.g2, by decide, ?_, .inl uh, .inr ⟨ug2, wg2⟩⟩
    have a3 : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
    have a4 : ⟪g 2, x 4 - x 6⟫ = 1 := (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans H.ng2
    have a5 : ⟪h, x 4 - x 6⟫ = ⟪h, x 3 - x 6⟫ := same hh (i := 3) (j := 4) (by decide) (by decide)
    have a2 : ⟪h, x 2 - x 6⟫ < ⟪h, x 3 - x 6⟫ := less hh (i := 3) (j := 2) (by decide) (by decide)
    refine orient (p := x 3 - x 6) (q := x 2 - x 6) (inner_eq hh (by decide) (by decide)) (inner_eq H.g2 (by decide) (by decide)) ?_
    have e : det3 (x 3 - x 6) (x 2 - x 6) (x 4 - x 3) = (q 0 1 * q 1 0 - q 0 0 * q 1 1) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [show x 4 - x 3 = (x 4 - x 6) - (x 3 - x 6) by abel, H.a0, H.a1]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have det : 0 < q 0 1 * q 1 0 - q 0 0 * q 1 1 := by
      have R0 := H.excess.1.1
      have R1 := H.excess.1.2.1
      have A := H.excess.2.1.1
      have B := H.excess.2.2.1.1
      have p00 := H.pos.1.1
      have p11' := H.pos.2.1.2.1
      have := mul_lt_mul'' A B (mul_nonneg R0.le p11'.le) (mul_nonneg R1.le p00.le)
      refine sub_pos.2 (lt_of_mul_lt_mul_left (a := (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1)) ?_ (mul_pos R0 R1).le)
      linarith only [this]
    rw [e, H.ng2, a3]
    exact mul_pos (by linarith only [a2]) (mul_pos det hD)
  have s06 : Side x u w 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl (by rw [ut2]; exact sub_pos.2 b), .inl (by rw [ut1]; linarith only [p11])⟩
    refine orient (p := x 2 - x 6) (q := x 1 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    have e : det3 (x 2 - x 6) (x 1 - x 6) (x 6 - x 0) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [show x 6 - x 0 = -(x 0 - x 6) by abel]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.neg_apply]; ring
    rw [e, e6, e4, H.nt2, H.nt1]
    simpa using hD
  refine hN (rim5' (u := u) (v := w) H.injective hu0 6 1 3 4 0 (by decide) s61 s13 s34 s40 s06 ?_ JD DE)
  rw [sub_self, inner_zero_left]; exact I

/-- **The view along `x 4 - x 2`.** -/
theorem second_corner_solid (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 1 2 < 1) {u : ℝ³} (hu : u = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (I : 0 < ⟪x 0 - x 6, u⟫) (JD : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (DE : ⟪x 3 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) : False := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine second_corner_aux H.neg ?_ (neg_normal hh) (fun k => hN (TipPiercing.of_neg k)) b (u := -u) ?_ ?_ ?_ ?_ ?_
    · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
    · rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact second_corner_aux H hD hh hN b hu n1 I JD DE

/-! ## The view along `x (3 + j) - x i` -/

/-- **The view along `x 4 - x 0`, for positive orientation.** The outline is `x 2`, `x 4`, `x 5`, `x 1`, `x 6`. -/
theorem third_corner_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 1 0 < 1) {u : ℝ³} (hu : u = (q 1 0 - 1) • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (K : 0 < ⟪x 2 - x 6, u⟫) (JF : ⟪x 1 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) (FE : ⟪x 5 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) : False := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, ⟨-, d1, -⟩, -⟩ := H.next
  obtain ⟨-, ⟨-, p11, p12⟩, -, -, p22⟩ := H.pos
  have O1 : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
    linarith only [this]
  have φ1 : ⟪f 1, x 1 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 1 1) ?_ p11.le
    linarith only [d1, O1]
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  have u4 : u = (x 4 - x 6) - (x 0 - x 6) := by rw [hu, H.a1]; module
  obtain ⟨w, hw⟩ : ∃ w, w = (-1 : ℝ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have ut0 : ⟪t 0, u⟫ = 1 - q 1 0 := by rw [hu, T, H.nt0, e1, e2]; ring
  have ut1 : ⟪t 1, u⟫ = -q 1 1 := by rw [hu, T, H.nt1, e3, e4]; ring
  have ut2 : ⟪t 2, u⟫ = -q 1 2 := by rw [hu, T, H.nt2, e5, e6]; ring
  have uf1 : ⟪f 1, u⟫ = 0 := by
    rw [u4, inner_sub_right, same H.f1 (i := 0) (j := 4) (by decide) (by decide), sub_self]
  have wf1 : ⟪f 1, w⟫ < 0 := by
    have e : ⟪f 1, w⟫ = ⟪f 1, x 1 - x 6⟫ - 1 := by rw [hw, T, h2, H.nf1]; ring
    linarith only [e, φ1]
  have uf2 : ⟪f 2, u⟫ < 0 := by
    have a := (less H.f2 (i := 0) (j := 4) (by decide) (by decide)).trans_eq H.nf2
    rw [u4, inner_sub_right, H.nf2]; linarith only [a]
  have ug2 : 0 < ⟪g 2, u⟫ := by
    have a := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
    rw [u4, inner_sub_right, same H.g2 (i := 2) (j := 4) (by decide) (by decide), H.ng2]; linarith only [a]
  have ug0 : ⟪g 0, u⟫ = 0 := by
    rw [u4, inner_sub_right, same H.g0 (i := 0) (j := 4) (by decide) (by decide), sub_self]
  have wg0 : ⟪g 0, w⟫ < 0 := by
    have e : ⟪g 0, w⟫ = ⟪g 0, x 1 - x 6⟫ - 1 := by rw [hw, T, H.ng0]; ring
    have a := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
    linarith only [e, a]
  have uh : 0 < ⟪h, u⟫ := by
    have a : ⟪h, x 0 - x 6⟫ < ⟪h, x 4 - x 6⟫ := less hh (i := 4) (j := 0) (by decide) (by decide)
    rw [u4, inner_sub_right]; exact sub_pos.2 a
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at K; exact lt_irrefl _ K
  have S := H.sides hD (-u) (-w)
  obtain ⟨-, -, -, -, m5, -⟩ := H.sides hD u w
  have s62 : Side x u w 6 2 := side_flip (S.2.2.2.2.2.2.2 (.inl (by rw [inner_neg_right, ut1]; linarith only [p11])) (.inl (by rw [inner_neg_right, ut0]; linarith only [b])))
  have s16 : Side x u w 1 6 := side_flip (S.2.2.2.2.2.2.1 (.inl (by rw [inner_neg_right, ut2]; linarith only [p12])) (.inl (by rw [inner_neg_right, ut0]; linarith only [b])))
  have s24 : Side x u w 2 4 := m5 (.inl ug2) (.inr ⟨uf1, wf1⟩)
  have s45 : Side x u w 4 5 := by
    refine ⟨h, g 0, {3, 4, 5}, {0, 4, 5}, hh, H.g0, by decide, ?_, .inl uh, .inr ⟨ug0, wg0⟩⟩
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
    refine ⟨g 1, f 2, {1, 3, 5}, {0, 1, 5}, H.g1, H.f2, by decide, ?_, .inl n1, .inl uf2⟩
    refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.g1 (by decide) (by decide)) (inner_eq H.f2 (by decide) (by decide)) ?_
    have e : det3 (x 0 - x 6) (x 1 - x 6) (x 1 - x 5) = -(q 2 2 * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) := by
      rw [show x 1 - x 5 = (x 1 - x 6) - (x 5 - x 6) by abel, H.a2]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have a := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
    rw [e, H.ng1, H.nf2, h3]
    exact mul_pos_of_neg_of_neg (by linarith only [a]) (neg_lt_zero.2 (mul_pos p22 hD))
  refine hN (rim5_down (u := u) (v := w) H.injective hu0 2 4 5 1 6 (by decide) s24 s45 s51 s16 s62 ?_ FE JF)
  rw [sub_self, inner_zero_left]; exact K

/-- **The view along `x 4 - x 0`.** -/
theorem third_corner_solid (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (b : q 1 0 < 1) {u : ℝ³} (hu : u = (q 1 0 - 1) • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6))
    (n1 : 0 < ⟪g 1, u⟫) (K : 0 < ⟪x 2 - x 6, u⟫) (JF : ⟪x 1 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) (FE : ⟪x 5 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) : False := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine third_corner_aux H.neg ?_ (neg_normal hh) (fun k => hN (TipPiercing.of_neg k)) b (u := -u) ?_ ?_ ?_ ?_ ?_
    · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
    · rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact third_corner_aux H hD hh hN b hu n1 K JF FE

/-! ## Any three indices -/

/-- **The view along `x (3 + j) - x k`.** The only condition on the normals is that the normal of the face with only `x j` has a positive product with this direction. -/
theorem second_corner (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q j k < 1)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m)
    (u : ℝ³) (hu : u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) (nj : 0 < ⟪m, u⟫)
    (I : 0 < ⟪![x 0, x 1, x 2] i - x 6, u⟫) (JD : ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] i - x 6, u⟫)
    (DE : ⟪![x 3, x 4, x 5] i - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  have hG : ∀ l : Fin 3, ∃ G : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) G ∧ (l = j → G = m) := fun l => by
    by_cases e : l = j
    · exact ⟨m, e ▸ hm, fun _ => rfl⟩
    · obtain ⟨G, a⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (by fin_cases l <;> decide)
      exact ⟨G, a, fun c => absurd c e⟩
  choose G hG hGm using hG
  obtain ⟨pos, H⟩ := normalize H0 hG
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  refine second_corner_solid (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (not_perm hij hjk hik hN) (u := u) b ?_ ?_ I JD DE
  · change _ = q j i • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + (q j k - 1) • (![x 0, x 1, x 2] k - x 6)
    rw [hu, ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] k) (x 6), hq j, sum_three' _ hij hjk hik]
    module
  · change 0 < ⟪(⟪G j, ![x 0, x 1, x 2] j - x 6⟫)⁻¹ • G j, u⟫
    rw [real_inner_smul_left, hGm j rfl]
    exact mul_pos (inv_pos.2 (hGm j rfl ▸ pos j)) nj

/-- **The view along `x (3 + j) - x i`.** The only condition on the normals is that the normal of the face with only `x j` has a positive product with this direction. -/
theorem third_corner (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q j i < 1)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m)
    (u : ℝ³) (hu : u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i) (nj : 0 < ⟪m, u⟫)
    (K : 0 < ⟪![x 0, x 1, x 2] k - x 6, u⟫) (JF : ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫)
    (FE : ⟪![x 3, x 4, x 5] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  have hG : ∀ l : Fin 3, ∃ G : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) G ∧ (l = j → G = m) := fun l => by
    by_cases e : l = j
    · exact ⟨m, e ▸ hm, fun _ => rfl⟩
    · obtain ⟨G, a⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (by fin_cases l <;> decide)
      exact ⟨G, a, fun c => absurd c e⟩
  choose G hG hGm using hG
  obtain ⟨pos, H⟩ := normalize H0 hG
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  refine third_corner_solid (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (not_perm hij hjk hik hN) (u := u) b ?_ ?_ K JF FE
  · change _ = (q j i - 1) • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6)
    rw [hu, ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] i) (x 6), hq j, sum_three' _ hij hjk hik]
    module
  · change 0 < ⟪(⟪G j, ![x 0, x 1, x 2] j - x 6⟫)⁻¹ • G j, u⟫
    rw [real_inner_smul_left, hGm j rfl]
    exact mul_pos (inv_pos.2 (hGm j rfl ▸ pos j)) nj

/-! ## With the signs of the products of the normals with the edges at the tip -/

/-- The product of the normal of the face with only `x j` with the direction `x (3 + j) - x a` is positive if `q j a < 1 ≤ q j j + q j a` and the product of the normal with the third edge is not negative. -/
theorem normal_pos (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (j a c : Fin 3) (hja : j ≠ a) (hac : a ≠ c) (hjc : j ≠ c) (b : q j a < 1) (s1 : 1 ≤ q j j + q j a)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m)
    (one : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ = 1) (nc : 0 ≤ ⟪m, ![x 0, x 1, x 2] c - x 6⟫) :
    0 < ⟪m, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] a⟫ := by
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  have na : ⟪m, ![x 0, x 1, x 2] a - x 6⟫ < 1 := by
    rw [← one]
    have h0 : j = 0 → IsOuterNormal x {0, 4, 5} m := fun e => by subst e; exact hm
    have h1 : j = 1 → IsOuterNormal x {1, 3, 5} m := fun e => by subst e; exact hm
    have h2 : j = 2 → IsOuterNormal x {2, 3, 4} m := fun e => by subst e; exact hm
    fin_cases j <;> fin_cases a <;> first
      | exact absurd rfl hja
      | exact less (h0 rfl) (by decide) (by decide)
      | exact less (h1 rfl) (by decide) (by decide)
      | exact less (h2 rfl) (by decide) (by decide)
  rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] a) (x 6), inner_sub_right, hq j, sum_three' _ hja hac hjc]
  simp only [inner_add_right, real_inner_smul_right, one]
  have h1 := mul_lt_mul_of_pos_left na (sub_pos.2 b)
  linarith only [h1, s1, mul_nonneg (H0.nums.pos j c).le nc]

/-- **The second corner.** As `second_corner`, with a condition on one product of a normal and an edge at the tip. -/
theorem secondCorner (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q j k < 1) (s1 : 1 ≤ q j j + q j k)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m)
    (one : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ = 1) (nji : 0 ≤ ⟪m, ![x 0, x 1, x 2] i - x 6⟫)
    (u : ℝ³) (hu : u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k)
    (I : 0 < ⟪![x 0, x 1, x 2] i - x 6, u⟫) (JD : ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] i - x 6, u⟫)
    (DE : ⟪![x 3, x 4, x 5] i - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) :=
  second_corner x q faces hq i j k hij hjk hik b m hm u hu (hu ▸ normal_pos faces hq j k i hjk hik.symm hij.symm b s1 m hm one nji) I JD DE

/-- **The third corner.** As `third_corner`, with a condition on one product of a normal and an edge at the tip. -/
theorem thirdCorner (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : q j i < 1) (s1 : 1 ≤ q j j + q j i)
    (m : ℝ³) (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m)
    (one : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ = 1) (njk : 0 ≤ ⟪m, ![x 0, x 1, x 2] k - x 6⟫)
    (u : ℝ³) (hu : u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i)
    (K : 0 < ⟪![x 0, x 1, x 2] k - x 6, u⟫) (JF : ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫)
    (FE : ⟪![x 3, x 4, x 5] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) :=
  third_corner x q faces hq i j k hij hjk hik b m hm u hu (hu ▸ normal_pos faces hq j i k hij.symm hik hjk b s1 m hm one njk) K JF FE

/-- **One of the three corners.** -/
theorem threeCorners (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) (n : Fin 3 → Fin 3 → ℝ) (hn : ∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) (one : ∀ l, n l l = 1)
    (W V U : ℝ³) (hW : W = ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i) (hV : V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) (hU : U = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i)
    (c : (q k i < 1 ∧ q j k < 1 ∧ n k i ≤ 0 ∧ 0 < ⟪![x 0, x 1, x 2] j - x 6, W⟫ ∧ ⟪![x 0, x 1, x 2] k - x 6, W⟫ < ⟪![x 3, x 4, x 5] j - x 6, W⟫ ∧
          ⟪![x 3, x 4, x 5] j - x 6, W⟫ < ⟪![x 3, x 4, x 5] k - x 6, W⟫) ∨
        (q j k < 1 ∧ 1 ≤ q j j + q j k ∧ 0 ≤ n j i ∧ 0 < ⟪![x 0, x 1, x 2] i - x 6, V⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, V⟫ < ⟪![x 3, x 4, x 5] i - x 6, V⟫ ∧
          ⟪![x 3, x 4, x 5] i - x 6, V⟫ < ⟪![x 3, x 4, x 5] j - x 6, V⟫) ∨
        (q j i < 1 ∧ 1 ≤ q j j + q j i ∧ 0 ≤ n j k ∧ 0 < ⟪![x 0, x 1, x 2] k - x 6, U⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, U⟫ < ⟪![x 3, x 4, x 5] k - x 6, U⟫ ∧
          ⟪![x 3, x 4, x 5] k - x 6, U⟫ < ⟪![x 3, x 4, x 5] j - x 6, U⟫)) : IsLocallyRupert (Finset.univ.image x) := by
  have o : ⟪G j, ![x 0, x 1, x 2] j - x 6⟫ = 1 := by rw [← hn]; exact one j
  rcases c with ⟨b1, b2, s, p1, p2, p3⟩ | ⟨b, s1, s, p1, p2, p3⟩ | ⟨b, s1, s, p1, p2, p3⟩
  · exact edge_view x q faces hq i j k hij hjk hik b1 b2 (G k) (hG k) (hn k i ▸ s) W hW p1 p2 p3
  · exact secondCorner x q faces hq i j k hij hjk hik b s1 (G j) (hG j) o (hn j i ▸ s) V hV p1 p2 p3
  · exact thirdCorner x q faces hq i j k hij hjk hik b s1 (G j) (hG j) o (hn j k ▸ s) U hU p1 p2 p3

/-! ## An example -/

/-- The solid with the tip at the origin, right angles at the tip, unit edges there, and the rows `(1/10, 19/20, 13/20)`, `(17/20, 1/10, 1/2)`, `(17/20, 11/20, 3/10)`. -/
noncomputable def cornerExample : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1/10, 19/20, 13/20], !₂[17/20, 1/10, 1/2], !₂[17/20, 11/20, 3/10], !₂[0, 0, 0]]

/-- The coordinates of `x 3`, `x 4`, `x 5` of `cornerExample`. -/
noncomputable def cornerExampleQ : Fin 3 → Fin 3 → ℝ := ![![1/10, 19/20, 13/20], ![17/20, 1/10, 1/2], ![17/20, 11/20, 3/10]]

/-- The outer normals of the faces next to the tip of `cornerExample`. -/
noncomputable def cornerExampleG : Fin 3 → ℝ³ := ![!₂[1, 6/49, 27/98], !₂[111/209, 1, -1/209], !₂[16/29, 9/29, 1]]

theorem cornerExample_normals (l : Fin 3) : IsOuterNormal cornerExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (cornerExampleG l) := by
  intro i hi j
  fin_cases l <;> fin_cases hi <;> fin_cases j <;> simp [cornerExample, cornerExampleG, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem cornerExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal cornerExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1, 0, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -1, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-60, 10, 10], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[10, -35, 10], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[10/3, 10/3, -40/9], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact ⟨_, cornerExample_normals 0⟩
  · exact ⟨_, cornerExample_normals 1⟩
  · exact ⟨_, cornerExample_normals 2⟩
  · refine ⟨!₂[380/617, 240/617, 540/617], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [cornerExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem cornerExample_coordinates (i : Fin 3) : ![cornerExample 3, cornerExample 4, cornerExample 5] i - cornerExample 6 = ∑ j, cornerExampleQ i j • (![cornerExample 0, cornerExample 1, cornerExample 2] j - cornerExample 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [cornerExample, cornerExampleQ, Fin.sum_univ_three]

/-- One normal of `cornerExample` has a negative product with an edge at the tip, and the second corner applies, with `i = 2`, `j = 0`, `k = 1`. -/
theorem cornerExample_second : ⟪cornerExampleG 1, ![cornerExample 0, cornerExample 1, cornerExample 2] 2 - cornerExample 6⟫ < 0 ∧ IsLocallyRupert (Finset.univ.image cornerExample) := by
  refine ⟨by simp [cornerExample, cornerExampleG, PiLp.inner_apply, Fin.sum_univ_three]; norm_num, ?_⟩
  refine secondCorner cornerExample cornerExampleQ cornerExample_faces cornerExample_coordinates 2 0 1 (by decide) (by decide) (by decide)
    (by simp [cornerExampleQ]; norm_num) (by simp [cornerExampleQ]; norm_num) (cornerExampleG 0) (cornerExample_normals 0) ?_ ?_ _ rfl ?_ ?_ ?_
  all_goals simp [cornerExample, cornerExampleG, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The third corner applies to `cornerExample` too, with `i = 1`, `j = 0`, `k = 2`. -/
theorem cornerExample_third : IsLocallyRupert (Finset.univ.image cornerExample) := by
  refine thirdCorner cornerExample cornerExampleQ cornerExample_faces cornerExample_coordinates 1 0 2 (by decide) (by decide) (by decide)
    (by simp [cornerExampleQ]; norm_num) (by simp [cornerExampleQ]; norm_num) (cornerExampleG 0) (cornerExample_normals 0) ?_ ?_ _ rfl ?_ ?_ ?_
  all_goals simp [cornerExample, cornerExampleG, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.OneWrongSign
