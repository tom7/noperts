module

public import MinimalityExtra.OneWrongSign

/-!
# Two views with one free number each

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different.

- `locallyRupertByAPentagonViewWithAFreeNumber`: the view is opposite to `(x (3 + i) - x j) + s • (x k - x j)`, with `s ≥ 0`. The outline is the pentagon
  `x i`, `x (3 + k)`, `x (3 + i)`, `x k`, `x 6`.
- `locallyRupertByAQuadrilateralViewWithAFreeNumber`: the view is `p i - a • p j - c • p k`. The outline is the quadrilateral `x j`, `x (3 + i)`, `x k`, `x 6`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoViewsWithAFreeNumber

open TipPiercing Below AcuteBase OneWrongSign

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {s : ℝ}

/-- Five edges of the outline, with heights that increase from `a` to `b` to `c` to `d`. -/
theorem rim5_up {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x a - x 6, u⟫ < ⟪x b - x 6, u⟫) (p2 : ⟪x b - x 6, u⟫ < ⟪x c - x 6, u⟫) (p3 : ⟪x c - x 6, u⟫ < ⟪x d - x 6, u⟫) :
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
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k2
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k4
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k2
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k4

/-! ## The pentagon -/

/-- The product of the two coordinates of `x 3` and `x 5` off the diagonal is larger than the product of those on the diagonal. -/
theorem cross (H : Solid x q t f g) : q 0 0 * q 2 2 < q 0 2 * q 2 0 := by
  obtain ⟨⟨R0, -, R2⟩, ⟨-, A⟩, -, B, -⟩ := H.excess
  obtain ⟨⟨p00, -, -⟩, -, -, -, p22⟩ := H.pos
  have := mul_lt_mul'' A B (mul_nonneg R0.le p22.le) (mul_nonneg R2.le p00.le)
  refine lt_of_mul_lt_mul_left (a := (q 0 0 + q 0 1 + q 0 2 - 1) * (q 2 0 + q 2 1 + q 2 2 - 1)) ?_ (mul_pos R0 R2).le
  linarith only [this]

/-- **The pentagon, for `i = 0`, `j = 1`, `k = 2` and positive orientation, with `x 5` strictly higher than `x 3`.** -/
theorem pentagon_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (b : q 0 1 < 1 + s) (s0 : 0 ≤ s) {w : ℝ³} (hw : w = (x 3 - x 1) + s • (x 2 - x 1))
    (n0 : 0 < ⟪g 0, w⟫) (nh : 0 < ⟪h, w⟫) (IZ : 0 < ⟪w, x 5 - x 0⟫) (ZX : ⟪w, x 5 - x 3⟫ < 0)
    (XK : ⟪w, x 3 - x 2⟫ < 0 ∨ 0 < ⟪w, x 2 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, -, h3⟩, -, ⟨-, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, -, -, -, p22⟩ := H.pos
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  have hw' : w = q 0 0 • (x 0 - x 6) + (q 0 1 - 1 - s) • (x 1 - x 6) + (q 0 2 + s) • (x 2 - x 6) := by
    rw [hw, show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel, H.a0]; module
  have wt0 : ⟪t 0, w⟫ = -q 0 0 := by rw [hw', T, H.nt0, e1, e2]; ring
  have wt1 : ⟪t 1, w⟫ = 1 + s - q 0 1 := by rw [hw', T, H.nt1, e3, e4]; ring
  have wt2 : ⟪t 2, w⟫ = -(q 0 2 + s) := by rw [hw', T, H.nt2, e5, e6]; ring
  have a03 : ⟪f 0, x 3 - x 6⟫ = 1 := (same H.f0 (i := 1) (j := 3) (by decide) (by decide)).trans H.nf0
  have wf0 : ⟪f 0, w⟫ = 0 := by
    rw [hw, show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel]
    simp only [inner_add_right, inner_sub_right _ (x 3 - x 6), inner_sub_right _ (x 2 - x 6), real_inner_smul_right, a03, H.nf0, h1]; ring
  have a13 : ⟪g 1, x 3 - x 6⟫ = 1 := (same H.g1 (i := 1) (j := 3) (by decide) (by decide)).trans H.ng1
  have wg1 : ⟪g 1, w⟫ ≤ 0 := by
    have e : ⟪g 1, w⟫ = s * (⟪g 1, x 2 - x 6⟫ - 1) := by
      rw [hw, show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel]
      simp only [inner_add_right, inner_sub_right _ (x 3 - x 6), inner_sub_right _ (x 2 - x 6), real_inner_smul_right, a13, H.ng1]; ring
    have := (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos s0 (by linarith only [this])
  have wg2 : 0 < ⟪g 2, w⟫ := by
    have a : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
    have e : ⟪g 2, w⟫ = (1 + s) * (1 - ⟪g 2, x 1 - x 6⟫) := by
      rw [hw, show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel]
      simp only [inner_add_right, inner_sub_right _ (x 3 - x 6), inner_sub_right _ (x 2 - x 6), real_inner_smul_right, a, H.ng2]; ring
    have := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
    rw [e]; exact mul_pos (by linarith only [s0]) (by linarith only [this])
  have wf2 : ⟪f 2, w⟫ < 0 := by
    have a := (less H.f2 (i := 0) (j := 3) (by decide) (by decide)).trans_eq H.nf2
    have c := (less H.f2 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.nf2
    have e : ⟪f 2, w⟫ = (⟪f 2, x 3 - x 6⟫ - 1) + s * (⟪f 2, x 2 - x 6⟫ - 1) := by
      rw [hw, show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel]
      simp only [inner_add_right, inner_sub_right _ (x 3 - x 6), inner_sub_right _ (x 2 - x 6), real_inner_smul_right, h3]
    rw [e]
    have := mul_nonpos_of_nonneg_of_nonpos s0 (show ⟪f 2, x 2 - x 6⟫ - 1 ≤ 0 by linarith only [c])
    linarith only [this, a]
  -- the view
  obtain ⟨u, hu⟩ : ∃ u, u = -w := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = x 1 - x 6 := ⟨_, rfl⟩
  have nu : ∀ m : ℝ³, ⟪m, u⟫ = -⟪m, w⟫ := fun m => by rw [hu, inner_neg_right]
  have nnu : -u = w := by rw [hu, neg_neg]
  have S := H.sides hD (-u) (-v)
  have s23 : Side x u v 2 3 := by
    refine side_flip (S.2.2.1 (.inl (by rw [nnu]; exact wg2)) (.inr ⟨by rw [nnu, wf0], ?_⟩))
    rw [inner_neg_right, hv, H.nf0]; norm_num
  have s62 : Side x u v 6 2 := by
    refine side_flip (S.2.2.2.2.2.2.2 (.inl (by rw [nnu, wt1]; linarith only [b])) (.inl (by rw [nnu, wt0]; linarith only [p00])))
  have s06 : Side x u v 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl (by rw [nu, wt2]; linarith only [p02, s0]), .inl (by rw [nu, wt1]; linarith only [b])⟩
    refine orient (p := x 2 - x 6) (q := x 1 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    have e : det3 (x 2 - x 6) (x 1 - x 6) (x 6 - x 0) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [← neg_sub (x 0) (x 6)]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.neg_apply]; ring
    rw [e, H.nt2, H.nt1, e4, e6]; linarith only [hD]
  have s35 : Side x u v 3 5 := by
    refine ⟨g 1, h, {1, 3, 5}, {3, 4, 5}, H.g1, hh, by decide, ?_, ?_, .inl (by rw [nu]; linarith only [nh])⟩
    swap
    · rcases wg1.lt_or_eq with c | c
      · exact .inl (by rw [nu]; linarith only [c])
      · exact .inr ⟨by rw [nu, c, neg_zero], by rw [hv, H.ng1]; norm_num⟩
    refine orient (p := x 1 - x 6) (q := x 3 - x 6) (inner_eq H.g1 (by decide) (by decide)) (inner_eq hh (by decide) (by decide)) ?_
    have a : ⟪h, x 1 - x 6⟫ < ⟪h, x 3 - x 6⟫ := less hh (i := 3) (j := 1) (by decide) (by decide)
    have e : det3 (x 1 - x 6) (x 3 - x 6) (x 5 - x 3) = (q 0 2 * q 2 0 - q 0 0 * q 2 2) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [show x 5 - x 3 = (x 5 - x 6) - (x 3 - x 6) by abel, H.a0, H.a2]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [H.ng1, a13, e]
    exact mul_pos (by linarith only [a]) (mul_pos (sub_pos.2 (cross H)) hD)
  have s50 : Side x u v 5 0 := by
    refine ⟨f 2, g 0, {0, 1, 5}, {0, 4, 5}, H.f2, H.g0, by decide, ?_, .inl (by rw [nu]; linarith only [wf2]), .inl (by rw [nu]; linarith only [n0])⟩
    refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f2 (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have a := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
    have e : det3 (x 0 - x 6) (x 1 - x 6) (x 0 - x 5) = -(q 2 2 * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) := by
      rw [show x 0 - x 5 = (x 0 - x 6) - (x 5 - x 6) by abel, H.a2]
      generalize x 0 - x 6 = a; generalize x 1 - x 6 = c; generalize x 2 - x 6 = d
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, H.nf2, H.ng0, h3]
    exact mul_pos_of_neg_of_neg (by linarith only [a]) (neg_lt_zero.2 (mul_pos p22 hD))
  have hu0 : u ≠ 0 := fun k => by
    have : w = 0 := by rw [← nnu, k, neg_zero]
    rw [this, inner_zero_right] at n0; exact lt_irrefl _ n0
  have higher : ∀ m n : Fin 7, ⟪w, x n - x m⟫ < 0 → ⟪x m - x 6, u⟫ < ⟪x n - x 6, u⟫ := fun m n c => by
    rw [hu, inner_neg_right, inner_neg_right, real_inner_comm w, real_inner_comm w (x n - x 6), neg_lt_neg_iff]
    rw [← sub_sub_sub_cancel_right (x n) (x m) (x 6), inner_sub_right] at c
    linarith only [c]
  have XZ : ⟪x 3 - x 6, u⟫ < ⟪x 5 - x 6, u⟫ := higher 3 5 ZX
  have ZI : ⟪x 5 - x 6, u⟫ < ⟪x 0 - x 6, u⟫ := higher 5 0 (by rw [← neg_sub (x 5) (x 0), inner_neg_right]; linarith only [IZ])
  rcases XK with XK | KT
  · exact rim5_up (v := v) H.injective hu0 2 3 5 0 6 (by decide) s23 s35 s50 s06 s62 (higher 2 3 XK) XZ ZI
  · exact rim5' (u := u) (v := v) H.injective hu0 2 3 5 0 6 (by decide) s23 s35 s50 s06 s62 (higher 2 6 (by rw [← neg_sub (x 2) (x 6), inner_neg_right]; linarith only [KT])) XZ ZI

/-- **The pentagon, for `i = 0`, `j = 1`, `k = 2`.** -/
theorem pentagon_solid (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (b : q 0 1 < 1 + s) (s0 : 0 ≤ s) {w : ℝ³} (hw : w = (x 3 - x 1) + s • (x 2 - x 1))
    (n0 : 0 < ⟪g 0, w⟫) (nh : 0 < ⟪h, w⟫) (IZ : 0 < ⟪w, x 5 - x 0⟫) (ZX : ⟪w, x 5 - x 3⟫ < 0)
    (XK : ⟪w, x 3 - x 2⟫ < 0 ∨ 0 < ⟪w, x 2 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  swap
  · exact pentagon_aux H hD hh b s0 hw n0 nh IZ ZX XK
  have e : ∀ a c : Fin 7, -x a - -x c = -(x a - x c) := fun a c => by abel
  refine TipPiercing.of_neg (pentagon_aux H.neg ?_ (neg_normal hh) b s0 (w := -w) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
  · rw [hw]; simp only [e, smul_neg, neg_add]
  all_goals simp only [e, inner_neg_neg]; assumption

/-- The same with `x 5` not lower than `x 3`, if a larger `s` makes it strictly higher. -/
theorem pentagon_tie (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (b : q 0 1 < 1 + s) (s0 : 0 ≤ s) {w : ℝ³} (hw : w = (x 3 - x 1) + s • (x 2 - x 1))
    (n0 : 0 < ⟪g 0, w⟫) (nh : 0 < ⟪h, w⟫) (IZ : 0 < ⟪w, x 5 - x 0⟫)
    (ZX : ⟪w, x 5 - x 3⟫ < 0 ∨ ⟪w, x 5 - x 3⟫ = 0 ∧ ⟪x 2 - x 1, x 5 - x 3⟫ < 0)
    (XK : ⟪w, x 3 - x 2⟫ < 0 ∨ 0 < ⟪w, x 2 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases ZX with ZX | ⟨ZX, E⟩
  · exact pentagon_solid H hh b s0 hw n0 nh IZ ZX XK
  have shift : ∀ (m c : ℝ³), ⟪m, c⟫ > 0 → ∀ d : ℝ, ∀ᶠ e : ℝ in nhds 0, 0 < ⟪m, c⟫ + e * d := fun m c hc d => by
    have : Filter.Tendsto (fun e : ℝ => ⟪m, c⟫ + e * d) (nhds 0) (nhds (⟪m, c⟫ + 0 * d)) := (Continuous.tendsto (by fun_prop) 0)
    exact this.eventually_const_lt (by simpa using hc)
  have P : ∀ᶠ e : ℝ in nhds 0, 0 < ⟪g 0, w⟫ + e * ⟪g 0, x 2 - x 1⟫ ∧ 0 < ⟪h, w⟫ + e * ⟪h, x 2 - x 1⟫ ∧ 0 < ⟪w, x 5 - x 0⟫ + e * ⟪x 2 - x 1, x 5 - x 0⟫ ∧
      (⟪w, x 3 - x 2⟫ + e * ⟪x 2 - x 1, x 3 - x 2⟫ < 0 ∨ 0 < ⟪w, x 2 - x 6⟫ + e * ⟪x 2 - x 1, x 2 - x 6⟫) := by
    refine (shift _ _ n0 _).and ((shift _ _ nh _).and ((shift _ _ IZ _).and ?_))
    rcases XK with XK | KT
    · have := shift (-w) (x 3 - x 2) (by rw [inner_neg_left]; exact neg_pos.2 XK) (-⟪x 2 - x 1, x 3 - x 2⟫)
      exact this.mono fun e c => .inl (by rw [inner_neg_left] at c; linarith only [c])
    · exact (shift _ _ KT _).mono fun e c => .inr c
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 P
  have near : dist (d / 2) 0 < d := by rw [dist_zero_right, Real.norm_of_nonneg (half_pos d0).le]; exact half_lt_self d0
  obtain ⟨a, c, e, k⟩ := hd near
  refine pentagon_solid H hh (s := s + d / 2) (by linarith only [b, d0]) (by linarith only [s0, d0]) (w := w + (d / 2) • (x 2 - x 1))
    (by rw [hw, add_smul, add_assoc]) ?_ ?_ ?_ ?_ ?_
  · rwa [inner_add_right, real_inner_smul_right]
  · rwa [inner_add_right, real_inner_smul_right]
  · rwa [inner_add_left, real_inner_smul_left]
  · rw [inner_add_left, real_inner_smul_left, ZX, zero_add]; exact mul_neg_of_pos_of_neg (half_pos d0) E
  · rwa [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]

theorem _root_.MinimalityExtra.locallyRupertByAPentagonViewWithAFreeNumber : LocallyRupertByAPentagonViewWithAFreeNumber := by
  intro x q faces hq i j k hij hjk hik s s0 b w hw G hG h hh ni nh IZ ZX XK
  obtain ⟨t, f, g, H0⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨pos, H⟩ := normalize H0 hG
  have key := pentagon_tie (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (s := s) b s0 (w := w) hw
    (by
      change 0 < ⟪(⟪G i, ![x 0, x 1, x 2] i - x 6⟫)⁻¹ • G i, w⟫
      rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 (pos i)) ni)
    nh IZ ZX XK
  rwa [image_perm hij hjk hik] at key

/-! ## The quadrilateral -/

/-- **The quadrilateral, for `i = 0`, `j = 1`, `k = 2` and positive orientation.** -/
theorem quadrilateral_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {a c : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) {u : ℝ³} (hu : u = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-c) • (x 2 - x 6))
    (n1 : 0 ≤ ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) (JX : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (XK : ⟪x 3 - x 6, u⟫ < ⟪x 2 - x 6, u⟫) : False := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, -, -⟩, ⟨d0, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, -, -⟩, -⟩ := H.pos
  have O0 : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
  have T : ∀ (a b c : ℝ) (m : ℝ³), ⟪m, a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
    fun a b c m => TipPiercing.comb m _ _ _ _ _ _
  have φ0 : ⟪f 0, x 0 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 0 0) ?_ p00.le
    linarith only [d0, O0]
  have ut0 : ⟪t 0, u⟫ = -1 := by rw [hu, T, H.nt0, e1, e2]; ring
  have ut1 : ⟪t 1, u⟫ = a := by rw [hu, T, H.nt1, e3, e4]; ring
  have ut2 : ⟪t 2, u⟫ = c := by rw [hu, T, H.nt2, e5, e6]; ring
  have uf0 : ⟪f 0, u⟫ < 0 := by
    rw [hu, T, H.nf0, h1]; linarith only [φ0, a0, c0]
  obtain ⟨m, hm⟩ : ∃ m, m = |⟪g 1, x 2 - x 6⟫| + 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (0 : ℝ) • (x 0 - x 6) + m • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have vt2 : ⟪t 2, v⟫ = 1 := by rw [hv, T, H.nt2, e5, e6]; ring
  have vg1 : 0 < ⟪g 1, v⟫ := by
    rw [hv, T, H.ng1]; linarith only [hm, le_abs_self ⟪g 1, x 2 - x 6⟫]
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at ut0; norm_num at ut0
  have S := H.sides hD u v
  have s13 : Side x u v 1 3 := by
    refine S.2.1 ?_ (.inl uf0)
    rcases n1.lt_or_eq with z | z
    · exact .inl z
    · exact .inr ⟨z.symm, vg1⟩
  have s32 : Side x u v 3 2 := S.2.2.1 (.inl n2) (.inl uf0)
  have s26 : Side x u v 2 6 := S.2.2.2.2.2.2.2 (.inl (by rw [ut1]; exact a0)) (.inl (by rw [ut0]; norm_num))
  have s61 : Side x u v 6 1 := by
    refine S.2.2.2.2.2.2.1 ?_ (.inl (by rw [ut0]; norm_num))
    rw [ut2, vt2]
    rcases c0.lt_or_eq with z | z
    · exact .inl z
    · exact .inr ⟨z.symm, one_pos⟩
  refine hN (rim4 (u := u) (v := v) H.injective hu0 1 3 2 6 (by decide) s13 s32 s26 s61 (fun k _ _ _ => ?_) (fun _ k _ _ => ?_))
  · exact not_le.2 JX k
  · exact not_le.2 XK k

/-- **The quadrilateral, for `i = 0`, `j = 1`, `k = 2`.** -/
theorem quadrilateral_solid (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {a c : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) {u : ℝ³} (hu : u = (1 : ℝ) • (x 0 - x 6) + (-a) • (x 1 - x 6) + (-c) • (x 2 - x 6))
    (n1 : 0 ≤ ⟪g 1, u⟫) (n2 : 0 < ⟪g 2, u⟫) (JX : ⟪x 1 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (XK : ⟪x 3 - x 6, u⟫ < ⟪x 2 - x 6, u⟫) : False := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  swap
  · exact quadrilateral_aux H hD hN a0 c0 hu n1 n2 JX XK
  refine quadrilateral_aux H.neg ?_ (fun k => hN (TipPiercing.of_neg k)) a0 c0 (u := -u) ?_ ?_ ?_ ?_ ?_
  · simp only [TipPiercing.neg_sub', det_neg]; linarith only [hD]
  · rw [hu]; simp only [TipPiercing.neg_sub', smul_neg, neg_add]
  all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption

theorem _root_.MinimalityExtra.locallyRupertByAQuadrilateralViewWithAFreeNumber : LocallyRupertByAQuadrilateralViewWithAFreeNumber := by
  intro x q faces hq i j k hij hjk hik a c a0 c0 u hu G hG nj nk JX XK
  by_contra hN
  obtain ⟨t, f, g, H0⟩ := exists_solid faces hq
  obtain ⟨pos, H⟩ := normalize H0 hG
  have sc : ∀ l, ⟪(⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ • G l, u⟫ = (⟪G l, ![x 0, x 1, x 2] l - x 6⟫)⁻¹ * ⟪G l, u⟫ := fun l => real_inner_smul_left _ _ _
  refine quadrilateral_solid (H.perm hij hjk hik) (not_perm hij hjk hik hN) a0 c0 (u := u) ?_ ?_ ?_ JX XK
  · rw [hu]; change _ = (1 : ℝ) • (![x 0, x 1, x 2] i - x 6) + (-a) • (![x 0, x 1, x 2] j - x 6) + (-c) • (![x 0, x 1, x 2] k - x 6); module
  · change 0 ≤ ⟪(⟪G j, ![x 0, x 1, x 2] j - x 6⟫)⁻¹ • G j, u⟫
    rw [sc]; exact mul_nonneg (inv_pos.2 (pos j)).le nj
  · change 0 < ⟪(⟪G k, ![x 0, x 1, x 2] k - x 6⟫)⁻¹ • G k, u⟫
    rw [sc]; exact mul_pos (inv_pos.2 (pos k)) nk

/-! ## Examples -/

/-- The solid of the example. -/
noncomputable def pentagonExample : Fin 7 → ℝ³ := ![!₂[8/5, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[6/25, 43/50, 17/20], !₂[38/25, 2/5, 67/100], !₂[8/5, 59/100, 11/25], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def pentagonExampleq : Fin 3 → Fin 3 → ℝ := ![![3/20, 43/50, 17/20], ![19/20, 2/5, 67/100], ![1, 59/100, 11/25]]

theorem pentagonExample_face0 : IsOuterNormal pentagonExample {1, 2, 6} !₂[-1, 0, 0] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three]

theorem pentagonExample_face1 : IsOuterNormal pentagonExample {0, 2, 6} !₂[0, -8/5, 0] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face2 : IsOuterNormal pentagonExample {0, 1, 6} !₂[0, 0, -8/5] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face3 : IsOuterNormal pentagonExample {1, 2, 3} !₂[-71/100, 6/25, 6/25] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face4 : IsOuterNormal pentagonExample {0, 2, 4} !₂[2/5, -124/125, 16/25] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face5 : IsOuterNormal pentagonExample {0, 1, 5} !₂[11/25, 88/125, -118/125] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face6 : IsOuterNormal pentagonExample {0, 4, 5} !₂[2193/10000, -22/625, 59/1250] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face7 : IsOuterNormal pentagonExample {1, 3, 5} !₂[2869/10000, 784/625, 157/1250] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face8 : IsOuterNormal pentagonExample {2, 3, 4} !₂[1119/5000, 93/625, 757/625] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_face9 : IsOuterNormal pentagonExample {3, 4, 5} !₂[7/50, 7/25, 7/25] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem pentagonExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal pentagonExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, pentagonExample_face0⟩
  · exact ⟨_, pentagonExample_face1⟩
  · exact ⟨_, pentagonExample_face2⟩
  · exact ⟨_, pentagonExample_face3⟩
  · exact ⟨_, pentagonExample_face4⟩
  · exact ⟨_, pentagonExample_face5⟩
  · exact ⟨_, pentagonExample_face6⟩
  · exact ⟨_, pentagonExample_face7⟩
  · exact ⟨_, pentagonExample_face8⟩
  · exact ⟨_, pentagonExample_face9⟩

theorem pentagonExample_coordinates (i : Fin 3) : ![pentagonExample 3, pentagonExample 4, pentagonExample 5] i - pentagonExample 6 = ∑ j, pentagonExampleq i j • (![pentagonExample 0, pentagonExample 1, pentagonExample 2] j - pentagonExample 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [pentagonExample, pentagonExampleq, Fin.sum_univ_three] <;> norm_num

/-- All hypotheses of the pentagon theorem hold, with `i = 0`, `j = 1`, `k = 2` and `s = 1/5`. -/
example : IsLocallyRupert (Finset.univ.image pentagonExample) := by
  have hG : ∀ l : Fin 3, IsOuterNormal pentagonExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (![!₂[2193/10000, -22/625, 59/1250], !₂[2869/10000, 784/625, 157/1250], !₂[1119/5000, 93/625, 757/625]] l) := fun l => by
    fin_cases l; exacts [pentagonExample_face6, pentagonExample_face7, pentagonExample_face8]
  refine locallyRupertByAPentagonViewWithAFreeNumber pentagonExample pentagonExampleq pentagonExample_faces pentagonExample_coordinates 0 1 2 (by decide) (by decide) (by decide) (1/5) (by norm_num)
    (by simp [pentagonExampleq]; norm_num) _ rfl _ hG _ pentagonExample_face9 ?_ ?_ ?_ (.inl ?_) ?_
  rotate_right
  · refine .inl ?_
    simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  all_goals simp [pentagonExample, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The solid of the example. -/
noncomputable def quadExample : Fin 7 → ℝ³ := ![!₂[27/10, 0, 0], !₂[0, 13/10, 0], !₂[0, 0, 1], !₂[27/200, 156/125, 19/20], !₂[2673/1000, 91/200, 7/10], !₂[27/10, 143/250, 3/5], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def quadExampleq : Fin 3 → Fin 3 → ℝ := ![![1/20, 24/25, 19/20], ![99/100, 7/20, 7/10], ![1, 11/25, 3/5]]

theorem quadExample_face0 : IsOuterNormal quadExample {1, 2, 6} !₂[-13/10, 0, 0] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face1 : IsOuterNormal quadExample {0, 2, 6} !₂[0, -27/10, 0] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face2 : IsOuterNormal quadExample {0, 1, 6} !₂[0, 0, -351/100] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face3 : IsOuterNormal quadExample {1, 2, 3} !₂[-1183/1000, 27/200, 351/2000] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face4 : IsOuterNormal quadExample {0, 2, 4} !₂[91/200, -1863/1000, 2457/2000] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face5 : IsOuterNormal quadExample {0, 1, 5} !₂[39/50, 81/50, -3861/2500] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face6 : IsOuterNormal quadExample {0, 4, 5} !₂[637/5000, -81/5000, 3861/250000] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face7 : IsOuterNormal quadExample {1, 3, 5} !₂[1651/2500, 621/250, 1053/25000] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_face8 : IsOuterNormal quadExample {2, 3, 4} !₂[7033/20000, 1863/20000, 3274479/1000000] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem quadExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal quadExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, quadExample_face0⟩
  · exact ⟨_, quadExample_face1⟩
  · exact ⟨_, quadExample_face2⟩
  · exact ⟨_, quadExample_face3⟩
  · exact ⟨_, quadExample_face4⟩
  · exact ⟨_, quadExample_face5⟩
  · exact ⟨_, quadExample_face6⟩
  · exact ⟨_, quadExample_face7⟩
  · exact ⟨_, quadExample_face8⟩

theorem quadExample_coordinates (i : Fin 3) : ![quadExample 3, quadExample 4, quadExample 5] i - quadExample 6 = ∑ j, quadExampleq i j • (![quadExample 0, quadExample 1, quadExample 2] j - quadExample 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [quadExample, quadExampleq, Fin.sum_univ_three] <;> norm_num

/-- All hypotheses of the quadrilateral theorem hold, with `i = 0`, `j = 1`, `k = 2`, `a = 127/230` and `c = 0`. -/
example : IsLocallyRupert (Finset.univ.image quadExample) := by
  have hG : ∀ l : Fin 3, IsOuterNormal quadExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (![!₂[637/5000, -81/5000, 3861/250000], !₂[1651/2500, 621/250, 1053/25000], !₂[7033/20000, 1863/20000, 3274479/1000000]] l) := fun l => by
    fin_cases l; exacts [quadExample_face6, quadExample_face7, quadExample_face8]
  refine locallyRupertByAQuadrilateralViewWithAFreeNumber quadExample quadExampleq quadExample_faces quadExample_coordinates 0 1 2 (by decide) (by decide) (by decide) (127/230) (0) (by norm_num) (by norm_num)
    _ rfl _ hG ?_ ?_ ?_ ?_
  all_goals simp [quadExample, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.TwoViewsWithAFreeNumber
