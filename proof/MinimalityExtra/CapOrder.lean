module

public import MinimalityExtra.TricappedInterval

/-!
# The scalar products at the hub of a tetrahedron with three caps

The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, the caps `p`, `q`, `r` are opposite to `i`, `j`, `k`, and `T i j = b i j / d i`.

* `caps_above_hub`: Suppose that the outline is `i k p 0 r`, and `j` is inside. If the solid is not locally Rupert, then the caps `p` and `r` are not lower than the hub, on the side of the
  view on which `j` is in front of the plane `0ik`. `caps_above_hub_closed`: The same for the limits of such views.
* `endpoint`: In the limit in the base plane, where the hub, `i` and the cap `q` are in a line (or at the edge `ij`), the cap `r` is not lower than the hub.
* `gap`: If `1 < T k j`, then `x i` has a larger scalar product with `x j` than with `x k`, with an explicit lower bound for the difference. This is a linear combination of `endpoint` and of
  the three inequalities at the lower end of `interval`.
* `no_tie`, `no_cycle`: So the comparisons `1 < T k j` order the three caps strictly.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-! ### The pentagon -/

/-- The cap `p` is beyond the side `0k` of the outline. The sides are `p0` (values `y`, `z` at `i`, `k`) and `kp` (values `s`, `M` at `i`, `k`). -/
theorem cap_beyond {A B D y z s M : ℝ} (hy : y < 0) (hz : z < 0) (e : A * y = B * z) (M0 : 0 < M) (hs : s < M) (e2 : -A * s + B * M = D * M) (h : B - A < D) :
    0 < A ∧ 0 < B := by
  have A0 : 0 < A := by
    by_contra hn
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (sub_pos.2 hs).le, mul_pos (sub_pos.2 h) M0]
  refine ⟨A0, ?_⟩
  by_contra hn
  linarith only [e, mul_neg_of_pos_of_neg A0 hy, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) hz.le]

/-- A linear function on the screen. -/
theorem Tent.screen (H : Tent x d b i j k p q r) {α β : ℝ} {m : ℝ³} (h : ⟪m, view x i j k α β⟫ = 0) :
    D d b i j k * ⟪m, x p - x 0⟫ = -(d i - b i j * α) * ⟪m, x i - x 0⟫ + (b i j * β + b i k) * ⟪m, x k - x 0⟫ ∧
    D d b k i j * ⟪m, x r - x 0⟫ = (b k i + b k j * α) * ⟪m, x i - x 0⟫ - (d k - b k j * β) * ⟪m, x k - x 0⟫ := by
  rw [inner_view'] at h
  exact ⟨by linear_combination H.ci.inner m + b i j * h, by linear_combination H.ck.inner m + b k j * h⟩

/-- The signs of the coordinates of the two caps, from the outline `i k p 0 r`. -/
theorem outline_signs (H : Tent x d b i j k p q r) {α β : ℝ} (hO : HasOutline x (view x i j k α β) ![i, k, p, 0, r]) :
    0 < d i - b i j * α ∧ 0 < b i j * β + b i k ∧ 0 < b k i + b k j * α ∧ 0 < d k - b k j * β ∧
      (d i - b i j * α) * (d k - b k j * β) < (b i j * β + b i k) * (b k i + b k j * α) ∧
      (b i j * β + b i k) - (d i - b i j * α) < D d b i j k ∧ (b k i + b k j * α) - (d k - b k j * β) < D d b k i j := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
  have z : ∀ m : ℝ³, ⟪m, x 0 - x 0⟫ = 0 := fun m => by simp
  obtain ⟨m1, u1, v1, l1⟩ : Side x (view x i j k α β) i k := hO.2 0
  obtain ⟨m2, u2, v2, l2⟩ : Side x (view x i j k α β) k p := hO.2 1
  obtain ⟨m3, u3, v3, l3⟩ : Side x (view x i j k α β) p 0 := hO.2 2
  obtain ⟨m4, u4, v4, l4⟩ : Side x (view x i j k α β) 0 r := hO.2 3
  obtain ⟨m5, u5, v5, l5⟩ : Side x (view x i j k α β) r i := hO.2 4
  rw [w] at v1 v2 v3 v4 v5
  rw [z] at v3 v4
  have D1 := H.ci.D0
  have D2 := H.ck.D0
  obtain ⟨p1, r1⟩ := H.screen u1
  obtain ⟨p2, -⟩ := H.screen u2
  obtain ⟨p3, r3⟩ := H.screen u3
  obtain ⟨p4, r4⟩ := H.screen u4
  obtain ⟨-, r5⟩ := H.screen u5
  have a0 := l1 0 (by grind) (by grind)
  have a1 := l1 p (by grind) (by grind)
  have a2 := l1 r (by grind) (by grind)
  have b0 := l2 0 (by grind) (by grind)
  have b1 := l2 i (by grind) (by grind)
  have c1 := l3 i (by grind) (by grind)
  have c2 := l3 k (by grind) (by grind)
  have c3 := l3 r (by grind) (by grind)
  have e1 := l4 i (by grind) (by grind)
  have e2 := l4 k (by grind) (by grind)
  have f0 := l5 0 (by grind) (by grind)
  have f1 := l5 k (by grind) (by grind)
  rw [w] at a0 a1 a2 b0 b1 c1 c2 c3 f0 f1
  rw [z] at a0 b0 f0
  have p3' : ⟪m3, x p - x 0⟫ = 0 := by linarith only [v3]
  have r4' : ⟪m4, x r - x 0⟫ = 0 := by linarith only [v4]
  rw [p3'] at p3 c1 c2 c3
  rw [r4'] at r4
  have s1 : (b i j * β + b i k) - (d i - b i j * α) < D d b i j k := by
    refine lt_of_mul_lt_mul_right (a := ⟪m1, x i - x 0⟫) ?_ (by linarith only [a0])
    have := mul_lt_mul_of_pos_left (by linarith only [a1] : ⟪m1, x p - x 0⟫ < ⟪m1, x i - x 0⟫) D1
    rw [p1, show ⟪m1, x k - x 0⟫ = ⟪m1, x i - x 0⟫ by linarith only [v1]] at this
    linarith only [this]
  have s2 : (b k i + b k j * α) - (d k - b k j * β) < D d b k i j := by
    refine lt_of_mul_lt_mul_right (a := ⟪m1, x i - x 0⟫) ?_ (by linarith only [a0])
    have := mul_lt_mul_of_pos_left (by linarith only [a2] : ⟪m1, x r - x 0⟫ < ⟪m1, x i - x 0⟫) D2
    rw [r1, show ⟪m1, x k - x 0⟫ = ⟪m1, x i - x 0⟫ by linarith only [v1]] at this
    linarith only [this]
  obtain ⟨g1, g2⟩ := cap_beyond (y := ⟪m3, x i - x 0⟫) (z := ⟪m3, x k - x 0⟫) (s := ⟪m2, x i - x 0⟫) (M := ⟪m2, x k - x 0⟫)
    (by linarith only [c1]) (by linarith only [c2]) (by linarith only [p3])
    (by linarith only [b0]) (by linarith only [b1])
      (by rw [show ⟪m2, x p - x 0⟫ = ⟪m2, x k - x 0⟫ by linarith only [v2]] at p2; linarith only [p2]) s1
  obtain ⟨g3, g4⟩ := cap_beyond (y := ⟪m4, x k - x 0⟫) (z := ⟪m4, x i - x 0⟫) (s := ⟪m5, x k - x 0⟫) (M := ⟪m5, x i - x 0⟫) (by linarith)
    (by linarith) (by linarith only [r4])
    (by linarith) (by linarith only [v5, f1])
      (by rw [show ⟪m5, x r - x 0⟫ = ⟪m5, x i - x 0⟫ by linarith only [v5]] at r5; linarith only [r5]) s2
  refine ⟨g1, g2, g4, g3, ?_, s1, s2⟩
  have c3' : D d b k i j * ⟪m3, x r - x 0⟫ < 0 := mul_neg_of_pos_of_neg D2 (by linarith only [c3])
  rw [r3] at c3'
  have h1 := mul_neg_of_pos_of_neg g2 c3'
  refine sub_pos.1 (pos_of_mul_neg_left (b := ⟪m3, x i - x 0⟫) ?_ (by linarith))
  have e : (b i j * β + b i k) * ((b k i + b k j * α) * ⟪m3, x i - x 0⟫ - (d k - b k j * β) * ⟪m3, x k - x 0⟫) =
      ((b i j * β + b i k) * (b k i + b k j * α) - (d i - b i j * α) * (d k - b k j * β)) * ⟪m3, x i - x 0⟫ := by
    linear_combination (d k - b k j * β) * p3
  rwa [e] at h1

/-- The peaks, if the cap `p` is lower than the hub. The heights of `i`, `j`, `k`, `p`, `r` are `I`, `J`, `K`, `P`, `R`, and `V` is the square of the length of the view. -/
theorem peaks {di bij bik dk bki bkj α β I J K P R V Dp Dr : ℝ} (hJ : J = α * I + β * K + V) (hP : Dp * P = -di * I + bij * J + bik * K)
    (hR : Dr * R = -dk * K + bki * I + bkj * J) (V0 : 0 < V) (hDp : Dp = 1 - di + bij + bik) (hDr : Dr = 1 - dk + bki + bkj) (Dp1 : 1 < Dp) (Dr0 : 0 < Dr)
    (dk0 : 0 < dk) (bij0 : 0 < bij) (bik0 : 0 < bik) (bkj0 : 0 < bkj)
    (A0 : 0 < di - bij * α) (B0 : 0 < bij * β + bik) (E0 : 0 < dk - bkj * β)
    (hc : (di - bij * α) * (dk - bkj * β) < (bij * β + bik) * (bki + bkj * α))
    (s1 : (bij * β + bik) - (di - bij * α) < Dp) (s2 : (bki + bkj * α) - (dk - bkj * β) < Dr) (P0 : P < 0) :
    (0 < R ∧ R < I) ∨ (K < I ∨ K < P) ∧ ((I < K ∨ I < R) ∨ 0 < R) := by
  have eP : Dp * P = -(di - bij * α) * I + (bij * β + bik) * K + bij * V := by rw [hP, hJ]; ring
  have eR : Dr * R = (bki + bkj * α) * I - (dk - bkj * β) * K + bkj * V := by rw [hR, hJ]; ring
  have t1 := mul_pos bij0 V0
  have t2 := mul_pos bkj0 V0
  have t3 : Dp * P < 0 := mul_neg_of_pos_of_neg (by linarith only [Dp1]) P0
  -- if `i` is above the hub, then so is `r`
  have up : 0 < I → 0 < R := fun I0 => by
    refine pos_of_mul_pos_right (a := (bij * β + bik) * Dr) ?_ (mul_pos B0 Dr0).le
    have h1 := mul_pos (sub_pos.2 hc) I0
    have h2 := mul_pos E0 (neg_pos.2 t3)
    have h3 := mul_pos B0 t2
    have h4 := mul_pos E0 t1
    have e : (bij * β + bik) * Dr * R = (bij * β + bik) * (Dr * R) := by ring
    rw [e, eR]
    rw [eP] at h2
    linarith only [h1, h2, h3, h4]
  by_cases hk : K < I ∨ K < P
  · refine Or.inr ⟨hk, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    have I0 : I ≤ 0 := not_lt.1 fun h => absurd (up h) (not_lt.2 n3)
    linarith only [eR, t2, mul_nonneg E0.le (sub_nonneg.2 n1), mul_nonneg (sub_pos.2 s2).le (neg_nonneg.2 I0),
      mul_nonneg Dr0.le (sub_nonneg.2 n2)]
  · push Not at hk
    obtain ⟨k1, k2⟩ := hk
    have K0 : 0 ≤ K := by
      by_contra hn
      linarith [mul_nonneg A0.le (sub_nonneg.2 k1), mul_pos (sub_pos.2 s1) (neg_pos.2 (not_le.1 hn)),
        mul_nonneg (by linarith only [Dp1] : 0 ≤ Dp) (sub_nonneg.2 k2)]
    have I0 : 0 < I := pos_of_mul_pos_right (a := di - bij * α) (by linarith only [eP, t1, t3, mul_nonneg B0.le K0]) A0.le
    refine Or.inl ⟨up I0, ?_⟩
    have JI : J < I := lt_of_mul_lt_mul_left (a := bij) (by linarith [mul_nonneg bik0.le (sub_nonneg.2 k1), mul_pos (sub_pos.2 (hDp ▸ Dp1)) I0]) bij0.le
    refine lt_of_mul_lt_mul_left (a := Dr) ?_ Dr0.le
    rw [hR, hDr]
    linarith only [I0, mul_pos bkj0 (sub_pos.2 JI), mul_nonneg dk0.le (sub_nonneg.2 k1)]

theorem cap_above_hub (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {α β : ℝ}
    (hO : HasOutline x (view x i j k α β) ![i, k, p, 0, r]) : 0 ≤ ⟪x p - x 0, view x i j k α β⟫ := by
  by_contra hp
  obtain ⟨g1, g2, -, g4, g5, g6, g7⟩ := outline_signs H hO
  have hP := H.ci.inner (view x i j k α β)
  have hR := H.ck.inner (view x i j k α β)
  have hJ : ⟪view x i j k α β, view x i j k α β⟫ = _ := inner_view' (i := i) (j := j) (k := k) (x := x) (view x i j k α β) α β
  simp only [real_inner_comm _ (view x i j k α β)] at hP hR hJ
  have hr := peaks (α := α) (β := β) (V := ⟪view x i j k α β, view x i j k α β⟫)
    (by linarith only [hJ]) hP hR (real_inner_self_pos.2 (H.view_ne α β)) rfl rfl
    (D_symm (d := d) (b := b) ▸ one_lt_D H.rot hx hN) H.ck.D0 H.ck.d0 H.ci.b0 H.ci.b1 H.ck.b1 g1 g2 g4 g5 g6 g7 (not_le.1 hp)
  replace hp := not_le.1 hp
  have inj : Function.Injective ![i, k, p, 0, r] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have L0 : ⟪x 0 - x 0, view x i j k α β⟫ = 0 := by simp
  rw [← L0] at hp hr
  refine hN ?_
  rcases hr with ⟨r1, r2⟩ | ⟨hk, hi | hi⟩
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 0 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t1, absurd rfl t2, Or.inr (inner_lt hp), Or.inr (inner_lt r1), Or.inr (inner_lt r2)]
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 3 fun t t1 t2 => ?_
    fin_cases t
    exacts [(hi.imp inner_lt inner_lt).symm, hk.imp inner_lt inner_lt, Or.inr (inner_lt hp), absurd rfl t1, absurd rfl t2]
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 4 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t2, hk.imp inner_lt inner_lt, Or.inr (inner_lt hp), Or.inr (inner_lt hi), absurd rfl t1]

/-- **The pentagon lemma.** The outline is `i k p 0 r`, and `j` is hidden. The view is oriented such that `j` has the coefficient 1. Then the caps `p` and `r` are not lower than the hub. -/
theorem caps_above_hub (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {α β : ℝ}
    (hO : HasOutline x (view x i j k α β) ![i, k, p, 0, r]) : 0 ≤ ⟪x p - x 0, view x i j k α β⟫ ∧ 0 ≤ ⟪x r - x 0, view x i j k α β⟫ := by
  refine ⟨cap_above_hub H hx hN hO, ?_⟩
  rw [← view_symm]
  refine cap_above_hub H.swap hx hN ⟨H.swap.view_ne β α, fun l => ?_⟩
  rw [view_symm]
  have s : ∀ a c, Side x (view x i j k α β) a c → Side x (view x i j k α β) c a := fun _ _ => Side.symm
  fin_cases l
  exacts [s _ _ (hO.2 0), s _ _ (hO.2 4), s _ _ (hO.2 3), s _ _ (hO.2 2), s _ _ (hO.2 1)]

/-- The same for the limits of these views, with any lengths. In the limit the coefficient of `j` can be 0. -/
theorem caps_above_hub_closed (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {v : ℝ³}
    (hv : v ∈ closure {w | ∃ c α β : ℝ, 0 < c ∧ w = c • view x i j k α β ∧ HasOutline x (view x i j k α β) ![i, k, p, 0, r]}) :
    0 ≤ ⟪x p - x 0, v⟫ ∧ 0 ≤ ⟪x r - x 0, v⟫ := by
  have cl : IsClosed {w : ℝ³ | 0 ≤ ⟪x p - x 0, w⟫ ∧ 0 ≤ ⟪x r - x 0, w⟫} :=
    (isClosed_le (g := fun w => ⟪x p - x 0, w⟫) continuous_const (by fun_prop)).inter (isClosed_le (g := fun w => ⟪x r - x 0, w⟫) continuous_const (by fun_prop))
  refine closure_minimal ?_ cl hv
  rintro _ ⟨c, α, β, c0, rfl, hO⟩
  obtain ⟨h1, h2⟩ := caps_above_hub H hx hN hO
  refine ⟨?_, ?_⟩ <;> rw [real_inner_smul_right]
  exacts [mul_nonneg c0.le h1, mul_nonneg c0.le h2]

/-- This outline, next to the base plane. -/
theorem outline_pent (H : Tent x d b i j k p q r) {α β : ℝ} (h : Inside d j α β) (h1 : b i j * α < d i) (h2 : b k j * β < d k)
    (h3 : d j * α < b j i) (h4 : d j * β < b j k) : HasOutline x (view x i j k α β) ![i, k, p, 0, r] := by
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have c1 : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α) := by
    have e1 : (d i - b i j * α) * (d k - b k j * β) ≤ d i * d k :=
      mul_le_mul (by linarith [mul_pos b1 h.a]) (by linarith [mul_pos b2 h.b]) (by linarith) H.ci.d0.le
    have e2 : b i k * b k i ≤ (b i j * β + b i k) * (b k i + b k j * α) :=
      mul_le_mul (by linarith [mul_pos b1 h.b]) (by linarith [mul_pos b2 h.a]) H.ck.b0.le (by linarith [mul_pos b1 h.b, H.ci.b1])
    linarith [H.ik]
  have s1 := side_kp H.swap h.symm h2 h4
  have s2 := side_p0 H.swap h.symm h2 h4 h3 (by linarith)
  rw [view_symm] at s1 s2
  refine ⟨H.view_ne α β, fun l => ?_⟩
  fin_cases l
  exacts [side_ik H h, side_kp H h h1 h3, side_p0 H h h1 h3 h4 c1, s2.symm, s1.symm]

/-! ### The other end of the interval -/

/-- The cap `r` is beyond the side `0i`. Move the view in the base plane towards `i`, up to the edge `ij` or until the hub, `i` and `q` are in a line. The cap `r` is not lower than the hub. -/
theorem endpoint (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1)
    (h1 : d j * t ≤ b j i) (h2 : b k j * (1 - t) < d k) (h3 : d j * (1 - t) < b j k) : 0 ≤ ⟪x r - x 0, view x i j k t (1 - t)⟫ := by
  have b1 := H.ci.b0
  have d2 := H.cj.d0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have ne : (∀ᶠ ε in 𝓝[>] (0 : ℝ), b i j * ((1 - ε) * t) < d i) ∨ ∀ᶠ ε in 𝓝[>] (0 : ℝ), d i < b i j * ((1 - ε) * t) := by
    rcases le_or_gt (b i j * t) (d i) with g | g
    · exact Or.inl (pos.mono fun ε e => by linarith [mul_pos b1 (mul_pos e t0)])
    · exact Or.inr ((ev0 (f := fun ε => b i j * ((1 - ε) * t) - d i) (by fun_prop) (by simpa using g)).mono fun _ h => sub_pos.1 h)
  have c : Continuous fun ε : ℝ => view x i j k ((1 - ε) * t) ((1 - ε) * (1 - t) + ε * t / 2) := by unfold view; fun_prop
  have v0 : view x i j k ((1 - 0) * t) ((1 - 0) * (1 - t) + 0 * t / 2) = view x i j k t (1 - t) := by norm_num
  have ins : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside d j ((1 - ε) * t) ((1 - ε) * (1 - t) + ε * t / 2) ∧ b k j * ((1 - ε) * (1 - t) + ε * t / 2) < d k ∧
      d j * ((1 - ε) * t) < b j i ∧ d j * ((1 - ε) * (1 - t) + ε * t / 2) < b j k := by
    filter_upwards [pos, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp),
      ev0 (f := fun ε => d k - b k j * ((1 - ε) * (1 - t) + ε * t / 2)) (by fun_prop) (by simpa using h2),
      ev0 (f := fun ε => b j k - d j * ((1 - ε) * (1 - t) + ε * t / 2)) (by fun_prop) (by simpa using h3)] with ε e0 e1 e2 e3 e4
    have g0 := mul_pos e0 t0
    have g1 := mul_pos e0 (by linarith only [t1, e0, e1] : 0 < 1 - t / 2)
    refine ⟨⟨mul_pos e1 t0, by linarith [mul_nonneg e1.le (sub_nonneg.2 t1)], by linarith only [g1], ?_⟩, by linarith,
      by linarith only [h1, mul_pos d2 g0], by linarith⟩
    linarith only [e2, mul_pos d2 g0]
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪x r - x 0, view x i j k ((1 - ε) * t) ((1 - ε) * (1 - t) + ε * t / 2)⟫ := by
    rcases ne with ne | ne
    · filter_upwards [ins, ne] with ε ⟨g, g2, g3, g4⟩ g1
      exact (caps_above_hub H hx hN (outline_pent H g g1 g2 g3 g4)).2
    · filter_upwards [ins, ne] with ε ⟨g, g2, g3, g4⟩ g1
      have := (quad H.swap hN g.symm g2 g1 g4 g3).2.1
      rwa [view_symm] at this
  rw [← v0]
  exact lim0 (f := fun ε => ⟪x r - x 0, view x i j k ((1 - ε) * t) ((1 - ε) * (1 - t) + ε * t / 2)⟫) (by fun_prop) key

/-! ### The order of the scalar products -/

/-- The linear combination. Here `ii`, `ij`, ... are the scalar products of the edges at the hub. On the right side there are the inequalities at the lower end of the interval, and `endpoint`. -/
theorem gap_identity {ii ij ik jj jk kk di bij bik dk τ g t s : ℝ} (hs : s = bij + bik) (s0 : s ≠ 0) (k0 : dk ≠ 0) :
    g * (τ + g - 1) * (g - (g - 1) * t) * (ij - ik) - (t - bij / s) * (g - 1) *
        (g ^ 2 * jj + (g - 1) ^ 2 * ii + kk - 2 * g * (g - 1) * ij - 2 * g * jk + 2 * (g - 1) * ik) =
      (t - bij / s) * (g - 1) ^ 2 * ((g * ij - (g - 1) * ii - ik) - (g * jk - (g - 1) * ik - kk)) +
      g * (τ + (g - 1) * (di / s)) * (g * ij - (g - 1) * ii - ik) +
      g * (g - 1) / s * (-di * (g * ij - (g - 1) * ii - ik) + bij * (g * jj - (g - 1) * ij - jk) + bik * (g * jk - (g - 1) * ik - kk)) +
      g * (g - 1) / dk * (-dk * (ik - t * jk - (1 - t) * kk) + τ * dk * (ii - t * ij - (1 - t) * ik) + g * dk * (ij - t * jj - (1 - t) * jk)) := by
  obtain rfl : bik = s - bij := by linarith
  field_simp
  ring

/-- **Every comparison of the fold ratios orders two scalar products.** `g` is `T k j`, and `w` is the direction in the base plane in which the hub, `k` and the cap `r` are in a line. -/
theorem gap (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d k < b k j) {g A t δ L : ℝ} {w : ℝ³}
    (hg : g = b k j / d k) (hA : A = b k i / d k + g - 1) (ht : t = min 1 (b i j / d i)) (hδ : δ = t - b i j / (b i j + b i k)) (hL : L = g - (g - 1) * t)
    (hw : w = g • (x j - x i) - (x k - x i)) :
    1 < g ∧ 0 < A ∧ 0 < L ∧ 0 < δ ∧ 0 < ⟪w, w⟫ ∧ δ * (g - 1) * ⟪w, w⟫ ≤ g * A * L * (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) := by
  have di := H.ci.d0
  have dj := H.cj.d0
  have dk := H.ck.d0
  have b1 := H.ci.b0
  have b2 := H.ci.b1
  have b3 := H.ck.b0
  have Di : 1 < D d b i j k := D_symm (d := d) (b := b) ▸ one_lt_D H.rot hx hN
  have Di' : d i < b i j + b i k := by simp only [D] at Di; linarith only [Di]
  have g1 : 1 < g := by rw [hg, one_lt_div dk]; exact hT
  have g0 : 0 < g := by linarith only [g1]
  have hkj : b k j = g * d k := by rw [hg]; field_simp
  have τ0 : 0 < b k i / d k := div_pos b3 dk
  have hki : b k i = b k i / d k * d k := by field_simp
  have s0 : 0 < b i j + b i k := by linarith only [b1, b2]
  have t0 : 0 < t := by rw [ht]; exact lt_min one_pos (div_pos b1 di)
  have t1 : t ≤ 1 := ht ▸ min_le_left _ _
  have t2 : t ≤ b i j / d i := ht ▸ min_le_right _ _
  have A0 : 0 < A := by linarith only [hA, g1, τ0]
  have L0 : 0 < L := by linarith only [hL, mul_nonneg (sub_pos.2 g1).le (sub_nonneg.2 t1)]
  have δ0 : 0 < δ := by
    rw [hδ, sub_pos, ht, lt_min_iff, div_lt_one s0]
    exact ⟨by linarith only [b2], div_lt_div_of_pos_left b1 di Di'⟩
  -- the lower end of the interval
  have gi : g * (1 / g) = 1 := by field_simp
  obtain ⟨F1, F2, F3, -⟩ := interval H hx hN hT (s := 1 / g) (by rw [hkj]; exact le_of_eq (by field_simp)) (by rw [div_le_one g0]; exact g1.le) (by
    rw [mul_one_div, div_le_iff₀ g0, hg, ← mul_div_assoc, le_div_iff₀ dk]; exact H.jk.le)
  -- the other end, with `i` hidden
  have F4 := endpoint H.rot.swap hx hN t0 t1 (by rw [le_div_iff₀ di] at t2; linarith only [t2]) (by
      have F := folds H.rot.swap hx hN
      rcases min_choice 1 (b i j / d i) with h | h
      · rw [ht, h]; linarith only [dk]
      · have l : d j / b j i < b i j / d i := by rw [div_lt_div_iff₀ H.cj.b0 di]; linarith only [H.ij]
        have e : 1 - t < d k / b k i := by rw [ht, h]; linarith only [F, l]
        rw [lt_div_iff₀ b3] at e; linarith only [e]) (by
      rcases min_choice 1 (b i j / d i) with h | h
      · rw [ht, h]; linarith only [b2]
      · have e : d i * (b i j / d i) = b i j := by field_simp
        rw [ht, h]; linarith only [Di', e])
  have F3' : 0 ≤ ⟪x i - x 0, view x i j k (1 - 1 / g) (1 / g)⟫ - ⟪x k - x 0, view x i j k (1 - 1 / g) (1 / g)⟫ := by
    rw [← inner_sub_left, show x i - x 0 - (x k - x 0) = x i - x k by abel]; exact F3
  rw [inner_view'] at F1 F2 F4
  rw [inner_view', inner_view'] at F3'
  have p1 := H.ci.inner (x i - x 0)
  have p2 := H.ci.inner (x j - x 0)
  have p3 := H.ci.inner (x k - x 0)
  have r1 := H.ck.inner (x i - x 0)
  have r2 := H.ck.inner (x j - x 0)
  have r3 := H.ck.inner (x k - x 0)
  have w0 : w = g • view x i j k (1 - 1 / g) (1 / g) := by
    have e : g • view x i j k (1 - 1 / g) (1 / g) = g • (x j - x 0) - (g - g * (1 / g)) • (x i - x 0) - (g * (1 / g)) • (x k - x 0) := by rw [view]; module
    rw [e, gi, hw]; module
  have W0 : 0 < ⟪w, w⟫ := real_inner_self_pos.2 (by rw [w0]; exact smul_ne_zero g0.ne' (H.view_ne _ _))
  have c1 := real_inner_comm (x i - x 0) (x j - x 0)
  have c2 := real_inner_comm (x i - x 0) (x k - x 0)
  have c3 := real_inner_comm (x j - x 0) (x k - x 0)
  have W : ⟪w, w⟫ = g ^ 2 * ⟪x j - x 0, x j - x 0⟫ + (g - 1) ^ 2 * ⟪x i - x 0, x i - x 0⟫ + ⟪x k - x 0, x k - x 0⟫ - 2 * g * (g - 1) * ⟪x i - x 0, x j - x 0⟫ -
      2 * g * ⟪x j - x 0, x k - x 0⟫ + 2 * (g - 1) * ⟪x i - x 0, x k - x 0⟫ := by
    have e : w = g • (x j - x 0) + (1 - g) • (x i - x 0) + (-1 : ℝ) • (x k - x 0) := by rw [hw]; module
    rw [e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [c1, c2, c3]; ring
  rw [real_inner_comm (x p - x 0)] at p1 p2 p3
  rw [real_inner_comm (x r - x 0)] at r1 r2 r3
  rw [c1] at p2 r2
  rw [c2, c3] at p3 r3 F3'
  refine ⟨g1, A0, L0, δ0, W0, ?_⟩
  have G1 := mul_nonneg g0.le F1
  have G2 := mul_nonneg (mul_pos g0 H.ci.D0).le F2
  have G3 := mul_nonneg g0.le F3'
  have G4 := mul_nonneg H.ck.D0.le F4
  have id := gap_identity (ii := ⟪x i - x 0, x i - x 0⟫) (ij := ⟪x i - x 0, x j - x 0⟫) (ik := ⟪x i - x 0, x k - x 0⟫) (jj := ⟪x j - x 0, x j - x 0⟫)
    (jk := ⟪x j - x 0, x k - x 0⟫) (kk := ⟪x k - x 0, x k - x 0⟫) (di := d i) (τ := b k i / d k) (g := g) (t := t) (rfl : b i j + b i k = b i j + b i k) s0.ne' dk.ne'
  rw [← W, ← hδ, ← hL, ← hA, ← hki, ← hkj] at id
  rw [← sub_nonneg, id]
  have g2 := sub_pos.2 g1
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_)) (mul_nonneg (by positivity) ?_)) (mul_nonneg (by positivity) ?_)
  · refine G3.trans_eq ?_
    linear_combination (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫ - ⟪x i - x 0, x k - x 0⟫ + ⟪x k - x 0, x k - x 0⟫) * gi
  · refine G1.trans_eq ?_
    linear_combination (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) * gi
  · refine G2.trans_eq ?_
    linear_combination g * p2 - (g - 1) * p1 - p3 + D d b i j k * (⟪x p - x 0, x i - x 0⟫ - ⟪x p - x 0, x k - x 0⟫) * gi
  · refine G4.trans_eq ?_
    linear_combination r1 - t * r2 - (1 - t) * r3

/-- If `1 < T k j`, then `x i` has a larger scalar product with `x j` than with `x k`. -/
theorem inner_lt_inner (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d k < b k j) :
    ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫ := by
  obtain ⟨g1, A0, L0, δ0, W0, h⟩ := gap H hx hN hT rfl rfl rfl rfl rfl rfl
  have := (mul_pos (mul_pos δ0 (sub_pos.2 g1)) W0).trans_le h
  exact sub_pos.1 (pos_of_mul_pos_right this (mul_pos (mul_pos (by linarith only [g1]) A0) L0).le)

/-- **No tie.** If both comparisons of `j` and `k` are strict, then the solid is locally Rupert. -/
theorem no_tie (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : d k < b k j) (h2 : d j < b j k) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact lt_asymm (inner_lt_inner H hx hN h1) (inner_lt_inner H.rot.rot.swap hx hN h2)

/-- **No cycle.** The comparisons `d j < b j k` cannot go around the base. -/
theorem no_cycle (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : d k < b k j) (h2 : d j < b j i) (h3 : d i < b i k) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have g1 := inner_lt_inner H hx hN h1
  have g2 := inner_lt_inner H.rot hx hN h2
  have g3 := inner_lt_inner H.rot.rot hx hN h3
  linarith only [g1, g2, g3, real_inner_comm (x i - x 0) (x k - x 0), real_inner_comm (x j - x 0) (x k - x 0),
    real_inner_comm (x i - x 0) (x j - x 0)]

/-- The comparison of the fold ratios is the comparison of the scalar products, and these are not equal. -/
theorem lt_iff_inner_lt (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) :
    (d k < b k j ↔ ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫) ∧ ⟪x i - x 0, x k - x 0⟫ ≠ ⟪x i - x 0, x j - x 0⟫ := by
  have g1 := inner_lt_inner H hx hN
  have g2 := inner_lt_inner H.rot.rot.swap hx hN
  have h : d k < b k j ∨ d j < b j k := by
    by_contra h
    push Not at h
    linarith [mul_le_mul h.2 h.1 H.ck.b1.le H.cj.d0.le, H.jk]
  rcases h with h | h
  · exact ⟨iff_of_true h (g1 h), (g1 h).ne⟩
  · exact ⟨iff_of_false (fun h' => lt_asymm (g1 h') (g2 h)) (g2 h).not_gt, (g2 h).ne'⟩

end Minimality.TricappedInterval
