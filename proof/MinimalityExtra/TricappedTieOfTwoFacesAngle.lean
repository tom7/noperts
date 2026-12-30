module

public import MinimalityExtra.TricappedTieOfTwoFaces

/-!
# A tie of two faces: the view along the edge from the hub to `j`

The notation is that of `TricappedTieOfTwoFaces`. `isLocallyRupert_of_low_corner`: In the view along `0j`, with `j` in front of the hub, let `i` be lower than the cap `r`, and `r` lower than `j`,
and let `k` be lower than the cap `p` and lower than `j`. Turn a little so that the hub is hidden behind `j`. The outline is `r j p k i` or `r j p k q i`, and it has only one peak.
`angle_nonneg`: the corner `i` is not lower than the cap `r` in this view.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open Minimality.TricappedInterval Minimality.FaceParallelToABaseEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- The conditions for the view `view x i j k α β` next to the edge `0j`. -/
structure Near (di dj bik bji bjk bki bkj α β : ℝ) : Prop where
  s : α + β < 1
  a : α < 1
  h1 : α + bki * β < 0
  h2 : bik * α + di * β < 0
  V : 0 < 1 + bki * β
  L : 0 < bik + di * β
  M1 : 0 < bji - dj * α
  M2 : 0 < bjk - dj * β
  V2 : 0 < di + (1 + bik - di) * α
  U2 : 0 < bik - (1 + bik - di) * β
  h3 : (1 - bkj * β) * (di + (1 + bik - di) * α) < (bki + bkj * α) * (bik - (1 + bik - di) * β)
  lb : di * β < 1
  kb : bkj * β < 1
  R : 0 < bki + bkj * α
  h4 : α * (-(1 - di * β)) + β * (di * (1 - α)) < di * (1 - α)
  h5 : 0 < 1 - dj + bji + dj * β
  h6 : α * (1 - dj + bji + dj * β) + β * (bji - dj * α) < bji - dj * α
  h7 : α * (bjk - dj * β) + β * (1 - dj + bjk + dj * α) < bjk - dj * β
  h8 : (bki + bkj * α) * (bjk - dj * β) + (bkj * β - 1) * (1 - dj + bjk + dj * α) < (bki + bkj) * (bjk - dj * β)
  h9 : α * (1 - bkj * β) + β * (-(bkj * (1 - α))) < 1 - bkj * β
  h10 : (bji - dj * α) * (1 - bkj * β) + (bjk - dj * β) * (-(bkj * (1 - α))) < (1 - dj + bji + bjk) * (1 - bkj * β)

section
variable (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) {α β : ℝ} (A : Near (d i) (d j) (b i k) (b j i) (b j k) (b k i) (b k j) α β)
include H e e' A

theorem side_rj : Side x (view x i j k α β) r j := by
  have bki := H.ck.b0
  have ik := H.ik
  rw [e', mul_one] at ik
  have U : 0 < b k i * (1 - α) := mul_pos bki (sub_pos.2 A.a)
  have h1 := A.h1
  have V := A.V
  refine side H (-(1 + b k i * β)) (-(b k i * (1 - α))) (-(α + b k i * β)) fun v v' => ⟨val_eq H.ck.D0 v'.vr (by simp only [D, e']; ring), by rw [v'.vj]; ring, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; linarith
  · rw [v'.vi]; linarith
  · exact absurd rfl n2
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    have t1 := mul_pos H.ci.D0 (neg_pos.2 h1)
    have t2 := mul_pos (sub_pos.2 A.a) (sub_pos.2 ik)
    rw [e]; linarith
  · refine lt_of H.cj.D0 v'.vq ?_
    have t1 := mul_pos H.cj.D0 (neg_pos.2 h1)
    have t2 := mul_pos A.M1 V
    have t3 := mul_pos A.M2 U
    linarith
  · exact absurd rfl n1

theorem side_jp : Side x (view x i j k α β) j p := by
  have h2 := A.h2
  refine side H (-(b i k - (1 + b i k - d i) * β)) (-(d i + (1 + b i k - d i) * α)) (-(b i k * α + d i * β)) fun v v' => ⟨by rw [v'.vj]; ring, val_eq H.ci.D0 v'.vp (by simp only [D, e]; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; linarith
  · rw [v'.vi]; linarith [A.U2]
  · exact absurd rfl n1
  · rw [v'.vk]; linarith [A.V2]
  · exact absurd rfl n2
  · refine lt_of H.cj.D0 v'.vq ?_
    linarith [mul_pos H.cj.D0 (neg_pos.2 h2), mul_pos A.M1 A.U2, mul_pos A.M2 A.V2]
  · refine lt_of H.ck.D0 v'.vr ?_
    rw [e']
    linarith [mul_pos H.ck.D0 (neg_pos.2 h2), A.h3]

theorem side_pk : Side x (view x i j k α β) p k := by
  have z0 : 0 < d i * (1 - α) := mul_pos H.ci.d0 (sub_pos.2 A.a)
  have y0 : 0 < 1 - d i * β := by linarith [A.lb]
  refine side H (-(1 - d i * β)) (d i * (1 - α)) (d i * (1 - α)) fun v v' => ⟨val_eq H.ci.D0 v'.vp (by simp only [D, e]; ring), v'.vk, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact z0
  · rw [v'.vi]; linarith
  · rw [v'.vj]; exact A.h4
  · exact absurd rfl n2
  · exact absurd rfl n1
  · refine lt_of H.cj.D0 v'.vq ?_
    have := mul_pos A.M1 y0
    have := mul_pos A.h5 z0
    simp only [D]; linarith
  · refine lt_of H.ck.D0 v'.vr ?_
    have := mul_pos A.R y0
    have := mul_pos (sub_pos.2 A.kb) z0
    have := mul_pos H.ck.D0 z0
    rw [e']; linarith

theorem side_ki' (h : d j * (1 - α - β) < 1) : Side x (view x i j k α β) k i := by
  refine side H 1 1 1 fun v v' => ⟨v'.vk, v'.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; norm_num
  · exact absurd rfl n2
  · rw [v'.vj]; linarith [A.s]
  · exact absurd rfl n1
  · refine lt_of H.ci.D0 v'.vp ?_
    simp only [D, e]; linarith [mul_pos H.ci.d0 (sub_pos.2 A.s)]
  · refine lt_of H.cj.D0 v'.vq ?_
    simp only [D]; linarith
  · refine lt_of H.ck.D0 v'.vr ?_
    simp only [D, e']; linarith [mul_pos H.ck.b1 (sub_pos.2 A.s)]

theorem side_kq (h : 1 < d j * (1 - α - β)) : Side x (view x i j k α β) k q := by
  have yz : 0 < b j i - d j * α - (1 - d j + b j i + d j * β) := by linarith
  refine side H (1 - d j + b j i + d j * β) (b j i - d j * α) (b j i - d j * α) fun v v' => ⟨v'.vk, val_eq H.cj.D0 v'.vq (by simp only [D]; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact A.M1
  · rw [v'.vi]; linarith
  · rw [v'.vj]; exact A.h6
  · exact absurd rfl n1
  · refine lt_of H.ci.D0 v'.vp ?_
    have := mul_pos (sub_pos.2 A.lb) A.M1
    have := mul_pos (mul_pos H.ci.d0 (sub_pos.2 A.a)) A.h5
    simp only [D, e]; linarith
  · exact absurd rfl n2
  · refine lt_of H.ck.D0 v'.vr ?_
    have := mul_pos A.R yz
    have := mul_pos (mul_pos H.ck.b1 (sub_pos.2 A.s)) A.M1
    simp only [D, e']; linarith [A.M1]

theorem side_qi (h : 1 < d j * (1 - α - β)) : Side x (view x i j k α β) q i := by
  have yz : 0 < b j k - d j * β - (1 - d j + b j k + d j * α) := by linarith
  refine side H (b j k - d j * β) (1 - d j + b j k + d j * α) (b j k - d j * β) fun v v' => ⟨val_eq H.cj.D0 v'.vq (by simp only [D]; ring), v'.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact A.M2
  · exact absurd rfl n2
  · rw [v'.vj]; exact A.h7
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    have := mul_pos A.L yz
    have := mul_pos (mul_pos H.ci.d0 (sub_pos.2 A.a)) A.M2
    have := mul_pos (sub_pos.2 A.lb) A.M2
    simp only [D, e]; linarith
  · exact absurd rfl n1
  · refine lt_of H.ck.D0 v'.vr ?_
    simp only [D, e']; linarith [A.h8]

theorem side_ir : Side x (view x i j k α β) i r := by
  have y0 : 0 < 1 - b k j * β := by linarith [A.kb]
  have z0 : 0 < b k j * (1 - α) := mul_pos H.ck.b1 (sub_pos.2 A.a)
  refine side H (1 - b k j * β) (-(b k j * (1 - α))) (1 - b k j * β) fun v v' => ⟨v'.vi, val_eq H.ck.D0 v'.vr (by simp only [D, e']; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact y0
  · exact absurd rfl n1
  · rw [v'.vj]; exact A.h9
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    have := mul_pos H.ci.D0 y0
    have := mul_pos (mul_pos H.ci.d0 (sub_pos.2 A.a)) y0
    have := mul_pos A.L z0
    rw [e]; linarith
  · refine lt_of H.cj.D0 v'.vq ?_
    simp only [D]; linarith [A.h10]
  · exact absurd rfl n2

end

/-- The conditions `Near` hold for all small views in a suitable direction. -/
theorem near_eventually {di dj bik bji bjk bki bkj s : ℝ} (di0 : 0 < di) (dj0 : 0 < dj) (bik0 : 0 < bik) (bjk0 : 0 < bjk) (bki0 : 0 < bki)
    (s0 : 0 < s) (ji : dj < bji) (ik : di < bik * bki) (jk : dj < bjk * bkj) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Near di dj bik bji bjk bki bkj (ε * (di - s * bki)) (ε * (s - bik)) := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have E : ∀ {f : ℝ → ℝ}, Continuous f → 0 < f 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε := fun h h' => ev0 h h'
  set a := di - s * bki with ha
  set c := s - bik with hc
  filter_upwards [pos,
    E (f := fun ε => 1 - ε * a - ε * c) (by fun_prop) (by simp),
    E (f := fun ε => 1 - ε * a) (by fun_prop) (by simp),
    E (f := fun ε => 1 + bki * (ε * c)) (by fun_prop) (by simp),
    E (f := fun ε => bik + di * (ε * c)) (by fun_prop) (by simpa using bik0),
    E (f := fun ε => bji - dj * (ε * a)) (by fun_prop) (by simp; linarith),
    E (f := fun ε => bjk - dj * (ε * c)) (by fun_prop) (by simpa using bjk0),
    E (f := fun ε => di + (1 + bik - di) * (ε * a)) (by fun_prop) (by simpa using di0),
    E (f := fun ε => bik - (1 + bik - di) * (ε * c)) (by fun_prop) (by simpa using bik0),
    E (f := fun ε => (bki + bkj * (ε * a)) * (bik - (1 + bik - di) * (ε * c)) - (1 - bkj * (ε * c)) * (di + (1 + bik - di) * (ε * a))) (by fun_prop) (by simp; linarith),
    E (f := fun ε => 1 - di * (ε * c)) (by fun_prop) (by simp),
    E (f := fun ε => 1 - bkj * (ε * c)) (by fun_prop) (by simp),
    E (f := fun ε => bki + bkj * (ε * a)) (by fun_prop) (by simpa using bki0),
    E (f := fun ε => di * (1 - ε * a) - (ε * a * (-(1 - di * (ε * c))) + ε * c * (di * (1 - ε * a)))) (by fun_prop) (by simpa using di0),
    E (f := fun ε => 1 - dj + bji + dj * (ε * c)) (by fun_prop) (by simp; linarith),
    E (f := fun ε => bji - dj * (ε * a) - (ε * a * (1 - dj + bji + dj * (ε * c)) + ε * c * (bji - dj * (ε * a)))) (by fun_prop) (by simp; linarith),
    E (f := fun ε => bjk - dj * (ε * c) - (ε * a * (bjk - dj * (ε * c)) + ε * c * (1 - dj + bjk + dj * (ε * a)))) (by fun_prop) (by simpa using bjk0),
    E (f := fun ε => (bki + bkj) * (bjk - dj * (ε * c)) - ((bki + bkj * (ε * a)) * (bjk - dj * (ε * c)) + (bkj * (ε * c) - 1) * (1 - dj + bjk + dj * (ε * a)))) (by fun_prop)
      (by simp only [zero_mul, mul_zero, add_zero, sub_zero]; linarith),
    E (f := fun ε => 1 - bkj * (ε * c) - (ε * a * (1 - bkj * (ε * c)) + ε * c * (-(bkj * (1 - ε * a))))) (by fun_prop) (by simp),
    E (f := fun ε => (1 - dj + bji + bjk) * (1 - bkj * (ε * c)) - ((bji - dj * (ε * a)) * (1 - bkj * (ε * c)) + (bjk - dj * (ε * c)) * (-(bkj * (1 - ε * a))))) (by fun_prop)
      (by simp only [zero_mul, mul_zero, sub_zero]; linarith)]
    with ε e0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
  have t1 := mul_pos e0 (sub_pos.2 ik)
  have t2 := mul_pos s0 t1
  exact ⟨by linarith, by linarith, by rw [ha, hc]; linarith, by rw [ha, hc]; linarith, a3, a4, a5, a6, a7, a8, by linarith, by linarith, by linarith, a12, by linarith, a14, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **A low corner in the view along the edge from the hub to `j`.** -/
theorem isLocallyRupert_of_low_corner (H : Tent x d b i j k p q r) (hx : Function.Injective x) (e : b i j = d i) (e' : d k = 1)
    (c1 : ⟪x i - x 0, x j - x 0⟫ < ⟪x r - x 0, x j - x 0⟫) (c2 : ⟪x r - x 0, x j - x 0⟫ < ⟪x j - x 0, x j - x 0⟫)
    (c3 : ⟪x k - x 0, x j - x 0⟫ < ⟪x p - x 0, x j - x 0⟫) (c4 : ⟪x k - x 0, x j - x 0⟫ < ⟪x j - x 0, x j - x 0⟫) : IsLocallyRupert (univ.image x) := by
  have ik := H.ik
  have jk := H.jk
  rw [e', mul_one] at ik jk
  have di0 := H.ci.d0
  have dj0 := H.cj.d0
  have ji : d j < b j i := one_lt_of_fold H.ij e.le H.ci.b0 H.cj.b0
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have J0 : 0 < ⟪x j - x 0, x j - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (Ne.symm hn.1.2.1)))
  -- the direction of the turn
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ d i - s * b k i + (s - b i k) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    have : b k i = 1 := by linarith
    rw [this] at ik h1; linarith
  have N := near_eventually di0 dj0 H.ci.b1 H.cj.b1 H.ck.b0 s0 ji ik jk
  have ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d j - 1 + ε * (-(d j * (d i - s * b k i + (s - b i k)))) ≠ 0 :=
    ne_near (Or.inr (neg_ne_zero.2 (mul_ne_zero dj0.ne' hs)))
  have low : ∀ {l l' : Fin 7}, ⟪x l - x 0, x j - x 0⟫ < ⟪x l' - x 0, x j - x 0⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ⟪x l - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫ < ⟪x l' - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫ := by
    intro l l' h
    simp only [height_view]
    exact (ev0 (f := fun ε => ⟪x l' - x 0, x j - x 0⟫ - ε * (d i - s * b k i) * ⟪x l' - x 0, x i - x 0⟫ - ε * (s - b i k) * ⟪x l' - x 0, x k - x 0⟫ -
      (⟪x l - x 0, x j - x 0⟫ - ε * (d i - s * b k i) * ⟪x l - x 0, x i - x 0⟫ - ε * (s - b i k) * ⟪x l - x 0, x k - x 0⟫)) (by fun_prop) (by simpa using h)).mono fun _ h => sub_pos.1 h
  have hq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d j * (1 - ε * (d i - s * b k i) - ε * (s - b i k)) < 1 ∨
      (⟪x q - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫ < ⟪x k - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫ ∨
        ⟪x q - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫ < ⟪x i - x 0, view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))⟫) := by
    rcases lt_or_ge (d j) 1 with g | g
    · exact (ev0 (f := fun ε => 1 - d j * (1 - ε * (d i - s * b k i) - ε * (s - b i k))) (by fun_prop) (by simpa using g)).mono fun _ h => Or.inl (sub_pos.1 h)
    · have E := H.cj.inner (x j - x 0)
      simp only [real_inner_comm _ (x j - x 0)] at E
      have g' : 0 ≤ d j - 1 := by linarith
      have b0 := H.cj.b0
      have b1 := H.cj.b1
      rcases le_total ⟪x i - x 0, x j - x 0⟫ ⟪x k - x 0, x j - x 0⟫ with h | h
      · refine (low (l := q) (l' := k) (lt_of H.cj.D0 E ?_)).mono fun _ h => Or.inr (Or.inl h)
        simp only [D]
        linarith [mul_le_mul_of_nonneg_left h b0.le, mul_le_mul_of_nonneg_left c4.le g']
      · refine (low (l := q) (l' := i) (lt_of H.cj.D0 E ?_)).mono fun _ h => Or.inr (Or.inr h)
        simp only [D]
        linarith [mul_le_mul_of_nonneg_left h b1.le, mul_le_mul_of_nonneg_left (c1.trans c2).le g']
  obtain ⟨ε, A, ne, y1, y2, y3, hq⟩ := (N.and (ne.and ((low c1).and ((low c2).and ((low c3).and hq))))).exists
  rcases lt_or_gt_of_ne ne with g | g
  · have g : d j * (1 - ε * (d i - s * b k i) - ε * (s - b i k)) < 1 := by linarith
    have hO : HasOutline x (view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))) ![r, j, p, k, i] := by
      refine ⟨H.view_ne _ _, fun l => ?_⟩
      fin_cases l
      exacts [side_rj H e e' A, side_jp H e e' A, side_pk H e e' A, side_ki' H e e' A g, side_ir H e e' A]
    have inj : Function.Injective ![r, j, p, k, i] := by
      intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
    refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 1 fun t t1 t2 => ?_
    fin_cases t
    exacts [Or.inr (inner_lt y2), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt y3), Or.inr (inner_lt y1)]
  · have g : 1 < d j * (1 - ε * (d i - s * b k i) - ε * (s - b i k)) := by linarith
    have hO : HasOutline x (view x i j k (ε * (d i - s * b k i)) (ε * (s - b i k))) ![r, j, p, k, q, i] := by
      refine ⟨H.view_ne _ _, fun l => ?_⟩
      fin_cases l
      exacts [side_rj H e e' A, side_jp H e e' A, side_pk H e e' A, side_kq H e e' A g, side_qi H e e' A g, side_ir H e e' A]
    have inj : Function.Injective ![r, j, p, k, q, i] := by
      intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
    refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) inj hO 1 fun t t1 t2 => ?_
    fin_cases t
    exacts [Or.inr (inner_lt y2), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt y3), (hq.resolve_left g.not_gt).imp inner_lt inner_lt, Or.inr (inner_lt y1)]

/-! ### The metric, in coordinates along the axis -/

theorem square_expand (u v w : ℝ³) (s t : ℝ) : ⟪s • (u - w) + t • (v - w), s • (u - w) + t • (v - w)⟫ =
    s ^ 2 * (⟪u, u⟫ - 2 * ⟪u, w⟫ + ⟪w, w⟫) + 2 * s * t * (⟪u, v⟫ - ⟪u, w⟫ - ⟪v, w⟫ + ⟪w, w⟫) + t ^ 2 * (⟪v, v⟫ - 2 * ⟪v, w⟫ + ⟪w, w⟫) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]; ring

/-- The products of the edges at the hub, for a solid with a tie that is not locally Rupert. `A`, `B`, `C` are the products of the parts of `i` and `j` perpendicular to the axis from the hub
to the cap `r`, and `Z` is the square of the length of the axis. -/
structure Metric (x : Fin 7 → ℝ³) (b : Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) (A B C Z : ℝ) : Prop where
  A0 : 0 < A
  B0 : 0 < B
  Z0 : 0 < Z
  AB : C ^ 2 < A * B
  ii : ⟪x i - x 0, x i - x 0⟫ = A + Z
  jj : ⟪x j - x 0, x j - x 0⟫ = B + Z
  ij : ⟪x i - x 0, x j - x 0⟫ = C + Z
  ik : ⟪x i - x 0, x k - x 0⟫ = b k i * A + b k j * C
  jk : ⟪x j - x 0, x k - x 0⟫ = b k i * C + b k j * B
  kk : ⟪x k - x 0, x k - x 0⟫ = b k i * (b k i * A + b k j * C) + b k j * (b k i * C + b k j * B)
  /-- `heights`: `k` is lower than the hub in the view along `ij`. -/
  low : b k i * (C - A) + b k j * (B - C) < 0

theorem exists_metric (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1) :
    ∃ A B C Z, Metric x b i j k A B C Z ∧ ⟪x r - x 0, x j - x 0⟫ = Z := by
  obtain ⟨hw, hij⟩ := cap_perp H hx hN e e'
  obtain ⟨-, -, hk, -⟩ := heights H hx hN e
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have E := fun m => H.ck.inner m
  simp only [D, e'] at E
  -- the linear independence of `x i - x r` and `x j - x r`
  obtain ⟨f1, f2, f3, ⟨e1, e2, e3⟩, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := H.dual
  have sq : ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → 0 < ⟪s • (x i - x r) + t • (x j - x r), s • (x i - x r) + t • (x j - x r)⟫ := by
    intro s t hst
    refine real_inner_self_pos.2 fun h0 => ?_
    have F1 := congrArg (fun z => ⟪f1, z⟫) h0
    have F2 := congrArg (fun z => ⟪f2, z⟫) h0
    have F3 := congrArg (fun z => ⟪f3, z⟫) h0
    have w : ∀ m : ℝ³, ⟪m, s • (x i - x r) + t • (x j - x r)⟫ = s * (⟪m, x i - x 0⟫ - ⟪m, x r - x 0⟫) + t * (⟪m, x j - x 0⟫ - ⟪m, x r - x 0⟫) := fun m => by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← inner_sub_right, ← inner_sub_right]; congr 3 <;> abel
    simp only [w, inner_zero_right] at F1 F2 F3
    have R1 := E f1
    have R2 := E f2
    have R3 := E f3
    rw [e1, e2, e3] at R1; rw [g1, g2, g3] at R2; rw [h1, h2, h3] at R3
    rw [h1, h2] at F3; rw [e1, e2] at F1; rw [g1, g2] at F2
    have S : 0 < b k i + b k j := add_pos bki bkj
    have r3 : ⟪f3, x r - x 0⟫ ≠ 0 := by intro h; rw [h] at R3; linarith
    have st : s + t = 0 := by
      have : (s + t) * ⟪f3, x r - x 0⟫ = 0 := by linear_combination -F3
      exact (mul_eq_zero.1 this).resolve_right r3
    have s0 : s = 0 := by linear_combination F1 + ⟪f1, x r - x 0⟫ * st
    have t0 : t = 0 := by linear_combination F2 + ⟪f2, x r - x 0⟫ * st
    rcases hst with h | h
    exacts [h s0, h t0]
  set m := fun a c : Fin 7 => ⟪x a - x 0, x c - x 0⟫ with hm
  have symm : ∀ a c, m a c = m c a := fun a c => real_inner_comm _ _
  have Ei := E (x i - x 0)
  have Ej := E (x j - x 0)
  have Ek := E (x k - x 0)
  have Er := E (x r - x 0)
  change (1 - 1 + b k i + b k j) * m i r = -1 * m i k + b k i * m i i + b k j * m i j at Ei
  change (1 - 1 + b k i + b k j) * m j r = -1 * m j k + b k i * m j i + b k j * m j j at Ej
  change (1 - 1 + b k i + b k j) * m k r = -1 * m k k + b k i * m k i + b k j * m k j at Ek
  change (1 - 1 + b k i + b k j) * m r r = -1 * m r k + b k i * m r i + b k j * m r j at Er
  change m r k = 0 at hw
  change m r j = m r i at hij
  have rr : m r r = m r j := by
    have S : b k i + b k j ≠ 0 := (add_pos bki bkj).ne'
    refine mul_left_cancel₀ S ?_
    linear_combination Er - hw - b k i * hij
  have Q : ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → 0 < s ^ 2 * (m i i - m r j) + 2 * s * t * (m i j - m r j) + t ^ 2 * (m j j - m r j) := by
    intro s t hst
    have := sq s t hst
    have w : ⟪s • (x i - x r) + t • (x j - x r), s • (x i - x r) + t • (x j - x r)⟫ =
        s ^ 2 * (m i i - m r j) + 2 * s * t * (m i j - m r j) + t ^ 2 * (m j j - m r j) := by
      have v : ∀ a : Fin 7, x a - x r = (x a - x 0) - (x r - x 0) := fun a => by abel
      have s1 := symm i r
      have s2 := symm j r
      rw [v i, v j, square_expand]
      simp only [hm] at s1 s2 rr hij ⊢
      rw [s1, s2, rr, ← hij]; ring
    rwa [w] at this
  have A0 := Q 1 0 (Or.inl one_ne_zero)
  have B0 := Q 0 1 (Or.inr one_ne_zero)
  refine ⟨m i i - m r j, m j j - m r j, m i j - m r j, m r j, ⟨by linarith, by linarith, ?_, ?_, by ring, by ring, by ring, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [← rr]; exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (Ne.symm hn.1.2.2.2.2.2)))
  · have := Q (m j j - m r j) (-(m i j - m r j)) (Or.inl (by linarith))
    have h : 0 < (m j j - m r j) * ((m i i - m r j) * (m j j - m r j) - (m i j - m r j) ^ 2) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h (by linarith))
  · change m i k = _
    rw [symm i r, ← hij] at Ei; linarith
  · change m j k = _
    rw [symm j r, symm j i] at Ej; linarith
  · change m k k = _
    rw [symm k r, symm k i, symm k j, hw] at Ek
    rw [symm i r, ← hij] at Ei
    rw [symm j r, symm j i] at Ej
    linear_combination Ek + b k i * Ei + b k j * Ej
  · have : m k j - m k i < 0 := by
      rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right] at hk; exact hk
    rw [symm k j, symm k i] at this
    rw [symm i r, ← hij] at Ei
    rw [symm j r, symm j i] at Ej
    linarith

/-- **The angle at the axis is not obtuse.** -/
theorem angle_nonneg (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1)
    (h : b k j < d i) (c : ⟪x k - x 0, x j - x 0⟫ < ⟪x j - x 0, x j - x 0⟫) {A B C Z : ℝ} (M : Metric x b i j k A B C Z) (hZ : ⟪x r - x 0, x j - x 0⟫ = Z) : 0 ≤ C := by
  by_contra hC
  push Not at hC
  have B0 := M.B0
  refine hN (isLocallyRupert_of_low_corner H hx e e' ?_ ?_ ?_ c)
  · rw [M.ij, hZ]; linarith
  · rw [M.jj, hZ]; linarith
  · have E := H.ci.inner (x j - x 0)
    simp only [real_inner_comm _ (x j - x 0)] at E
    refine lt_of_mul_lt_mul_left (a := D d b i j k) ?_ H.ci.D0.le
    rw [E, M.ij, M.jj, real_inner_comm, M.jk]
    simp only [D, e]
    have t1 := mul_pos (sub_pos.2 h) B0
    have t2 := mul_pos (add_pos H.ci.d0 H.ck.b0) (neg_pos.2 hC)
    linarith

end Minimality.TieOfTwoFaces
