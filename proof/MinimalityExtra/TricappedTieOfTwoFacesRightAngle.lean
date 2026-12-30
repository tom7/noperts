module

public import MinimalityExtra.TricappedTieOfTwoFacesAngle

/-!
# A tie of two faces: the angle at the axis is a right angle

The notation is that of `TricappedTieOfTwoFaces` and `Metric`. `angle_nonpos`: Look along the parallel faces `0kp` and `ijr`, perpendicular to the edge `ri`. If the angle at the axis between `i` and `j` is acute, then
after a small turn the outline is `0 p k i r` or `0 p k q i r`, and it has only one peak.
`right_angle`: So the angle is a right angle, if `b k j < d i` and `b k j ≤ 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open Minimality.TricappedInterval Minimality.FaceParallelToABaseEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- The conditions for the view `view x i j k (1 - ε) (-c)`. -/
structure Flat (di dj bik bji bjk bki bkj c ε : ℝ) : Prop where
  e0 : 0 < ε
  e1 : ε < 1
  c0 : 0 < c
  L : 0 < bik - di * c
  M : 0 < bji - dj * (1 - ε)
  R : 0 < bki + bkj * (1 - ε)
  h1 : c * (di * ε) < (1 - ε) * (bik - di * c)
  h2 : (bjk + dj * c) * (di * ε) < (bji - dj * (1 - ε)) * (1 + di * c)
  h3 : 0 < (1 + di * c) * (bji - dj * (1 - ε)) + di * ε * (1 - dj + bji - dj * c)
  h4 : 0 < 1 + bjk - dj * ε
  h5 : c * (bki + bkj * (1 - ε)) < (1 - ε) * (bkj * c + 1)
  h6 : di * ε * (bkj * c + 1) < (bik - di * c) * (bki + bkj * (1 - ε))

section
variable (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) {c ε : ℝ} (A : Flat (d i) (d j) (b i k) (b j i) (b j k) (b k i) (b k j) c ε)
include H e e' A

theorem flat_0p : Side x (view x i j k (1 - ε) (-c)) 0 p := by
  have t1 := mul_pos H.ci.d0 A.e0
  have t2 := mul_pos H.cj.d0 A.c0
  refine side H (-(b i k - d i * c)) (-(d i * ε)) 0 fun v v' => ⟨v'.v0, val_eq H.ci.D0 v'.vp (by rw [e]; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · exact absurd rfl n1
  · rw [v'.vi]; linarith [A.L]
  · rw [v'.vj]; linarith [A.h1]
  · rw [v'.vk]; linarith
  · exact absurd rfl n2
  · refine lt_of H.cj.D0 v'.vq ?_
    linarith [mul_pos A.M A.L, mul_pos (add_pos H.cj.b1 t2) t1]
  · refine lt_of H.ck.D0 v'.vr ?_
    rw [e']; linarith [A.h6]

theorem flat_pk : Side x (view x i j k (1 - ε) (-c)) p k := by
  have t1 := mul_pos H.ci.d0 A.e0
  have t2 := mul_pos H.ci.d0 A.c0
  have t3 : 0 < 1 + d i * c := by linarith
  refine side H (-(1 + d i * c)) (d i * ε) (d i * ε) fun v v' => ⟨val_eq H.ci.D0 v'.vp (by simp only [D, e]; ring), v'.vk, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact t1
  · rw [v'.vi]; linarith
  · rw [v'.vj]; linarith [mul_pos (sub_pos.2 A.e1) t3, mul_pos A.c0 t1]
  · exact absurd rfl n2
  · exact absurd rfl n1
  · refine lt_of H.cj.D0 v'.vq ?_
    linarith [A.h2, mul_pos H.cj.D0 t1]
  · refine lt_of H.ck.D0 v'.vr ?_
    rw [e']; linarith [mul_pos H.ck.D0 t1, mul_pos A.R t3, mul_pos (mul_pos H.ck.b1 A.c0) t1]

theorem flat_ki (h : d j * (1 - (1 - ε) - -c) < 1) : Side x (view x i j k (1 - ε) (-c)) k i := by
  refine side H 1 1 1 fun v v' => ⟨v'.vk, v'.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; norm_num
  · exact absurd rfl n2
  · rw [v'.vj]; linarith [A.e0, A.c0]
  · exact absurd rfl n1
  · refine lt_of H.ci.D0 v'.vp ?_
    simp only [D, e]; linarith [mul_pos H.ci.d0 A.e0, mul_pos H.ci.d0 A.c0]
  · refine lt_of H.cj.D0 v'.vq ?_
    simp only [D]; linarith
  · refine lt_of H.ck.D0 v'.vr ?_
    simp only [D, e']; linarith [mul_pos H.ck.b1 A.e0, mul_pos H.ck.b1 A.c0]

theorem flat_kq (h : 1 < d j * (1 - (1 - ε) - -c)) : Side x (view x i j k (1 - ε) (-c)) k q := by
  have yz : 0 < b j i - d j * (1 - ε) - (1 - d j + b j i - d j * c) := by linarith
  have M := A.M
  refine side H (1 - d j + b j i - d j * c) (b j i - d j * (1 - ε)) (b j i - d j * (1 - ε)) fun v v' => ⟨v'.vk, val_eq H.cj.D0 v'.vq (by simp only [D]; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact M
  · rw [v'.vi]; linarith
  · rw [v'.vj]; linarith [mul_pos (sub_pos.2 A.e1) yz, mul_pos A.e0 M, mul_pos A.c0 M]
  · exact absurd rfl n1
  · refine lt_of H.ci.D0 v'.vp ?_
    simp only [D, e]; linarith [A.h3]
  · exact absurd rfl n2
  · refine lt_of H.ck.D0 v'.vr ?_
    simp only [D, e']; linarith [mul_pos A.R yz, mul_pos (mul_pos H.ck.b1 A.e0) M, mul_pos (mul_pos H.ck.b1 A.c0) M]

theorem flat_qi (h : 1 < d j * (1 - (1 - ε) - -c)) : Side x (view x i j k (1 - ε) (-c)) q i := by
  have yz : 0 < b j k + d j * c - (1 + b j k - d j * ε) := by linarith
  have y0 : 0 < b j k + d j * c := add_pos H.cj.b1 (mul_pos H.cj.d0 A.c0)
  have z0 := A.h4
  refine side H (b j k + d j * c) (1 + b j k - d j * ε) (b j k + d j * c) fun v v' => ⟨val_eq H.cj.D0 v'.vq (by simp only [D]; ring), v'.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact y0
  · exact absurd rfl n2
  · rw [v'.vj]; linarith [mul_pos A.e0 y0, mul_pos A.c0 z0]
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    simp only [D, e]
    linarith [mul_pos (mul_pos H.ci.d0 A.e0) y0, mul_pos A.L yz, mul_pos (mul_pos H.ci.d0 A.c0) y0]
  · exact absurd rfl n1
  · refine lt_of H.ck.D0 v'.vr ?_
    simp only [D, e']; linarith [mul_pos (mul_pos H.ck.b1 A.e0) y0, mul_pos (mul_pos H.ck.b1 A.c0) z0]

theorem flat_ir : Side x (view x i j k (1 - ε) (-c)) i r := by
  have t1 := mul_pos H.ck.b1 A.e0
  have y0 : 0 < b k j * c + 1 := by linarith [mul_pos H.ck.b1 A.c0]
  refine side H (b k j * c + 1) (-(b k j * ε)) (b k j * c + 1) fun v v' => ⟨v'.vi, val_eq H.ck.D0 v'.vr (by simp only [D, e']; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · rw [v'.v0]; exact y0
  · exact absurd rfl n1
  · rw [v'.vj]; linarith [A.e0]
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    rw [e]; linarith [mul_pos H.ci.D0 y0, mul_pos (mul_pos H.ci.d0 A.e0) y0, mul_pos A.L t1]
  · refine lt_of H.cj.D0 v'.vq ?_
    simp only [D]
    linarith [mul_pos (show 0 < 1 + b j k - d j * ε from A.h4) y0, mul_pos (add_pos H.cj.b1 (mul_pos H.cj.d0 A.c0)) t1]
  · exact absurd rfl n2

theorem flat_r0 : Side x (view x i j k (1 - ε) (-c)) r 0 := by
  have y0 : 0 < b k j * c + 1 := by linarith [mul_pos H.ck.b1 A.c0]
  have R := A.R
  refine side H (-(b k j * c + 1)) (-(b k i + b k j * (1 - ε))) 0 fun v v' => ⟨val_eq H.ck.D0 v'.vr (by rw [e']; ring), v'.v0, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
  · exact absurd rfl n2
  · rw [v'.vi]; linarith
  · rw [v'.vj]; linarith [A.h5]
  · rw [v'.vk]; linarith
  · refine lt_of H.ci.D0 v'.vp ?_
    rw [e]; linarith [A.h6]
  · refine lt_of H.cj.D0 v'.vq ?_
    linarith [mul_pos A.M y0, mul_pos (add_pos H.cj.b1 (mul_pos H.cj.d0 A.c0)) R]
  · exact absurd rfl n1

end

theorem flat_eventually {di dj bik bji bjk bki bkj c : ℝ} (c0 : 0 < c) (di0 : 0 < di) (bjk0 : 0 < bjk) (bki0 : 0 < bki) (bkj0 : 0 < bkj) (ji : dj < bji)
    (hc : c * bki < 1) (ik : di < bik * bki) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Flat di dj bik bji bjk bki bkj c ε := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have L : 0 < bik - di * c := by
    refine pos_of_mul_pos_left (b := bki) ?_ bki0.le
    have := mul_pos di0 (sub_pos.2 hc)
    linarith
  have t := mul_pos di0 c0
  have M := sub_pos.2 ji
  filter_upwards [pos, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp),
    ev0 (f := fun ε => bji - dj * (1 - ε)) (by fun_prop) (by simpa using ji),
    ev0 (f := fun ε => bki + bkj * (1 - ε)) (by fun_prop) (by simp; linarith),
    ev0 (f := fun ε => (1 - ε) * (bik - di * c) - c * (di * ε)) (by fun_prop) (by simp only [sub_zero, mul_zero, one_mul]; exact L),
    ev0 (f := fun ε => (bji - dj * (1 - ε)) * (1 + di * c) - (bjk + dj * c) * (di * ε)) (by fun_prop)
      (by simp only [sub_zero, mul_zero, mul_one]; exact mul_pos M (by linarith)),
    ev0 (f := fun ε => (1 + di * c) * (bji - dj * (1 - ε)) + di * ε * (1 - dj + bji - dj * c)) (by fun_prop)
      (by simp only [sub_zero, mul_zero, mul_one, zero_mul, add_zero]; exact mul_pos (by linarith) M),
    ev0 (f := fun ε => 1 + bjk - dj * ε) (by fun_prop) (by simp; linarith),
    ev0 (f := fun ε => (1 - ε) * (bkj * c + 1) - c * (bki + bkj * (1 - ε))) (by fun_prop) (by simp only [sub_zero, mul_one, one_mul]; linarith),
    ev0 (f := fun ε => (bik - di * c) * (bki + bkj * (1 - ε)) - di * ε * (bkj * c + 1)) (by fun_prop)
      (by simp only [sub_zero, mul_one, mul_zero, zero_mul]; exact mul_pos L (by linarith))]
    with ε e0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨e0, by linarith, c0, L, a2, a3, by linarith, by linarith, a6, a7, by linarith, by linarith⟩

/-- **The angle at the axis is not acute.** -/
theorem angle_nonpos (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1)
    {A B C Z : ℝ} (M : Metric x b i j k A B C Z) (hZ : ⟪x r - x 0, x j - x 0⟫ = Z) : C ≤ 0 := by
  by_contra hC
  push Not at hC
  have ik := H.ik
  have jk := H.jk
  rw [e', mul_one] at ik jk
  have di0 := H.ci.d0
  have dj0 := H.cj.d0
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have A0 := M.A0
  have B0 := M.B0
  have ji : d j < b j i := one_lt_of_fold H.ij e.le H.ci.b0 H.cj.b0
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨hw, hij⟩ := cap_perp H hx hN e e'
  have CA : C < A := by
    by_contra h
    push Not at h
    have h2 : C < B := by
      by_contra h3
      push Not at h3
      have := mul_le_mul h h3 B0.le hC.le
      linarith [M.AB]
    linarith [M.low, mul_nonneg bki.le (sub_nonneg.2 h), mul_pos bkj (sub_pos.2 h2)]
  have W0 : 0 < b k i * A + b k j * C := add_pos (mul_pos bki A0) (mul_pos bkj hC)
  obtain ⟨c, hc⟩ : ∃ c, c * (b k i * A + b k j * C) = A - C := ⟨(A - C) / (b k i * A + b k j * C), by field_simp⟩
  have c0 : 0 < c := pos_of_mul_pos_left (hc ▸ sub_pos.2 CA) W0.le
  have c1 : c * b k i < 1 := by
    refine lt_of_mul_lt_mul_right (a := A) ?_ A0.le
    linarith [mul_pos (mul_pos c0 bkj) hC]
  -- the height of `j` in the limit
  have N0 : 0 < B - C + c * (b k i * C + b k j * B) := by
    refine pos_of_mul_pos_left (b := b k i * A + b k j * C) ?_ W0.le
    have : (B - C + c * (b k i * C + b k j * B)) * (b k i * A + b k j * C) = (b k i + b k j) * (A * B - C ^ 2) := by
      linear_combination (b k i * C + b k j * B) * hc
    rw [this]; exact mul_pos (add_pos bki bkj) (sub_pos.2 M.AB)
  set N := B - C + c * (b k i * C + b k j * B) with hNd
  have F := flat_eventually (dj := d j) c0 di0 H.cj.b1 bki bkj ji c1 ik
  have m1 : ⟪x j - x 0, x i - x 0⟫ = C + Z := by rw [real_inner_comm]; exact M.ij
  have m2 : ⟪x k - x 0, x i - x 0⟫ = b k i * A + b k j * C := by rw [real_inner_comm]; exact M.ik
  have m3 : ⟪x k - x 0, x j - x 0⟫ = b k i * C + b k j * B := by rw [real_inner_comm]; exact M.jk
  have hi : ∀ ε, ⟪x i - x 0, view x i j k (1 - ε) (-c)⟫ = ε * (A + Z) := fun ε => by
    rw [height_view, M.ij, M.ii, M.ik]; linear_combination hc
  have hj : ∀ ε, ⟪x j - x 0, view x i j k (1 - ε) (-c)⟫ = N + ε * (C + Z) := fun ε => by
    rw [height_view, M.jj, m1, M.jk, hNd]; ring
  have hk : ∀ ε, ⟪x k - x 0, view x i j k (1 - ε) (-c)⟫ = b k j * N + ε * (b k i * A + b k j * C) := fun ε => by
    rw [height_view, m3, m2, M.kk, hNd]; linear_combination b k i * hc
  have hr : ∀ ε, ⟪x r - x 0, view x i j k (1 - ε) (-c)⟫ = ε * Z := fun ε => by
    rw [height_view, ← hij, hw, hZ]; ring
  have hq : ∀ ε, D d b j i k * ⟪x q - x 0, view x i j k (1 - ε) (-c)⟫ = -(d j) * (N + ε * (C + Z)) + b j i * (ε * (A + Z)) + b j k * (b k j * N + ε * (b k i * A + b k j * C)) := fun ε => by
    have E := H.cj.inner (view x i j k (1 - ε) (-c))
    simp only [real_inner_comm _ (view x i j k (1 - ε) (-c))] at E
    rw [E, hi, hj, hk]
  have hp : ∀ ε, D d b i j k * ⟪x p - x 0, view x i j k (1 - ε) (-c)⟫ = -(d i) * (ε * (A + Z)) + d i * (N + ε * (C + Z)) + b i k * (b k j * N + ε * (b k i * A + b k j * C)) := fun ε => by
    have E := H.ci.inner (view x i j k (1 - ε) (-c))
    simp only [real_inner_comm _ (view x i j k (1 - ε) (-c))] at E
    rw [E, hi, hj, hk, e]
  have Dq := H.cj.D0
  have nq := mul_pos (sub_pos.2 jk) N0
  have nk := mul_pos bkj N0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d j * c - 1 + ε * d j ≠ 0 := ne_near (Or.inr dj0.ne')
  obtain ⟨ε, e0, A', ne, y1, y2, y3, y4⟩ := (pos.and (F.and (ne.and
    ((ev0 (f := fun ε => -(d i) * (ε * (A + Z)) + d i * (N + ε * (C + Z)) + b i k * (b k j * N + ε * (b k i * A + b k j * C))) (by fun_prop)
      (by simp only [zero_mul, mul_zero, zero_add, add_zero]; exact add_pos (mul_pos di0 N0) (mul_pos H.ci.b1 nk))).and
    ((ev0 (f := fun ε => b k j * N + ε * (b k i * A + b k j * C) - ε * (A + Z)) (by fun_prop) (by simpa using nk)).and
    ((ev0 (f := fun ε => -(d j) * (N + ε * (C + Z)) + b j i * (ε * (A + Z)) + b j k * (b k j * N + ε * (b k i * A + b k j * C)) - D d b j i k * (ε * (A + Z))) (by fun_prop)
      (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith)).and
    (ev0 (f := fun ε => D d b j i k * (b k j * N + ε * (b k i * A + b k j * C)) - (-(d j) * (N + ε * (C + Z)) + b j i * (ε * (A + Z)) + b j k * (b k j * N + ε * (b k i * A + b k j * C)))) (by fun_prop)
      (by simp only [zero_mul, mul_zero, add_zero, D]; linarith [mul_pos (show 0 < 1 - d j + b j i by linarith) nk, mul_pos dj0 N0])))))))).exists
  have h0 : ⟪x 0 - x 0, view x i j k (1 - ε) (-c)⟫ = 0 := by simp
  have l1 : ⟪x 0 - x 0, view x i j k (1 - ε) (-c)⟫ < ⟪x p - x 0, view x i j k (1 - ε) (-c)⟫ := by
    rw [h0]; exact pos_of_mul_pos_right (a := D d b i j k) (by rw [hp]; exact y1) H.ci.D0.le
  have l2 : ⟪x r - x 0, view x i j k (1 - ε) (-c)⟫ < ⟪x i - x 0, view x i j k (1 - ε) (-c)⟫ := by
    rw [hr, hi]; linarith [mul_pos e0 A0]
  have l3 : ⟪x i - x 0, view x i j k (1 - ε) (-c)⟫ < ⟪x k - x 0, view x i j k (1 - ε) (-c)⟫ := by
    rw [hi, hk]; linarith
  have l4 : ⟪x i - x 0, view x i j k (1 - ε) (-c)⟫ < ⟪x q - x 0, view x i j k (1 - ε) (-c)⟫ := by
    refine lt_of_mul_lt_mul_left (a := D d b j i k) ?_ Dq.le
    rw [hq, hi]; linarith
  have l5 : ⟪x q - x 0, view x i j k (1 - ε) (-c)⟫ < ⟪x k - x 0, view x i j k (1 - ε) (-c)⟫ := by
    refine lt_of_mul_lt_mul_left (a := D d b j i k) ?_ Dq.le
    rw [hq, hk]; linarith
  rcases lt_or_gt_of_ne ne with g | g
  · have g : d j * (1 - (1 - ε) - -c) < 1 := by linarith
    have hO : HasOutline x (view x i j k (1 - ε) (-c)) ![0, p, k, i, r] := by
      refine ⟨H.view_ne _ _, fun l => ?_⟩
      fin_cases l
      exacts [flat_0p H e e' A', flat_pk H e e' A', flat_ki H e e' A' g, flat_ir H e e' A', flat_r0 H e e' A']
    have inj : Function.Injective ![0, p, k, i, r] := by
      intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
    refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 1 fun t t1 t2 => ?_)
    fin_cases t
    exacts [Or.inr (inner_lt l1), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt l3), Or.inl (inner_lt l2)]
  · have g : 1 < d j * (1 - (1 - ε) - -c) := by linarith
    have hO : HasOutline x (view x i j k (1 - ε) (-c)) ![0, p, k, q, i, r] := by
      refine ⟨H.view_ne _ _, fun l => ?_⟩
      fin_cases l
      exacts [flat_0p H e e' A', flat_pk H e e' A', flat_kq H e e' A' g, flat_qi H e e' A' g, flat_ir H e e' A', flat_r0 H e e' A']
    have inj : Function.Injective ![0, p, k, q, i, r] := by
      intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
    refine hN (LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) inj hO 1 fun t t1 t2 => ?_)
    fin_cases t
    exacts [Or.inr (inner_lt l1), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt l5), Or.inl (inner_lt l4), Or.inl (inner_lt l2)]

/-- **The angle at the axis is a right angle**, if `b k j < d i` and `b k j ≤ 1`. -/
theorem right_angle (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1)
    (h : b k j < d i) (h1 : b k j ≤ 1) {A B C Z : ℝ} (M : Metric x b i j k A B C Z) (hZ : ⟪x r - x 0, x j - x 0⟫ = Z) : C = 0 := by
  refine le_antisymm (angle_nonpos H hx hN e e' M hZ) ?_
  by_contra hC
  push Not at hC
  refine hC.not_ge (angle_nonneg H hx hN e e' h ?_ M hZ)
  rw [real_inner_comm, M.jk, M.jj]
  linarith [mul_neg_of_pos_of_neg H.ck.b0 hC, mul_nonneg (sub_nonneg.2 h1) M.B0.le, M.Z0]

end Minimality.TieOfTwoFaces

