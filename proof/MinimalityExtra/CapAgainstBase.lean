module

public import MinimalityExtra.TricappedInterval

/-!
# A cap against a side of the base of a tetrahedron with three caps

The last part of `OuterFacesOfTricappedNoperts`. The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, and the caps `p`, `q`, `r` are opposite to
`i`, `j`, `k`. We assume `d j < b j k` (or `d j ≤ b j k`), and look next to the direction `x j - x k`.

* `tilt_side_kp`, `tilt_side_p0`: The sides of the outline at the cap `p`. In `Inside` the corner `j` is in the triangle `0ik`; here it may also be in the triangle `0kp`.
* `tilt_quad`, `tilt_pent`: Unimodality, for the outlines `i k p 0` and `i k p 0 r`.
* `tilt_false`: If the cap `p` is lower than the hub in the tilted views, then the solid is locally Rupert. The view is given by the direction `a` in which `j` moves away from `k`.
* `inner_cap_nonneg`, `cap_angle`: The angle between the cap `p` and the side `kj`, and the case in which this is a right angle.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-! ### The sides of the outline -/

section
variable (H : Tent x d b i j k p q r) {α β : ℝ}
include H

theorem tilt_sums (h1 : α + β < 1) (h2 : d j * (1 - α - β) < 1) : (b i j * α - d i) + (b i j * β + b i k) < D d b i j k ∧
    (b j i - d j * α) + (b j k - d j * β) < D d b j i k ∧ (b k i + b k j * α) + (b k j * β - d k) < D d b k i j := by
  have t1 := mul_pos H.ci.b0 (sub_pos.2 h1)
  have t2 := mul_pos H.ck.b1 (sub_pos.2 h1)
  simp only [D]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem tilt_side_ik (h1 : α + β < 1) (h2 : d j * (1 - α - β) < 1) : Side x (view x i j k α β) i k := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β 1 1
  obtain ⟨s1, s2, s3⟩ := tilt_sums H h1 h2
  refine side_of m0 mi mk (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> intro n1 n2
  · simp
  · exact absurd rfl n1
  · rw [mj]; linarith
  · exact absurd rfl n2
  · exact lt_of H.ci.D0 mp (by linarith)
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith only [s3])

/-- The side `0i`, if no cap is beyond it. -/
theorem tilt_side_0i (b0 : 0 < β) (Yj : d j * β < b j k) (Yk : d k < b k j * β) : Side x (view x i j k α β) 0 i := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β 0 (-1)
  have t2 := mul_pos H.ci.b0 b0
  have t3 := H.ci.b1
  refine side_of m0 (by simp) mi (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> intro n1 n2
  · exact absurd rfl n1
  · exact absurd rfl n2
  · rw [mj]; linarith
  · rw [mk]; norm_num
  · exact lt_of H.ci.D0 mp (by linarith only [t2, t3])
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith only [Yk])

/-- The side `kp`. The corner `j` is inside of it if `0 < α + d i * (1 - α - β)`. -/
theorem tilt_side_kp (h1 : α + β < 1) (h2 : d j * (1 - α - β) < 1) (h3 : 0 < α + d i * (1 - α - β)) (Xi : b i j * α < d i) (Xj : d j * α < b j i)
    (Xk : 0 < b k i + b k j * α) : Side x (view x i j k α β) k p := by
  obtain ⟨s1, s2, s3⟩ := tilt_sums H h1 h2
  have A : 0 < d i - b i j * α := by linarith
  have DD : D d b i j k = 1 - d i + b i j + b i k := rfl
  -- the value at `i` is `1 - δ`
  set δ := (1 + b i j * (1 - α - β)) / (d i - b i j * α) with hδ
  have e : (d i - b i j * α) * δ = 1 + b i j * (1 - α - β) := by have := A.ne'; rw [hδ]; field_simp
  have δ0 : 0 < δ := div_pos (by linarith only [s1, DD]) A
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β (1 - δ) 1
  have t2 := mul_pos (sub_pos.2 Xj) δ0
  have t3 := mul_pos Xk δ0
  refine side_of m0 mk ?_ (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact mul_left_cancel₀ H.ci.D0.ne' (by rw [mp, DD]; linear_combination e)
  all_goals intro n1 n2
  · simp
  · rw [mi]; linarith only [δ0]
  · rw [mj]
    have g : (d i - b i j * α) * (1 - α - β + α * δ) = α + d i * (1 - α - β) := by linear_combination α * e
    linarith only [pos_of_mul_pos_right (g ▸ h3) A.le]
  · exact absurd rfl n1
  · exact absurd rfl n2
  · exact lt_of H.cj.D0 mq (by linarith only [s2, t2])
  · exact lt_of H.ck.D0 mr (by linarith only [s3, t3])

/-- The side `p0`. -/
theorem tilt_side_p0 (B : 0 < b i j * β + b i k) (Xi : b i j * α < d i) (Xj : d j * α < b j i) (Yj : d j * β < b j k) (J : 0 < α * b i k + β * d i)
    (hc : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α)) : Side x (view x i j k α β) p 0 := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β (-(b i j * β + b i k)) (b i j * α - d i)
  have t3 := mul_pos (sub_pos.2 Xj) B
  have t4 := mul_pos (sub_pos.2 Yj) (sub_pos.2 Xi)
  refine side_of (M := 0) m0 ?_ (by simp) (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have : D d b i j k * ⟪m, x p - x 0⟫ = 0 := by rw [mp]; ring
    exact (mul_eq_zero.1 this).resolve_left H.ci.D0.ne'
  all_goals intro n1 n2
  · exact absurd rfl n2
  · rw [mi]; linarith only [B]
  · rw [mj]; linarith only [J]
  · rw [mk]; linarith only [Xi]
  · exact absurd rfl n1
  · exact lt_of H.cj.D0 mq (by linarith only [t3, t4])
  · exact lt_of H.ck.D0 mr (by linarith only [hc])

/-! ### Unimodality -/

/-- The outline `i k p 0`. The corner `k` and the cap `p` are not peaks. -/
theorem tilt_quad (h1 : α + β < 1) (h2 : d j * (1 - α - β) < 1) (h3 : 0 < α + d i * (1 - α - β)) (b0 : 0 < β) (Xi : b i j * α < d i) (Xj : d j * α < b j i)
    (Xk : 0 < b k i + b k j * α) (Yj : d j * β < b j k) (J : 0 < α * b i k + β * d i)
    (hc : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α)) (Yk : d k < b k j * β)
    (hk : ⟪x k - x 0, view x i j k α β⟫ < ⟪x i - x 0, view x i j k α β⟫ ∨ ⟪x k - x 0, view x i j k α β⟫ < ⟪x p - x 0, view x i j k α β⟫)
    (hp : ⟪x p - x 0, view x i j k α β⟫ < 0) : IsLocallyRupert (univ.image x) := by
  have B := add_pos (mul_pos H.ci.b0 b0) H.ci.b1
  have hO : HasOutline x (view x i j k α β) ![i, k, p, 0] := by
    refine ⟨H.view_ne α β, fun l => ?_⟩
    fin_cases l
    exacts [tilt_side_ik H h1 h2, tilt_side_kp H h1 h2 h3 Xi Xj Xk, tilt_side_p0 H B Xi Xj Yj J hc, tilt_side_0i H b0 Yj Yk]
  have inj : Function.Injective ![i, k, p, 0] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  rw [show (0 : ℝ) = ⟪x 0 - x 0, view x i j k α β⟫ by simp] at hp
  refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) inj hO 3 fun t t1 t2 => ?_
  fin_cases t
  exacts [absurd rfl t2, hk.imp inner_lt inner_lt, Or.inr (inner_lt hp), absurd rfl t1]

/-- The outline `i k p 0 r`. The corner `k` and the cap `p` are not peaks, and `i` and the hub are not both peaks. -/
theorem tilt_pent (h1 : α + β < 1) (h2 : d j * (1 - α - β) < 1) (h3 : 0 < α + d i * (1 - α - β)) (b0 : 0 < β) (Xi : b i j * α < d i) (Xj : d j * α < b j i)
    (Xk : 0 < b k i + b k j * α) (Yj : d j * β < b j k) (J : 0 < α * b i k + β * d i)
    (hc : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α)) (Yk : b k j * β < d k) (J' : 0 < β * b k i + α * d k)
    (hk : ⟪x k - x 0, view x i j k α β⟫ < ⟪x i - x 0, view x i j k α β⟫ ∨ ⟪x k - x 0, view x i j k α β⟫ < ⟪x p - x 0, view x i j k α β⟫)
    (hi : (⟪x i - x 0, view x i j k α β⟫ < ⟪x k - x 0, view x i j k α β⟫ ∨ ⟪x i - x 0, view x i j k α β⟫ < ⟪x r - x 0, view x i j k α β⟫) ∨
      0 < ⟪x r - x 0, view x i j k α β⟫)
    (hp : ⟪x p - x 0, view x i j k α β⟫ < 0) : IsLocallyRupert (univ.image x) := by
  have B := add_pos (mul_pos H.ci.b0 b0) H.ci.b1
  have c0 := mul_pos H.ck.d0 (sub_pos.2 h1)
  have s1 := tilt_side_kp H.swap (α := β) (β := α) (by linarith) (by linarith) (by linarith) Yk Yj (by linarith)
  have s2 := tilt_side_p0 H.swap (α := β) (β := α) (by linarith) Yk Yj Xj J' (by linarith only [hc])
  rw [view_symm] at s1 s2
  have hO : HasOutline x (view x i j k α β) ![i, k, p, 0, r] := by
    refine ⟨H.view_ne α β, fun l => ?_⟩
    fin_cases l
    exacts [tilt_side_ik H h1 h2, tilt_side_kp H h1 h2 h3 Xi Xj Xk, tilt_side_p0 H B Xi Xj Yj J hc, s2.symm, s1.symm]
  have inj : Function.Injective ![i, k, p, 0, r] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have L0 : ⟪x 0 - x 0, view x i j k α β⟫ = 0 := by simp
  rw [← L0] at hp hi
  rcases hi with hi | hi
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 3 fun t t1 t2 => ?_
    fin_cases t
    exacts [(hi.imp inner_lt inner_lt).symm, hk.imp inner_lt inner_lt, Or.inr (inner_lt hp), absurd rfl t1, absurd rfl t2]
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 4 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t2, hk.imp inner_lt inner_lt, Or.inr (inner_lt hp), Or.inr (inner_lt hi), absurd rfl t1]

end

/-! ### The heights along the side `kj` -/

theorem height_along (h : Cap x d b i j k p) : D d b i j k * ⟪x p - x 0, x j - x k⟫ =
    -(d i) * ⟪x i - x 0, x j - x k⟫ + b i j * ⟪x j - x 0, x j - x k⟫ + b i k * ⟪x k - x 0, x j - x k⟫ := by
  have := h.inner (x j - x k)
  simpa only [real_inner_comm _ (x j - x k)] using this

theorem height_step (x : Fin 7 → ℝ³) (j k : Fin 7) : ⟪x j - x 0, x j - x k⟫ = ⟪x k - x 0, x j - x k⟫ + ⟪x j - x k, x j - x k⟫ := by
  rw [← inner_add_left]; congr 1; abel

/-- If `p` is not above the hub, then `k` is not a peak. -/
theorem k_low {D di bj bk hi hj hk hp E : ℝ} (hD : D = 1 - di + bj + bk) (D1 : 1 < D) (d0 : 0 < di) (b0 : 0 < bj) (E0 : 0 < E) (ej : hj = hk + E)
    (e : D * hp = -di * hi + bj * hj + bk * hk) (h : hp ≤ 0) : hk < hi ∨ hk < hp := by
  by_contra hn
  push Not at hn
  have t0 := mul_pos b0 E0
  have t1 := mul_nonneg d0.le (sub_nonneg.2 hn.1)
  have e2 : D * hp = (D - 1) * hk + di * (hk - hi) + bj * E := by rw [e, ej, hD]; ring
  rcases le_or_gt 0 hk with g | g
  · linarith [mul_nonneg (sub_pos.2 D1).le g, mul_nonneg (by linarith only [D1] : 0 ≤ D) (neg_nonneg.2 h)]
  · linarith [mul_nonneg (by linarith only [D1] : 0 ≤ D) (sub_nonneg.2 hn.2)]

/-- If the cap `r` is beyond the side `0i`, then `i` and the hub are not both peaks. -/
theorem i_low {D dk bi bj hi hj hk hr E : ℝ} (hD : D = 1 - dk + bi + bj) (D1 : 1 < D) (b0 : 0 < bj) (T : bj ≤ dk) (E0 : 0 < E) (ej : hj = hk + E)
    (e : D * hr = -dk * hk + bi * hi + bj * hj) : (hi < hk ∨ hi < hr) ∨ 0 < hr := by
  by_contra hn
  push Not at hn
  have t0 := mul_pos b0 E0
  have t1 := mul_nonneg (sub_nonneg.2 T) (sub_nonneg.2 hn.1.1)
  have e2 : D * hr = (D - 1) * hi + (dk - bj) * (hi - hk) + bj * E := by rw [e, ej, hD]; ring
  rcases le_or_gt 0 hi with g | g
  · linarith [mul_nonneg (sub_pos.2 D1).le g, mul_nonneg (by linarith only [D1] : 0 ≤ D) (neg_nonneg.2 hn.2)]
  · linarith only [t0, t1, e2, g, mul_nonneg (by linarith only [D1] : 0 ≤ D) (sub_nonneg.2 hn.1.2)]

/-! ### Tilted views -/

/-- Tilt the view along `kj`, such that `j` moves away from `k` in the direction `a (x i - x 0) - (1 + a) (x k - x 0)`. For `-d i < a` this is to the inside. If the cap `p` is then lower than
the hub, the solid is locally Rupert. -/
theorem tilt_false (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {a : ℝ} (hT : d j < b j k ∨ d j ≤ b j k ∧ 0 < 1 + a) (a1 : -d i < a) (a2 : 1 + a ≠ 0)
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x p - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < 0) : False := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have c : Continuous fun ε : ℝ => view x i j k (ε * a) (1 - ε * (1 + a)) := by unfold view; fun_prop
  have v0 : view x i j k (0 * a) (1 - 0 * (1 + a)) = x j - x k := by simp only [view]; module
  have E0 : 0 < ⟪x j - x k, x j - x k⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne hn.2.2.1.1))
  have Di : 1 < D d b i j k := D_symm (d := d) (b := b) ▸ one_lt_D H.rot hx hN
  have Dk : 1 < D d b k i j := one_lt_D H.rot.rot.swap hx hN
  have p0 : ⟪x p - x 0, x j - x k⟫ ≤ 0 := by
    have := lim0 (f := fun ε => -⟪x p - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫) (by fun_prop) (hp.mono fun _ h => by linarith)
    simp only [v0] at this
    linarith
  have ej := height_step x j k
  have ek : D d b k i j * ⟪x r - x 0, x j - x k⟫ = -(d k) * ⟪x k - x 0, x j - x k⟫ + b k i * ⟪x i - x 0, x j - x k⟫ + b k j * ⟪x j - x 0, x j - x k⟫ := by
    have := H.ck.inner (x j - x k)
    simpa only [real_inner_comm _ (x j - x k)] using this
  have lt : ∀ l m, ⟪x l - x 0, x j - x k⟫ < ⟪x m - x 0, x j - x k⟫ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x l - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < ⟪x m - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ := fun l m h =>
    (ev0 (f := fun ε => ⟪x m - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ - ⟪x l - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫) (by fun_prop)
      (by simp only [v0]; linarith)).mono fun _ h => sub_pos.1 h
  have hk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x k - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < ⟪x i - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ ∨
      ⟪x k - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < ⟪x p - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ := by
    rcases k_low rfl Di H.ci.d0 H.ci.b0 E0 ej (height_along H.ci) p0 with h | h
    · exact (lt _ _ h).mono fun _ => Or.inl
    · exact (lt _ _ h).mono fun _ => Or.inr
  have b1 := H.ck.b1
  have hc0 : 0 < (b i j + b i k) * b k i + d i * (b k j - d k) := by
    linarith [mul_pos H.ci.b0 H.ck.b0, mul_pos H.ci.d0 b1, H.ik]
  have G : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < 1 - d j * ε ∧ 0 < 1 - ε * (1 + a) ∧ 0 < d i - b i j * (ε * a) ∧ 0 < b j i - d j * (ε * a) ∧ 0 < b k i + b k j * (ε * a) ∧
      0 < b j k - d j * (1 - ε * (1 + a)) ∧ 0 < ε * a * b i k + (1 - ε * (1 + a)) * d i ∧ 0 < (1 - ε * (1 + a)) * b k i + ε * a * d k ∧
      0 < (b i j * (1 - ε * (1 + a)) + b i k) * (b k i + b k j * (ε * a)) - (b i j * (ε * a) - d i) * (b k j * (1 - ε * (1 + a)) - d k) := by
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    refine pos.and ?_
    refine (ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp)).and ?_
    refine (ev0 (f := fun ε => 1 - ε * (1 + a)) (by fun_prop) (by simp)).and ?_
    refine (ev0 (f := fun ε => d i - b i j * (ε * a)) (by fun_prop) (by simpa using H.ci.d0)).and ?_
    refine (ev0 (f := fun ε => b j i - d j * (ε * a)) (by fun_prop) (by simpa using H.cj.b0)).and ?_
    refine (ev0 (f := fun ε => b k i + b k j * (ε * a)) (by fun_prop) (by simpa using H.ck.b0)).and ?_
    have Yj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b j k - d j * (1 - ε * (1 + a)) := by
      rcases hT with h | ⟨h, h'⟩
      · exact ev0 (f := fun ε => b j k - d j * (1 - ε * (1 + a))) (by fun_prop) (by simpa using h)
      · exact pos.mono fun ε e => by linarith [mul_pos H.cj.d0 (mul_pos e h')]
    refine Yj.and ?_
    refine (ev0 (f := fun ε => ε * a * b i k + (1 - ε * (1 + a)) * d i) (by fun_prop) (by simpa using H.ci.d0)).and ?_
    refine (ev0 (f := fun ε => (1 - ε * (1 + a)) * b k i + ε * a * d k) (by fun_prop) (by simpa using H.ck.b0)).and ?_
    exact ev0 (f := fun ε => (b i j * (1 - ε * (1 + a)) + b i k) * (b k i + b k j * (ε * a)) - (b i j * (ε * a) - d i) * (b k j * (1 - ε * (1 + a)) - d k))
      (by fun_prop) (by simp only [zero_mul, mul_zero, sub_zero, mul_one, add_zero]; linarith)
  have quad : (∀ᶠ ε in 𝓝[>] (0 : ℝ), d k < b k j * (1 - ε * (1 + a))) → False := fun Y => by
    obtain ⟨ε, ⟨e0, g1, g2, g3, g4, g5, g6, g7, -, g9⟩, y, k1, k2⟩ := (G.and (Y.and (hk.and hp))).exists
    have s : 1 - ε * a - (1 - ε * (1 + a)) = ε := by ring
    exact hN (tilt_quad H (by linarith) (by rw [s]; linarith)
      (by rw [s]; linarith only [mul_pos e0 (by linarith only [a1] : 0 < a + d i)]) g2 (by linarith) (by linarith) g5
      (by linarith) g7 (by linarith) y k1 k2)
  have pent : b k j ≤ d k → (∀ᶠ ε in 𝓝[>] (0 : ℝ), b k j * (1 - ε * (1 + a)) < d k) → False := fun T Y => by
    have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (⟪x i - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < ⟪x k - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ ∨
        ⟪x i - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ < ⟪x r - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫) ∨
        0 < ⟪x r - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫ := by
      rcases i_low rfl Dk b1 T E0 ej ek with (h | h) | h
      · exact (lt _ _ h).mono fun _ h => Or.inl (Or.inl h)
      · exact (lt _ _ h).mono fun _ h => Or.inl (Or.inr h)
      · exact (ev0 (f := fun ε => ⟪x r - x 0, view x i j k (ε * a) (1 - ε * (1 + a))⟫) (by fun_prop) (by simpa only [v0] using h)).mono fun _ => Or.inr
    obtain ⟨ε, ⟨e0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, y, k1, k2, k3⟩ := (G.and (Y.and (hk.and (hi.and hp)))).exists
    have s : 1 - ε * a - (1 - ε * (1 + a)) = ε := by ring
    exact hN (tilt_pent H (by linarith) (by rw [s]; linarith)
      (by rw [s]; linarith [mul_pos e0 (by linarith only [a1] : 0 < a + d i)]) g2 (by linarith) (by linarith) g5
      (by linarith) g7 (by linarith) y g8 k1 k2 k3)
  rcases lt_trichotomy (d k) (b k j) with h | h | h
  · exact quad ((ev0 (f := fun ε => b k j * (1 - ε * (1 + a)) - d k) (by fun_prop) (by simpa using h)).mono fun _ h => sub_pos.1 h)
  · -- the hub, `i` and the cap `r` are in a line, and the tilt decides on which side `r` is
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne a2 with g | g
    · exact quad (pos.mono fun ε e => by linarith [mul_pos b1 (mul_pos e (neg_pos.2 g))])
    · exact pent h.ge (pos.mono fun ε e => by linarith [mul_pos b1 (mul_pos e g)])
  · exact pent h.le ((ev0 (f := fun ε => d k - b k j * (1 - ε * (1 + a))) (by fun_prop) (by simpa using h)).mono fun _ h => sub_pos.1 h)

/-- **A cap against a side of the base.** If `d j ≤ b j k`, then the cap `p` is not lower than the hub in the direction from `k` to `j`. -/
theorem inner_cap_nonneg (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d j ≤ b j k) :
    0 ≤ ⟪x p - x 0, x j - x k⟫ := by
  by_contra h
  have c : Continuous fun ε : ℝ => view x i j k (ε * 0) (1 - ε * (1 + 0)) := by unfold view; fun_prop
  have v0 : view x i j k (0 * 0) (1 - 0 * (1 + 0)) = x j - x k := by simp only [view]; module
  exact tilt_false H hx hN (a := 0) (Or.inr ⟨hT, by norm_num⟩) (by linarith [H.ci.d0]) (by norm_num)
    ((ev0 (f := fun ε => -⟪x p - x 0, view x i j k (ε * 0) (1 - ε * (1 + 0))⟫) (by fun_prop) (by simp only [v0]; linarith)).mono fun _ h => neg_pos.1 h)

/-- **The case of a right angle.** Then the angles at the cap `p` between the hub and the corners `j` and `k` are not acute. -/
theorem cap_angle (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d j < b j k)
    (h0 : ⟪x p - x 0, x j - x k⟫ = 0) : ⟪x p - x 0, x p - x 0⟫ ≤ ⟪x p - x 0, x j - x 0⟫ ∧ ⟪x p - x 0, x p - x 0⟫ ≤ ⟪x p - x 0, x k - x 0⟫ := by
  have e : ⟪x p - x 0, x j - x 0⟫ = ⟪x p - x 0, x k - x 0⟫ := by
    rw [← sub_eq_zero, ← inner_sub_right, ← h0]; congr 1; abel
  suffices h : ⟪x p - x 0, x p - x 0⟫ ≤ ⟪x p - x 0, x k - x 0⟫ from ⟨e ▸ h, h⟩
  by_contra hn
  have ep := H.ci.inner (x p - x 0)
  have DD : D d b i j k = 1 - d i + b i j + b i k := rfl
  -- the height of `p` for the direction `a = -d i + η`
  have f0 : 0 < -((1 + (-d i + 0)) * ⟪x p - x 0, x k - x 0⟫ - (-d i + 0) * ⟪x p - x 0, x i - x 0⟫) := by
    have := mul_pos H.ci.D0 (sub_pos.2 (not_le.1 hn))
    have e2 : -((1 + (-d i + 0)) * ⟪x p - x 0, x k - x 0⟫ - (-d i + 0) * ⟪x p - x 0, x i - x 0⟫) =
        D d b i j k * (⟪x p - x 0, x p - x 0⟫ - ⟪x p - x 0, x k - x 0⟫) := by
      rw [mul_sub, ep, DD, e]; ring
    rwa [e2]
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have ne : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 + (-d i + η) ≠ 0 := by
    rcases le_or_gt (d i) 1 with g | g
    · exact pos.mono fun η h => (by linarith : 0 < 1 + (-d i + η)).ne'
    · exact (ev0 (f := fun η => -(1 + (-d i + η))) (by fun_prop) (by linarith only [g])).mono fun _ h => (neg_pos.1 h).ne
  obtain ⟨η, η0, η1, η2⟩ := (pos.and (ne.and (ev0 (f := fun η => -((1 + (-d i + η)) * ⟪x p - x 0, x k - x 0⟫ - (-d i + η) * ⟪x p - x 0, x i - x 0⟫)) (by fun_prop) f0))).exists
  refine tilt_false H hx hN (a := -d i + η) (Or.inl hT) (by linarith) η1 (pos.mono fun ε e0 => ?_)
  rw [inner_view', e]
  linarith [mul_pos e0 η2]

/-- `inner_cap_nonneg`, the other way round. -/
theorem isLocallyRupert_of_inner_cap_neg (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hT : d j ≤ b j k) (h : ⟪x p - x 0, x j - x k⟫ < 0) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact absurd (inner_cap_nonneg H hx hN hT) (not_le.2 h)

end Minimality.TricappedInterval
