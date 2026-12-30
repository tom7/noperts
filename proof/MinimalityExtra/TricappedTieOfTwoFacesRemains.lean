module

public import MinimalityExtra.TricappedTieOfTwoFacesRightAngle
public import MinimalityExtra.TricappedTieOfTwoFacesAboveOne

/-!
# A tie of two faces: the view along the edge `jk`

The notation is that of `TricappedTieOfTwoFaces` and `Metric`. `isLocallyRupert_of_edge_view`: Look along `jk`, and turn a little so that `j` is hidden behind `k`. The outline is `k p 0 r i`.
It has only one peak if the cap `p` is lower than the hub.
`remains`: what we know if the solid is not locally Rupert, `b k j < d i` and `b k j ≤ 1`.

The end of the file proves `TricappedWithTwoParallelFacesAndARatioAboveOneIsLocallyRupert` and
`TricappedWithTwoParallelFacesThatIsNotLocallyRupertHasThreeRightAngles`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

theorem outline_edge (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) (h1 : b k j ≤ 1) (h2 : d j ≤ b j k) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1)
    (E1 : 0 < 1 - d j * ε) (E2 : 0 < (d i * (1 - ε) + b i k) * b k i - d i * (1 - b k j * (1 - ε))) : HasOutline x (view x i j k 0 (1 - ε)) ![k, p, 0, r, i] := by
  have di := H.ci.d0
  have dj := H.cj.d0
  have bik := H.ci.b1
  have bji := H.cj.b0
  have bjk := H.cj.b1
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have P1 := H.ci.D0
  have P2 := H.cj.D0
  have P3 := H.ck.D0
  have k1 := mul_pos di e0
  have k2 := mul_pos bkj e0
  have k3 := mul_pos dj e0
  have T : 0 < 1 - b k j * (1 - ε) := by linarith
  have U : 0 < d i * (1 - ε) + b i k := by have := mul_pos di (sub_pos.2 e1); linarith
  have Y : 0 < b j k - d j * (1 - ε) := by linarith
  have be := mul_pos bkj (sub_pos.2 e1)
  refine ⟨H.view_ne _ _, fun l => ?_⟩
  fin_cases l
  · change Side x _ k p
    refine side H (d i * (1 - ε) - 1) (d i) (d i) fun v V => ⟨V.vk, val_eq P1 V.vp (by simp only [D, e]; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; exact di
    · rw [V.vi]; linarith
    · rw [V.vj]; linarith
    · exact absurd rfl n1
    · exact absurd rfl n2
    · refine lt_of P2 V.vq ?_
      simp only [D]; linarith [mul_pos bji k1, mul_pos di E1]
    · refine lt_of P3 V.vr ?_
      simp only [D, e']; linarith [mul_pos bki k1, mul_pos di k2]
  · change Side x _ p 0
    refine side H (-(d i * (1 - ε) + b i k)) (-(d i)) 0 fun v V => ⟨val_eq P1 V.vp (by rw [e]; ring), V.v0, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n2
    · rw [V.vi]; linarith
    · rw [V.vj]; linarith [mul_pos di (sub_pos.2 e1)]
    · rw [V.vk]; linarith
    · exact absurd rfl n1
    · refine lt_of P2 V.vq ?_
      linarith [mul_pos bji U, mul_pos di Y]
    · refine lt_of P3 V.vr ?_
      rw [e']; linarith
  · change Side x _ 0 r
    refine side H (-(1 - b k j * (1 - ε))) (-(b k i)) 0 fun v V => ⟨V.v0, val_eq P3 V.vr (by rw [e']; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n1
    · rw [V.vi]; linarith
    · rw [V.vj]; linarith [mul_pos bki (sub_pos.2 e1)]
    · rw [V.vk]; linarith
    · refine lt_of P1 V.vp ?_
      rw [e]; linarith
    · refine lt_of P2 V.vq ?_
      linarith [mul_pos bji T, mul_pos bki Y]
    · exact absurd rfl n2
  · change Side x _ r i
    refine side H (1 - b k j * (1 - ε)) (-(b k j)) (1 - b k j * (1 - ε)) fun v V => ⟨val_eq P3 V.vr (by simp only [D, e']; ring), V.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; exact T
    · exact absurd rfl n2
    · rw [V.vj]; linarith
    · rw [V.vk]; linarith
    · refine lt_of P1 V.vp ?_
      rw [e]; linarith [mul_pos P1 T, mul_pos di T, mul_pos U bkj]
    · refine lt_of P2 V.vq ?_
      simp only [D]; linarith [mul_pos Y bkj, mul_nonneg (sub_nonneg.2 h2) T.le]
    · exact absurd rfl n1
  · change Side x _ i k
    refine side H 1 1 1 fun v V => ⟨V.vi, V.vk, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; norm_num
    · exact absurd rfl n1
    · rw [V.vj]; linarith
    · exact absurd rfl n2
    · refine lt_of P1 V.vp ?_
      simp only [D, e]; linarith
    · refine lt_of P2 V.vq ?_
      simp only [D]; linarith
    · refine lt_of P3 V.vr ?_
      simp only [D, e']; linarith

/-- **The cap `p` is lower than the hub in the view along `jk`.** -/
theorem isLocallyRupert_of_edge_view (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) (h1 : b k j ≤ 1) (h2 : d j ≤ b j k)
    (hp : ⟪x p - x 0, x j - x 0⟫ < ⟪x p - x 0, x k - x 0⟫) (hr : ⟪x r - x 0, x k - x 0⟫ < ⟪x r - x 0, x j - x 0⟫)
    (hk : ⟪x k - x 0, x j - x 0⟫ - ⟪x k - x 0, x k - x 0⟫ < ⟪x p - x 0, x j - x 0⟫ - ⟪x p - x 0, x k - x 0⟫) : IsLocallyRupert (univ.image x) := by
  have ik := H.ik
  rw [e', mul_one] at ik
  have di := H.ci.d0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, e1, E1, E2, y1, y2, y3⟩ := (pos.and
    ((ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => (d i * (1 - ε) + b i k) * b k i - d i * (1 - b k j * (1 - ε))) (by fun_prop)
      (by simp only [sub_zero, mul_one]; linarith [mul_pos di H.ck.b0, mul_pos di H.ck.b1])).and
    ((ev0 (f := fun ε => (1 - ε) * ⟪x p - x 0, x k - x 0⟫ - ⟪x p - x 0, x j - x 0⟫) (by fun_prop) (by simpa using hp)).and
    ((ev0 (f := fun ε => ⟪x r - x 0, x j - x 0⟫ - (1 - ε) * ⟪x r - x 0, x k - x 0⟫) (by fun_prop) (by simpa using hr)).and
    (ev0 (f := fun ε => ⟪x p - x 0, x j - x 0⟫ - (1 - ε) * ⟪x p - x 0, x k - x 0⟫ - (⟪x k - x 0, x j - x 0⟫ - (1 - ε) * ⟪x k - x 0, x k - x 0⟫)) (by fun_prop)
      (by simp only [sub_zero, one_mul]; linarith)))))))).exists
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have inj : Function.Injective ![k, p, 0, r, i] := by
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have h0 : ⟪x 0 - x 0, view x i j k 0 (1 - ε)⟫ = 0 := by simp
  have l1 : ⟪x k - x 0, view x i j k 0 (1 - ε)⟫ < ⟪x p - x 0, view x i j k 0 (1 - ε)⟫ := by
    rw [height_view, height_view]; linarith
  have l2 : ⟪x p - x 0, view x i j k 0 (1 - ε)⟫ < ⟪x 0 - x 0, view x i j k 0 (1 - ε)⟫ := by
    rw [h0, height_view]; linarith
  have l3 : ⟪x 0 - x 0, view x i j k 0 (1 - ε)⟫ < ⟪x r - x 0, view x i j k 0 (1 - ε)⟫ := by
    rw [h0, height_view]; linarith
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj (outline_edge H e e' h1 h2 e0 (by linarith) E1 E2) 3 fun t t1 t2 => ?_
  fin_cases t
  exacts [Or.inr (inner_lt l1), Or.inr (inner_lt l2), Or.inr (inner_lt l3), absurd rfl t1, absurd rfl t2]

/-- **What remains.** The corners `i`, `j` and the axis are at right angles, and the cap `p` is not lower than the hub in the view along `jk`. -/
theorem remains (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1)
    (h : b k j < d i) (h1 : b k j ≤ 1) (h2 : d j ≤ b j k) :
    ∃ A B Z, Metric x b i j k A B 0 Z ∧ ⟪x r - x 0, x j - x 0⟫ = Z ∧ b k i * (b i k * b k i - d i) * A ≤ (1 - b k j) * (b i k * b k j + d i) * B := by
  obtain ⟨A, B, C, Z, M, hZ⟩ := exists_metric H hx hN e e'
  obtain rfl := right_angle H hx hN e e' h h1 M hZ
  refine ⟨A, B, Z, M, hZ, ?_⟩
  by_contra hc
  push Not at hc
  have ik := H.ik
  rw [e', mul_one] at ik
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have m1 : ⟪x k - x 0, x i - x 0⟫ = b k i * A := by rw [real_inner_comm, M.ik]; ring
  have m2 : ⟪x k - x 0, x j - x 0⟫ = b k j * B := by rw [real_inner_comm, M.jk]; ring
  have p1 := H.ci.inner (x j - x 0)
  have p2 := H.ci.inner (x k - x 0)
  simp only [real_inner_comm _ (x j - x 0)] at p1
  simp only [real_inner_comm _ (x k - x 0)] at p2
  rw [M.ij, M.jj, m2] at p1
  rw [M.ik, M.jk, M.kk] at p2
  have D0 := H.ci.D0
  have hw := (cap_perp H hx hN e e').1
  refine hN (isLocallyRupert_of_edge_view H e e' h1 h2 (lt_of_mul_lt_mul_left (a := D d b i j k) ?_ D0.le) (by rw [hw, hZ]; exact M.Z0) (lt_of_mul_lt_mul_left (a := D d b i j k) ?_ D0.le))
  · rw [p1, p2, e]; linarith
  · rw [mul_sub, mul_sub, p1, p2, m2, M.kk, e]
    simp only [D, e]
    have t1 := mul_pos (mul_pos bki (add_pos bki H.ci.d0)) M.A0
    have t2 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 h).le) M.B0.le
    linarith

end Minimality.TieOfTwoFaces

namespace MinimalityExtra

open Minimality.TieOfTwoFaces in
theorem tricappedWithTwoParallelFacesAndARatioAboveOneIsLocallyRupert : TricappedWithTwoParallelFacesAndARatioAboveOneIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 e e' h h1 c2 c3
  replace hS : Minimality.TricappedViews.Solid x := hS
  obtain ⟨d, b, T, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := Minimality.PathInTheBasePlane.tent_of_numbers hS n1 n2 n3
  exact isLocallyRupert_of_one_lt_ratio T hS.injective e e' h h1 c2 c3

open Minimality.TieOfTwoFaces in
theorem tricappedWithTwoParallelFacesThatIsNotLocallyRupertHasThreeRightAngles : TricappedWithTwoParallelFacesThatIsNotLocallyRupertHasThreeRightAngles := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 e e' h h1 h2 hN
  replace hS : Minimality.TricappedViews.Solid x := hS
  obtain ⟨d, b, T, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := Minimality.PathInTheBasePlane.tent_of_numbers hS n1 n2 n3
  have inj := hS.injective
  obtain ⟨A, B, Z, M, hZ, ineq⟩ := remains T inj hN e e' h h1 h2
  obtain ⟨hw, hij⟩ := cap_perp T inj hN e e'
  have ww : ⟪x 4 - x 0, x 4 - x 0⟫ = Z := by
    have E := T.ck.inner (x 4 - x 0)
    simp only [Minimality.TricappedInterval.D, e'] at E
    have S : b 3 1 + b 3 2 ≠ 0 := (add_pos T.ck.b0 T.ck.b1).ne'
    rw [← hZ]
    refine mul_left_cancel₀ S ?_
    linear_combination E - hw - b 3 1 * hij
  intro w u v
  have wa : ⟪x 1 - x 0, w⟫ = Z := by rw [real_inner_comm, ← hij]; exact hZ
  have wb : ⟪x 2 - x 0, w⟫ = Z := by rw [real_inner_comm]; exact hZ
  have wc : ⟪x 3 - x 0, w⟫ = 0 := by rw [real_inner_comm]; exact hw
  have uw : ⟪u, w⟫ = 0 := by
    change ⟪x 1 - x 0 - w, w⟫ = 0
    rw [inner_sub_left, wa, ww, sub_self]
  have vw : ⟪v, w⟫ = 0 := by
    change ⟪x 2 - x 0 - w, w⟫ = 0
    rw [inner_sub_left, wb, ww, sub_self]
  have uu : ⟪u, u⟫ = A := by
    change ⟪x 1 - x 0 - w, x 1 - x 0 - w⟫ = A
    rw [real_inner_sub_sub_self, wa, ww, M.ii]; ring
  have vv : ⟪v, v⟫ = B := by
    change ⟪x 2 - x 0 - w, x 2 - x 0 - w⟫ = B
    rw [real_inner_sub_sub_self, wb, ww, M.jj]; ring
  have uv : ⟪u, v⟫ = 0 := by
    change ⟪x 1 - x 0 - w, x 2 - x 0 - w⟫ = 0
    rw [inner_sub_left (x 1 - x 0) w, inner_sub_right (x 1 - x 0) (x 2 - x 0) w, inner_sub_right w (x 2 - x 0) w, real_inner_comm (x 2 - x 0) w, wa, wb, ww, M.ij]; ring
  have cu : ⟪x 3 - x 0, u⟫ = b 3 1 * A := by
    change ⟪x 3 - x 0, x 1 - x 0 - w⟫ = _
    rw [inner_sub_right, wc, real_inner_comm, M.ik]; ring
  have cv : ⟪x 3 - x 0, v⟫ = b 3 2 * B := by
    change ⟪x 3 - x 0, x 2 - x 0 - w⟫ = _
    rw [inner_sub_right, wc, real_inner_comm, M.jk]; ring
  have third : x 3 - x 0 = b 3 1 • u + b 3 2 • v := by
    have key : ∀ y : ℝ³, ⟪y, y⟫ = b 3 1 * (b 3 1 * A) + b 3 2 * (b 3 2 * B) → ⟪y, u⟫ = b 3 1 * A → ⟪y, v⟫ = b 3 2 * B → y = b 3 1 • u + b 3 2 • v := by
      intro y yy yu yv
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm y u, real_inner_comm y v, real_inner_comm u v, yy, yu, yv, uu, vv, uv]
      ring
    refine key _ ?_ cu cv
    rw [M.kk]; ring
  have ne : ∀ {y : ℝ³} {t : ℝ}, ⟪y, y⟫ = t → 0 < t → y ≠ 0 := fun h t0 z => by
    rw [z, inner_zero_left] at h; exact t0.ne h
  refine ⟨ne uu M.A0, ne vv M.B0, ne ww M.Z0, uv, uw, vw, third, ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, uu, vv]
  exact ineq

end MinimalityExtra

