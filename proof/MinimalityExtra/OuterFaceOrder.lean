module

public import MinimalityExtra.TricappedInterval

/-!
# The order of the caps of a tetrahedron with three caps

Proof of `OuterFacesOfTricappedNoperts`.

* `tent_of_solid`: The coordinates `d`, `b` of the three caps, from the ten faces.
* `hidden_iff`: The outer face at a corner is hidden in one of the two views if and only if `d j < b j k`. So the theorem follows from `tie` and `no_cycle`.
-/

@[expose] public section

open scoped RealInnerProductSpace EuclideanGeometry Topology
open Finset MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

/-! ### Coordinates of a tetrahedron with three caps -/

theorem exists_dual {P Q R : ℝ³} (h : det3 P Q R ≠ 0) : ∃ e f g : ℝ³, (⟪e, P⟫ = 1 ∧ ⟪e, Q⟫ = 0 ∧ ⟪e, R⟫ = 0) ∧ (⟪f, P⟫ = 0 ∧ ⟪f, Q⟫ = 1 ∧ ⟪f, R⟫ = 0) ∧
    (⟪g, P⟫ = 0 ∧ ⟪g, Q⟫ = 0 ∧ ⟪g, R⟫ = 1) ∧ ∀ y, y = ⟪e, y⟫ • P + ⟪f, y⟫ • Q + ⟪g, y⟫ • R := by
  have k : ∀ A B y : ℝ³, ⟪(det3 P Q R)⁻¹ • cross A B, y⟫ = (det3 P Q R)⁻¹ * det3 A B y := fun A B y => by rw [real_inner_smul_left]; rfl
  refine ⟨(det3 P Q R)⁻¹ • cross Q R, (det3 P Q R)⁻¹ • cross R P, (det3 P Q R)⁻¹ • cross P Q, ?_, ?_, ?_, fun y => ?_⟩
  · simp only [k]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 Q R P = det3 P Q R by simp only [det3_expand]; ring, inv_mul_cancel₀ h]
    · rw [show det3 Q R Q = 0 by simp only [det3_expand]; ring, mul_zero]
    · rw [show det3 Q R R = 0 by simp only [det3_expand]; ring, mul_zero]
  · simp only [k]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 R P P = 0 by simp only [det3_expand]; ring, mul_zero]
    · rw [show det3 R P Q = det3 P Q R by simp only [det3_expand]; ring, inv_mul_cancel₀ h]
    · rw [show det3 R P R = 0 by simp only [det3_expand]; ring, mul_zero]
  · simp only [k]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 P Q P = 0 by simp only [det3_expand]; ring, mul_zero]
    · rw [show det3 P Q Q = 0 by simp only [det3_expand]; ring, mul_zero]
    · rw [inv_mul_cancel₀ h]
  · simp only [k, mul_smul, ← smul_add]
    rw [eq_inv_smul_iff₀ h]
    ext i
    fin_cases i <;> simp only [det3_expand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The signs of the coordinates of a cap. `n` belongs to the base, `m` to the outer face `jkp`, `s` to `0kp` and `t` to `0jp`. -/
theorem cap_signs {P Q R y n m s t : ℝ³} {a b c B M : ℝ} (hy : y = a • P + b • Q + c • R)
    (nP : ⟪n, P⟫ = B) (nQ : ⟪n, Q⟫ = B) (nR : ⟪n, R⟫ = B) (B0 : 0 < B) (ny : ⟪n, y⟫ < B)
    (mP : ⟪m, P⟫ < M) (mQ : ⟪m, Q⟫ = M) (mR : ⟪m, R⟫ = M) (M0 : 0 < M) (my : ⟪m, y⟫ = M)
    (sP : ⟪s, P⟫ < 0) (sQ : ⟪s, Q⟫ < 0) (sR : ⟪s, R⟫ = 0) (sy : ⟪s, y⟫ = 0)
    (tP : ⟪t, P⟫ < 0) (tR : ⟪t, R⟫ < 0) (tQ : ⟪t, Q⟫ = 0) (ty : ⟪t, y⟫ = 0) : a + b + c < 1 ∧ a < 0 ∧ 0 < b ∧ 0 < c := by
  rw [hy] at ny my sy ty
  simp only [inner_add_right, real_inner_smul_right, nP, nQ, nR, mQ, mR, sR, tQ] at ny my sy ty
  have h1 : a + b + c < 1 := lt_of_mul_lt_mul_right (by linarith) B0.le
  have h2 : a < 0 := by
    by_contra hn
    linarith [mul_nonneg (not_lt.1 hn) (sub_pos.2 mP).le, mul_pos M0 (sub_pos.2 h1)]
  refine ⟨h1, h2, ?_, ?_⟩
  · by_contra hn
    linarith [mul_pos_of_neg_of_neg h2 sP, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) sQ.le]
  · by_contra hn
    linarith [mul_pos_of_neg_of_neg h2 tP, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) tR.le]

/-- The fold at the edge `0k`, between the caps `y = p` and `y' = q`. `s` is the normal of the face `0kp`. -/
theorem fold_signs {P Q R y y' s : ℝ³} {a b c a' b' c' : ℝ} (hy : y = a • P + b • Q + c • R) (hy' : y' = a' • P + b' • Q + c' • R)
    (sP : ⟪s, P⟫ < 0) (sR : ⟪s, R⟫ = 0) (sy : ⟪s, y⟫ = 0) (sy' : ⟪s, y'⟫ < 0) (hb : 0 < b) : a * b' < b * a' := by
  rw [hy] at sy
  rw [hy'] at sy'
  simp only [inner_add_right, real_inner_smul_right, sR] at sy sy'
  have h := mul_neg_of_pos_of_neg hb sy'
  have e : b * (a' * ⟪s, P⟫ + b' * ⟪s, Q⟫ + c' * 0) = (b * a' - a * b') * ⟪s, P⟫ := by linear_combination b' * sy
  rw [e] at h
  linarith [pos_of_mul_neg_left h sP.le]

theorem cap_of {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p : Fin 7} {a1 a2 a3 : ℝ}
    (hy : x p - x 0 = a1 • (x i - x 0) + a2 • (x j - x 0) + a3 • (x k - x 0)) (h : a1 + a2 + a3 < 1 ∧ a1 < 0 ∧ 0 < a2 ∧ 0 < a3)
    (e1 : d i = -(a1 * (1 - a1 - a2 - a3)⁻¹)) (e2 : b i j = a2 * (1 - a1 - a2 - a3)⁻¹) (e3 : b i k = a3 * (1 - a1 - a2 - a3)⁻¹) : Cap x d b i j k p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have N0 : 0 < 1 - a1 - a2 - a3 := by linarith
  have N1 := inv_pos.2 N0
  have hD : D d b i j k = (1 - a1 - a2 - a3)⁻¹ := by
    have := inv_mul_cancel₀ N0.ne'
    simp only [D, e1, e2, e3]; linear_combination -this
  refine ⟨by rw [e1]; linarith [mul_neg_of_neg_of_pos h2 N1], by rw [e2]; exact mul_pos h3 N1, by rw [e3]; exact mul_pos h4 N1, by rw [hD]; exact N1, ?_⟩
  rw [hD, hy, e1, e2, e3]; module

theorem tent_of_solid {x : Fin 7 → ℝ³} (h : Solid x) : ∃ d b, Tent x d b 1 2 3 5 6 4 := by
  obtain ⟨n, hn⟩ := h {1, 2, 3} (by decide)
  obtain ⟨o1, h1⟩ := h {2, 3, 5} (by decide)
  obtain ⟨o2, h2⟩ := h {1, 3, 6} (by decide)
  obtain ⟨o3, h3⟩ := h {1, 2, 4} (by decide)
  obtain ⟨n14, h14⟩ := h {0, 1, 4} (by decide)
  obtain ⟨n16, h16⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n24, h24⟩ := h {0, 2, 4} (by decide)
  obtain ⟨n25, h25⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n35, h35⟩ := h {0, 3, 5} (by decide)
  obtain ⟨n36, h36⟩ := h {0, 3, 6} (by decide)
  have D0 : det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := fun h0 => by
    have g := gram n o1 o2 (x 0 - x 3) (x 1 - x 3) (x 2 - x 3)
    have e : det3 (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) = -det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e, h0, on hn 1 3, on hn 2 3, on h1 2 3, on h2 1 3] at g
    linarith [mul_neg_of_neg_of_pos (off hn 0 3) (mul_pos_of_neg_of_neg (off h1 1 3) (off h2 2 3))]
  obtain ⟨e, f, g, he, hf, hg, co⟩ := exists_dual D0
  -- values relative to the hub
  have v : ∀ (m : ℝ³) (i j : Fin 7), ⟪m, x i - x 0⟫ = ⟪m, x i - x j⟫ + ⟪m, x j - x 0⟫ := fun m i j => by rw [← inner_add_right]; congr 1; abel
  have s1 := cap_signs (co (x 5 - x 0)) (n := n) (m := o1) (s := n35) (t := n25) (M := ⟪o1, x 2 - x 0⟫) rfl (by rw [v n 2 1, on hn 2 1, zero_add])
    (by rw [v n 3 1, on hn 3 1, zero_add]) (off' hn 1 0) (by rw [v n 5 1]; linarith [off hn 5 1]) (by rw [v o1 1 2]; linarith [off h1 1 2]) rfl
    (by rw [v o1 3 2, on h1 3 2, zero_add]) (off' h1 2 0) (by rw [v o1 5 2, on h1 5 2, zero_add])
    (off h35 1 0) (off h35 2 0) (on h35 3 0) (on h35 5 0) (off h25 1 0) (off h25 3 0) (on h25 2 0) (on h25 5 0)
  have co' : ∀ y, y = ⟪f, y⟫ • (x 2 - x 0) + ⟪e, y⟫ • (x 1 - x 0) + ⟪g, y⟫ • (x 3 - x 0) := fun y => (co y).trans (by abel)
  have co3 : ∀ y, y = ⟪g, y⟫ • (x 3 - x 0) + ⟪e, y⟫ • (x 1 - x 0) + ⟪f, y⟫ • (x 2 - x 0) := fun y => (co y).trans (by abel)
  have co2 : ∀ y, y = ⟪f, y⟫ • (x 2 - x 0) + ⟪g, y⟫ • (x 3 - x 0) + ⟪e, y⟫ • (x 1 - x 0) := fun y => (co y).trans (by abel)
  have co1 : ∀ y, y = ⟪e, y⟫ • (x 1 - x 0) + ⟪g, y⟫ • (x 3 - x 0) + ⟪f, y⟫ • (x 2 - x 0) := fun y => (co y).trans (by abel)
  have s2 := cap_signs (co' (x 6 - x 0)) (n := n) (m := o2) (s := n36) (t := n16) (M := ⟪o2, x 1 - x 0⟫) rfl (by rw [v n 1 2, on hn 1 2, zero_add])
    (by rw [v n 3 2, on hn 3 2, zero_add]) (off' hn 2 0) (by rw [v n 6 2]; linarith [off hn 6 2]) (by rw [v o2 2 1]; linarith [off h2 2 1]) rfl
    (by rw [v o2 3 1, on h2 3 1, zero_add]) (off' h2 1 0) (by rw [v o2 6 1, on h2 6 1, zero_add])
    (off h36 2 0) (off h36 1 0) (on h36 3 0) (on h36 6 0) (off h16 2 0) (off h16 3 0) (on h16 1 0) (on h16 6 0)
  have s3 := cap_signs (co3 (x 4 - x 0)) (n := n) (m := o3) (s := n24) (t := n14) (M := ⟪o3, x 1 - x 0⟫) rfl (by rw [v n 1 3, on hn 1 3, zero_add])
    (by rw [v n 2 3, on hn 2 3, zero_add]) (off' hn 3 0) (by rw [v n 4 3]; linarith [off hn 4 3]) (by rw [v o3 3 1]; linarith [off h3 3 1]) rfl
    (by rw [v o3 2 1, on h3 2 1, zero_add]) (off' h3 1 0) (by rw [v o3 4 1, on h3 4 1, zero_add])
    (off h24 3 0) (off h24 1 0) (on h24 2 0) (on h24 4 0) (off h14 3 0) (off h14 2 0) (on h14 1 0) (on h14 4 0)
  have f12 := fold_signs (co (x 5 - x 0)) (co (x 6 - x 0)) (off h35 1 0) (on h35 3 0) (on h35 5 0) (off h35 6 0) s1.2.2.1
  have f13 := fold_signs (co1 (x 5 - x 0)) (co1 (x 4 - x 0)) (off h25 1 0) (on h25 2 0) (on h25 5 0) (off h25 4 0) s1.2.2.2
  have f23 := fold_signs (co2 (x 6 - x 0)) (co2 (x 4 - x 0)) (off h16 2 0) (on h16 1 0) (on h16 6 0) (off h16 4 0) s2.2.2.2
  have N1 := inv_pos.2 (by linarith [s1.1] : 0 < 1 - ⟪e, x 5 - x 0⟫ - ⟪f, x 5 - x 0⟫ - ⟪g, x 5 - x 0⟫)
  have N2 := inv_pos.2 (by linarith [s2.1] : 0 < 1 - ⟪f, x 6 - x 0⟫ - ⟪e, x 6 - x 0⟫ - ⟪g, x 6 - x 0⟫)
  have N3 := inv_pos.2 (by linarith [s3.1] : 0 < 1 - ⟪g, x 4 - x 0⟫ - ⟪e, x 4 - x 0⟫ - ⟪f, x 4 - x 0⟫)
  let N : Fin 7 → ℝ := ![0, (1 - ⟪e, x 5 - x 0⟫ - ⟪f, x 5 - x 0⟫ - ⟪g, x 5 - x 0⟫)⁻¹, (1 - ⟪f, x 6 - x 0⟫ - ⟪e, x 6 - x 0⟫ - ⟪g, x 6 - x 0⟫)⁻¹,
    (1 - ⟪g, x 4 - x 0⟫ - ⟪e, x 4 - x 0⟫ - ⟪f, x 4 - x 0⟫)⁻¹, 0, 0, 0]
  let E : Fin 7 → ℝ³ := ![0, e, f, g, 0, 0, 0]
  let κ : Fin 7 → Fin 7 := ![0, 5, 6, 4, 0, 0, 0]
  have M1 : 0 < N 1 := N1
  have M2 : 0 < N 2 := N2
  have M3 : 0 < N 3 := N3
  refine ⟨fun l => -(⟪E l, x (κ l) - x 0⟫ * N l), fun l l' => ⟪E l', x (κ l) - x 0⟫ * N l, by decide, by decide, ⟨e, f, g, he, hf, hg⟩, fun y => ⟨_, _, _, co y⟩,
    cap_of (co _) s1 rfl rfl rfl, cap_of (co' _) s2 rfl rfl rfl, cap_of (co3 _) s3 rfl rfl rfl, ?_, ?_, ?_⟩
  · have := mul_pos (sub_pos.2 f12) (mul_pos M1 M2)
    show -(⟪e, x 5 - x 0⟫ * N 1) * -(⟪f, x 6 - x 0⟫ * N 2) < (⟪f, x 5 - x 0⟫ * N 1) * (⟪e, x 6 - x 0⟫ * N 2)
    linarith
  · have := mul_pos (sub_pos.2 f13) (mul_pos M1 M3)
    show -(⟪e, x 5 - x 0⟫ * N 1) * -(⟪g, x 4 - x 0⟫ * N 3) < (⟪g, x 5 - x 0⟫ * N 1) * (⟪e, x 4 - x 0⟫ * N 3)
    linarith
  · have := mul_pos (sub_pos.2 f23) (mul_pos M2 M3)
    show -(⟪f, x 6 - x 0⟫ * N 2) * -(⟪g, x 4 - x 0⟫ * N 3) < (⟪g, x 6 - x 0⟫ * N 2) * (⟪f, x 4 - x 0⟫ * N 3)
    linarith

/-! ### Fold ratios and visible faces -/

section
variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- Look along the line of the planes `0iq` and `ijk`, from the side where `0ir` is visible. The face `jkp` is hidden if and only if `d j < b j k`. -/
theorem hidden_iff (H : Tent x d b i j k p q r) {t t' o s : Finset (Fin 7)} (ht : t = {0, i, q}) (ht' : t' = {0, i, r}) (ho : o = {j, k, p}) (hs : s = {i, j, k})
    (e1 : ∃ m, IsOuterNormal x t m) (e2 : ∃ m, IsOuterNormal x t' m) (e3 : ∃ m, IsOuterNormal x o m) (e4 : ∃ m, IsOuterNormal x s m) :
    IsHiddenAlong x t s t' o ↔ d j < b j k := by
  subst ht ht' ho hs
  have hd := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  -- the signs at a direction with the coordinates `a1`, `a2`, `a3`
  have key : ∀ m n m' o u : ℝ³, IsOuterNormal x {0, i, q} m → IsOuterNormal x {i, j, k} n → IsOuterNormal x {0, i, r} m' → IsOuterNormal x {j, k, p} o →
      ∀ a1 a2 a3 : ℝ, u = a1 • (x i - x 0) + a2 • (x j - x 0) + a3 • (x k - x 0) → a1 + a2 + a3 = 0 → a2 * b j k + a3 * d j = 0 →
        ⟪m, u⟫ = 0 ∧ ⟪n, u⟫ = 0 ∧ (0 < ⟪m', u⟫ ↔ 0 < a2) ∧ (⟪o, u⟫ < 0 ↔ a2 * (d j - b j k) < 0) := by
    intro m n m' o u hm hn hm' ho a1 a2 a3 hu h1 h2
    have m1 := on hm i 0 (by simp) (by simp)
    have m2 := on hm q 0 (by simp) (by simp)
    have m3 := H.cj.inner m
    have n1 := on hn j i (by simp) (by simp)
    have n2 := on hn k i (by simp) (by simp)
    have m1' := on hm' i 0 (by simp) (by simp)
    have m2' := on hm' r 0 (by simp) (by simp)
    have m3' := H.ck.inner m'
    have m4' := off hm' j 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    have o1 := on ho k j (by simp) (by simp)
    have o2 := off ho i j (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
    rw [w] at n1 n2 o1 o2
    rw [m1, m2] at m3
    rw [m1', m2'] at m3'
    have dj := H.cj.d0
    have dk := H.ck.d0
    have hU : ∀ m, ⟪m, u⟫ = a1 * ⟪m, x i - x 0⟫ + a2 * ⟪m, x j - x 0⟫ + a3 * ⟪m, x k - x 0⟫ := fun m => by
      rw [hu]; simp only [inner_add_right, real_inner_smul_right]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : d j * ⟪m, u⟫ = 0 := by rw [hU, m1]; linear_combination ⟪m, x k - x 0⟫ * h2 + a2 * m3
      exact (mul_eq_zero.1 this).resolve_left dj.ne'
    · rw [hU]; linear_combination a2 * n1 + a3 * n2 + ⟪n, x i - x 0⟫ * h1
    · have e : d j * d k * ⟪m', u⟫ = a2 * ((b j k * b k j - d j * d k) * -⟪m', x j - x 0⟫) := by
        rw [hU, m1']; linear_combination d k * ⟪m', x k - x 0⟫ * h2 - b j k * a2 * m3'
      have c1 := mul_pos (sub_pos.2 H.jk) (neg_pos.2 m4')
      have c2 := mul_pos dj dk
      rw [← mul_pos_iff_of_pos_left c2, e, mul_pos_iff_of_pos_right c1]
    · have e : d j * ⟪o, u⟫ = a2 * (d j - b j k) * -(⟪o, x i - x 0⟫ - ⟪o, x j - x 0⟫) := by
        rw [hU]; linear_combination d j * a3 * o1 + d j * ⟪o, x i - x 0⟫ * h1 - (⟪o, x i - x 0⟫ - ⟪o, x j - x 0⟫) * h2
      constructor
      · intro h; exact neg_of_mul_neg_left (e ▸ mul_neg_of_pos_of_neg dj h) (neg_pos.2 o2).le
      · intro h; exact neg_of_mul_neg_right (e.symm ▸ mul_neg_of_neg_of_pos h (neg_pos.2 o2)) dj.le
  constructor
  · intro h
    obtain ⟨m, hm⟩ := e1
    obtain ⟨m', hm'⟩ := e2
    obtain ⟨o, ho⟩ := e3
    obtain ⟨n, hn⟩ := e4
    obtain ⟨k1, k2, k3, k4⟩ := key m n m' o _ hm hn hm' ho (b j k - d j) (d j) (-b j k) rfl (by ring) (by ring)
    have := k4.1 (h m n m' o hm hn hm' ho _ k1 k2 (k3.2 H.cj.d0))
    linarith [neg_of_mul_neg_right this H.cj.d0.le]
  · intro h m n m' o hm hn hm' ho u u1 u2 u3
    obtain ⟨a1, a2, a3, hu⟩ := H.span u
    have hU : ∀ m, ⟪m, u⟫ = a1 * ⟪m, x i - x 0⟫ + a2 * ⟪m, x j - x 0⟫ + a3 * ⟪m, x k - x 0⟫ := fun m => by
      rw [hu]; simp only [inner_add_right, real_inner_smul_right]
    have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
    have n1 := on hn j i (by simp) (by simp)
    have n2 := on hn k i (by simp) (by simp)
    have n3 := off' hn i 0 (by simp) (by simp only [mem_insert, mem_singleton]; grind)
    have m1 := on hm i 0 (by simp) (by simp)
    have m2 := on hm q 0 (by simp) (by simp)
    have m3 := H.cj.inner m
    have m4 := off hm k 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    rw [w] at n1 n2
    rw [m1, m2] at m3
    have h1 : a1 + a2 + a3 = 0 := by
      have : (a1 + a2 + a3) * ⟪n, x i - x 0⟫ = 0 := by rw [hU] at u2; linear_combination u2 - a2 * n1 - a3 * n2
      exact (mul_eq_zero.1 this).resolve_right n3.ne'
    have h2 : a2 * b j k + a3 * d j = 0 := by
      have : (a2 * b j k + a3 * d j) * ⟪m, x k - x 0⟫ = 0 := by rw [hU, m1] at u1; linear_combination d j * u1 - a2 * m3
      exact (mul_eq_zero.1 this).resolve_right m4.ne
    obtain ⟨-, -, k3, k4⟩ := key m n m' o u hm hn hm' ho a1 a2 a3 hu h1 h2
    exact k4.2 (mul_neg_of_pos_of_neg (k3.1 u3) (by linarith))

theorem one_lt_or (H : Tent x d b i j k p q r) : d j < b j k ∨ d k < b k j := by
  by_contra h
  push Not at h
  linarith [mul_le_mul h.1 h.2 H.ck.b1.le H.cj.d0.le, H.jk]

theorem right_angle {a c o : ℝ³} (h : ⟪a - o, a - o⟫ ≤ ⟪a - o, c - o⟫) : Real.pi / 2 ≤ ∠ o a c := by
  have e : ⟪o - a, c - a⟫ = ⟪a - o, a - o⟫ - ⟪a - o, c - o⟫ := by
    rw [show o - a = -(a - o) by abel, show c - a = (c - o) - (a - o) by abel, inner_neg_left, inner_sub_right]; ring
  show Real.pi / 2 ≤ Real.arccos (⟪o - a, c - a⟫ / (‖o - a‖ * ‖c - a‖))
  rw [Real.pi_div_two_le_arccos, e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem tie_geometry (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : d k < b k j) (h2 : d j < b j k) :
    ⟪x j - x k, x i - x 0⟫ = 0 ∧ ⟪x j - x k, x p - x 0⟫ = 0 ∧ Real.pi / 2 ≤ ∠ (x 0) (x i) (x j) ∧ Real.pi / 2 ≤ ∠ (x 0) (x i) (x k) := by
  obtain ⟨t1, t2, t3⟩ := tie H hx hN h1 h2
  have e : ∀ y, ⟪x j - x k, y⟫ = ⟪y, x j - x 0⟫ - ⟪y, x k - x 0⟫ := fun y => by rw [real_inner_comm, ← inner_sub_right]; congr 1; abel
  exact ⟨by rw [e, t1, sub_self], by rw [e, t2, sub_self], right_angle t3, right_angle (t1 ▸ t3)⟩

end

theorem _root_.MinimalityExtra.outerFacesOfTricappedNoperts : OuterFacesOfTricappedNoperts := by
  intro x h hN H
  replace h : Solid x := h
  have hx := h.injective
  obtain ⟨d, b, T⟩ := tent_of_solid h
  have T2 := T.rot.rot
  have T3 := T.rot
  have f := fun t ht => h t ht
  have a23 : H {0, 1, 6} {0, 1, 4} {2, 3, 5} ↔ d 2 < b 2 3 :=
    hidden_iff T (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  have a32 : H {0, 1, 4} {0, 1, 6} {2, 3, 5} ↔ d 3 < b 3 2 :=
    hidden_iff T.rot.rot.swap (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  have a31 : H {0, 2, 4} {0, 2, 5} {1, 3, 6} ↔ d 3 < b 3 1 :=
    hidden_iff T2 (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  have a13 : H {0, 2, 5} {0, 2, 4} {1, 3, 6} ↔ d 1 < b 1 3 :=
    hidden_iff T3.swap (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  have a12 : H {0, 3, 5} {0, 3, 6} {1, 2, 4} ↔ d 1 < b 1 2 :=
    hidden_iff T3 (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  have a21 : H {0, 3, 6} {0, 3, 5} {1, 2, 4} ↔ d 2 < b 2 1 :=
    hidden_iff T.swap (by decide) (by decide) (by decide) (by decide) (f _ (by decide)) (f _ (by decide)) (f _ (by decide)) (f _ (by decide))
  refine ⟨?_, ?_, ?_⟩
  · rw [a32, a13, a21]
    exact fun c => hN (no_cycle T hx c.1 c.2.2 c.2.1)
  · rw [a23, a31, a12]
    exact fun c => hN (no_cycle T.swap hx c.2.2 c.1 c.2.1)
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨?_, fun c1 c2 => tie_geometry T hx hN (a32.1 c1) (a23.1 c2)⟩
      show H _ _ _ ∨ H _ _ _
      rw [a32, a23]; exact (one_lt_or T).symm
    · refine ⟨?_, fun c1 c2 => ?_⟩
      · show H {0, 2, 5} {0, 2, 4} {3, 1, 6} ∨ H {0, 2, 4} {0, 2, 5} {3, 1, 6}
        rw [show ({3, 1, 6} : Finset (Fin 7)) = {1, 3, 6} by decide, a13, a31]; exact (one_lt_or T2).symm
      · change H {0, 2, 5} {0, 2, 4} {3, 1, 6} at c1
        change H {0, 2, 4} {0, 2, 5} {3, 1, 6} at c2
        rw [show ({3, 1, 6} : Finset (Fin 7)) = {1, 3, 6} by decide] at c1 c2
        exact tie_geometry T2 hx hN (a13.1 c1) (a31.1 c2)
    · refine ⟨?_, fun c1 c2 => tie_geometry T3 hx hN (a21.1 c1) (a12.1 c2)⟩
      show H _ _ _ ∨ H _ _ _
      rw [a21, a12]; exact (one_lt_or T3).symm

/-! ### An example -/

/-- A solid of this type in which every outer face is hidden at both views. -/
noncomputable def example30 : Fin 7 → ℝ³ := ![0, !₂[5, 0, 0], !₂[0, 5, 0], !₂[0, 0, 5], !₂[2, 2, -1], !₂[-1, 2, 2], !₂[2, -1, 2]]

theorem example30_solid : Solid example30 := by
  intro t ht
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], example30 j⟫ = ⟪!₂[a, c, e], example30 i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], example30 j⟫ < ⟪!₂[a, c, e], example30 i⟫)) → ∃ m, IsOuterNormal example30 t m := fun t a c e h => ⟨_, h⟩
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine key _ 0 (-1) (-2) ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ 0 (-2) (-1) ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ (-1) 0 (-2) ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ (-2) 0 (-1) ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ (-2) (-1) 0 ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ (-1) (-2) 0 ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ 1 1 1 ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ 1 1 (-1) ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ 1 (-1) 1 ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)
  · refine key _ (-1) 1 1 ?_
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [example30, inner3] <;> norm_num)

/-- The coordinates of the example: `d = 1/2` and `b = 1` for all three caps. -/
theorem example30_tent : Tent example30 (fun _ => 1 / 2) (fun _ _ => 1) 1 2 3 5 6 4 := by
  have c : ∀ i j k p : Fin 7, (5 / 2 : ℝ) • (example30 p - example30 0) = -(1 / 2 : ℝ) • (example30 i - example30 0) + (1 : ℝ) • (example30 j - example30 0) +
      (1 : ℝ) • (example30 k - example30 0) → Cap example30 (fun _ => 1 / 2) (fun _ _ => 1) i j k p := fun i j k p h => by
    have e : D (fun _ => 1 / 2) (fun _ _ => 1) i j k = 5 / 2 := by norm_num [D]
    exact ⟨by norm_num, one_pos, one_pos, by rw [e]; norm_num, by rw [e]; exact h⟩
  refine ⟨by decide, by decide, ⟨!₂[1 / 5, 0, 0], !₂[0, 1 / 5, 0], !₂[0, 0, 1 / 5], ?_, ?_, ?_⟩, fun y => ⟨y 0 / 5, y 1 / 5, y 2 / 5, ?_⟩, c _ _ _ _ ?_, c _ _ _ _ ?_, c _ _ _ _ ?_,
    by norm_num, by norm_num, by norm_num⟩
  · simp [example30, inner3]
  · simp [example30, inner3]
  · simp [example30, inner3]
  · ext l; fin_cases l <;> simp [example30]
  · ext l; fin_cases l <;> norm_num [example30]
  · ext l; fin_cases l <;> norm_num [example30]
  · ext l; fin_cases l <;> norm_num [example30]

theorem example30_isLocallyRupert : IsLocallyRupert (univ.image example30) :=
  no_cycle example30_tent example30_solid.injective (by norm_num) (by norm_num) (by norm_num)

end Minimality.TricappedInterval
