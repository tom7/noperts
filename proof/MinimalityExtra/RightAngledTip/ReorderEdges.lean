module

public import MinimalityExtra.RightAngledTip.Inequalities

/-!
# A right-angled tip with one nonpositive product: the order of the edges

The solid is a `RightTip`, and one product `b i j` of a normal with an edge at the tip is not positive. Suppose that the view from `x j` to `x (3 + i)` has a first product `rise q W i k j` that is not positive. Then the first product is positive for another order of the three edges, and there is a nonpositive product for this order, too.

- `Scaled`: the numbers, if each lower vertex is divided by one of its coordinates. `Scaled.first_height`: the first product of the view from `x i` to `x (3 + k)` is positive.
- `Scaled.low`: what follows if the second product of this view is not positive.
- `Scaled.w_large`, `Scaled.guard`, `Scaled.other_second`, `Scaled.other_first`: the views from `x i` to `x (3 + j)` and from `x j` to `x (3 + k)`. `last` is the last contradiction.
- `of_not_rise`: the same for the coordinates. `reorder`: the new order.
- `RightTip.exists_order`: the statement for the solid.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.NonpositiveProduct.Reorder

/-! ## The scaled numbers -/

/-- **The numbers, scaled.** The three lower vertices have the coordinates `(D y, 1 - A y, y)`, `(1 - K z, E z (1 - K), z)` and `(1 - u, s, h)`, with `y (1 + B) = 1`. The squared lengths of the edges at the tip are `w`, `1`, `t`. -/
structure Scaled (A B D E K y z s h u w t : ℝ) : Prop where
  A0 : 0 < A
  A1 : A < 1
  AD : A ≤ D
  B0 : 0 < B
  BD : B ≤ D
  E0 : 0 < E
  K0 : 0 < K
  KE : K ≤ E * (1 - K)
  y0 : 0 < y
  yB : y * (1 + B) = 1
  z0 : 0 < z
  z1 : z < 1
  zE : 1 - z ≤ E * (z * (1 - K))
  s1 : s < 1
  u0 : 0 < u
  us : u < s
  uK : u ≤ h * K
  sh : 1 - s ≤ h
  w0 : 0 < w
  t0 : 0 < t
  DE : D * E < 1 - A
  hE : h * E < s - u
  /-- The view through two piercing points, for four orders. -/
  P02 : w * D * (1 + E) ≤ t * ((1 - A) - D * E)
  P12 : E * (D + (1 - A)) ≤ t * ((1 - A) - D * E)
  P10 : E * (h + (s - u)) ≤ w * ((s - u) - h * E)
  P01 : D * w * (h + (s - u)) ≤ (1 - A) * (s - u) - D * h
  /-- The first product of the view from `x j` to `x (3 + i)` is not positive. -/
  S0 : t * h ≤ s * A + D * w * u

namespace Scaled

variable {A B D E K y z s h u w t n b10 b12 : ℝ} (S : Scaled A B D E K y z s h u w t)
include S

private theorem D0 : 0 < D := S.A0.trans_le S.AD
private theorem C0 : 0 < 1 - A := sub_pos.2 S.A1
private theorem s0 : 0 < s := S.u0.trans S.us
private theorem h0 : 0 < h := (sub_pos.2 S.s1).trans_le S.sh

private theorem K1 : K < 1 := by
  by_contra! h
  linarith [mul_nonneg S.E0.le (sub_nonneg.2 h), S.KE, S.K0]

private theorem K_le_E : K ≤ E := by linarith [S.KE, mul_pos S.E0 S.K0]

private theorem K_lt : K * (D + (1 - A)) < 1 - A := by
  have a : 0 < 1 + E := by linarith [S.E0]
  refine lt_of_mul_lt_mul_right (a := 1 + E) ?_ a.le
  have k : K * (1 + E) ≤ E := by linarith [S.KE]
  linarith [mul_le_mul_of_nonneg_right k (add_pos S.D0 S.C0).le, S.DE]

private theorem K_lt_C : K < 1 - A := by linarith [S.K_lt, mul_nonneg S.K0.le (sub_nonneg.2 S.AD)]

private theorem Dh_lt : D * h < (1 - A) * (s - u) := by
  linarith [S.P01, mul_pos (mul_pos S.D0 S.w0) (add_pos S.h0 (sub_pos.2 S.us))]

private theorem h_le : h ≤ h * (D + (1 - A)) := by linarith [mul_nonneg S.h0.le (sub_nonneg.2 S.AD)]

/-- The number `n` bounds the quotient of the two lengths `w` and `t`. -/
private theorem exists_n : ∃ n, n * (1 + E) = (1 - A) - D * E ∧ 0 < n ∧ 4 * (n * K) < 1 ∧ w * D ≤ t * n := by
  have a : 0 < 1 + E := by linarith [S.E0]
  have c := sub_pos.2 S.DE
  have e := div_mul_cancel₀ ((1 - A) - D * E) a.ne'
  have p := div_pos c a
  generalize ((1 - A) - D * E) / (1 + E) = n at e p
  refine ⟨n, e, p, ?_, ?_⟩
  · by_contra! H
    have k : K * (1 + E) ≤ E := by linarith [S.KE]
    linarith [mul_le_mul_of_nonneg_left k c.le, mul_pos S.E0 (add_pos S.A0 (mul_pos S.D0 S.E0)), sq_nonneg (1 - E), mul_nonneg (sub_nonneg.2 H) (sq_nonneg (1 + E)), congrArg (· * (K * (1 + E))) e]
  · refine le_of_mul_le_mul_right (a := 1 + E) ?_ a
    rw [mul_assoc t, e]; exact S.P02

/-- The bound for `t h`. -/
private theorem th_le (n0 : 0 < n) (hw : w * D ≤ t * n) : t * h * (1 - n * K) ≤ s * A := by
  linarith [S.S0, mul_le_mul_of_nonneg_right hw S.u0.le, mul_le_mul_of_nonneg_left S.uK (mul_pos S.t0 n0).le]

private theorem eh_lt : E * (z * (1 - K)) * h < z * s := by
  linarith [mul_lt_mul_of_pos_left S.hE S.z0, mul_pos S.z0 S.u0, mul_pos (mul_pos (mul_pos S.E0 S.z0) S.K0) S.h0]

/-- The second product of the view is not positive. Why: insert the bounds for `w u` and `t h`. The bound for `t h` is multiplied by a number that must not be negative, which is shown first. -/
private theorem six (n0 : 0 < n) (nK : 4 * (n * K) < 1) (hw : w * D ≤ t * n) (Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h)) :
    (1 - n * K) * s ≤ (1 - n * K) * (E * (z * (1 - K))) + A * (s - (1 - z)) + n * K ^ 2 := by
  have e := div_mul_cancel₀ (n * K) S.D0.ne'
  have m0 := div_pos (mul_pos n0 S.K0) S.D0
  generalize n * K / D = μ at e m0
  have a1 : w * u ≤ t * h * μ := by
    refine le_of_mul_le_mul_right (a := D) ?_ S.D0
    linarith [mul_le_mul_of_nonneg_right hw S.u0.le, mul_le_mul_of_nonneg_left S.uK (mul_pos S.t0 n0).le, congrArg (t * h * ·) e]
  have wu := mul_pos S.w0 S.u0
  have th := mul_pos S.t0 S.h0
  have a2 : s * (s - E * (z * (1 - K))) ≤ t * h * (z - h + μ * K) := by
    linarith [mul_le_mul_of_nonneg_right a1 S.K0.le, mul_pos wu S.u0, mul_pos (mul_pos wu S.K0) (sub_pos.2 S.z1)]
  have G : 0 ≤ z - h + μ * K := by
    by_contra! c
    have b1 : s < E * (z * (1 - K)) := by
      have : 0 < s * (E * (z * (1 - K)) - s) := by linarith [mul_pos th (neg_pos.2 c)]
      linarith [pos_of_mul_pos_right this S.s0.le]
    have b2 : z < h := by linarith [mul_pos m0 S.K0]
    linarith [S.eh_lt, mul_pos S.h0 (sub_pos.2 b1), mul_pos S.s0 (sub_pos.2 b2)]
  have Q : 0 < 1 - n * K := by linarith
  have a3 : (1 - n * K) * (s - E * (z * (1 - K))) ≤ A * (z - h + μ * K) := by
    refine le_of_mul_le_mul_left (a := s) ?_ S.s0
    linarith [mul_le_mul_of_nonneg_left a2 Q.le, mul_le_mul_of_nonneg_right (S.th_le n0 hw) G]
  linarith [mul_nonneg S.A0.le (sub_nonneg.2 S.sh), congrArg (· * K) e, mul_nonneg (mul_pos m0 S.K0).le (sub_nonneg.2 S.AD)]

private theorem seven (e : n * (1 + E) = (1 - A) - D * E) : (n * (s + K) - (1 - A) * s) * (1 + E) ≤ E * (((1 - s) - A) - (D - A) * s - D * E) := by
  linarith [congrArg (· * (s + K)) e, mul_nonneg (sub_pos.2 S.DE).le (sub_nonneg.2 S.K_le_E)]

private theorem eight (n0 : 0 < n) (nK : 4 * (n * K) < 1) (hw : w * D ≤ t * n) : E * (h * (D + (1 - A)) * (1 - n * K) + A * s * D) ≤ A * (1 - A) * s := by
  have Q : 0 < 1 - n * K := by linarith
  linarith [mul_le_mul_of_nonneg_right S.P12 (mul_pos S.h0 Q).le, mul_le_mul_of_nonneg_right (S.th_le n0 hw) (sub_pos.2 S.DE).le]

/-- The first case is impossible. -/
private theorem v_lt (e : n * (1 + E) = (1 - A) - D * E) (n0 : 0 < n) (nK : 4 * (n * K) < 1) (hw : w * D ≤ t * n)
    (H6 : (1 - n * K) * s ≤ (1 - n * K) * (E * (z * (1 - K))) + A * (s - (1 - z)) + n * K ^ 2) : 1 - s < A := by
  by_contra! c
  have E1 : 0 < 1 + E := by linarith [S.E0]
  have K1 := sub_pos.2 S.K1
  have Q : 0 < 1 - n * K := by linarith
  have c' := sub_nonneg.2 c
  have L := sub_pos.2 S.z1
  have a1 : K * (n * (s + K) - (1 - A) * s) ≤ (1 - K) * (E * ((1 - s) - A)) := by
    refine le_of_mul_le_mul_right (a := 1 + E) ?_ E1
    have m := mul_nonneg S.E0.le c'
    linarith [mul_le_mul_of_nonneg_left (S.seven e) S.K0.le, mul_nonneg (mul_pos S.K0 S.E0).le (mul_nonneg (sub_nonneg.2 S.AD) S.s0.le), mul_pos (mul_pos S.K0 S.E0) (mul_pos S.D0 S.E0), mul_nonneg m (sub_nonneg.2 S.KE), mul_nonneg m K1.le]
  have a2 : (1 - A) * s - E * ((1 - s) - A) ≤ E * (1 - n * K) := by
    refine le_of_mul_le_mul_left (a := 1 - K) ?_ K1
    linarith [mul_pos (mul_pos (mul_pos S.E0 Q) K1) L, mul_pos S.A0 L]
  have a3 : A < 1 / 2 := by linarith [S.Dh_lt, mul_nonneg (sub_nonneg.2 S.AD) S.h0.le, mul_nonneg S.A0.le (sub_nonneg.2 S.sh), mul_pos S.C0 S.u0]
  have a4 : 0 ≤ ((1 - s) - A) * ((1 - n * K) - A) := mul_nonneg c' (by linarith)
  have a5 : (1 - s) * (1 - n * K) ≤ h * (D + (1 - A)) * (1 - n * K) := mul_le_mul_of_nonneg_right (S.sh.trans S.h_le) Q.le
  linarith [S.eight n0 nK hw, mul_pos S.E0 (mul_pos (mul_pos S.A0 S.s0) S.D0), mul_nonneg S.E0.le a4, mul_le_mul_of_nonneg_left a5 S.E0.le, mul_le_mul_of_nonneg_left a2 S.A0.le]

private theorem nine (e : n * (1 + E) = (1 - A) - D * E) (H6 : (1 - n * K) * s ≤ (1 - n * K) * (E * (z * (1 - K))) + A * (s - (1 - z)) + n * K ^ 2) (v : 1 - s < A) :
    (1 - A) * s + A * (1 - z) ≤ z * (E * (1 - n * K)) := by
  have E1 : 0 < 1 + E := by linarith [S.E0]
  have K1 := sub_pos.2 S.K1
  have a1 : n * (s + K) - (1 - A) * s ≤ 0 := by
    refine nonpos_of_mul_nonpos_left ((S.seven e).trans ?_) E1
    exact mul_nonpos_of_nonneg_of_nonpos S.E0.le (by linarith [mul_nonneg (sub_nonneg.2 S.AD) S.s0.le, mul_pos S.D0 S.E0])
  refine le_of_mul_le_mul_left (a := 1 - K) ?_ K1
  linarith [mul_nonneg S.K0.le (neg_nonneg.2 a1), mul_pos S.K0 (mul_pos S.A0 (sub_pos.2 S.z1))]

private theorem four (n0 : 0 < n) (nK : 4 * (n * K) < 1) (hw : w * D ≤ t * n) (H9 : (1 - A) * s + A * (1 - z) ≤ z * (E * (1 - n * K))) :
    h * (D + (1 - A)) ≤ A * (z - s * D - A * (z * (1 - z))) := by
  have L := sub_pos.2 S.z1
  have p : 0 < (1 - A) * s + A * (1 - z) := add_pos (mul_pos S.C0 S.s0) (mul_pos S.A0 L)
  have f : 0 ≤ h * (D + (1 - A)) + A * s * D := (add_pos (mul_pos S.h0 (add_pos S.D0 S.C0)) (mul_pos (mul_pos S.A0 S.s0) S.D0)).le
  have a1 : E * (1 - n * K) * (h * (D + (1 - A)) + A * s * D) ≤ A * (1 - A) * s := by
    linarith [S.eight n0 nK hw, mul_pos (mul_pos S.E0 (mul_pos n0 S.K0)) (mul_pos (mul_pos S.A0 S.s0) S.D0)]
  have a2 : 0 ≤ 1 - (1 - A) * s - A * (1 - z) := by linarith [mul_pos S.C0 (sub_pos.2 S.s1), mul_pos S.A0 S.z0]
  have a3 : ((1 - A) * s + A * (1 - z)) * (h * (D + (1 - A)) + A * s * D) ≤ ((1 - A) * s + A * (1 - z)) * (A * (z - A * (z * (1 - z)))) := by
    linarith [mul_le_mul_of_nonneg_right H9 f, mul_le_mul_of_nonneg_left a1 S.z0.le, mul_nonneg (mul_pos (mul_pos S.A0 S.A0) (mul_pos S.z0 L)).le a2]
  linarith [le_of_mul_le_mul_left a3 p]

end Scaled

/-- What follows if the second product of the view from `x 0` to `x 5` is not positive. -/
structure Low (A D z s h w : ℝ) : Prop where
  four : h * (D + (1 - A)) ≤ A * (z - s * D - A * (z * (1 - z)))
  sD : s * D < 1
  vD : 1 - s ≤ s * D
  ten : h * (D + (1 - A)) ≤ A * s
  hs : h < s
  wC : 1 - A < w

namespace Scaled

variable {A B D E K y z s h u w t n b10 b12 : ℝ} (S : Scaled A B D E K y z s h u w t)
include S

/-- **The case with a second product that is not positive.** -/
private theorem low (Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h)) : Low A D z s h w := by
  obtain ⟨n, e, n0, nK, hw⟩ := S.exists_n
  have H6 := S.six n0 nK hw Bh
  have H9 := S.nine e H6 (S.v_lt e n0 nK hw H6)
  have H4 := S.four n0 nK hw H9
  have L := sub_pos.2 S.z1
  have f : h * (D + (1 - A)) ≤ A * (1 - s * D) := by linarith [mul_pos S.A0 L, mul_pos (mul_pos S.A0 S.A0) (mul_pos S.z0 L)]
  have sD : 0 < 1 - s * D := pos_of_mul_pos_right ((mul_pos S.h0 (add_pos S.D0 S.C0)).trans_le f) S.A0.le
  have vD : 1 - s ≤ s * D := by
    rcases lt_or_ge D 1 with d | d
    · have : 1 * (1 - D) ≤ s * (1 + D) * (1 - D) := by linarith [S.h_le, S.sh, mul_nonneg (sub_nonneg.2 S.AD) sD.le]
      linarith [le_of_mul_le_mul_right this (sub_pos.2 d)]
    · linarith [S.Dh_lt, S.sh, mul_nonneg S.h0.le (sub_nonneg.2 d), mul_pos S.C0 S.u0, mul_pos S.A0 S.s0, mul_nonneg S.s0.le (sub_nonneg.2 d)]
  have ten : h * (D + (1 - A)) ≤ A * s := by linarith [mul_nonneg S.A0.le (sub_nonneg.2 vD)]
  refine ⟨H4, by linarith, vD, ten, by linarith [S.h_le, mul_pos S.C0 S.s0], ?_⟩
  have Z := sub_pos.2 S.us
  have Es : (1 - A) * s ≤ E := by
    have : 0 ≤ E * (1 - z * (1 - n * K)) := mul_nonneg S.E0.le (by linarith [mul_pos S.z0 (mul_pos n0 S.K0), S.z1])
    linarith [mul_pos S.A0 L]
  refine lt_of_mul_lt_mul_right (a := s - u) ?_ Z.le
  have k : s - u ≤ s * (h + (s - u)) := by linarith [mul_nonneg S.s0.le (sub_nonneg.2 S.sh), mul_pos (sub_pos.2 S.s1) S.u0]
  linarith [S.P10, mul_pos S.w0 (mul_pos S.h0 S.E0), mul_le_mul_of_nonneg_right Es (add_pos S.h0 Z).le, mul_le_mul_of_nonneg_left k S.C0.le]

private theorem x_le : 1 - A * y ≤ y * (D + (1 - A)) := by linarith [S.yB, mul_nonneg S.y0.le (sub_nonneg.2 S.BD)]

private theorem y1 : y < 1 := by linarith [S.yB, mul_pos S.y0 S.B0]

private theorem x0 : 0 < 1 - A * y := by linarith [S.y1, mul_pos S.y0 S.C0]

private theorem k_le_e : K * z ≤ E * (z * (1 - K)) := by linarith [mul_nonneg S.z0.le (sub_nonneg.2 S.KE)]

variable (L : Low A D z s h w)
include L

private theorem b10_lt (e1 : b12 = A - D * b10) (e2 : b10 * (1 - u) + h * b12 = 1 - s) : b10 * (D + (1 - A)) < A * (1 - A) := by
  have p := add_pos S.D0 S.C0
  rcases le_or_gt b10 0 with c | c
  · linarith [mul_nonneg (neg_nonneg.2 c) p.le, mul_pos S.A0 S.C0]
  have sD := sub_pos.2 L.sD
  have a1 : u + D * h < s * D := by linarith [S.uK, mul_pos S.h0 (sub_pos.2 S.K_lt_C), L.ten, mul_nonneg S.s0.le (sub_nonneg.2 S.AD)]
  have a2 : b10 * (1 - s * D) < (1 - s) * (1 - A) := by
    subst e1
    linarith [mul_pos c (sub_pos.2 a1), mul_nonneg S.A0.le (sub_nonneg.2 S.sh)]
  have a3 : (1 - s) * (D + (1 - A)) ≤ A * (1 - s * D) := by
    linarith [mul_le_mul_of_nonneg_right S.sh p.le, L.four, mul_pos S.A0 (sub_pos.2 S.z1), mul_pos (mul_pos S.A0 S.A0) (mul_pos S.z0 (sub_pos.2 S.z1))]
  refine lt_of_mul_lt_mul_right (a := 1 - s * D) ?_ sD.le
  linarith [mul_lt_mul_of_pos_right a2 p, mul_le_mul_of_nonneg_left a3 S.C0.le]

private theorem b10_lt_b12 (e1 : b12 = A - D * b10) (e2 : b10 * (1 - u) + h * b12 = 1 - s) : b10 < b12 := by
  have a := S.b10_lt L e1 e2
  refine lt_of_mul_lt_mul_right (a := D + (1 - A)) ?_ (add_pos S.D0 S.C0).le
  subst e1
  linarith [mul_lt_mul_of_pos_left a (by linarith [S.D0] : 0 < 1 + D), mul_pos (mul_pos S.A0 S.A0) S.D0]

private theorem b12_pos (e1 : b12 = A - D * b10) (e2 : b10 * (1 - u) + h * b12 = 1 - s) : 0 < b12 := by
  rcases le_or_gt b10 0 with c | c
  · linarith [mul_nonneg S.D0.le (neg_nonneg.2 c), S.A0]
  · exact c.trans (S.b10_lt_b12 L e1 e2)

private theorem h_lt_z : h < z := by
  have p := add_pos S.D0 S.C0
  refine lt_of_mul_lt_mul_right (a := D + (1 - A)) ?_ p.le
  have L0 := sub_pos.2 S.z1
  linarith [L.four, mul_pos S.A0 L0, mul_pos (mul_pos S.A0 S.A0) (mul_pos S.z0 L0), mul_pos S.A0 (mul_pos S.s0 S.D0), S.AD, mul_le_mul_of_nonneg_left S.zE S.D0.le, mul_pos S.z0 (sub_pos.2 S.DE), mul_pos (mul_pos S.D0 S.E0) (mul_pos S.z0 S.K0)]

private theorem u_lt : u < K * z := by linarith [S.uK, mul_pos S.K0 (sub_pos.2 (S.h_lt_z L))]

/-- The second product of the view from `x 0` to `x 4` is positive. -/
private theorem second_height (Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h)) :
    0 < w * (K * z) * (K * z - u) + E * (z * (1 - K)) * (E * (z * (1 - K)) - s) + t * z * (z - h) := by
  have a := sub_pos.2 (S.u_lt L)
  have b := sub_pos.2 (S.h_lt_z L)
  have k := mul_pos S.K0 S.z0
  have e0 := k.trans_le S.k_le_e
  generalize E * (z * (1 - K)) = e at *
  have c1 := mul_pos (mul_pos S.w0 k) a
  have c2 := mul_pos (mul_pos S.t0 S.z0) b
  rcases le_or_gt s e with c | c
  · linarith [mul_nonneg e0.le (sub_nonneg.2 c)]
  · linarith [mul_pos (sub_pos.2 c) (sub_pos.2 c), mul_pos (mul_pos S.w0 a) a, mul_pos (mul_pos S.t0 b) b]

omit L in
/-- **The length `w` is large.** Why: add the hypotheses `Bh` and `H`, and use the view through two piercing points for the order `1`, `0`. -/
private theorem w_large (Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h)) (H : t * h * z ≤ w * (K * z) * (1 - u) + E * (z * (1 - K)) * (1 - s)) : s < w * (1 - u) * z := by
  have Z := sub_pos.2 S.us
  have k0 := mul_pos S.K0 S.z0
  have ke := S.k_le_e
  have P : E * (z * (1 - K)) * (h + (s - u)) ≤ w * (z * (1 - K) * (s - u) - E * (z * (1 - K)) * h) := by
    linarith [mul_le_mul_of_nonneg_right S.P10 (mul_pos S.z0 (sub_pos.2 S.K1)).le]
  generalize E * (z * (1 - K)) = e at *
  have e0 := k0.trans_le ke
  have r1 := div_mul_cancel₀ u S.s0.ne'
  have r0 := div_pos S.u0 S.s0
  generalize u / s = ρ at r1 r0
  have g1 := div_mul_cancel₀ (e * h * (1 + w)) Z.ne'
  generalize e * h * (1 + w) / (s - u) = g at g1
  have eh := mul_pos e0 S.h0
  have b1 : e + g ≤ w * (z * (1 - K)) := by
    refine le_of_mul_le_mul_right (a := s - u) ?_ Z
    linarith
  have b2 : e * h * (1 + w + w * ρ) ≤ g := by
    refine le_of_mul_le_mul_right (a := s - u) ?_ Z
    rw [g1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ eh.le
    have q : s - u ≤ 1 - ρ := by
      have : 0 ≤ (1 - s) * (1 - ρ) := mul_nonneg (sub_pos.2 S.s1).le (by
        refine le_of_lt (pos_of_mul_pos_left (b := s) ?_ S.s0.le); linarith)
      linarith
    have q' : 0 < 1 + w + w * ρ := by linarith [S.w0, mul_pos S.w0 r0]
    linarith [mul_le_mul_of_nonneg_left q q'.le, mul_pos S.w0 (mul_pos r0 r0)]
  have b3 : s - e - w * ρ * (K * z - u) ≤ t * h := by
    refine le_of_mul_le_mul_left (a := s) ?_ S.s0
    linarith [mul_nonneg (mul_pos S.t0 S.h0).le (by linarith [S.sh, S.z1] : 0 ≤ s - (z - h)), congrArg (w * (K * z - u) * ·) r1]
  linarith [mul_le_mul_of_nonneg_left b3 S.h0.le, mul_nonneg (mul_pos S.h0 (mul_pos S.w0 r0)).le (by linarith [S.u0] : 0 ≤ e - K * z + u), mul_nonneg (mul_pos S.h0 S.w0).le (sub_nonneg.2 ke),
    mul_nonneg S.s0.le (sub_nonneg.2 S.sh), mul_nonneg (mul_pos S.w0 S.z0).le (sub_nonneg.2 S.uK), mul_pos S.w0 (mul_pos S.u0 S.u0)]

end Scaled

/-! ## Three polynomials -/

private theorem poly_small {A : ℝ} (h0 : 0 < A) (h1 : A ≤ 13 / 32) : 16 * A ^ 2 * ((5 + 4 * (1 - A)) * (A + (1 + A) / 2) + 5 * (1 - A) ^ 2 * (1 + A)) < 15 * (5 * (1 - A) * A ^ 2 + 4 * (1 - A) ^ 2) := by
  have c := sub_nonneg.2 h1
  have a := h0.le
  linarith [pow_pos h0 5, mul_nonneg (pow_nonneg a 4) c, mul_nonneg (pow_nonneg a 3) (pow_nonneg c 2), mul_nonneg (pow_nonneg a 2) (pow_nonneg c 3), mul_nonneg a (pow_nonneg c 4), pow_nonneg c 5]

private theorem poly_large {A : ℝ} (h0 : 13 / 32 ≤ A) (h1 : A < 1 / 2) : 3 * (1 - 2 * A) * ((5 + 4 * (1 - A)) * (A + (1 + A) / 2) + 5 * (1 - A) ^ 2 * (1 + A)) < 8 * A * (5 * (1 - A) * A ^ 2 + 4 * (1 - A) ^ 2) := by
  have a := sub_nonneg.2 h0
  have c := sub_pos.2 h1
  linarith [pow_nonneg a 4, mul_nonneg (pow_nonneg a 3) c.le, mul_nonneg (pow_nonneg a 2) (pow_nonneg c.le 2), mul_nonneg a (pow_nonneg c.le 3), pow_pos c 4]

/-- **The last contradiction.** Why: the inequality `H` is linear in `M`, and it becomes weaker if `B` is replaced by `D`, then `D` by `A`. What is left are two polynomials in `A`. -/
private theorem last {A B D M κ : ℝ} (A0 : 0 < A) (AD : A ≤ D) (B0 : 0 < B) (BD : B ≤ D) (DC : D < 1 - A) (M0 : 0 < M) (M5 : 5 * M ≤ 1) (hκ : 2 * κ ≤ 1 + A) (hb : 15 * M ≤ 16 * A ^ 2) (hc : 8 * (M * A) ≤ 3 * (1 - 2 * A))
    (H : (5 + 4 * (1 - A)) * (B * ((1 - A) - M * (D + κ))) + 5 * (1 - A) ^ 2 * (1 + B) * (D - A) < 5 * (1 - A) ^ 2 * B * (1 + B) * (1 + M)) : False := by
  have D0 := A0.trans_le AD
  have C0 : 0 < 1 - A := D0.trans DC
  have A2 : A < 1 / 2 := by linarith
  have DA := sub_nonneg.2 AD
  have c2 := pow_pos C0 2
  have s1 : (5 + 4 * (1 - A)) * (D * ((1 - A) - M * (D + κ))) + 5 * (1 - A) ^ 2 * (1 + D) * (D - A) < 5 * (1 - A) ^ 2 * (1 + B) * (1 + M) * D := by
    refine lt_of_mul_lt_mul_left (a := B) ?_ B0.le
    linarith [mul_lt_mul_of_pos_left H D0, mul_nonneg (mul_nonneg c2.le DA) (sub_nonneg.2 BD)]
  have s2 : 5 * (1 - A) ^ 2 * (1 + B) * (1 + M) * D ≤ 5 * (1 - A) ^ 2 * (1 + D) * (1 + M) * D := by
    linarith [mul_nonneg (mul_nonneg c2.le (sub_nonneg.2 BD)) (mul_pos (by linarith : 0 < 1 + M) D0).le]
  have s3 : M * D * (5 + 4 * (1 - A) + 5 * (1 - A) ^ 2) ≤ 5 * (1 - A) ^ 2 := by
    have p : 0 < 5 + 4 * (1 - A) + 5 * (1 - A) ^ 2 := by linarith
    have m : M * D ≤ (1 - A) / 5 := by linarith [mul_nonneg D0.le (sub_nonneg.2 M5)]
    have k : 5 + 4 * (1 - A) + 5 * (1 - A) ^ 2 ≤ 25 * (1 - A) := by linarith [mul_nonneg A0.le (sub_pos.2 A2).le]
    linarith [mul_le_mul_of_nonneg_right m p.le, mul_le_mul_of_nonneg_left k C0.le]
  have c4 : 0 < 5 + 4 * (1 - A) := by linarith
  have MD := mul_pos M0 D0
  have s4 : 5 * (1 - A) * A ^ 2 + 4 * (1 - A) ^ 2 < M * ((5 + 4 * (1 - A)) * (A + (1 + A) / 2) + 5 * (1 - A) ^ 2 * (1 + A)) := by
    refine lt_of_mul_lt_mul_left (a := D) ?_ D0.le
    linarith [mul_le_mul_of_nonneg_right s3 DA, mul_nonneg (mul_pos c4 MD).le (sub_nonneg.2 hκ)]
  have P : 0 < (5 + 4 * (1 - A)) * (A + (1 + A) / 2) + 5 * (1 - A) ^ 2 * (1 + A) := by positivity
  rcases le_total A (13 / 32) with a | a
  · linarith [poly_small A0 a, mul_le_mul_of_nonneg_right hb P.le]
  · linarith [poly_large a A2, mul_le_mul_of_nonneg_right hc P.le, mul_lt_mul_of_pos_left s4 A0]

namespace Scaled

variable {A B D E K y z s h u w t b01 b02 M κ : ℝ} (S : Scaled A B D E K y z s h u w t)
include S

/-- **The first product of the view from `x 0` to `x 5` is positive.** -/
private theorem first_height : 0 < s * (E * (z * (1 - K))) - w * u * (1 - K * z) - t * h * (1 - z) := by
  obtain ⟨n, e, n0, -, hw⟩ := S.exists_n
  have E1 : 0 < 1 + E := by linarith [S.E0]
  have Y := mul_pos S.z0 (sub_pos.2 S.K1)
  have p0 : 0 < 1 - K * z := by linarith [mul_pos S.K0 (sub_pos.2 S.z1), S.K1]
  have e0 := mul_pos S.E0 Y
  have zE := S.zE
  have k1 : K * (1 - K * z + E * (z * (1 - K))) ≤ E * (z * (1 - K)) * (1 + E) := by
    linarith [mul_nonneg S.K0.le (sub_nonneg.2 S.zE), mul_nonneg (mul_pos Y E1).le (sub_nonneg.2 S.KE), mul_nonneg e0.le (sub_nonneg.2 S.K_le_E), mul_pos Y (mul_pos S.K0 S.E0), mul_nonneg Y.le (sub_nonneg.2 S.KE)]
  have k2 : n * K * (1 - K * z + E * (z * (1 - K))) < (1 - A) * (E * (z * (1 - K))) := by
    refine lt_of_mul_lt_mul_right (a := 1 + E) ?_ E1.le
    have q := mul_pos S.K0 (add_pos p0 e0)
    linarith [mul_le_mul_of_nonneg_left k1 S.C0.le, congrArg (· * (K * (1 - K * z + E * (z * (1 - K))))) e, mul_pos (mul_pos S.D0 S.E0) q]
  generalize E * (z * (1 - K)) = ε at *
  have k3 : n * u * (1 - K * z + ε) < h * ((1 - A) * ε) := by
    linarith [mul_le_mul_of_nonneg_left S.uK (mul_pos n0 (add_pos p0 e0)).le, mul_lt_mul_of_pos_left k2 S.h0]
  have k4 : A * (n * u * (1 - K * z) + h * (1 - z) * D) < D * ε * (h - n * u) := by
    linarith [mul_lt_mul_of_pos_left k3 S.D0, mul_nonneg (mul_pos (mul_pos n0 S.u0) p0).le (sub_nonneg.2 S.AD), mul_nonneg (mul_pos (mul_pos S.A0 S.h0) S.D0).le (sub_nonneg.2 zE)]
  have k5 : t * (h - n * u) ≤ s * A := by linarith [S.S0, mul_le_mul_of_nonneg_right hw S.u0.le]
  have k6 : D * A * (w * u * (1 - K * z) + t * h * (1 - z)) < D * A * (s * ε) := by
    linarith [mul_lt_mul_of_pos_left k4 S.t0, mul_le_mul_of_nonneg_left k5 (mul_pos S.D0 e0).le, mul_le_mul_of_nonneg_right hw (mul_pos S.A0 (mul_pos S.u0 p0)).le]
  linarith [lt_of_mul_lt_mul_left k6 (mul_pos S.D0 S.A0).le]

/-! ### After the test from `x 0` to `x 4` -/

private theorem r0 : 0 < 1 - u := by linarith [S.us, S.s1]

/-- A bound for the length of the edge `0`. -/
private theorem wD_le : w * D ≤ s * (1 - A) - D * (1 - s) := by
  have Z := sub_pos.2 S.us
  refine le_of_mul_le_mul_right (a := h + (s - u)) ?_ (add_pos S.h0 Z)
  linarith [S.P01, mul_nonneg (add_pos S.C0 S.D0).le (by linarith [mul_nonneg S.s0.le (sub_nonneg.2 S.sh), mul_pos (sub_pos.2 S.s1) S.u0] : 0 ≤ s * h - (1 - s) * (s - u))]

variable (W : s < w * (1 - u) * z)
include W

private theorem wr_gt : s < w * (1 - u) := by linarith [mul_pos (mul_pos S.w0 (S.r0)) (sub_pos.2 S.z1)]

private theorem c17 : D * (s + h * z) < z * (1 - A) * (s - u) := by
  have a : D * w * (1 - u) ≤ (1 - A) * (s - u) - D * h := by linarith [S.P01, mul_nonneg (mul_pos S.D0 S.w0).le (sub_nonneg.2 S.sh)]
  linarith [mul_le_mul_of_nonneg_left a S.z0.le, mul_lt_mul_of_pos_left W S.D0]

private theorem D_lt : D < 1 - A := by
  refine lt_of_mul_lt_mul_right (a := s) ?_ S.s0.le
  linarith [S.c17 W, mul_pos S.D0 (mul_pos S.h0 S.z0), mul_pos (mul_pos S.z0 S.C0) S.u0, mul_pos (mul_pos S.C0 S.s0) (sub_pos.2 S.z1)]

private theorem Dh_lt_r : D * h < (1 - u) * ((1 - A) - D) := by
  have d := sub_pos.2 (S.D_lt W)
  rcases le_or_gt s (1 - u) with c | c
  · have a : D * s + D * h < (1 - A) * s := by
      refine lt_of_mul_lt_mul_left (a := z) ?_ S.z0.le
      linarith [S.c17 W, mul_pos (mul_pos S.z0 S.C0) S.u0, mul_pos (mul_pos S.D0 S.s0) (sub_pos.2 S.z1)]
    linarith [mul_nonneg d.le (sub_nonneg.2 c)]
  · have a : D * w * (1 - u) ≤ (1 - A) * (s - u) - D * h := by linarith [S.P01, mul_nonneg (mul_pos S.D0 S.w0).le (sub_nonneg.2 S.sh)]
    linarith [mul_pos S.D0 (sub_pos.2 (c.trans (S.wr_gt W))), mul_pos S.C0 (sub_pos.2 S.s1)]

variable (H : w * (1 - u) * b02 ≤ t * h) (Kb : K ≤ b02) (ub : u ≤ b02 * h)
include H ub

omit W in
private theorem wru_le : w * (1 - u) * u ≤ t * h * h := by
  linarith [mul_le_mul_of_nonneg_left ub (mul_pos S.w0 (S.r0)).le, mul_le_mul_of_nonneg_right H S.h0.le]

omit W in
private theorem thr_le : t * h * ((1 - u) - D * h) ≤ s * A * (1 - u) := by
  linarith [mul_le_mul_of_nonneg_right S.S0 (S.r0).le, mul_le_mul_of_nonneg_left (S.wru_le H ub) S.D0.le]

private theorem th_AD : t * h * (A + D) < s * A := by
  refine lt_of_mul_lt_mul_right (a := 1 - u) ?_ (S.r0).le
  linarith [S.thr_le H ub, mul_lt_mul_of_pos_left (S.Dh_lt_r W) (mul_pos S.t0 S.h0)]

private theorem two_th : 2 * (t * h) < s := by
  refine lt_of_mul_lt_mul_right (a := A) ?_ S.A0.le
  linarith [S.th_AD W H ub, mul_nonneg (mul_pos S.t0 S.h0).le (sub_nonneg.2 S.AD)]

private theorem two_b (b0 : 0 < b02) : 2 * b02 < 1 := by
  refine lt_of_mul_lt_mul_right (a := s) ?_ S.s0.le
  linarith [S.two_th W H ub, mul_pos b0 (sub_pos.2 (S.wr_gt W))]

/-- **The product with the normal is positive** for the view from `x 2` to `x 3`. -/
private theorem guard (L : Low A D z s h w) (b0 : 0 < b02) (e : b01 * s = u - b02 * h) : 0 < D * y + b01 * (1 - A * y) - b02 * (B * y) := by
  refine pos_of_mul_pos_left (b := s) ?_ S.s0.le
  have a : (1 - A * y) * h ≤ y * (A * s) := by linarith [mul_le_mul_of_nonneg_right S.x_le S.h0.le, mul_le_mul_of_nonneg_left L.ten S.y0.le]
  have ys := mul_pos S.y0 S.s0
  linarith [congrArg (· * (1 - A * y)) e, mul_le_mul_of_nonneg_left a b0.le, mul_pos (mul_pos ys (add_pos S.A0 S.B0)) (sub_pos.2 (S.two_b W H ub b0)), mul_nonneg ys.le (sub_nonneg.2 S.AD), mul_nonneg ys.le (sub_nonneg.2 S.BD), mul_pos S.x0 S.u0]

/-- **The second product of the view from `x 1` to `x 5` is positive.** -/
private theorem other_second : 0 < w * (1 - u) * ((1 - u) - D * y) + (1 - s) * ((1 - s) - A * y) - t * h * (y - h) := by
  have v := sub_pos.2 S.s1
  linarith [S.wru_le H ub, S.wr_gt W, mul_le_mul_of_nonneg_left S.S0 S.y0.le, mul_le_mul_of_nonneg_left (S.wD_le) S.y0.le, mul_pos v v, mul_nonneg (mul_pos S.y0 v).le (sub_nonneg.2 S.AD), mul_pos S.s0 (sub_pos.2 S.y1)]

/-- **The first product of the view from `x 1` to `x 5` is positive**, if the product of the normal at `x 2` with the edge `0` is not negative (`G`). -/
private theorem other_first (L : Low A D z s h w) (b0 : 0 < b02) (Kb : K ≤ b02) (Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h))
    (G : B * (E * (z * (1 - K))) ≤ (1 - z) * ((1 - A) + B)) : 0 < w * (1 - u) * (D * y) - (1 - s) * (1 - A * y) - t * h * (B * y) := by
  by_contra! F
  have L0 := sub_pos.2 S.z1
  have C0 := S.C0
  have Dc := S.D_lt W
  have r0 := S.r0
  have v := sub_pos.2 S.s1
  have hz := sub_pos.2 (S.h_lt_z L)
  have A2 : A < 1 / 2 := by linarith [S.AD]
  have u2 : 2 * u < h := by linarith [S.uK, mul_nonneg S.h0.le (sub_nonneg.2 Kb), mul_pos S.h0 (sub_pos.2 (S.two_b W H ub b0))]
  have hA : h * (1 + A) ≤ A := by
    have a1 : h ≤ A * (1 - s * A) := by linarith [L.four, S.h_le, mul_pos S.A0 L0, mul_pos (mul_pos S.A0 S.A0) (mul_pos S.z0 L0), mul_nonneg (mul_pos S.A0 S.s0).le (sub_nonneg.2 S.AD)]
    refine le_of_mul_le_mul_right (a := 1 - A) ?_ C0
    linarith [mul_nonneg (mul_pos S.A0 S.A0).le (sub_nonneg.2 S.sh)]
  have sA : 1 ≤ s * (1 + A) := by linarith [mul_nonneg (sub_nonneg.2 S.sh) (by linarith [S.A0] : 0 ≤ 1 + A)]
  have h3 : 3 * h < 1 := by
    refine lt_of_mul_lt_mul_right (a := 1 + A) ?_ (by linarith [S.A0])
    linarith
  have Ms := div_mul_cancel₀ (w * u) S.s0.ne'
  have M0 := div_pos (mul_pos S.w0 S.u0) S.s0
  generalize w * u / s = M at Ms M0
  have m1 : 2 * (1 - u) * M < h := by
    refine lt_of_mul_lt_mul_right (a := s) ?_ S.s0.le
    linarith [congrArg (2 * (1 - u) * ·) Ms, S.wru_le H ub, mul_lt_mul_of_pos_right (S.two_th W H ub) S.h0]
  have u6 : 6 * u < 1 := by linarith
  have M5 : 5 * M < 1 := by linarith [mul_pos M0 (sub_pos.2 u6)]
  have m2 : 15 * M ≤ 16 * A ^ 2 := by
    have q : 0 < (1 - u) - D * h := by linarith [S.Dh_lt_r W, mul_pos r0 (add_pos S.A0 S.D0)]
    have a1 : M * ((1 - u) - D * h) ≤ h * A := by
      refine le_of_mul_le_mul_right (a := s * (1 - u)) ?_ (mul_pos S.s0 r0)
      linarith [congrArg ((1 - u) * ((1 - u) - D * h) * ·) Ms, mul_le_mul_of_nonneg_right (S.wru_le H ub) q.le, mul_le_mul_of_nonneg_right (S.thr_le H ub) S.h0.le]
    have a2 : M * (1 + A * (1 / 2 - D)) ≤ A ^ 2 := by
      refine le_of_mul_le_mul_right (a := h) ?_ S.h0
      linarith [mul_le_mul_of_nonneg_left a1 S.A0.le, mul_le_mul_of_nonneg_left hA M0.le, mul_pos (mul_pos M0 S.A0) (sub_pos.2 u2)]
    linarith [mul_nonneg M0.le (sq_nonneg (A - 1 / 4)), mul_pos (mul_pos M0 S.A0) (sub_pos.2 Dc)]
  have m3 : 8 * (M * A) < 3 * (1 - 2 * A) := by
    have a1 : D * M ≤ (1 - A) * u := by
      refine le_of_mul_le_mul_right (a := s) ?_ S.s0
      linarith [congrArg (D * ·) Ms, mul_le_mul_of_nonneg_right (S.wD_le) S.u0.le, mul_pos (mul_pos S.D0 v) S.u0]
    have DM := mul_pos S.D0 M0
    have a2 : 8 * (z * (D * M)) < 3 * (s * (z * (1 - A) - D)) := by
      linarith [S.c17 W, mul_le_mul_of_nonneg_left a1 S.z0.le, mul_lt_mul_of_pos_left m1 (mul_pos S.D0 S.z0), mul_pos (mul_pos DM S.z0) (sub_pos.2 u6)]
    have a3 : 0 < z * (1 - A) - D := by
      refine pos_of_mul_pos_right (a := s) ?_ S.s0.le
      linarith [mul_pos S.z0 DM]
    have a4 : 8 * (D * M) < 3 * ((1 - A) - D) := by
      refine lt_of_mul_lt_mul_left (a := z) ?_ S.z0.le
      linarith [mul_pos v a3, mul_pos S.D0 L0]
    linarith [mul_nonneg M0.le (sub_nonneg.2 S.AD), S.AD]
  -- the bound from the failure of the first product
  have H20 : w * (1 - u) ≤ z - s * D + B * (s + w * u) := by
    refine le_of_mul_le_mul_right (a := D * y) ?_ (mul_pos S.D0 S.y0)
    have a0 : 0 < z - s * D := by
      have := pos_of_mul_pos_right ((mul_pos S.h0 (add_pos S.D0 C0)).trans_le L.four) S.A0.le
      linarith [mul_pos S.A0 (mul_pos S.z0 L0)]
    have a1 : (1 - s) * (1 - A * y) ≤ y * (A * (z - s * D)) := by
      linarith [mul_le_mul_of_nonneg_right S.sh S.x0.le, mul_le_mul_of_nonneg_left S.x_le S.h0.le, mul_le_mul_of_nonneg_left L.four S.y0.le, mul_pos (mul_pos S.y0 (mul_pos S.A0 S.A0)) (mul_pos S.z0 L0)]
    have By := mul_pos S.B0 S.y0
    linarith [mul_nonneg (mul_pos S.y0 a0).le (sub_nonneg.2 S.AD), mul_le_mul_of_nonneg_left S.S0 By.le, mul_nonneg (mul_pos By S.s0).le (sub_nonneg.2 S.AD)]
  have H21 : A * (1 + A * z) * (1 - z) ≤ (1 - A) * (s * A - (1 - s)) := by
    linarith [L.four, S.h_le, S.sh, mul_nonneg (mul_pos S.A0 S.s0).le (sub_nonneg.2 S.AD)]
  have H22 : (5 + 4 * (1 - A)) * (1 - z) + 5 * (1 - A) * s * (D - A) < 5 * (1 - A) * B * (s + w * u) := by
    have σz := div_mul_cancel₀ s S.z0.ne'
    generalize s / z = σ at σz
    have a1 : σ < w * (1 - u) := by
      refine lt_of_mul_lt_mul_right (a := z) ?_ S.z0.le
      rw [σz]; exact W
    have σ0 : 0 < σ := pos_of_mul_pos_left (by rw [σz]; exact S.s0) S.z0.le
    have a2 : s ≤ σ := by linarith [mul_pos σ0 L0]
    have A3 := pow_pos S.A0 3
    have aa : A ^ 2 < A / 2 := by linarith [mul_pos S.A0 (sub_pos.2 A2)]
    have a3 : A ^ 2 ≤ (1 - A) * s := by
      refine le_of_mul_le_mul_right (a := 1 + A) ?_ (by linarith [S.A0])
      linarith [mul_le_mul_of_nonneg_left sA C0.le, mul_pos S.A0 (sub_pos.2 aa)]
    have a4 : 4 * (1 - A) ≤ 5 * ((1 - A) * σ + A ^ 2 * z) := by
      have b1 : (1 - A) * s + A ^ 2 ≤ (1 - A) * σ + A ^ 2 * z := by
        linarith [mul_nonneg (by linarith [mul_le_mul_of_nonneg_left a2 C0.le] : 0 ≤ (1 - A) * σ - A ^ 2) L0.le, congrArg ((1 - A) * ·) σz]
      have b2 : 4 * (1 - A) ≤ 5 * ((1 - A) * s + A ^ 2) := by
        refine le_of_mul_le_mul_right (a := 1 + A) ?_ (by linarith [S.A0])
        linarith [mul_le_mul_of_nonneg_left sA C0.le, sq_nonneg (A - 5 / 18)]
      linarith
    linarith [mul_lt_mul_of_pos_left a1 C0, mul_le_mul_of_nonneg_left H20 C0.le, mul_le_mul_of_nonneg_right a4 L0.le, congrArg ((1 - A) * ·) σz]
  have κs := div_mul_cancel₀ (K * z) S.s0.ne'
  have κ0 := div_pos (mul_pos S.K0 S.z0) S.s0
  generalize K * z / s = κ at κs κ0
  have hκ : 2 * κ ≤ 1 + A := by
    have a1 : 2 * (K * z) ≤ 1 := by linarith [mul_pos S.K0 L0, S.two_b W H ub b0]
    linarith [mul_le_mul_of_nonneg_left sA κ0.le, mul_nonneg (sub_nonneg.2 a1) (by linarith [S.A0] : 0 ≤ 1 + A), congrArg (· * (1 + A)) κs]
  have H23 : B * s * ((1 - A) - M * (D + κ)) ≤ (1 - A) * (1 + B) * (1 - z) := by
    have q := add_pos S.A0 (mul_pos S.D0 M0)
    have a1 : s - M * (K * z) - (A + D * M) * (s - (1 - z)) ≤ E * (z * (1 - K)) := by
      refine le_of_mul_le_mul_left (a := s) ?_ S.s0
      linarith [mul_le_mul_of_nonneg_right S.S0 hz.le, congrArg (D * (z - h) * ·) Ms, congrArg (K * z * ·) Ms, mul_pos (mul_pos S.w0 S.u0) S.u0, mul_nonneg (mul_pos S.s0 q).le (sub_nonneg.2 S.sh)]
    linarith [mul_le_mul_of_nonneg_left a1 S.B0.le, congrArg (B * M * ·) κs, mul_pos S.B0 (mul_pos (mul_pos S.D0 M0) L0)]
  refine last S.A0 S.AD S.B0 S.BD Dc M0 M5.le hκ m2 m3.le ?_
  refine lt_of_mul_lt_mul_right (a := s) ?_ S.s0.le
  have B1 : 0 < 1 + B := by linarith [S.B0]
  linarith [mul_lt_mul_of_pos_left H22 (mul_pos C0 B1), mul_le_mul_of_nonneg_left H23 (by linarith : 0 ≤ 5 + 4 * (1 - A)), congrArg (5 * (1 - A) ^ 2 * B * (1 + B) * ·) Ms]

end Scaled

/-- An instance of the hypotheses in `Scaled`. -/
private theorem scaled_example : Scaled (291 / 1000) (2 / 125) (309 / 1000) (22 / 25) (19 / 100) (125 / 127) (121 / 125) (913 / 1000) (117 / 1000) (11 / 1000) (142 / 125) (2149 / 1000) := by
  constructor <;> norm_num

/-- An instance of the hypotheses of `Scaled.low`, `Scaled.w_large` and `Scaled.other_first`, with `b02 = 103 / 500`. -/
example : (0 : ℝ) < 142 / 125 * (1 - 11 / 1000) * (309 / 1000 * (125 / 127)) - (1 - 913 / 1000) * (1 - 291 / 1000 * (125 / 127)) - 2149 / 1000 * (117 / 1000) * (2 / 125 * (125 / 127)) := by
  have S := scaled_example
  have Bh : (913 / 1000 : ℝ) * (913 / 1000 - 22 / 25 * (121 / 125 * (1 - 19 / 100))) ≤ 142 / 125 * (11 / 1000) * (19 / 100 * (121 / 125) - 11 / 1000) + 2149 / 1000 * (117 / 1000) * (121 / 125 - 117 / 1000) := by norm_num
  exact S.other_first (S.w_large Bh (by norm_num)) (b02 := 103 / 500) (by norm_num) (by norm_num) (S.low Bh) (by norm_num) (by norm_num) Bh (by norm_num)

/-! ## From the coordinates to the scaled numbers -/

/-- The scaled numbers exist. The coordinates of the lower vertices are `(d, x, y)`, `(p, e, z)`, `(r, s, h)`. -/
private theorem exists_scaled {d x y p e z r s h w t : ℝ} (d0 : 0 < d) (y0 : 0 < y) (e0 : 0 < e) (z0 : 0 < z) (h0 : 0 < h) (x1 : x < 1) (y1 : y < 1) (p1 : p < 1) (z1 : z < 1) (r1 : r < 1) (s1 : s < 1)
    (a1 : 1 ≤ d + x) (a2 : 1 ≤ d + y) (a3 : 1 ≤ e + p) (a4 : 1 ≤ e + z) (a5 : 1 ≤ h + s) (X : 1 < x + y) (Y : 1 < p + z) (Z : 1 < r + s) (w0 : 0 < w) (t0 : 0 < t)
    (P02 : w * d * (e + (p + z - 1)) ≤ t * ((x + y - 1) * (p + z - 1) - d * e)) (P12 : e * (d + (x + y - 1)) ≤ t * ((p + z - 1) * (x + y - 1) - e * d))
    (P10 : e * (h + (s + r - 1)) ≤ w * ((z + p - 1) * (s + r - 1) - e * h)) (P01 : w * d * (h + (r + s - 1)) ≤ (y + x - 1) * (r + s - 1) - d * h)
    (uz : (1 - r) * z ≤ h * (1 - p)) (S0 : t * y * h - w * d * (1 - r) - (1 - x) * s ≤ 0) :
    ∃ A B D E K, Scaled A B D E K y z s h (1 - r) w t ∧ d = D * y ∧ x = 1 - A * y ∧ 1 - y = B * y ∧ p = 1 - K * z ∧ e = E * (z * (1 - K)) := by
  obtain ⟨A, hA⟩ : ∃ A, x = 1 - A * y := ⟨(1 - x) / y, by rw [div_mul_cancel₀ _ y0.ne']; ring⟩
  obtain ⟨B, hB⟩ : ∃ B, 1 - y = B * y := ⟨(1 - y) / y, by rw [div_mul_cancel₀ _ y0.ne']⟩
  obtain ⟨D, hD⟩ : ∃ D, d = D * y := ⟨d / y, by rw [div_mul_cancel₀ _ y0.ne']⟩
  obtain ⟨K, hK⟩ : ∃ K, p = 1 - K * z := ⟨(1 - p) / z, by rw [div_mul_cancel₀ _ z0.ne']; ring⟩
  subst hA hD hK
  have Y0 : 0 < z * (1 - K) := by linarith
  obtain ⟨E, hE⟩ : ∃ E, e = E * (z * (1 - K)) := ⟨e / (z * (1 - K)), by rw [div_mul_cancel₀ _ Y0.ne']⟩
  subst hE
  have D0 : 0 < D := pos_of_mul_pos_left d0 y0.le
  have E0 : 0 < E := pos_of_mul_pos_left e0 Y0.le
  have yY := mul_pos y0 Y0
  have Z0 : 0 < r + s - 1 := by linarith
  have A1 : 0 < 1 - A := by
    refine pos_of_mul_pos_left (b := y) ?_ y0.le; linarith
  have de : D * E < 1 - A := by
    have := pos_of_mul_pos_right ((mul_pos (mul_pos w0 d0) (add_pos e0 (by linarith : 0 < 1 - K * z + z - 1))).trans_le P02) t0.le
    refine lt_of_mul_lt_mul_right (a := y * (z * (1 - K))) ?_ yY.le
    linarith
  have he : h * E < s - (1 - r) := by
    have := pos_of_mul_pos_right ((mul_pos e0 (add_pos h0 (by linarith : 0 < s + r - 1))).trans_le P10) w0.le
    refine lt_of_mul_lt_mul_right (a := z * (1 - K)) ?_ Y0.le
    linarith
  refine ⟨A, B, D, E, K, ⟨?_, by linarith, ?_, ?_, ?_, E0, ?_, ?_, y0, by linarith, z0, z1, by linarith, s1, by linarith, by linarith, ?_, by linarith, w0, t0, de, he, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, hB, rfl, rfl⟩
  · exact pos_of_mul_pos_left (b := y) (by linarith) y0.le
  · exact le_of_mul_le_mul_right (by linarith) y0
  · exact pos_of_mul_pos_left (b := y) (by linarith) y0.le
  · exact le_of_mul_le_mul_right (by linarith) y0
  · exact pos_of_mul_pos_left (b := z) (by linarith) z0.le
  · exact le_of_mul_le_mul_right (by linarith) z0
  · exact le_of_mul_le_mul_right (by linarith) z0
  · exact le_of_mul_le_mul_right (by linarith) yY
  · exact le_of_mul_le_mul_right (by linarith) yY
  · exact le_of_mul_le_mul_right (by linarith) Y0
  · exact le_of_mul_le_mul_right (by linarith) y0
  · exact le_of_mul_le_mul_right (by linarith) y0

variable {q b : Fin 3 → Fin 3 → ℝ} {W : Fin 3 → ℝ}

private theorem rise_smul (c : ℝ) (i j k : Fin 3) : rise q (fun l => c * W l) i j k = c * rise q W i j k := by unfold rise; ring
private theorem drop_smul (c : ℝ) (i j k : Fin 3) : drop q (fun l => c * W l) i j k = c * drop q W i j k := by unfold drop; ring

/-- The facts do not change if all lengths are multiplied by the same number. -/
private theorem scale (L : Letters q b W) {c : ℝ} (hc : 0 < c) : Letters q b fun l => c * W l where
  length i := mul_pos hc (L.length i)
  pos := L.pos
  below := L.below
  normal := L.normal
  row := L.row
  altitude := L.altitude
  excess := L.excess
  piercing i j k hij hjk hik := by linarith [mul_le_mul_of_nonneg_left (L.piercing i j k hij hjk hik) hc.le]
  edge i j k hij hjk hik l l0 l1 h1 h2 := L.edge i j k hij hjk hik l l0 l1 h1 (lt_of_mul_lt_mul_left (by linarith) hc.le)
  view i j k hij hjk hik h1 h2 := by
    rw [rise_smul] at h2
    rw [drop_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (L.view i j k hij hjk hik h1 (pos_of_mul_pos_right h2 hc.le))

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- The facts that need only the first product. -/
private theorem first_facts (L : Letters q b W) (b0 : b i j ≤ 0) : 0 < b i k ∧ 1 - q j i ≤ b i k * q j k ∧ 1 - q k i ≤ b i k * q k k ∧ q j j * q k k < q j k * q k j ∧ (1 - q k i) * q j k ≤ q k k * (1 - q j i) := by
  have r1 := L.row i j k hij hjk hik
  have r2 := L.row i k j hik hjk.symm hij
  have m1 := mul_nonneg (L.pos j j).le (neg_nonneg.2 b0)
  have m2 := mul_nonneg (L.pos k j).le (neg_nonneg.2 b0)
  have p := L.below j i hij.symm
  have r := L.below k i hik.symm
  have Y := L.excess j i k hij.symm hik hjk
  have Z := L.excess k i j hik.symm hij hjk.symm
  have P := L.piercing j k i hjk hik.symm hij.symm
  have eh : q j j * q k k < q j k * q k j := by
    have a := pos_of_mul_pos_right ((mul_pos (mul_pos (L.length j) (L.pos j j)) (add_pos (L.pos k k) (by linarith : 0 < q k j + q k i - 1))).trans_le P) (L.length i).le
    linarith [mul_lt_mul (by linarith : q j k + q j i - 1 < q j k) (by linarith : q k j + q k i - 1 ≤ q k j) (by linarith) (L.pos j k).le]
  refine ⟨pos_of_mul_pos_left (b := q j k) (by linarith) (L.pos j k).le, by linarith, by linarith, eh, ?_⟩
  linarith [mul_nonneg (neg_nonneg.2 b0) (sub_pos.2 eh).le, congrArg (· * q k k) r1, congrArg (· * q j k) r2]

/-- **The view from `x i` to `x (3 + k)`**, if the edge `j` has the length 1. The second part is for a second product that is not positive. -/
private theorem of_unit (L : Letters q b W) (hW : W j = 1) (b0 : b i j ≤ 0) (S0 : rise q W i k j ≤ 0) :
    0 < rise q W k j i ∧ (drop q W k j i ≤ 0 → 0 < q i i + q i j * b i j - (1 - q i k) * b i k ∧ b k i < 0) := by
  obtain ⟨c0, kb, ub, -, uz⟩ := first_facts hij hjk hik L b0
  have R1 := L.row j i k hij.symm hik hjk
  have R2 := L.row j k i hjk hik.symm hij.symm
  have R3 := L.row k i j hik.symm hij hjk.symm
  have R4 := L.row k j i hjk.symm hij.symm hik.symm
  have R5 := L.row i k j hik hjk.symm hij
  have T1 := L.view j k i hjk hik.symm hij.symm
  have T2 := L.edge j k i hjk hik.symm hij.symm
  have T3 := L.view k i j hik.symm hij hjk.symm
  have P02 := L.piercing i j k hij hjk hik
  have P12 := L.piercing j i k hij.symm hik hjk
  have P10 := L.piercing j k i hjk hik.symm hij.symm
  have P01 := L.piercing i k j hik hjk.symm hij
  have n1 := L.normal j i hij.symm
  have n2 := L.normal k j hjk.symm
  have w0 := L.length i
  have t0 := L.length k
  unfold rise drop at *
  rw [hW] at *
  obtain ⟨A, B, D, E, K, S, hd, hx, hy, hp, he⟩ := exists_scaled (w := W i) (t := W k) (L.pos i i) (L.pos i k) (L.pos j j) (L.pos j k) (L.pos k k) (L.below i j hij) (L.below i k hik) (L.below j i hij.symm) (L.below j k hjk) (L.below k i hik.symm)
    (L.below k j hjk.symm) (L.altitude i j hij) (L.altitude i k hik) (L.altitude j i hij.symm) (L.altitude j k hjk) (L.altitude k j hjk.symm) (L.excess i j k hij hjk hik) (L.excess j i k hij.symm hik hjk) (L.excess k i j hik.symm hij hjk.symm) w0 t0
    P02 (by linarith) (by linarith) (by linarith) uz (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, q k i = 1 - u := ⟨1 - q k i, by ring⟩
  simp only [hy, hd, hx, hp, he, hu, sub_sub_cancel] at R1 R2 R3 R4 R5 T1 T2 T3 S S0 uz kb ub ⊢
  clear P02 P12 P10 P01 hy hd hx hp he hu
  have y0 := S.y0
  have z0 := S.z0
  generalize q i k = y at *
  generalize q j k = z at *
  generalize q k j = s at *
  generalize q k k = h at *
  generalize W i = w at *
  generalize W k = t at *
  have e1 : b j k = A - D * b j i := by
    refine mul_left_cancel₀ y0.ne' ?_
    linarith
  have e2 : b j i * (1 - u) + h * b j k = 1 - s := by linarith
  refine ⟨by linarith [S.first_height], fun g => ?_⟩
  have Bh : s * (s - E * (z * (1 - K))) ≤ w * u * (K * z - u) + t * h * (z - h) := by linarith
  have Lo := S.low Bh
  have b1 := S.b10_lt_b12 Lo e1 e2
  have b2 := S.b12_pos Lo e1 e2
  have k0 := mul_pos S.K0 z0
  -- the view from `x i` to `x (3 + j)`
  have H14 : t * h * z ≤ w * (K * z) * (1 - u) + E * (z * (1 - K)) * (1 - s) := by
    by_contra! c
    have g0 : 0 ≤ E * (z * (1 - K)) + z * b j k - K * z * b j i := by
      linarith [mul_pos z0 b2, S.k_le_e, mul_pos k0 (sub_pos.2 n1)]
    linarith [T1 g0 (by linarith), S.second_height Lo Bh]
  have Wl := S.w_large Bh H14
  -- the view close to an edge
  have H15 : w * (1 - u) * b i k ≤ t * h := by
    by_contra! c
    have p := mul_pos S.w0 S.r0
    have b3 : b i k < 1 := L.normal i k hik
    have q0 : t * h / (w * (1 - u)) < b i k := (div_lt_iff₀ p).2 (by linarith)
    obtain ⟨l, l1, l2⟩ := exists_between q0
    have l0 : 0 < l := (div_pos (mul_pos S.t0 S.h0) p).trans l1
    rw [div_lt_iff₀ p] at l1
    refine (T2 l l0 (l2.trans b3).le ?_ (by linarith)).not_gt l2
    rcases le_or_gt (b j i) 0 with m | m
    · linarith [mul_nonneg l0.le (neg_nonneg.2 m)]
    · linarith [mul_pos (sub_pos.2 (l2.trans b3)) m]
  have Kb : K ≤ b i k := le_of_mul_le_mul_right (by linarith) z0
  have ub' : u ≤ b i k * h := by linarith
  have G1 := S.guard Wl H15 ub' Lo c0 (b01 := b i j) (by linarith)
  refine ⟨by linarith, ?_⟩
  by_contra! m
  have G2 : B * (E * (z * (1 - K))) ≤ (1 - z) * ((1 - A) + B) := by
    refine le_of_mul_le_mul_left (a := y) ?_ y0
    have x0 := S.x0
    have pos : 0 < (1 - A * y) * (1 - K * z) - D * y * (E * (z * (1 - K))) := by
      have c1 : 0 < y * (z * (1 - K)) := mul_pos y0 (mul_pos z0 (sub_pos.2 S.K1))
      have x1 : y * (1 - A) < 1 - A * y := by linarith [S.y1]
      have p1 : z * (1 - K) < 1 - K * z := by linarith [S.z1]
      have c2 := mul_pos z0 (sub_pos.2 S.K1)
      linarith [mul_pos c1 (sub_pos.2 S.DE), mul_lt_mul x1 p1.le c2 x0.le]
    linarith [mul_nonneg m pos.le, congrArg (· * (E * (z * (1 - K)))) R3, congrArg (· * (1 - A * y)) R4, congrArg (· * (E * (z * (1 - K)))) S.yB, congrArg (· * (1 - z)) S.yB]
  have F1 := S.other_first Wl H15 ub' Lo c0 Kb Bh G2
  have F2 := S.other_second Wl H15 ub'
  have g0 : 0 ≤ h + (1 - u) * b k i - (1 - s) * b k j := by
    linarith [mul_nonneg S.r0.le m, S.sh, mul_pos (sub_pos.2 S.s1) (sub_pos.2 n2)]
  linarith [T3 g0 (by linarith)]

/-- **The view from `x i` to `x (3 + k)`**, if the first product of the view from `x j` to `x (3 + i)` is not positive. Its first product is positive. If its second product is not positive, then two products with normals have a known sign. -/
private theorem of_not_rise (L : Letters q b W) (b0 : b i j ≤ 0) (S0 : rise q W i k j ≤ 0) :
    0 < rise q W k j i ∧ (drop q W k j i ≤ 0 → 0 < q i i + q i j * b i j - (1 - q i k) * b i k ∧ b k i < 0) := by
  have wj := L.length j
  have c := inv_pos.2 wj
  obtain ⟨a1, a3⟩ := of_unit hij hjk hik (scale L c) (inv_mul_cancel₀ wj.ne') b0 (by rw [rise_smul]; exact mul_nonpos_of_nonneg_of_nonpos c.le S0)
  rw [rise_smul] at a1
  rw [drop_smul] at a3
  exact ⟨pos_of_mul_pos_right a1 c.le, fun h => a3 (mul_nonpos_of_nonneg_of_nonpos c.le h)⟩

/-- **A new order of the edges.** For one of two other orders the product is not positive, and the first product of the view is positive. -/
private theorem reorder (L : Letters q b W) (b0 : b i j ≤ 0) (S0 : rise q W i k j ≤ 0) : (b k i ≤ 0 ∧ 0 < rise q W k j i) ∨ (b k j ≤ 0 ∧ 0 < rise q W k i j) := by
  obtain ⟨A, C⟩ := of_not_rise hij hjk hik L b0 S0
  rcases le_or_gt (drop q W k j i) 0 with B | B
  · exact .inl ⟨(C B).2.le, A⟩
  -- the view from `x i` to `x (3 + k)` has a negative product with the normal
  have g2 : q k k + q k j * b k j - (1 - q k i) * b k i < 0 := by
    by_contra! g
    exact (L.view k j i hjk.symm hij.symm hik.symm g A).not_gt B
  have r := sub_pos.2 (L.below k i hik.symm)
  have x0 := L.pos i j
  have s0 := L.pos k j
  have b1 := L.normal k i hik.symm
  have b2 := L.normal i k hik
  have u : 1 - q k i ≤ q k k := by linarith [L.altitude k i hik.symm]
  have n1 : b k j < 0 := neg_of_mul_neg_right (a := q k j) (by linarith [mul_pos r (sub_pos.2 b1)]) s0.le
  have R := L.row k i j hik.symm hij hjk.symm
  have R' := L.row i k j hik hjk.symm hij
  have y1 := sub_pos.2 (L.below i k hik)
  refine .inr ⟨n1.le, ?_⟩
  by_contra! F
  obtain ⟨A', C'⟩ := of_not_rise hjk.symm hij.symm hik.symm L n1.le F
  rcases le_or_gt (drop q W i j k) 0 with B' | B'
  · linarith [(C' B').1]
  have g0 : q i i + q i j * b i j - (1 - q i k) * b i k < 0 := by
    by_contra! g
    exact (L.view i j k hij hjk hik g A').not_gt B'
  have m1 := mul_pos (sub_pos.2 b2) (add_pos (mul_pos x0 (L.pos k k)) (mul_pos s0 y1))
  have m2 := mul_pos (sub_pos.2 b1) (add_pos (mul_pos x0 r) (mul_pos s0 (L.pos i i)))
  linarith [mul_pos x0 (neg_pos.2 g2), mul_pos s0 (neg_pos.2 g0), congrArg (q k j * ·) R, congrArg (q i j * ·) R']

end Order

end MinimalityExtra.NonpositiveProduct.Reorder

namespace MinimalityExtra.NonpositiveProduct

open Below (prod)

/-- **The order of the edges.** If one of the six products is not positive, then there is an order with such a product for which the view from `x j` to `x (3 + i)` has a positive first product. -/
theorem RightTip.exists_order {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {g : Fin 3 → ℝ³} {W : Fin 3 → ℝ} (R : RightTip x q g W) {i j : Fin 3} (hij : i ≠ j) (b0 : prod x g i j ≤ 0) :
    ∃ i' j' k' : Fin 3, i' ≠ j' ∧ j' ≠ k' ∧ i' ≠ k' ∧ prod x g i' j' ≤ 0 ∧ 0 < rise q W i' k' j' := by
  obtain ⟨k, hjk, hik⟩ : ∃ k, j ≠ k ∧ i ≠ k := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k) i j hij
  rcases le_or_gt (rise q W i k j) 0 with P | P
  · rcases Reorder.reorder hij hjk hik R.letters b0 P with T | T
    exacts [⟨k, i, j, hik.symm, hij, hjk.symm, T⟩, ⟨k, j, i, hjk.symm, hij.symm, hik.symm, T⟩]
  · exact ⟨i, j, k, hij, hjk, hik, b0, P⟩

end MinimalityExtra.NonpositiveProduct
