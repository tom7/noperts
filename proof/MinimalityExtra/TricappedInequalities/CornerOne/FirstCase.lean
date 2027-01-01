module

public import MinimalityExtra.TricappedInequalities.CornerOne.Numbers
public import Mathlib.Tactic.FieldSimp

/-!
# The corner `1` above the cap `5`: the first case

Let `U = 1 + P`, `y = Y - b`, and let the row `ten` be `i X + j (b + z) ≤ E`. With `H = N + b i κ`, `d = c Y - U i b`, `f = U H + d κ`,
    the product of `H` and the
difference is `d ML + f ten + L A + Z z + Y Φ + B`, where `Φ = D (N + b i) - c (s D - b j)`. All terms are not negative if `0 ≤ Φ`. The number `Z` is
    affine
in `i`, because `p j + (p + q) i = M`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

namespace Shape

variable {p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ} (H : Shape p q r s D t a b w x h P J G M c L S N K₀ Fz)
include H

theorem t0 : 0 < t := by linarith [H.ht, H.sp, H.p1]
theorem a0 : 0 < a := by linarith [H.ha, H.sp]
theorem at' : a < t := by linarith [H.ha, H.ht, H.p1]
theorem p0 : 0 < p := H.s0.trans H.sp
theorem w0 : 0 < w := by linarith [H.hw, H.r1]
theorem rs0 : 0 < r * s := mul_pos H.r0 H.s0
theorem b0 : 0 < b := by linarith [H.hb, H.t0, H.rs0]
theorem b1 : b < 1 := by linarith [H.hb, H.ht, mul_pos (sub_pos.2 H.r1) H.s0]
theorem x0 : 0 < x := pos_of_mul_pos_right (H.t0.trans H.lev) H.r0.le
theorem rx : r * x < x := by linarith [mul_pos (sub_pos.2 H.r1) H.x0]
theorem tx : t < x := H.lev.trans H.rx
theorem xD : x < D := by linarith [H.hx, H.q1]
theorem D0 : 0 < D := H.x0.trans H.xD
theorem tq : t < q := by linarith [H.hx, H.D1, H.tx]
theorem q0 : 0 < q := H.t0.trans H.tq
theorem trD : t < r * D := H.lev.trans (mul_lt_mul_of_pos_left H.xD H.r0)
theorem G0 : 0 < G := by linarith [H.hG, H.r0, mul_pos H.q0 H.w0]
theorem tDM : t * D < M := by
  refine lt_of_mul_lt_mul_right (a := G) ?_ H.G0.le
  have h1 : q * b - t * G = r * (q - t) := by rw [H.hb, H.hG, H.hw, H.ht]; ring
  have h2 := mul_pos (mul_pos H.r0 (sub_pos.2 H.tq)) H.D0
  rw [← h1] at h2
  linarith [H.wall]
theorem M0 : 0 < M := (mul_pos H.t0 H.D0).trans H.tDM
theorem c0 : 0 < c := by linarith [H.hc, H.M0, mul_pos H.s0 H.D0]
theorem P0 : 0 < P := by linarith [H.hP, H.hx, H.x0, H.p0]
theorem DP : D < P := by linarith [H.hP, H.tq, H.ht, H.sp]
theorem K0 : 0 < K₀ := by linarith [H.hK, mul_pos H.a0 (add_pos H.p0 H.q0), mul_pos H.p0 H.D0]
theorem N0 : 0 < N := by linarith [H.hN, mul_pos H.a0 H.t0, mul_pos H.s0 H.D0]
theorem cU : c = s * (1 + P) - p := by rw [H.hc, H.hP, H.hM, H.ht]; ring
theorem KM : K₀ + M = p * P := by rw [H.hK, H.hP, H.hM, H.ha, H.ht]; ring
theorem cpU : c ≤ p * (1 + P) := by linarith [H.cU, mul_pos (sub_pos.2 H.sp) (add_pos one_pos H.P0), H.p0]
theorem cp : p < c + p - D := by
  have : t * D + s * D = D := by rw [H.ht]; ring
  linarith [H.hc, H.tDM]
theorem Ms : M ≤ s := by linarith [H.hM, mul_pos H.s0 (sub_pos.2 H.q1), mul_pos H.p0 H.t0]
theorem M_ge : s * (1 - D) - a * t ≤ M := by
  have h := mul_nonneg H.s0.le (sub_pos.2 H.tx).le
  rw [H.hx] at h
  rw [H.hM, H.ha]; linarith

/-- The bracket in the two ends of `Z` at `y = 0`. -/
theorem bracket : -(b * (a * t)) ≤ b * M - (b - D) * (s * r * p) := by
  have h1 := mul_le_mul_of_nonneg_left H.M_ge H.b0.le
  have pr : p * r < 1 := by linarith [mul_pos H.p0 (sub_pos.2 H.r1), H.p1]
  have h2 := mul_pos (mul_pos H.b0 H.s0) (mul_pos (sub_pos.2 pr) (sub_pos.2 H.D1))
  have h3 := mul_pos (mul_pos (mul_pos H.rs0 H.p0) H.D0) (sub_pos.2 H.b1)
  linarith

theorem end1 : 0 ≤ t * p * D * M + p * D * t * (a + s * D) + (1 + P) * a * t * M + c * (b * M - (b - D) * (s * r * p)) := by
  have at0 := mul_pos H.a0 H.t0
  have h1 := mul_le_mul_of_nonneg_left H.bracket H.c0.le
  have h2 := mul_pos (mul_pos H.c0 at0) (sub_pos.2 H.b1)
  have h3 : 0 ≤ a * t * (p * D + (1 + P) * M - c) := by
    refine mul_nonneg at0.le ?_
    linarith [H.hc, mul_pos H.P0 H.M0, mul_pos (sub_pos.2 H.sp) H.D0]
  have h4 := mul_pos (mul_pos (mul_pos H.t0 H.p0) H.D0) H.M0
  have h5 := mul_pos (mul_pos (mul_pos H.p0 H.D0) H.t0) (mul_pos H.s0 H.D0)
  linarith

theorem end2 : 0 ≤ t * s * D * M + K₀ * t * (a + s * D) + (1 + P) * a * t * M + s * P * (b * M - (b - D) * (s * r * p)) := by
  have at0 := mul_pos H.a0 H.t0
  have sP := mul_pos H.s0 H.P0
  have h1 := mul_le_mul_of_nonneg_left H.bracket sP.le
  have h2 := mul_pos (mul_pos sP at0) (sub_pos.2 H.b1)
  have h3 : 0 ≤ a * t * (K₀ + (1 + P) * M - s * P) := by
    refine mul_nonneg at0.le ?_
    linarith [H.KM, mul_pos H.P0 H.M0, mul_pos (sub_pos.2 H.sp) H.P0]
  have h4 := mul_pos (mul_pos (mul_pos H.t0 H.s0) H.D0) H.M0
  have h5 := mul_pos (mul_pos H.K0 H.t0) (mul_pos H.s0 H.D0)
  linarith

theorem end3 : 0 ≤ (1 + P) * p * N + c * (M - s * r * p) := by
  have pr : p * r < 1 := by linarith [mul_pos H.p0 (sub_pos.2 H.r1), H.p1]
  have h1 := mul_le_mul_of_nonneg_left H.M_ge H.c0.le
  have h2 := mul_nonneg H.N0.le (sub_nonneg.2 H.cpU)
  have h3 := mul_pos (mul_pos H.s0 H.c0) (sub_pos.2 pr)
  have e : c * N = c * (a * t + s * D) := by rw [H.hN]
  linarith

theorem end4 : a * M * D * (p + q) ≤ b * (s * (1 + P) * K₀ * D + (1 + P) * a * t * (p * P) + c * M * D - s * s * r * p * P * D) := by
  have pr : p * r < 1 := by linarith [mul_pos H.p0 (sub_pos.2 H.r1), H.p1]
  have at0 := mul_pos H.a0 H.t0
  have bD : t ≤ b * D := by
    have h1 := mul_pos H.t0 (mul_pos (sub_pos.2 H.r1) H.D0)
    have e : b * D = t * D + r * D * (1 - t) := by rw [H.hb, H.ht]; ring
    have e' := mul_pos H.t0 (sub_pos.2 H.D1)
    have h2 := H.trD
    rw [e]; linarith
  have pq := add_pos H.p0 H.q0
  have h1 := mul_le_mul_of_nonneg_left H.M_ge (mul_pos H.c0 H.D0).le
  have h2 := mul_nonneg (mul_pos H.s0 (mul_pos H.D0 H.D0)).le (sub_nonneg.2 H.cpU)
  have h3 : 0 ≤ a * t * ((1 + P) * (p * P) - c * D) := by
    refine mul_nonneg at0.le (sub_nonneg.2 ?_)
    have := mul_le_mul H.cpU H.DP.le H.D0.le (mul_pos H.p0 (add_pos one_pos H.P0)).le
    linarith
  -- the first charge
  have h4 : 0 ≤ a * D * ((s * (1 + P) - M) * (p + q) - s * r * p) := by
    refine mul_nonneg (mul_pos H.a0 H.D0).le ?_
    have e : s * (1 + P) - M = p + s * D := by linarith [H.cU, H.hc]
    rw [e]
    have a1 : s * r ≤ p := by linarith [mul_pos H.s0 (sub_pos.2 H.r1), H.sp]
    have a2 := mul_le_mul_of_nonneg_right a1 H.p0.le
    have a3 := mul_pos (mul_pos H.s0 H.D0) pq
    have a4 := mul_pos H.p0 H.q0
    linarith
  -- the second charge
  have h5 : a * (1 - b) * M * (p + q) ≤ b * (s * c * (1 - p * r)) := by
    have b1 := sub_pos.2 H.b1
    have a1 : a * (p + q) ≤ b * D * 2 :=
      mul_le_mul (H.at'.le.trans bD) (by linarith [H.p1, H.q1]) pq.le (mul_pos H.b0 H.D0).le
    have a2 := mul_le_mul_of_nonneg_right a1 (mul_pos b1 H.M0).le
    have a3 : 2 * D * M ≤ c := by
      linarith [H.hc, mul_nonneg (sub_nonneg.2 H.Ms) H.D0.le, mul_pos H.M0 (sub_pos.2 H.D1)]
    have a4 := mul_le_mul_of_nonneg_right a3 (mul_pos H.b0 b1).le
    have a5 : 1 - b ≤ s * (1 - p * r) := by
      linarith [H.hb, H.ht, mul_pos H.rs0 (sub_pos.2 H.p1)]
    have a6 := mul_le_mul_of_nonneg_left a5 (mul_pos H.b0 H.c0).le
    linarith
  have h5' := mul_le_mul_of_nonneg_right h5 H.D0.le
  have h6 : s * (1 + P) * K₀ * D + (1 + P) * a * t * (p * P) + c * M * D - s * s * r * p * P * D =
      s * (D * D) * (p * (1 + P) - c) + s * c * (1 - p * r) * D + a * t * ((1 + P) * (p * P) - c * D) +
        a * D * ((s * (1 + P) - M) * (p + q) - s * r * p) + a * D * M * (p + q) + (c * D * M - c * D * (s * (1 - D) - a * t)) := by
    rw [H.cU, H.hK, H.ha]; ring
  rw [h6]
  have h7 := mul_nonneg H.b0.le (add_nonneg (add_nonneg (add_nonneg h2 h3) h4) (sub_nonneg.2 h1))
  linarith

omit H in
/-- An affine function of a number between `0` and `n / m`. -/
theorem affine {m n i u v : ℝ} (n0 : 0 < n) (i0 : 0 ≤ i) (hi : i * m ≤ n) (h0 : 0 ≤ u) (h1 : 0 ≤ u * m + v * n) : 0 ≤ u + v * i := by
  refine nonneg_of_mul_nonneg_right (a := n) ?_ n0
  linear_combination mul_nonneg h0 (sub_nonneg.2 hi) + mul_nonneg i0 h1

/-- The coefficient of `z` at `y = 0`. -/
theorem Z_zero {i j : ℝ} (i0 : 0 ≤ i) (hi : i * K₀ ≤ a * M) (hj : p * j + (p + q) * i = M) :
    0 ≤ D * (N - s * c + i * (c + p + b - D)) + j * (p * D + (1 + P) * a * t + c * b) - (b - D) * s * r * (c - (1 + P) * i) := by
  refine nonneg_of_mul_nonneg_right (a := p) ?_ H.p0
  have h := affine (v := p * (D * (c + p + b - D) + (b - D) * s * r * (1 + P)) - (p + q) * (p * D + (1 + P) * a * t + c * b)) (mul_pos H.a0 H.M0) i0
      hi H.end1 (by
    have e := mul_nonneg (mul_pos H.p0 H.D0).le H.end2
    refine e.trans_eq ?_
    rw [H.cU, H.hb, H.hK, H.hM, H.hP, H.ha, H.ht]; ring)
  refine h.trans_eq ?_
  have hj' : p * j = M - (p + q) * i := by linarith
  have e : t * M + t * (a + s * D) - (N - s * c) - M = 0 := by rw [H.hN, H.hc, H.ht]; ring
  linear_combination (-(p * D + (1 + P) * a * t + c * b)) * hj' +
    (p * D) * e

/-- The coefficient of `z` in the direction of `y`. -/
theorem Z_inf {i j : ℝ} (i0 : 0 ≤ i) (hi : i * K₀ ≤ a * M) (hj : p * j + (p + q) * i = M) :
    i * D * (p + q) ≤ b * ((1 + P) * N + c * j + (1 + P) * i * b - c * s * r) := by
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := p) ?_ H.p0)
  have h := affine (v := b * (p * ((1 + P) * b) - (p + q) * c) - p * D * (p + q)) (mul_pos H.a0 H.M0) i0 hi (mul_nonneg H.b0.le H.end3) (by
    have e := mul_nonneg H.p0.le (sub_nonneg.2 H.end4)
    refine e.trans_eq ?_
    rw [H.cU, H.hN, H.hb, H.hK, H.hM, H.hP, H.ha, H.ht]; ring)
  refine h.trans_eq ?_
  linear_combination (-(b * c)) * hj

set_option maxRecDepth 4000 in
/-- **The first case.** -/
theorem caseOne {i j Y κ z F X E : ℝ} (i0 : 0 ≤ i) (j0 : 0 < j) (hi : i * K₀ ≤ a * M) (hj : p * j + (p + q) * i = M)
    (bY : b < Y) (DY : D < Y) (hκ : κ * Y = Y - D) (z0 : 0 ≤ z) (A : b * F ≤ X) (ten : i * X + j * (b + z) ≤ E)
    (ML : 0 ≤ s * D + s * (1 - κ * w) * z - s * (D - b * (1 - κ) - a * r) * F - (p - s * κ) * X - κ * E)
    (Φ : c * (s * D - b * j) ≤ D * (N + b * i)) :
    0 < (1 + P) * (E + (Y - b) * z) - c * (X + (Y - b) * F) + D * (Y + z) := by
  have Y0 := H.D0.trans DY
  have y0 := sub_pos.2 bY
  have U0 : 0 < 1 + P := add_pos one_pos H.P0
  have κ0 : 0 < κ := pos_of_mul_pos_left (by rw [hκ]; exact sub_pos.2 DY) Y0.le
  have hD : D = Y * (1 - κ) := by linarith
  have κ1 : 0 < 1 - κ := pos_of_mul_pos_right (by rw [← hD]; exact H.D0) Y0.le
  have g0 : 0 < c - (1 + P) * i := by
    refine pos_of_mul_pos_left (b := K₀) ?_ H.K0.le
    have e : c * K₀ - (1 + P) * (a * M) = s * D * (p * P) := by rw [H.cU, H.hK, H.hM, H.hP, H.ha, H.ht]; ring
    linarith [mul_le_mul_of_nonneg_left hi U0.le, mul_pos (mul_pos H.s0 H.D0) (mul_pos H.p0 H.P0)]
  have H0 : 0 < N + b * i * κ := add_pos_of_pos_of_nonneg H.N0 (mul_nonneg (mul_nonneg H.b0.le i0) κ0.le)
  have d0 : 0 < c * Y - (1 + P) * i * b := by linarith [mul_pos H.b0 g0, mul_pos H.c0 y0]
  have f0 : 0 < (1 + P) * (N + b * i * κ) + (c * Y - (1 + P) * i * b) * κ := add_pos (mul_pos U0 H0) (mul_pos d0 κ0)
  have L0 : 0 ≤ c * (Y - b) * (a + i) + a * r * s * (c - (1 + P) * i) + p * i * (Y - b) * (1 - κ) := by
    have h1 := mul_nonneg (mul_pos H.c0 y0).le (add_nonneg H.a0.le i0)
    have h2 := mul_pos (mul_pos (mul_pos H.a0 H.r0) H.s0) g0
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg H.p0.le i0) y0.le) κ1.le
    linarith
  have B0 : 0 < b * (j * (p * D + (1 + P) * a * t) + i * D * (c + p - D)) := by
    have h1 := mul_pos j0 (add_pos (mul_pos H.p0 H.D0) (mul_pos (mul_pos U0 H.a0) H.t0))
    have h2 := mul_nonneg (mul_nonneg i0 H.D0.le) (H.p0.trans H.cp).le
    exact mul_pos H.b0 (add_pos_of_pos_of_nonneg h1 h2)
  have Z0 : 0 ≤ D * (N - s * c + i * (c + p + b - D)) + j * (p * D + (1 + P) * a * t + c * b) - (b - D) * s * r * (c - (1 + P) * i) +
      (Y - b) * ((1 + P) * N + c * j + (1 + P) * i * b - c * s * r - i * (1 - κ) * (p + q)) := by
    refine add_nonneg (H.Z_zero i0 hi hj) (mul_nonneg y0.le (nonneg_of_mul_nonneg_right (a := b) ?_ H.b0))
    have h1 := H.Z_inf i0 hi hj
    have h2 : b * (1 - κ) ≤ D := by rw [hD]; exact mul_le_mul_of_nonneg_right bY.le κ1.le
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg i0 (add_pos H.p0 H.q0).le)
    linarith
  refine pos_of_mul_pos_right (a := N + b * i * κ) ?_ H0.le
  have t1 := mul_nonneg d0.le ML
  have t2 := mul_nonneg f0.le (sub_nonneg.2 ten)
  have t3 := mul_nonneg L0 (sub_nonneg.2 A)
  have t4 := mul_nonneg Z0 z0
  have t5 := mul_nonneg Y0.le (sub_nonneg.2 Φ)
  refine (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5) B0).trans_eq ?_
  have hb := H.hb; have hw := H.hw; have hM := H.hM; have hc := H.hc; have hN := H.hN; have hP := H.hP; have ha := H.ha; have ht := H.ht
  clear H Z0 B0 L0 f0 d0 H0 g0 t1 t2 t3 t4 t5 Φ ML ten A hi κ0 κ1 y0 Y0 U0 hκ bY DY
  subst hc hN hM hP hb hw ha ht hD
  ring

end Shape

end MinimalityExtra.TricappedCornerOne
