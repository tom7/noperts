module

public import Mathlib

/-!
# Five inequalities in two numbers

Pure real algebra. There are nine positive numbers of the shape, `n y beta b x t p r j`, and four numbers of the metric, `q l sig v`. A solution of the six rows
`S1`, `S2`, `S3`, `S4`, `S6`, `S9` gives numbers `v`, `l` with four inequalities (7), (12), (15), (16) in which `q` and `sig` no longer occur.

Abbreviations: `a = 1 + beta`, `m = n + t`, `T = 1 + x`, `R = 1 + r`, `B = b - m`, `D = beta - n`, `U = beta - x`, `e = D - y r`, `g = n - x + y r`,
`N = n + y R`, `J = T B + g`, `X = x + y`, `F = D + beta r`, `K = F / (R + n)`, `H1 = y R - x m - t`, `d = n - v`, `s = t + v`, `W = d (1 - l)`,
`k = q - sig`, `M = q + beta sig`, `A = y F + v (beta + y) + (y (d + R) + v) l`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.FiveRows

/-! ## The rows in solved form -/

theorem row1 {beta x q sig e M k : ℝ} (hM : M = q + beta * sig) (hk : k = q - sig) (S1 : (1 + x) * q + (beta - x) * sig ≤ e) :
    M + x * k ≤ e := by
  subst hM hk; linarith

theorem row2 {n y beta x r q sig v l a d D e N J u F A M k : ℝ} (hd : d = n - v) (hD : D = beta - n) (he : e = D - y * r)
    (hN : N = n + y * (1 + r)) (hF : F = D + beta * r) (hA : A = y * F + v * (beta + y) + (y * (d + (1 + r)) + v) * l) (hM : M = q + beta * sig)
    (hk : k = q - sig) (hu : u * J = a * x) (J0 : 0 ≤ J)
    (S2 : (beta + l) * N ≤ d * (N + e * (1 + u) + (y - 1) * (u * q - l) - u * (beta + y) * sig)) :
    J * A ≤ x * a * d * (e - M + y * k) := by
  have h := mul_le_mul_of_nonneg_left S2 J0
  have key : J * (d * (N + e * (1 + u) + (y - 1) * (u * q - l) - u * (beta + y) * sig)) - J * ((beta + l) * N)
      = x * a * d * (e - M + y * k) - J * A := by
    have hu' : J * (d * (N + e * (1 + u) + (y - 1) * (u * q - l) - u * (beta + y) * sig))
        = J * (d * (N + e - (y - 1) * l)) + (u * J) * (d * (e + (y - 1) * q - (beta + y) * sig)) := by ring
    rw [hu', hu]; subst hA hF he hD hN hd hM hk; ring
  linarith

theorem row3 {x B J C a q sig W k : ℝ} (hk : k = q - sig) (hC : C * J = a * B * x) (J0 : 0 ≤ J) 
    (S3 : W ≤ C * (1 + q - sig)) : W * J ≤ B * x * a * (1 + k) := by
  have h := mul_le_mul_of_nonneg_right S3 J0
  have e : C * (1 + q - sig) * J = (C * J) * (1 + q - sig) := by ring
  rw [e, hC] at h
  subst hk; linarith

theorem row4 {n y beta b t r q sig v l a m d s W e M : ℝ} (ha : a = 1 + beta) (hm : m = n + t) (hd : d = n - v) (hs : s = t + v)
    (hW : W = d * (1 - l)) (he : e = beta - n - y * r) (hM : M = q + beta * sig)
    (S4 : a * d * (beta - m) + s * (m * (beta + l) - (b - 1) * (1 - l) * d) ≤ a * d * (q + beta * sig)) :
    a * d * (e - M) ≤ b * s * W - a * d * (v + y * r) - s ^ 2 * (beta + l) := by
  have key : b * s * W - a * d * (v + y * r) - s ^ 2 * (beta + l) - a * d * (e - M)
      = a * d * (q + beta * sig) - (a * d * (beta - m) + s * (m * (beta + l) - (b - 1) * (1 - l) * d)) := by
    subst hM he hW hs hd hm ha; ring
  linarith

theorem row5 {n beta x r q sig l a D F K H1 R M k : ℝ} (hR : R = 1 + r) (hD : D = beta - n) (hF : F = D + beta * r) (hK : K * (R + n) = F)
    (hM : M = q + beta * sig) (hk : k = q - sig) (Rn : 0 ≤ R + n)
    (S9 : x * a * (q + K * sig) ≤ H1 * l + K * (x * a + H1)) :
    x * a * (R * M + n * k) ≤ x * a * F + H1 * (F + (R + n) * l) := by
  have h := mul_le_mul_of_nonneg_left S9 Rn
  have e1 : (R + n) * (x * a * (q + K * sig)) = x * a * ((R + n) * q + (K * (R + n)) * sig) := by ring
  have e2 : (R + n) * (H1 * l + K * (x * a + H1)) = H1 * ((R + n) * l) + (K * (R + n)) * (x * a + H1) := by ring
  rw [e1, e2, hK] at h
  have e3 : R * M + n * k = (R + n) * q + F * sig := by subst hM hk hF hD hR; ring
  rw [e3]; linarith

/-! ## The two inequalities without `q`, `sig` of the second degree -/

theorem six {beta x y b v l a d s W e M k J A X : ℝ} (hX : X = x + y) (y0 : 0 ≤ y) (X0 : 0 < X) (a0 : 0 ≤ a) (d0 : 0 ≤ d)
    (r1 : M + x * k ≤ e) (r2 : J * A ≤ x * a * d * (e - M + y * k)) {yr : ℝ}
    (r4 : a * d * (e - M) ≤ b * s * W - a * d * (v + yr) - s ^ 2 * (beta + l)) :
    J * A / X + a * d * (v + yr) + s ^ 2 * (beta + l) ≤ b * s * W := by
  have h1 : x * (e - M + y * k) ≤ (e - M) * X := by
    have := mul_le_mul_of_nonneg_left (show x * k ≤ e - M by linarith) y0
    subst hX; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg a0 d0)
  have h3 : J * A / X ≤ a * d * (e - M) := by
    rw [div_le_iff₀ X0]; linarith
  linarith

theorem seven {n y beta x r v l a d s W b e M k J A F N H1 R : ℝ} (hR : R = 1 + r) (hN : N = n + y * R) (he : e = beta - n - y * r)
    (hF : F = beta - n + beta * r) (x0 : 0 < x) (N0 : 0 < N) (n0 : 0 ≤ n) (y0 : 0 ≤ y) (d0 : 0 ≤ d)
    (r2 : J * A ≤ x * a * d * (e - M + y * k)) (r5 : x * a * (R * M + n * k) ≤ x * a * F + H1 * (F + (R + n) * l))
    (r4 : a * d * (e - M) ≤ b * s * W - a * d * (v + y * r) - s ^ 2 * (beta + l)) :
    (n * J * A - y * d * H1 * (F + (R + n) * l)) / (x * N) + a * d * v + s ^ 2 * (beta + l) ≤ b * s * W := by
  have h1 := mul_le_mul_of_nonneg_left r2 n0
  have h2 := mul_le_mul_of_nonneg_left r5 (mul_nonneg y0 d0)
  have key : n * (x * a * d * (e - M + y * k)) + y * d * (x * a * F + H1 * (F + (R + n) * l))
      - y * d * (x * a * (R * M + n * k)) = x * N * (a * d * (e - M) + a * d * (y * r)) + y * d * H1 * (F + (R + n) * l) := by
    subst hF he hN hR; ring
  have h3 : (n * J * A - y * d * H1 * (F + (R + n) * l)) / (x * N) ≤ a * d * (e - M) + a * d * (y * r) := by
    rw [div_le_iff₀ (mul_pos x0 N0)]; linarith
  linarith

/-! ## Consequences of the second degree inequalities -/

theorem eight {n y beta b x t v l a d s W J A F N H1 R : ℝ} (ha : a = 1 + beta) (hd : d = n - v) (hs : s = t + v) (hW : W = d * (1 - l))
    (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l) (hJ : J = x * (b - 1) + (b - y) + H1) (x0 : 0 < x) (N0 : 0 < N) (n0 : 0 ≤ n)
    (y0 : 0 ≤ y) (v0 : 0 ≤ v) (d0 : 0 ≤ d) (l0 : 0 ≤ l) (b1 : 1 ≤ b) (yb : y ≤ b) (H0 : 0 ≤ H1) (F0 : 0 ≤ F) (R0 : 0 ≤ R) (Ny : N ≤ beta + y)
    (r7 : (n * J * A - y * d * H1 * (F + (R + n) * l)) / (x * N) + a * d * v + s ^ 2 * (beta + l) ≤ b * s * W) :
    beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + (b - 1) * n * y * (F + (d + R) * l) / N ≤ b * t * W := by
  have xb : 0 ≤ x * (b - 1) := mul_nonneg x0.le (by linarith)
  have J0 : 0 ≤ J := by linarith
  have h1 : y * F * (n * (x * (b - 1))) ≤ y * F * (n * J - d * H1) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg y0 F0)
    have e : n * J - d * H1 - n * (x * (b - 1)) = n * (b - y) + v * H1 := by subst hJ hd; ring
    have := mul_nonneg n0 (sub_nonneg.2 yb)
    have := mul_nonneg v0 H0
    linarith
  have h2 : n * (x * (b - 1)) * N * v ≤ n * J * (beta + y) * v := by
    refine mul_le_mul_of_nonneg_right ?_ v0
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) n0) Ny N0.le (mul_nonneg n0 J0)
  have h3 : n * (x * (b - 1)) * (y * (d + R)) * l ≤ (n * J * (y * (d + R) + v) - y * d * H1 * (R + n)) * l := by
    refine mul_le_mul_of_nonneg_right ?_ l0
    have e : n * J * (y * (d + R) + v) - y * d * H1 * (R + n) - n * (x * (b - 1)) * (y * (d + R))
        = n * (b - y) * (y * (d + R)) + y * H1 * R * v + n * J * v := by subst hJ hd; ring
    have := mul_nonneg (mul_nonneg n0 (sub_nonneg.2 yb)) (mul_nonneg y0 (add_nonneg d0 R0))
    have := mul_nonneg (mul_nonneg (mul_nonneg y0 H0) R0) v0
    have := mul_nonneg (mul_nonneg n0 J0) v0
    linarith
  have h4 : n * (b - 1) * v + (b - 1) * n * y * (F + (d + R) * l) / N ≤ (n * J * A - y * d * H1 * (F + (R + n) * l)) / (x * N) := by
    have e : n * (b - 1) * v + (b - 1) * n * y * (F + (d + R) * l) / N
        = (x * N * (n * (b - 1) * v) + x * ((b - 1) * n * y * (F + (d + R) * l))) / (x * N) := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right (mul_pos x0 N0)]
    subst hA; linarith
  have h5 : 0 ≤ b * v * d * l := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) v0) d0) l0
  have key : b * t * W = b * s * W - a * d * v - s ^ 2 * (beta + l) + (beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l
      - n * (b - 1) * v) + b * v * d * l := by
    subst hW hs hd ha; ring
  linarith

theorem nine {n y beta b x t v l a d s W J A F H1 R X yr : ℝ} (ha : a = 1 + beta) (hd : d = n - v) (hs : s = t + v) (hW : W = d * (1 - l))
    (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l) (hJ : J = x * (b - 1) + (b - y) + H1) (X0 : 0 < X) (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (v0 : 0 ≤ v) (d0 : 0 ≤ d) (l0 : 0 ≤ l) (b1 : 1 ≤ b) (y1 : y ≤ 1) (H0 : 0 ≤ H1) (F0 : 0 ≤ F) (R0 : 0 ≤ R) (beta0 : 0 ≤ beta)
    (Xn : n * X ≤ (1 + x) * (beta + y))
    (r6 : J * A / X + a * d * (v + yr) + s ^ 2 * (beta + l) ≤ b * s * W) :
    beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + a * d * yr + (b - 1) * (1 + x) * y * (F + (d + R) * l) / X
      ≤ b * t * W := by
  have A0 : 0 ≤ A := by
    subst hA
    have := mul_nonneg y0 F0
    have := mul_nonneg v0 (add_nonneg beta0 y0)
    have := mul_nonneg (add_nonneg (mul_nonneg y0 (add_nonneg d0 R0)) v0) l0
    linarith
  have h1 : (b - 1) * (1 + x) * A ≤ J * A := by
    refine mul_le_mul_of_nonneg_right ?_ A0
    have e : J - (b - 1) * (1 + x) = (1 - y) + H1 := by subst hJ; ring
    linarith
  have h2 : X * (n * (b - 1) * v) + (b - 1) * (1 + x) * y * (F + (d + R) * l) ≤ (b - 1) * (1 + x) * A := by
    have h3 := mul_le_mul_of_nonneg_left Xn (mul_nonneg (by linarith : 0 ≤ b - 1) v0)
    have h4 : 0 ≤ (b - 1) * (1 + x) * (v * l) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg v0 l0)
    subst hA; linarith
  have h4 : n * (b - 1) * v + (b - 1) * (1 + x) * y * (F + (d + R) * l) / X ≤ J * A / X := by
    have e : n * (b - 1) * v + (b - 1) * (1 + x) * y * (F + (d + R) * l) / X
        = (X * (n * (b - 1) * v) + (b - 1) * (1 + x) * y * (F + (d + R) * l)) / X := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right X0]; linarith
  have h5 : 0 ≤ b * v * d * l := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) v0) d0) l0
  have key : b * t * W = b * s * W - a * d * (v + yr) - s ^ 2 * (beta + l) + (beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l
      - n * (b - 1) * v) + b * v * d * l + a * d * yr := by
    subst hW hs hd ha; ring
  linarith

theorem ten {n beta b t v W rest : ℝ} (n0 : 0 < n) (b0 : 0 ≤ b) (t0 : 0 ≤ t) (Wn : W ≤ n) (rest0 : 0 ≤ rest)
    (h8 : beta * n * v + rest ≤ b * t * W) : beta * v ≤ b * t := by
  have := mul_le_mul_of_nonneg_left Wn (mul_nonneg b0 t0)
  exact le_of_mul_le_mul_right (by linarith) n0

/-! ## The short edge -/

theorem sixteen {beta b t p v l m s W R E : ℝ} (hE : E = R * (beta + l) - W)
    (S6 : t * m * ((R - p * v) * (beta + l) - W) ≤ (R - t) * s * ((1 + p * b) * W - (R + p * t) * (beta + l)))
    :
    t * m * (E - p * v * (beta + l)) ≤ (R - t) * s * (p * b * W - E - p * t * (beta + l)) := by
  have e1 : E - p * v * (beta + l) = (R - p * v) * (beta + l) - W := by subst hE; ring
  have e2 : p * b * W - E - p * t * (beta + l) = (1 + p * b) * W - (R + p * t) * (beta + l) := by subst hE; ring
  rw [e1, e2]; exact S6

theorem seventeen {n beta b t p v l m d s R F E W : ℝ} (hm : m = n + t) (hs : s = t + v) (hd : d = n - v) (hW : W = d * (1 - l))
    (hE : E = F + v + (R + d) * l) (t0 : 0 < t) (n0 : 0 < n) (p0 : 0 < p) (b0 : 0 < b) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l) (F0 : 0 < F)
    (R0 : 0 < R) (beta0 : 0 < beta) (tp : t ≤ p * n) (Rp : p * n < R) (pb : p * beta < 1)
    (h16 : t * m * (E - p * v * (beta + l)) ≤ (R - t) * s * (p * b * W - E - p * t * (beta + l))) :
    F + v + d * l < p * b * W ∧ F < p * b * n ∧ t * m * F ≤ R * s * (p * b * n) := by
  have d0 : 0 < d := by linarith
  have Rt : 0 < R - t := by linarith
  have s0 : 0 < s := by linarith
  have pv : p * v ≤ R := by
    have := mul_le_mul_of_nonneg_left vn.le p0.le
    linarith
  have h1 : F ≤ E - p * v * (beta + l) := by
    have e : E - p * v * (beta + l) - F = (1 - p * beta) * v + (R - p * v) * l + d * l := by subst hE; ring
    have := mul_nonneg (sub_nonneg.2 pb.le) v0
    have := mul_nonneg (sub_nonneg.2 pv) l0
    have := mul_nonneg d0.le l0
    linarith
  have m0 : 0 < m := by linarith
  have h2 : t * m * F ≤ (R - t) * s * (p * b * W - E - p * t * (beta + l)) :=
    le_trans (mul_le_mul_of_nonneg_left h1 (mul_pos t0 m0).le) h16
  have h3 : 0 < p * b * W - E - p * t * (beta + l) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos t0 m0) F0) h2) (mul_pos Rt s0).le
  have h4 : 0 ≤ p * t * (beta + l) := mul_nonneg (mul_pos p0 t0).le (by linarith)
  have h5 : 0 ≤ R * l := mul_nonneg R0.le l0
  have h6 : F + v + d * l < p * b * W := by subst hE; linarith
  have Wn : W ≤ n := by
    have := mul_nonneg d0.le l0
    subst hW; linarith
  have h7 : p * b * W ≤ p * b * n := mul_le_mul_of_nonneg_left Wn (mul_pos p0 b0).le
  refine ⟨h6, ?_, ?_⟩
  · have := mul_nonneg d0.le l0
    linarith
  · have h8 : p * b * W - E - p * t * (beta + l) ≤ p * b * n := by
      have : 0 ≤ E := by subst hE; have := mul_nonneg (add_nonneg R0.le d0.le) l0; linarith
      linarith
    refine le_trans h2 ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) s0.le) h8 h3.le (mul_nonneg R0.le s0.le)

theorem seventeenB {n beta b t p v m s R F : ℝ} (hm : m = n + t) (hs : s = t + v) (t0 : 0 < t) (n0 : 0 < n) (b0 : 0 < b) (F0 : 0 < F)
    (R0 : 0 < R) (v0 : 0 ≤ v) (beta0 : 0 < beta) (pb : p * beta < 1) (h : t * m * F ≤ R * s * (p * b * n))
    (h10 : beta * v ≤ b * t) : F * beta ^ 2 < R * b * (beta + b) := by
  have h1 : t * F ≤ R * s * p * b := by
    have h2 : t * n * F ≤ t * m * F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) t0.le) F0.le
    exact le_of_mul_le_mul_right (by linarith) n0
  have sb : s * beta ≤ (beta + b) * t := by subst hs; linarith
  have s0 : 0 < s := by linarith
  have h3 : (F * beta ^ 2) * t ≤ (R * b * (s * beta)) * (p * beta) := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg beta)
    linarith
  have h4 : (R * b * (s * beta)) * (p * beta) < (R * b * (s * beta)) * 1 :=
    mul_lt_mul_of_pos_left pb (mul_pos (mul_pos R0 b0) (mul_pos s0 beta0))
  have h5 := mul_le_mul_of_nonneg_left sb (mul_pos R0 b0).le
  have h6 : (F * beta ^ 2) * t < (R * b * (beta + b)) * t := by linarith
  exact lt_of_mul_lt_mul_right h6 t0.le

/-! ## The three inequalities for the case cover -/

theorem twelve {n y beta b x r q sig v l a m d e J F B R c U D A L Z1 Q M k w W t : ℝ} (ha : a = 1 + beta) (hm : m = n + t) (hB : B = b - m)
    (hc : c = b - t) (hd : d = n - v) (hD : D = beta - n) (hU : U = beta - x) (he : e = D - y * r) (hW : W = d * (1 - l)) (hw : w = n - W)
    (hJ : J = (1 + x) * B + (n - x + y * r)) (hR : R = 1 + r) (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l)
    (hL : L = min (beta + y) (y * (1 + R / n))) (hZ : Z1 = B * L + d * (y - 1)) (hQ : Q = e / (1 + x)) (hM : M = q + beta * sig) (hk : k = q - sig)
    (n0 : 0 < n) (x0 : 0 ≤ x) (y0 : 0 < y) (beta0 : 0 ≤ beta) (r0 : 0 ≤ r) (B0 : 0 ≤ B) (J0 : 0 ≤ J) (U0 : 0 ≤ U) (q0 : 0 ≤ q)
    (sig0 : 0 ≤ sig) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l)
    (S1 : (1 + x) * q + (beta - x) * sig ≤ e) (r2 : J * A ≤ x * a * d * (e - M + y * k)) (r3 : W * J ≤ B * x * a * (1 + k)) :
    c * U ≤ c * D - n * y * r + B * x * D + (x * a * d * e - J * y * F + x * a * max 0 Z1 * Q) / L := by
  have d0 : 0 < d := by linarith
  have a0 : 0 ≤ a := by linarith
  have R0 : 0 ≤ R := by linarith
  have L0 : 0 < L := by
    rw [hL]; refine lt_min (by linarith) (mul_pos y0 ?_)
    have := div_nonneg R0 n0.le
    linarith
  have h13 : c * (n - x) ≤ B * x * (D + a * k) - n * y * r + J * w := by
    have key : B * x * (D + a * k) - n * y * r + J * w - c * (n - x) = B * x * a * (1 + k) - W * J := by
      subst hw hJ hD ha hc hB hm; ring
    linarith
  have hAw : y * F + L * w ≤ A := by
    have h1 : L * v ≤ (beta + y) * v := mul_le_mul_of_nonneg_right (hL ▸ min_le_left _ _) v0
    have h2 : L * d ≤ y * (d + R) + v := by
      have h3 : L * d ≤ y * (1 + R / n) * d := mul_le_mul_of_nonneg_right (hL ▸ min_le_right _ _) d0.le
      have h4 : R / n * d ≤ R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ n0]; exact mul_le_mul_of_nonneg_left (by linarith) R0
      have h5 := mul_le_mul_of_nonneg_left h4 y0.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right h2 l0
    have e : L * w = L * v + L * d * l := by subst hw hW hd; ring
    subst hA; linarith
  have h14 : L * (B * x * a * k + J * w) ≤ x * a * d * e - J * y * F + x * a * (Z1 * k - a * d * sig) := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left hAw J0) r2
    have key : x * a * d * e - J * y * F + x * a * (Z1 * k - a * d * sig) - L * (B * x * a * k + J * w)
        = x * a * d * (e - M + y * k) - J * (y * F + L * w) := by
      have eM : M = k + a * sig := by subst hM hk ha; ring
      subst hZ eM; ring
    linarith
  have Qq : q ≤ Q := by
    rw [hQ, le_div_iff₀ (by linarith)]
    have := mul_nonneg U0 sig0
    subst hU; linarith
  have h15 : Z1 * k - a * d * sig ≤ max 0 Z1 * Q := by
    have Q0 : 0 ≤ Q := q0.trans Qq
    have ads : 0 ≤ a * d * sig := mul_nonneg (mul_nonneg a0 d0.le) sig0
    rcases le_total 0 Z1 with h | h
    · rw [max_eq_right h]
      have := mul_le_mul_of_nonneg_left (show k ≤ Q by linarith) h
      linarith
    · rw [max_eq_left h, zero_mul]
      have h1 : Z1 * k ≤ (-Z1) * sig := by
        have := mul_le_mul_of_nonpos_left (show -sig ≤ k by linarith) h
        linarith
      have h2 : -Z1 ≤ a * d := by
        have := mul_nonneg B0 L0.le
        have := mul_nonneg d0.le y0.le
        have := mul_nonneg beta0 d0.le
        subst hZ ha; linarith
      have := mul_le_mul_of_nonneg_right h2 sig0
      linarith
  have h16 : B * x * a * k + J * w ≤ (x * a * d * e - J * y * F + x * a * max 0 Z1 * Q) / L := by
    rw [le_div_iff₀ L0]
    have := mul_le_mul_of_nonneg_left h15 (mul_nonneg x0 a0)
    linarith
  have e1 : c * U = c * D + c * (n - x) := by subst hU hD; ring
  linarith

theorem fifteen {x n l q sig a B J W K H1 R F k : ℝ} (hk : k = q - sig) (hK : K * (R + n) = F) (x0 : 0 < x) (a0 : 0 < a) (B0 : 0 ≤ B)
    (Rn : 0 < R + n) (F0 : 0 ≤ F) (sig0 : 0 ≤ sig) (r3 : W * J ≤ B * x * a * (1 + k))
    (S9 : x * a * (q + K * sig) ≤ H1 * l + K * (x * a + H1)) :
    W * J ≤ B * (x * a * (1 + K) + H1 * (K + l)) := by
  have K0 : 0 ≤ K := nonneg_of_mul_nonneg_left (hK ▸ F0) Rn
  have h1 : x * a * k ≤ x * a * (q + K * sig) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos x0 a0).le
    have := mul_nonneg K0 sig0
    linarith
  have h2 := mul_le_mul_of_nonneg_left (h1.trans S9) B0
  linarith

/-! ## Inequalities in the shape and one number -/

theorem eighteen {n y beta x t r v l q sig a d e J F A M k R D : ℝ} (ha : a = 1 + beta) (hd : d = n - v) (hD : D = beta - n) (he : e = D - y * r)
    (hR : R = 1 + r) (hF : F = D + beta * r) (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l) (hM : M = q + beta * sig) (hk : k = q - sig)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (y1 : y ≤ 1) (beta0 : 0 ≤ beta) (r0 : 0 ≤ r) (D0 : 0 < D) (J0 : 0 ≤ J) (q0 : 0 ≤ q) (sig0 : 0 ≤ sig) (v0 : 0 ≤ v)
    (d0 : 0 ≤ d) (l0 : 0 ≤ l) (n0 : 0 ≤ n) (H1 : x * (n + t) + t ≤ y * R) (r2 : J * A ≤ x * a * d * (e - M + y * k)) :
    J * (x * n + (1 + x) * t) ≤ a * x * n := by
  have a0 : 0 ≤ a := by linarith
  have h1 : J * A ≤ x * a * d * e := by
    refine le_trans r2 (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg x0 a0) d0))
    have := mul_nonneg (sub_nonneg.2 y1) q0
    have := mul_nonneg (add_nonneg beta0 y0) sig0
    subst hM hk; linarith
  have h2 : y * F ≤ A := by
    have := mul_nonneg v0 (add_nonneg beta0 y0)
    have := mul_nonneg (add_nonneg (mul_nonneg y0 (add_nonneg d0 (show 0 ≤ R by linarith))) v0) l0
    subst hA; linarith
  have h3 : (x * n + (1 + x) * t) * D ≤ y * F := by
    have h4 := mul_le_mul_of_nonneg_right (show x * n + (1 + x) * t ≤ y * R by linarith) D0.le
    have h5 : 0 ≤ y * n * r := mul_nonneg (mul_nonneg y0 n0) r0
    have e : y * F = y * R * D + y * n * r := by subst hF hD hR; ring
    linarith
  have h6 : x * a * d * e ≤ x * a * n * D := by
    have h7 : d * e ≤ n * D := by
      have h8 := mul_le_mul_of_nonneg_left (show e ≤ D by have := mul_nonneg y0 r0; linarith) d0
      have h9 := mul_le_mul_of_nonneg_right (show d ≤ n by linarith) D0.le
      linarith
    have := mul_le_mul_of_nonneg_left h7 (mul_nonneg x0 a0)
    linarith
  have h7 : (J * (x * n + (1 + x) * t)) * D ≤ (a * x * n) * D := by
    have := mul_le_mul_of_nonneg_left (h3.trans h2) J0
    linarith
  exact le_of_mul_le_mul_right h7 D0

theorem eighteenB {n y beta b x t r a J D : ℝ} (ha : a = 1 + beta) (hD : D = beta - n) (hJ : J = (1 + x) * (b - n - t) + (n - x + y * r))
    (x0 : 0 < x) (n0 : 0 < n) (t0 : 0 ≤ t) (y0 : 0 ≤ y) (y1 : y ≤ 1) (r0 : 0 ≤ r) (yr : y * r ≤ D) (H1 : x * (n + t) + t ≤ y * (1 + r))
    (h : J * (x * n + (1 + x) * t) ≤ a * x * n) : b ≤ a - x * D / (1 + x) := by
  have s0 : 0 < x * n + (1 + x) * t := add_pos_of_pos_of_nonneg (mul_pos x0 n0) (mul_nonneg (by linarith) t0)
  have sa : x * n + (1 + x) * t ≤ a := by linarith
  have Ja : J ≤ a - (1 + x) * t := by
    refine le_of_mul_le_mul_right ?_ s0
    have := mul_le_mul_of_nonneg_left sa (mul_nonneg (show 0 ≤ 1 + x by linarith) t0)
    linarith
  have h1 : (1 + x) * b ≤ (1 + x) * a - x * D := by
    have e : (1 + x) * a - x * D - (1 + x) * b = (a - (1 + x) * t - J) + y * r := by subst hJ hD ha; ring
    have := mul_nonneg y0 r0
    linarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  linarith

theorem twentynine {n y beta b x r q l sig v a d e J F A M k R K N H1 : ℝ} (hd : d = n - v) (hN : N = n + y * R)
    (he : e = beta - n - y * r) (hF : F = beta - n + beta * r) (hK : K * (R + n) = F) (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l)
    (hJ : J = (1 + x) * (b - y) + H1 + x * (y - 1)) (hM : M = q + beta * sig) (hk : k = q - sig)
    (x0 : 0 < x) (a0 : 0 < a) (y1 : 1 ≤ y) (yb : y ≤ b) (beta0 : 0 ≤ beta) (K0 : 0 < K) (H0 : 0 ≤ H1) (R0 : 0 ≤ R) (e0 : 0 ≤ e) 
    (sig0 : 0 ≤ sig) (v0 : 0 ≤ v) (d0 : 0 < d) (l0 : 0 ≤ l) (r2 : J * A ≤ x * a * d * (e - M + y * k))
    (S9 : x * a * (q + K * sig) ≤ H1 * l + K * (x * a + H1)) :
    (1 + x) * y * (R + n) * (b - y) + N * H1 + x * a * n * (beta + y) * r / K + x * y * (y - 1) * (R + n) ≤ x * a * n * (R + n + y - 1) := by
  have y10 : 0 ≤ y - 1 := by linarith
  have J1 : H1 ≤ J := by
    have := mul_nonneg (show 0 ≤ 1 + x by linarith) (sub_nonneg.2 yb)
    have := mul_nonneg x0.le y10
    linarith
  have J0 : 0 ≤ J := H0.trans J1
  have h1 := mul_le_mul_of_nonneg_left S9 (mul_nonneg d0.le y10)
  have h2 : J * A ≤ x * a * d * e + d * (y - 1) * (H1 * l + K * (x * a + H1)) := by
    have h3 : 0 ≤ x * a * d * (beta + y) * sig :=
      mul_nonneg (mul_nonneg (mul_pos (mul_pos x0 a0) d0).le (by linarith)) sig0
    have h4 : 0 ≤ d * (y - 1) * (x * a * (K * sig)) :=
      mul_nonneg (mul_nonneg d0.le y10) (mul_nonneg (mul_pos x0 a0).le (mul_nonneg K0.le sig0))
    have e1 : x * a * d * (e - M + y * k) = x * a * d * e - x * a * d * (beta + y) * sig + d * (y - 1) * (x * a * q) := by
      subst hM hk; ring
    linarith
  have h5 : J * (y * F) + d * (y - 1) * H1 * l ≤ J * A := by
    have hv : 0 ≤ J * (v * (beta + y)) := mul_nonneg J0 (mul_nonneg v0 (by linarith))
    have hc : d * (y - 1) ≤ y * (d + R) + v := by
      have := mul_nonneg (show 0 ≤ y by linarith) R0
      linarith
    have h6 : (d * (y - 1) * H1) * l ≤ (J * (y * (d + R) + v)) * l := by
      refine mul_le_mul_of_nonneg_right ?_ l0
      rw [mul_comm J]
      exact mul_le_mul hc J1 H0 (le_trans (mul_nonneg d0.le y10) hc)
    subst hA; linarith
  have h7 : J * (y * F) ≤ n * (x * a * e + (y - 1) * K * (x * a + H1)) := by
    have h8 : J * (y * F) ≤ d * (x * a * e + (y - 1) * K * (x * a + H1)) := by linarith
    refine h8.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have := mul_nonneg (mul_pos x0 a0).le e0
    have := mul_nonneg (mul_nonneg y10 K0.le) (add_nonneg (mul_pos x0 a0).le H0)
    linarith
  have ee : e = K * (R + n) - (beta + y) * r := by rw [hK]; subst he hF; ring
  have h9 : (J * y * (R + n) + x * a * n * (beta + y) * r / K) * K ≤ (x * a * n * (R + n) + n * (y - 1) * (x * a + H1)) * K := by
    have e1 : (J * y * (R + n) + x * a * n * (beta + y) * r / K) * K = J * (y * F) + x * a * n * (beta + y) * r := by
      rw [← hK]; field_simp
    have e2 : (x * a * n * (R + n) + n * (y - 1) * (x * a + H1)) * K
        = n * (x * a * e + (y - 1) * K * (x * a + H1)) + x * a * n * (beta + y) * r := by
      rw [ee]; ring
    rw [e1, e2]; linarith
  have h10 := le_of_mul_le_mul_right h9 K0
  have key : (1 + x) * y * (R + n) * (b - y) + N * H1 + x * y * (y - 1) * (R + n) - x * a * n * (R + n + y - 1)
      = J * y * (R + n) - (x * a * n * (R + n) + n * (y - 1) * (x * a + H1)) := by
    subst hJ hN; ring
  linarith

theorem nineteen {n y b x r a R N H1 K beta : ℝ} (hR : R = 1 + r) (hN : N = n + y * R) (x0 : 0 < x) (n0 : 0 < n) (y1 : 1 ≤ y) (yb : y ≤ b)
    (r0 : 0 ≤ r) (H0 : 0 < H1) (a0 : 0 < a) (na : n < a) (extra0 : 0 ≤ x * a * n * (beta + y) * r / K) (xy : x * n < y * R)
    (h : (1 + x) * y * (R + n) * (b - y) + N * H1 + x * a * n * (beta + y) * r / K + x * y * (y - 1) * (R + n) ≤ x * a * n * (R + n + y - 1)) :
    y < 2 * a + 1 ∧ b ≤ y + a * (1 + R) := by
  have R0 : 0 < R := by linarith
  have N0 : 0 < N := by rw [hN]; exact add_pos n0 (mul_pos (by linarith) R0)
  have Rn : 0 < R + n := by linarith
  have T0 : 0 < 1 + x := by linarith
  have NH : 0 < N * H1 := mul_pos N0 H0
  have h1 : 0 ≤ (1 + x) * y * (R + n) * (b - y) :=
    mul_nonneg (mul_nonneg (mul_pos T0 (by linarith : 0 < y)).le Rn.le) (sub_nonneg.2 yb)
  constructor
  · have h2 : y * (y - 1) * (R + n) < a * n * (R + n + y - 1) := by
      refine lt_of_mul_lt_mul_left (a := x) ?_ x0.le
      linarith
    have h3 : y * (y - 1) < a * (n + y - 1) := by
      refine lt_of_mul_lt_mul_right (a := R + n) ?_ Rn.le
      have := mul_le_mul_of_nonneg_left (show n ≤ R + n by linarith) (mul_nonneg a0.le (show 0 ≤ y - 1 by linarith))
      linarith
    by_contra hc
    have hc' : 2 * a + 1 ≤ y := not_lt.1 hc
    have h4 := mul_le_mul_of_nonneg_left na.le a0.le
    have h5 : (2 * a) * (a + 1) ≤ (y - 1) * (y - a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have := mul_pos a0 a0
    linarith
  · have h2 : (1 + x) * y * (R + n) * (b - y) ≤ x * a * n * (R + n + y - 1) := by
      have : 0 ≤ x * y * (y - 1) * (R + n) :=
        mul_nonneg (mul_nonneg (mul_pos x0 (by linarith : 0 < y)).le (by linarith)) Rn.le
      linarith
    have h3 : x * n * (R + n + y - 1) ≤ (1 + x) * y * (R + n) * (1 + R) := by
      have e : R + n + y - 1 = y + (n + r) := by subst hR; ring
      have h4 : x * n * y ≤ (1 + x) * y * (R + n) * 1 := by
        have h5 : x * n ≤ (1 + x) * (R + n) := by
          have := mul_nonneg x0.le R0.le
          linarith
        have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ y by linarith)
        linarith
      have h6 : x * n * (n + r) ≤ (1 + x) * y * (R + n) * R := by
        have h7 : x * n * (n + r) ≤ (y * R) * (R + n) :=
          mul_le_mul xy.le (by linarith) (by linarith) (mul_pos (by linarith) R0).le
        have := mul_nonneg x0.le (mul_nonneg (mul_nonneg (show 0 ≤ y by linarith) Rn.le) R0.le)
        linarith
      rw [e]; linarith
    have h8 := mul_le_mul_of_nonneg_left h3 a0.le
    have h9 : (b - y) * ((1 + x) * y * (R + n)) ≤ (a * (1 + R)) * ((1 + x) * y * (R + n)) := by linarith
    have := le_of_mul_le_mul_right h9 (mul_pos (mul_pos T0 (by linarith : 0 < y)) Rn)
    linarith

/-! ## The stopped wall -/

/-- The ordinary part of the stopped wall: everything but `max 0 (n - z) = 0` together with `S' = 0`. `z` is here any number. -/
theorem twentyA {n beta x a U g e D f0 S z h : ℝ} (ha : a = 1 + beta) (hU : U = beta - x) (hD : D = beta - n) (hUg : U = e + g)
    (hS : x * S = (1 + x) * (n - z) - g) (hh : h = max 0 (n - z)) (S0 : 0 ≤ S) (x0 : 0 < x) (beta0 : 0 < beta) {T0 : ℝ} (T00 : 0 ≤ T0)
    (hf : f0 = e - T0) (H3 : S * (h * U - beta * g) ≤ f0 * max (a * h) (S * beta)) (exc : h = 0 → S = 0 → False) :
    beta * T0 ≤ (D + z) * U := by
  have a0 : 0 < a := by linarith
  have goal : (n - z) * U - beta * g ≤ beta * f0 → beta * T0 ≤ (D + z) * U := by
    intro hg
    have e1 : (D + z) * U - beta * T0 = beta * f0 - ((n - z) * U - beta * g) := by
      have eU : beta * U = beta * e + beta * g := by rw [hUg]; ring
      subst hf hD; linarith
    linarith
  have Mz : x * (beta * S - a * (n - z)) = (n - z) * U - beta * g := by
    have e1 : x * (beta * S - a * (n - z)) = beta * (x * S) - x * a * (n - z) := by ring
    rw [e1, hS]; subst ha hU; ring
  apply goal
  rcases lt_or_ge 0 (n - z) with hnz | hnz
  · rw [max_eq_right hnz.le] at hh
    subst hh
    rcases le_or_gt 0 ((n - z) * U - beta * g) with hM | hM
    · have h1 : a * (n - z) ≤ S * beta := by
        have : 0 ≤ beta * S - a * (n - z) := nonneg_of_mul_nonneg_right (Mz ▸ hM) x0
        linarith
      rw [max_eq_right h1] at H3
      have h2 : 0 < S := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos a0 hnz) h1) beta0.le
      exact le_of_mul_le_mul_left (by linarith) h2
    · rcases le_or_gt 0 f0 with hf0 | hf0
      · have := mul_nonneg beta0.le hf0
        linarith
      · have h1 : S * beta ≤ a * (n - z) := by
          have : beta * S - a * (n - z) < 0 := neg_of_mul_neg_right (Mz ▸ hM) x0.le
          linarith
        rw [max_eq_left h1] at H3
        have h2 := mul_le_mul_of_nonpos_left h1 hf0.le
        rcases S0.lt_or_eq with hS0 | hS0
        · exact le_of_mul_le_mul_left (by linarith) hS0
        · have := mul_neg_of_neg_of_pos hf0 (mul_pos a0 hnz)
          rw [← hS0] at H3
          linarith
  · rw [max_eq_left hnz] at hh
    have hS0 : 0 < S := S0.lt_of_ne fun h' => exc hh h'.symm
    subst hh
    rw [mul_zero, zero_mul, zero_sub, max_eq_right (mul_nonneg S0 beta0.le)] at H3
    have h1 : -g ≤ f0 := by
      have h2 : (S * beta) * (-g) ≤ (S * beta) * f0 := by linarith
      exact le_of_mul_le_mul_left h2 (mul_pos hS0 beta0)
    have h3 : 0 ≤ U := by linarith
    have h4 := mul_nonpos_of_nonpos_of_nonneg hnz h3
    have h5 := mul_le_mul_of_nonneg_left h1 beta0.le
    linarith

/-- The exceptional endpoint `n ≤ z` and `S' = 0` does not occur. `h18` and `h19` are the two consequences of the rows used there. -/
theorem twentyB {n y beta b x p r a g F D z : ℝ} (ha : a = 1 + beta) (hD : D = beta - n) (hF : F = D + beta * r) (hg : g = n - x + y * r)
    (n0 : 0 < n) (y0 : 0 < y) (x0 : 0 < x) (p0 : 0 < p) (r0 : 0 < r) (b0 : 0 ≤ b) (yr : y * r < D) (nz : n ≤ z)
    (hS : (1 + x) * (n - z) = g) (hz : z < r * (x - p * y) / (p * (1 + x))) (h17 : F < p * b * n)
    (h18 : y ≤ 1 → b ≤ a - x * D / (1 + x))
    (h19 : 1 ≤ y → (1 + x) * y * (1 + r + n) * (b - y) ≤ x * a * n * (1 + r + n + y - 1)) (xy : x * n < y * (1 + r)) : False := by
  have T0 : 0 < 1 + x := by linarith
  have D0 : 0 < D := lt_trans (mul_pos y0 r0) yr
  have g0 : g ≤ 0 := by
    rw [← hS]; exact mul_nonpos_of_nonneg_of_nonpos T0.le (by linarith)
  have pr : p * (1 + n) < r := by
    have h1 : z * (p * (1 + x)) < r * (x - p * y) := (lt_div_iff₀ (mul_pos p0 T0)).1 hz
    have h2 : z * (1 + x) = x * (1 + n) - y * r := by rw [hg] at hS; linarith
    have h3 : z * (p * (1 + x)) = p * (x * (1 + n) - y * r) := by rw [← h2]; ring
    have h4 : x * (p * (1 + n)) < x * r := by rw [h3] at h1; linarith
    exact lt_of_mul_lt_mul_left h4 x0.le
  have bb : (beta + y) * (1 + n) < b * n := by
    have h1 : r * (beta + y) < F := by subst hF; linarith
    have h2 : r * (beta + y) * (1 + n) < r * (b * n) := by
      have h3 := mul_lt_mul_of_pos_right (h1.trans h17) (show 0 < 1 + n by linarith)
      have h4 := mul_le_mul_of_nonneg_right pr.le (mul_nonneg b0 n0.le)
      linarith
    exact lt_of_mul_lt_mul_left (a := r) (by linarith) r0.le
  have nb : n < beta := by
    have := mul_pos y0 r0
    linarith
  rcases le_total y 1 with y1 | y1
  · have h1 := h18 y1
    have h2 : 0 ≤ x * D / (1 + x) := div_nonneg (mul_nonneg x0.le D0.le) T0.le
    have h3 := mul_le_mul_of_nonneg_right (show b ≤ a by linarith) n0.le
    have h4 := mul_nonneg y0.le (show 0 ≤ 1 + n by linarith)
    subst ha; linarith
  · have h1 := h19 y1
    have xn : n + r ≤ x := by
      have := mul_le_mul_of_nonneg_right y1 r0.le
      subst hg; linarith
    have h2 : x * n * (1 + r + n + y - 1) ≤ (1 + x) * y * (1 + r + n) := by
      have h3 : x * n * (n + r) ≤ y * (n + (1 + r) + x * (1 + r)) := by
        have h4 := mul_le_mul_of_nonneg_right xy.le (show 0 ≤ n + r by linarith)
        have h5 : (1 + r) * (n + r) ≤ n + (1 + r) + x * (1 + r) := by
          have := mul_le_mul_of_nonneg_right xn r0.le
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 y0.le
        linarith
      linarith
    have a0 : 0 ≤ a := by linarith
    have h7 := mul_le_mul_of_nonneg_left h2 a0
    have h8 : (b - y) * ((1 + x) * y * (1 + r + n)) ≤ a * ((1 + x) * y * (1 + r + n)) := by linarith
    have h9 : b - y ≤ a := le_of_mul_le_mul_right h8 (mul_pos (mul_pos T0 y0) (by linarith))
    have h10 := mul_le_mul_of_nonneg_right (show b ≤ y + a by linarith) n0.le
    have h11 := mul_pos (show 0 < beta + y by linarith) (show (0 : ℝ) < 1 by norm_num)
    subst ha; linarith

theorem twentyTwo {beta x p r a U D z : ℝ} (ha : a = 1 + beta) (hU : U = beta - x) (x0 : 0 < x) (p0 : 0 < p) (r0 : 0 < r) (D0 : 0 < D)
    (z0 : 0 < z) (pz : p * z < r) (beta0 : 0 < beta) (h20 : beta * ((1 + x) * (p * D + r) / (1 + p)) ≤ (D + z) * U) : a * p * x < U := by
  have P0 : 0 < 1 + p := by linarith
  have pDr : 0 < p * D + r := add_pos (mul_pos p0 D0) r0
  have h1 : beta * ((1 + x) * (p * D + r)) ≤ (D + z) * U * (1 + p) := by
    rw [mul_div_assoc', div_le_iff₀ P0] at h20; exact h20
  have U0 : 0 < U := by
    have : 0 < beta * ((1 + x) * (p * D + r)) := mul_pos beta0 (mul_pos (by linarith) pDr)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left (this.trans_le h1) P0.le) (add_pos D0 z0).le
  have h2 : a * x * (p * D + r) ≤ U * (D + z + p * z - r) := by
    have e : beta * ((1 + x) * (p * D + r)) - U * (p * D + r) = a * x * (p * D + r) := by subst hU ha; ring
    linarith
  have a0 : 0 < a := by linarith
  have h3 : 0 < D + z + p * z - r := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos a0 x0) pDr) h2) U0.le
  by_contra hc
  have h4 := mul_le_mul_of_nonneg_right (not_lt.1 hc) h3.le
  have h5 : a * p * x * (D + z + p * z - r) < a * x * (p * D + r) := by
    have h6 : p * (D + z + p * z - r) < p * D + r := by
      have := mul_lt_mul_of_pos_left pz p0
      linarith
    have := mul_lt_mul_of_pos_left h6 (mul_pos a0 x0)
    linarith
  linarith

/-! ## The shape, the metric and the collected statement -/

/-- The number `z` of the stopped wall. -/
noncomputable def zed (x y p r j : ℝ) : ℝ := r * (x - j * y) / (j + p * x)

/-- The number `S' = H + n - z` of the stopped wall, with `H = 1 - (z + y r) / x`. -/
noncomputable def height (n y x p r j : ℝ) : ℝ := 1 - (zed x y p r j + y * r) / x + n - zed x y p r j

/-- The far cut does not apply: one of two inequalities. -/
def FarCutFails (n y beta b x t p r : ℝ) : Prop :=
  let a := 1 + beta
  let m := n + t
  let R := 1 + r
  let Wn := (b - 1) * (y * R - t)
  let Wd := b - y
  let Jw := Wn + (2 * m - a) * Wd
  (1 - p * beta) * (Wn + m * Wd) ≤ a * (R - p * n) * Wd ∨
    0 < Jw ∧ (p * (1 + x) * (R + p * t - (1 + p * b) * t) - (1 + p * b) * r * (x - p * y)) * Jw ≤ p * (1 + x) * (1 + p * b) * m * (a - m) * Wd

/-- The nine letters of the shape and their hypotheses. -/
structure Shape where
  (n y beta b x t p r j : ℝ)
  n0 : 0 < n
  y0 : 0 < y
  beta0 : 0 < beta
  t0 : 0 < t
  p0 : 0 < p
  r0 : 0 < r
  pj : p < j
  jx : j * y < x
  pbeta : p * beta < 1
  Rpn : p * n < 1 + r
  b1 : 1 ≤ b
  yb : y ≤ b
  B0 : 0 ≤ b - (n + t)
  e0 : 0 < beta - n - y * r
  wall : 0 ≤ height n y x p r j
  H1 : x * (n + t) + t < y * (1 + r)
  H2 : t ≤ p * n
  H3 : (1 + p) * height n y x p r j * (max 0 (n - zed x y p r j) * (beta - x) - beta * (n - x + y * r))
    ≤ ((1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y))
      * max ((1 + beta) * max 0 (n - zed x y p r j)) (height n y x p r j * beta)
  H4 : 1 < y → FarCutFails n y beta b x t p r

/-- A solution `q`, `l`, `sig`, `v` of the six rows. -/
structure Solution (S : Shape) where
  (q l sig v : ℝ)
  q0 : 0 ≤ q
  l0 : 0 ≤ l
  sig0 : 0 ≤ sig
  v0 : 0 ≤ v
  vn : v < S.n
  l1 : l < 1
  S1 : (1 + S.x) * q + (S.beta - S.x) * sig ≤ S.beta - S.n - S.y * S.r
  S2 : (S.beta + l) * (S.n + S.y * (1 + S.r)) ≤ (S.n - v) *
    ((S.n + S.y * (1 + S.r)) + (S.beta - S.n - S.y * S.r)
        * (1 + (1 + S.beta) * S.x / ((1 + S.x) * (S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r)))
      + (S.y - 1) * ((1 + S.beta) * S.x / ((1 + S.x) * (S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r)) * q - l)
      - (1 + S.beta) * S.x / ((1 + S.x) * (S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r)) * (S.beta + S.y) * sig)
  S3 : (1 - l) * (S.n - v) ≤ (1 + S.beta) * S.x * (S.b - (S.n + S.t))
    / ((1 + S.x) * (S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r)) * (1 + q - sig)
  S4 : (1 + S.beta) * (S.n - v) * (S.beta - (S.n + S.t))
      + (S.t + v) * ((S.n + S.t) * (S.beta + l) - (S.b - 1) * (1 - l) * (S.n - v))
    ≤ (1 + S.beta) * (S.n - v) * (q + S.beta * sig)
  S6 : S.t * (S.n + S.t) * ((1 + S.r - S.p * v) * (S.beta + l) - (1 - l) * (S.n - v))
    ≤ (1 + S.r - S.t) * (S.t + v) * ((1 + S.p * S.b) * ((1 - l) * (S.n - v)) - (1 + S.r + S.p * S.t) * (S.beta + l))
  S9 : S.x * (1 + S.beta) * (q + (S.beta - S.n + S.beta * S.r) / (1 + S.r + S.n) * sig)
    ≤ (S.y * (1 + S.r) - S.x * (S.n + S.t) - S.t) * l
      + (S.beta - S.n + S.beta * S.r) / (1 + S.r + S.n) * (S.x * (1 + S.beta - (S.n + S.t)) + S.y * (1 + S.r) - S.t)

/-- What a solution gives, in the two numbers `v`, `l` and the shape. -/
structure Five (n y beta b x t p r v l : ℝ) : Prop where
  v0 : 0 ≤ v
  vn : v < n
  l0 : 0 ≤ l
  l1 : l < 1
  seven :
    let a := 1 + beta; let R := 1 + r; let d := n - v; let s := t + v; let W := d * (1 - l); let N := n + y * R
    let F := beta - n + beta * r; let H1 := y * R - x * (n + t) - t
    let J := (1 + x) * (b - (n + t)) + (n - x + y * r); let A := y * F + v * (beta + y) + (y * (d + R) + v) * l
    (n * J * A - y * d * H1 * (F + (R + n) * l)) / (x * N) + a * d * v + s ^ 2 * (beta + l) ≤ b * s * W
  eight :
    let R := 1 + r; let d := n - v; let s := t + v; let W := d * (1 - l); let N := n + y * R; let F := beta - n + beta * r
    beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + (b - 1) * n * y * (F + (d + R) * l) / N ≤ b * t * W
  nine : y ≤ 1 →
    let a := 1 + beta; let R := 1 + r; let d := n - v; let s := t + v; let W := d * (1 - l); let F := beta - n + beta * r
    beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + a * d * (y * r)
      + (b - 1) * (1 + x) * y * (F + (d + R) * l) / (x + y) ≤ b * t * W
  ten : beta * v ≤ b * t
  twelve :
    let a := 1 + beta; let R := 1 + r; let d := n - v; let B := b - (n + t); let c := b - t; let D := beta - n; let U := beta - x
    let e := beta - n - y * r; let F := beta - n + beta * r; let J := (1 + x) * B + (n - x + y * r)
    let L := min (beta + y) (y * (1 + R / n)); let Z1 := B * L + d * (y - 1); let Q := e / (1 + x)
    c * U ≤ c * D - n * y * r + B * x * D + (x * a * d * e - J * y * F + x * a * max 0 Z1 * Q) / L
  fifteen :
    let a := 1 + beta; let R := 1 + r; let W := (n - v) * (1 - l); let B := b - (n + t)
    let K := (beta - n + beta * r) / (R + n); let H1 := y * R - x * (n + t) - t
    let J := (1 + x) * B + (n - x + y * r)
    W * J ≤ B * (x * a * (1 + K) + H1 * (K + l))
  sixteen :
    let R := 1 + r; let s := t + v; let W := (n - v) * (1 - l); let E := R * (beta + l) - W
    t * (n + t) * (E - p * v * (beta + l)) ≤ (R - t) * s * (p * b * W - E - p * t * (beta + l))
  B0 : 0 < b - (n + t)
  J0 : 0 < (1 + x) * (b - (n + t)) + (n - x + y * r)
  xpy : p * y < x
  Fpbn : beta - n + beta * r < p * b * n
  Fw : beta - n + beta * r + v + (n - v) * l < p * b * ((n - v) * (1 - l))
  Fbeta : (beta - n + beta * r) * beta ^ 2 < (1 + r) * b * (beta + b)
  U22 : (1 + beta) * p * x < beta - x
  twenty : ∃ z, 0 < z ∧ z < r * (x - p * y) / (p * (1 + x)) ∧
    beta * ((1 + x) * (p * (beta - n) + r) / (1 + p)) ≤ (beta - n + z) * (beta - x)
  eighteen : y ≤ 1 →
    ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (x * n + (1 + x) * t) ≤ (1 + beta) * x * n ∧
      b ≤ 1 + beta - x * (beta - n) / (1 + x)
  s29 : 1 ≤ y →
    let a := 1 + beta; let R := 1 + r; let N := n + y * R; let K := (beta - n + beta * r) / (R + n); let H1 := y * R - x * (n + t) - t
    (1 + x) * y * (R + n) * (b - y) + N * H1 + x * a * n * (beta + y) * r / K + x * y * (y - 1) * (R + n) ≤ x * a * n * (R + n + y - 1)
  nineteen : 1 ≤ y → y < 2 * (1 + beta) + 1 ∧ b ≤ y + (1 + beta) * (1 + (1 + r))
  farCut : 1 < y → FarCutFails n y beta b x t p r

theorem Shape.x0 (S : Shape) : 0 < S.x :=
  (mul_pos (S.p0.trans S.pj) S.y0).trans S.jx

/-- A solution of the six rows gives the inequalities (7), (12), (15), (16) and the inequalities of the shape. -/
theorem fiveRows (S : Shape) (M0 : Solution S) : Five S.n S.y S.beta S.b S.x S.t S.p S.r M0.v M0.l := by
  have x0 := S.x0
  obtain ⟨n, y, beta, b, x, t, p, r, j, n0, y0, beta0, t0, p0, r0, pj, jx, pbeta, Rpn, b1, yb, B0, e0, wall, H1', H2, H3, H4⟩ := S
  obtain ⟨q, l, sig, v, q0, l0, sig0, v0, vn, l1, S1, S2, S3, S4, S6, S9⟩ := M0
  dsimp only at *
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + beta := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + t := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + r := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t + v := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = d * (1 - l) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b - m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b - t := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = beta - x := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = beta - n - y * r := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = n - x + y * r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = n + y * R := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = beta - n + beta * r := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1, H1 = y * R - x * m - t := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + g := ⟨_, rfl⟩
  obtain ⟨K, hK'⟩ : ∃ K, K = F / (R + n) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = y * F + v * (beta + y) + (y * (d + R) + v) * l := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = q + beta * sig := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = q - sig := ⟨_, rfl⟩
  have R0 : 0 < R := by linarith
  have a0 : 0 < a := by linarith
  have d0 : 0 < d := by linarith
  have s0 : 0 < s := by linarith
  have W0 : 0 < W := hW ▸ mul_pos d0 (by linarith)
  have D0 : 0 < D := by have := mul_pos y0 r0; linarith
  have F0 : 0 < F := by have := mul_pos beta0 r0; linarith
  have N0 : 0 < N := hN ▸ add_pos n0 (mul_pos y0 R0)
  have Rn : 0 < R + n := by linarith
  have K0 : 0 < K := hK' ▸ div_pos F0 Rn
  have hK : K * (R + n) = F := by rw [hK', div_mul_cancel₀ _ Rn.ne']
  have H0 : 0 < H1 := by subst hH1 hm hR; linarith
  have Bn : 0 ≤ B := by subst hB hm; linarith
  have J2 : J = x * (b - 1) + (b - y) + H1 := by subst hJ hB hg hH1 hm hR; ring
  have J0 : 0 < J := by
    have := mul_nonneg x0.le (sub_nonneg.2 b1)
    linarith
  have pR : p * n < R := by linarith
  -- the rows in solved form
  have S9' : x * a * (q + K * sig) ≤ H1 * l + K * (x * a + H1) := by
    have e1 : K = (beta - n + beta * r) / (1 + r + n) := by rw [hK', hF, hR]
    rw [← e1] at S9
    have e2 : H1 * l + K * (x * a + H1) = (y * (1 + r) - x * (n + t) - t) * l + K * (x * (1 + beta - (n + t)) + y * (1 + r) - t) := by
      subst hH1 ha hm hR; ring
    rw [e2, ha]; exact S9
  have JBg : (1 + x) * (b - (n + t)) + (n - x + y * r) = J := by rw [hJ, hB, hg, hm]
  rw [JBg] at S2 S3
  have r1 : M + x * k ≤ e := row1 hM hk (he ▸ S1)
  have r2 : J * A ≤ x * a * d * (e - M + y * k) := by
    refine row2 (n := n) (beta := beta) (r := r) (q := q) (sig := sig) (D := D) (N := N) (u := a * x / J) (F := F) hd hD (by rw [he, hD])
      (by rw [hN, hR]) (by rw [hF, hD]) (by rw [hA, hR]) hM hk (div_mul_cancel₀ _ J0.ne') J0.le ?_
    rw [hd, he, hN, ha, hR]; exact S2
  have r3 : W * J ≤ B * x * a * (1 + k) := by
    refine row3 (C := a * B * x / J) hk (div_mul_cancel₀ _ J0.ne') J0.le ?_
    have e1 : a * B * x / J = (1 + beta) * x * (b - (n + t)) / J := by rw [ha, hB, hm]; ring
    have e2 : W = (1 - l) * (n - v) := by rw [hW, hd]; ring
    rw [e1, e2]; exact S3
  have r4 : a * d * (e - M) ≤ b * s * W - a * d * (v + y * r) - s ^ 2 * (beta + l) := by
    refine row4 (n := n) (t := t) (q := q) (sig := sig) (m := m) ha hm hd hs hW he hM ?_
    rw [ha, hd, hs, hm]; exact S4
  have r5 : x * a * (R * M + n * k) ≤ x * a * F + H1 * (F + (R + n) * l) :=
    row5 (beta := beta) (D := D) hR hD (by rw [hF, hD]) hK hM hk Rn.le S9'
  have r6 : J * A / (x + y) + a * d * (v + y * r) + s ^ 2 * (beta + l) ≤ b * s * W :=
    six rfl y0.le (add_pos x0 y0) a0.le d0.le r1 r2 r4
  have r7 := seven (beta := beta) hR hN he hF x0 N0 n0.le y0.le d0.le r2 r5 r4
  have Ny : N ≤ beta + y := by subst hN hR; linarith
  have r8 := eight ha hd hs hW hA J2 x0 N0 n0.le y0.le v0 d0.le l0 b1 yb H0.le F0.le R0.le Ny r7
  have Wn : W ≤ n := by
    have := mul_nonneg d0.le l0
    subst hW hd; linarith
  have r10 : beta * v ≤ b * t := by
    have b0 : 0 ≤ b := by linarith
    have h1 : 0 ≤ (b - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ beta * (2 * t * v + t ^ 2) :=
      mul_nonneg beta0.le (add_nonneg (mul_nonneg (by linarith) v0) (sq_nonneg _))
    have h3 : 0 ≤ s ^ 2 * l := mul_nonneg (sq_nonneg _) l0
    have h4 : 0 ≤ (b - 1) * n * y * (F + (d + R) * l) / N :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) n0.le) y0.le)
        (add_nonneg F0.le (mul_nonneg (by linarith) l0))) N0.le
    refine ten (rest := (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + (b - 1) * n * y * (F + (d + R) * l) / N)
      n0 b0 t0.le Wn (by linarith) (by linarith)
  -- the short edge
  obtain ⟨E, hE⟩ : ∃ E, E = R * (beta + l) - W := ⟨_, rfl⟩
  have r16 : t * m * (E - p * v * (beta + l)) ≤ (R - t) * s * (p * b * W - E - p * t * (beta + l)) := by
    refine sixteen hE ?_
    have e1 : W = (1 - l) * (n - v) := by rw [hW, hd]; ring
    rw [e1, hm, hR, hs]; exact S6
  have E2 : E = F + v + (R + d) * l := by subst hE hW hF hd hR; ring
  have r17 := seventeen hm hs hd hW E2 t0 n0 p0 (by linarith) v0 vn l0 F0 R0 beta0 H2 pR pbeta r16
  have r17b := seventeenB hm hs t0 n0 (by linarith : 0 < b) F0 R0 v0 beta0 pbeta r17.2.2 r10
  -- `y ≤ 1` and `1 ≤ y`
  have H1w : x * (n + t) + t ≤ y * R := by rw [hR]; exact H1'.le
  have r18 : y ≤ 1 → J * (x * n + (1 + x) * t) ≤ a * x * n := fun y1 =>
    eighteen ha hd hD (by rw [he, hD]) hR (by rw [hF, hD]) hA hM hk x0.le y0.le y1 beta0.le r0.le D0 J0.le q0 sig0 v0 d0.le l0 n0.le H1w r2
  have r18b : y ≤ 1 → b ≤ a - x * D / (1 + x) := fun y1 => by
    refine eighteenB (n := n) (beta := beta) (y := y) (t := t) (r := r) (J := J) ha hD (by rw [hJ, hB, hg, hm, sub_sub]) x0 n0 t0.le y0.le y1
      r0.le ?_ (hR ▸ H1w) (r18 y1)
    have := mul_pos y0 r0
    linarith
  have s29 : 1 ≤ y → (1 + x) * y * (R + n) * (b - y) + N * H1 + x * a * n * (beta + y) * r / K + x * y * (y - 1) * (R + n)
      ≤ x * a * n * (R + n + y - 1) := fun y1 => by
    have J3 : J = (1 + x) * (b - y) + H1 + x * (y - 1) := by rw [J2]; ring
    exact twentynine hd hN he hF hK hA J3 hM hk x0 a0 y1 yb beta0.le K0 H0.le R0.le (by subst he; linarith) sig0 v0 d0 l0 r2 S9'
  have xy : x * n < y * R := by
    have := mul_pos x0 t0
    subst hR; linarith
  have r19 : 1 ≤ y → y < 2 * a + 1 ∧ b ≤ y + a * (1 + R) := fun y1 => by
    refine nineteen hR hN x0 n0 y1 yb r0.le H0 a0 (by linarith) ?_ xy (s29 y1)
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg x0.le a0.le) n0.le) (by linarith)) r0.le) K0.le
  -- the stopped wall
  have j0 : 0 < j := p0.trans pj
  obtain ⟨z, hz⟩ : ∃ z, z = zed x y p r j := ⟨_, rfl⟩
  have zj : 0 < j + p * x := add_pos j0 (mul_pos p0 x0)
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos r0 (sub_pos.2 jx)) zj
  have zz : z * (j + p * x) = r * (x - j * y) := by rw [hz, zed, div_mul_cancel₀ _ zj.ne']
  have xpy : p * y < x := (mul_lt_mul_of_pos_right pj y0).trans jx
  have pz : p * z < r := by
    refine lt_of_mul_lt_mul_right ?_ zj.le
    have e1 : p * z * (j + p * x) = p * (r * (x - j * y)) := by rw [← zz]; ring
    have := mul_pos (mul_pos r0 j0) (add_pos one_pos (mul_pos p0 y0))
    rw [e1]; linarith
  have zlt : z < r * (x - p * y) / (p * (1 + x)) := by
    rw [lt_div_iff₀ (mul_pos p0 (by linarith))]
    refine lt_of_mul_lt_mul_right ?_ zj.le
    have e1 : z * (p * (1 + x)) * (j + p * x) = r * (x - j * y) * (p * (1 + x)) := by rw [← zz]; ring
    have := mul_pos (mul_pos (mul_pos r0 x0) (sub_pos.2 pj)) (add_pos one_pos (mul_pos p0 y0))
    rw [e1]; linarith
  obtain ⟨S', hS'⟩ : ∃ S', S' = height n y x p r j := ⟨_, rfl⟩
  have xS : x * S' = (1 + x) * (n - z) - g := by
    rw [hS', height, ← hz, hg]; field_simp; ring
  have P0 : 0 < 1 + p := by linarith
  have h20 : beta * ((1 + x) * (p * D + r) / (1 + p)) ≤ (D + z) * U := by
    refine twentyA (n := n) (x := x) (a := a) (g := g) (e := e) (S := S') (h := max 0 (n - z)) (f0 := e - (1 + x) * (p * D + r) / (1 + p))
      ha hU hD (by rw [hU, he, hg]; ring) xS rfl (hS' ▸ wall) x0 beta0
      (div_nonneg (mul_nonneg (by linarith) (add_nonneg (mul_pos p0 D0).le r0.le)) P0.le) rfl ?_ ?_
    · rw [← hz, ← hS', ← hD, ← hU, ← hg, ← ha] at H3
      have e1 : (1 - p * x) * (D - r) - r * (1 + p) * (x + y) = (1 + p) * (e - (1 + x) * (p * D + r) / (1 + p)) := by
        rw [he, hD]; field_simp; ring
      rw [e1, mul_assoc, mul_assoc] at H3
      exact le_of_mul_le_mul_left H3 P0
    · intro h0 S0
      have nz : n ≤ z := by
        have := le_max_right 0 (n - z)
        linarith
      refine twentyB (n := n) (y := y) (beta := beta) (b := b) (x := x) (p := p) (r := r) (a := a) (g := g) (F := F) (D := D) (z := z)
        ha hD (by rw [hF, hD]) hg n0 y0 x0 p0 r0 (by linarith) (by have := e0; linarith) nz (by rw [S0, mul_zero] at xS; linarith) zlt r17.2.1
        r18b ?_ (hR ▸ xy)
      intro y1
      rw [← hR]
      have h := s29 y1
      have h1 : 0 ≤ N * H1 := (mul_pos N0 H0).le
      have h2 : 0 ≤ x * a * n * (beta + y) * r / K :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg x0.le a0.le) n0.le) (by linarith)) r0.le) K0.le
      have h3 : 0 ≤ x * y * (y - 1) * (R + n) := mul_nonneg (mul_nonneg (mul_pos x0 y0).le (by linarith)) Rn.le
      linarith
  have r22 : a * p * x < U := twentyTwo ha hU x0 p0 r0 D0 z0 pz beta0 h20
  have U0 : 0 ≤ U := (mul_pos (mul_pos a0 p0) x0).le.trans r22.le
  -- the last two inequalities
  have r12 : c * U ≤ c * D - n * y * r + B * x * D
      + (x * a * d * e - J * y * F + x * a * max 0 (B * min (beta + y) (y * (1 + R / n)) + d * (y - 1)) * (e / (1 + x)))
        / min (beta + y) (y * (1 + R / n)) :=
    twelve (m := m) (w := n - W) (t := t) ha hm hB hc hd hD hU (by rw [he, hD]) hW rfl (by rw [hJ, hg]) hR hA rfl rfl rfl hM hk n0 x0.le y0 beta0.le r0.le Bn
      J0.le U0 q0 sig0 v0 vn l0 (he ▸ S1) r2 r3
  have r15 : W * J ≤ B * (x * a * (1 + K) + H1 * (K + l)) :=
    fifteen hk hK x0 a0 Bn Rn F0.le sig0 r3 S9'
  have Bpos : 0 < B := by
    refine Bn.lt_of_ne fun h => ?_
    rw [← h] at r3
    have := mul_pos W0 J0
    linarith
  have r9 : y ≤ 1 → beta * n * v + (b - 1) * v ^ 2 + beta * (2 * t * v + t ^ 2) + s ^ 2 * l + a * d * (y * r)
      + (b - 1) * (1 + x) * y * (F + (d + R) * l) / (x + y) ≤ b * t * W := fun y1 => by
    have Xn : n * (x + y) ≤ (1 + x) * (beta + y) := by
      have h1 := mul_le_mul_of_nonneg_left Ny (show 0 ≤ 1 + x by linarith)
      have e1 : (1 + x) * N - n * (x + y) = n * (1 - y) + y * R * (1 + x) := by rw [hN]; ring
      have h2 := mul_nonneg n0.le (sub_nonneg.2 y1)
      have h3 := mul_nonneg (mul_nonneg y0.le R0.le) (show 0 ≤ 1 + x by linarith)
      linarith
    exact nine ha hd hs hW hA J2 (add_pos x0 y0) x0.le y0.le v0 d0.le l0 b1 y1 H0.le F0.le R0.le beta0.le Xn r6
  subst hK' hA hN hF hH1 hJ hg he hD hU hc hB hE hW hs hd hR hm ha
  exact ⟨v0, vn, l0, l1, r7, r8, r9, r10, r12, r15, r16, Bpos, J0, xpy, r17.2.1, r17.1, r17b, r22, ⟨z, z0, zlt, h20⟩,
    fun y1 => ⟨r18 y1, r18b y1⟩, s29, r19, H4⟩

end MinimalityExtra.PentagonalBipyramid.FiveRows
