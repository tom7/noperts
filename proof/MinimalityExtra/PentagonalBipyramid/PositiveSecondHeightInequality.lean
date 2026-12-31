module

public import Mathlib

@[expose] public section

/-! # One inequality between nine positive numbers

The nine numbers `A B K l V U j n C` with the hypotheses `ScalarNumbers`
satisfy a strict inequality.  Abbreviations: `t = A - K`, `p = K l / (1 + l)`,
`β = t + p`, `δ = B - β`, `v = V + p`, `x = n + B`, `Y = l (A + U)`,
`c₀ = (1 + B) Y / (1 + j)`, `d₀ = c₀ - B + t`, `s = x - c₀`,
`P = C (n + t) / K + C - n`, `Z = min 1 (s / (1 + t - d₀))`. -/

namespace PositiveSecondHeightInequality

private lemma U_lt_one {l U C A : ℝ} (hA : 0 < A) (hl : 0 < l)
    (hC : 1 ≤ C) (h3 : U * (C + l) ≤ C - A * l) : U < 1 := by
  by_contra h
  have h1 : 1 ≤ U := not_lt.1 h
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ C + l by linarith), mul_pos hA hl]

private lemma C_ge {l U C A : ℝ} (hU : 0 < U) (_ : U < 1)
    (hC : 1 ≤ C) (h3 : U * (C + l) ≤ C - A * l) : U + l * (A + U) ≤ C := by
  nlinarith [mul_le_mul_of_nonneg_left hC (show 0 ≤ 1 - U by linarith)]

private lemma key27 {B V j Y h : ℝ} (hB : 0 < B) (hh : 0 < h) (hY : h * (1 + j) = Y)
    (hj : B + V + Y < j) :
    (1 + B) * h * (1 + B + V) < Y * (1 + B - (1 + B) * h) := by
  have h1 : h * (B + V + Y) < h * j := mul_lt_mul_of_pos_left hj hh
  have h2 : h * (1 + B + V + Y) < Y := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < 1 + B by linarith)]

private lemma K_lt_one {A B K l V U p t c Y : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hl : 0 < l) (hV : 0 < V) (hU1 : U < 1)
    (ht : t = A - K) (htpos : 0 < t) (hp : p * (1 + l) = K * l) (hY : Y = l * (A + U))
    (hbeta : t + p < B) (hc : p + K * B < c) (hc1 : c < 1 + B)
    (h27 : c * (1 + B + V) < Y * (1 + B - c)) : K < 1 := by
  by_contra hcon
  have hK1 : 1 ≤ K := not_lt.1 hcon
  have hKB : B ≤ K * B := by nlinarith
  have hppos : 0 < p := by
    have : 0 < p * (1 + l) := by rw [hp]; positivity
    exact pos_of_mul_pos_left this (by linarith)
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have h1p : 1 + B - c < 1 - p := by linarith
  have hY0 : 0 < Y := by
    rw [hY]; have : 0 < A := by linarith
    have hU0 : 0 < A + U := by
      by_contra hn
      have : Y ≤ 0 := by rw [hY]; exact mul_nonpos_of_nonneg_of_nonpos hl.le (not_lt.1 hn)
      have h0 : 0 < c * (1 + B + V) := mul_pos hc0 (by linarith)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg this (show 0 ≤ 1 + B - c by linarith)]
    positivity
  have h2 : p + K * B < Y * (1 - p) := by
    have hD : c ≤ c * (1 + B + V) := le_mul_of_one_le_right hc0.le (by linarith)
    have := mul_le_mul_of_nonneg_left h1p.le hY0.le
    linarith
  have hR : (1 + l) * (1 - p) ≤ 1 := by
    have : K * l ≥ l := le_mul_of_one_le_left hl.le hK1
    nlinarith
  have h3 : (1 + l) * (p + K * B) < Y := by
    have h4 := mul_lt_mul_of_pos_left h2 (show 0 < 1 + l by linarith)
    have h5 := mul_le_mul_of_nonneg_left hR hY0.le
    nlinarith
  have h6 : l + A * l ≤ K * (l + (1 + l) * (t + p)) := by
    have e : l + (1 + l) * (t + p) = l + t + A * l := by
      have : (1 + l) * p = K * l := by linarith
      rw [mul_add, this, ht]; ring
    rw [e]
    have : 0 ≤ l + t + A * l := by
      have : 0 < A := by linarith
      positivity
    exact le_trans (by linarith) (le_mul_of_one_le_left this hK1)
  have h7 : K * (l + (1 + l) * (t + p)) ≤ (1 + l) * (p + K * B) := by
    have : K * ((1 + l) * (t + p)) ≤ K * ((1 + l) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbeta.le (by linarith)) hK.le
    have e : (1 + l) * p = K * l := by linarith
    nlinarith
  have : l * U < l := by nlinarith
  nlinarith

private lemma key28 {A B K l U p t c Y : ℝ} (hY : Y = l * (A + U)) (ht : t = A - K)
    (hp : p * (1 + l) = K * l) (hc : B - (t + p) + p + K * B < c) (hcY : c < Y) :
    (1 + K) * (B - (t + p)) < l * (U + (t + p)) - K * (t + p) := by
  have e : Y - p = l * (U + (t + p)) := by
    have : p * l = K * l - p := by linarith
    rw [hY, ht]; linear_combination (-1 : ℝ) * hp
  linarith

private lemma key29 {B K l V U p t c Y : ℝ} (hK : 0 < K) (hp0 : 0 < p)
    (hdel : t + p < B) (ht : 0 < t) (hV : 0 < V)
    (hc : B - (t + p) + p + B * K < c) (hcB : 0 < c - B + t) (hY0 : 0 < Y)
    (h27 : c * (1 + B + V) < Y * (1 + B - c))
    (e : Y - p = l * (U + (t + p))) :
    (1 + K) * (B - (t + p)) * (1 + B + V) < l * (1 + t) * (U + (t + p)) := by
  have hD : 0 < 1 + B + V := by linarith
  have h1 := mul_lt_mul_of_pos_right hc hD
  have h2 : Y * (1 + B - c) < Y * (1 + t) := mul_lt_mul_of_pos_left (by linarith) hY0
  have h3 : p * (1 + t) ≤ p * (1 + B + V) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
  have h4 : K * (B - (t + p)) ≤ B * K := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 hD.le
  have h6 : (Y - p) * (1 + t) = l * (1 + t) * (U + (t + p)) := by rw [e]; ring
  nlinarith

private lemma M_gt {B K U C t : ℝ} (hC : U + (B - t + B * K) < C) :
    U + B - t < C - K * B := by linarith

private lemma M_big {A B K C U t : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (ht : t = A - K) (hM : U + B - t < C - K * B)
    (hU : 1 ≤ B + K * B → A < U) : 1 < (1 + K) * (C - K * B) := by
  by_cases h : (1 + K) * B < 1
  · have h1 : 1 - K * B ≤ C - K * B := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + K by linarith)
    nlinarith [mul_pos hK (show 0 < 1 - (1 + K) * B by linarith)]
  · have h' : 1 ≤ (1 + K) * B := not_lt.1 h
    have hAU := hU (by linarith)
    have h1 : K + B < C - K * B := by linarith
    have h2 : 1 < (1 + K) * (K + B) := by nlinarith
    exact lt_trans h2 (mul_lt_mul_of_pos_left h1 (by linarith))

private lemma key31 {B K C n t : ℝ} (hB : 0 < B) (hK : 0 < K) (ht : 0 < t) (hC : 1 ≤ C) (hn : 0 < n)
    (hnC : n ≤ C) (hM : 1 < B → B < C - K * B) :
    (C - K * B) * n < K * (C * (n + t) / K + C - n - B) := by
  have e : K * (C * (n + t) / K + C - n - B) = C * (n + t) + K * (C - n - B) := by
    field_simp; ring
  rw [e]
  have hCt : 0 < C * t := mul_pos (by linarith) ht
  by_cases h1 : 1 ≤ n
  · nlinarith [mul_nonneg hK.le (show 0 ≤ C - n by linarith),
      mul_nonneg (mul_nonneg hK.le hB.le) (show 0 ≤ n - 1 by linarith)]
  · have hn1 : 0 ≤ 1 - n := by linarith
    have h2 : 0 ≤ K * (C - 1) := mul_nonneg hK.le (by linarith)
    by_cases hB1 : B ≤ 1
    · nlinarith [mul_nonneg (mul_nonneg hK.le hn1) (show 0 ≤ 1 - B by linarith)]
    · have hB' : 1 < B := not_le.1 hB1
      have h3 : B < C := lt_trans (hM hB') (by linarith [mul_pos hK (lt_trans one_pos hB')])
      nlinarith [mul_pos hK (show 0 < C - B by linarith),
        mul_nonneg (mul_nonneg hK.le hn.le) (show 0 ≤ B - 1 by linarith)]

private lemma key32 {A B K l U C p t c Y : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hl : 0 < l) (hU : 0 < U) (hU1 : U < 1) (hC : 1 ≤ C)
    (hp0 : 0 < p) (ht : 0 < t) (hAK : t = A - K) (hbeta : t + p < B)
    (hUA : A * B < U) (hCY : U + Y ≤ C) (hY : Y = l * (A + U))
    (hc : B - (t + p) + p + B * K < c) (hcY : c < Y)
    (hM : 1 < B → B < C - K * B)
    (h28 : (1 + K) * (B - (t + p)) < l * (U + (t + p)) - K * (t + p)) :
    max 1 B * (1 + K) * (B - (t + p)) < l * (1 + (t + p)) * (C - K * B) := by
  have hb0 : 0 < t + p := by linarith
  have hKb : 0 < K * (t + p) := mul_pos hK hb0
  have h28' : (1 + K) * (B - (t + p)) < l * (1 + (t + p)) := by
    have := mul_lt_mul_of_pos_left hU1 hl
    nlinarith
  by_cases hB1 : 1 < B
  · rw [max_eq_right hB1.le]
    have h1 := mul_lt_mul_of_pos_left h28' hB
    have h2 := mul_lt_mul_of_pos_left (hM hB1) (mul_pos hl (show 0 < 1 + (t + p) by linarith))
    nlinarith
  · have hB1' : B ≤ 1 := not_lt.1 hB1
    rw [max_eq_left hB1', one_mul]
    refine lt_of_lt_of_le h28 ?_
    have hMlow : U + (B - (t + p)) + p < C - K * B := by
      have : B - (t + p) + p + B * K < Y := lt_trans hc hcY
      linarith
    have hM1 : 1 - K * B ≤ C - K * B := by linarith
    by_cases hlB : l * B ≤ 1
    · have h1 := mul_le_mul_of_nonneg_left hM1 hb0.le
      have h2 : U + (t + p) - (t + p) * (K * B) ≤ (1 + (t + p)) * (C - K * B) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hl.le
      have h4 : (l * B) * (K * (t + p)) ≤ 1 * (K * (t + p)) :=
        mul_le_mul_of_nonneg_right hlB hKb.le
      nlinarith
    · have hlB' : 1 < l * B := not_le.1 hlB
      have hl1 : 1 < l := lt_of_lt_of_le hlB' (mul_le_of_le_one_right hl.le hB1')
      have hKBU : K * B < U := by
        have : K * B < A * B := mul_lt_mul_of_pos_right (by linarith) hB
        linarith
      have h1 : l * U < Y - K * B := by
        have hA : 0 < A := by linarith
        have h2 : K * B < l * A := by
          have : K * B < K * l := mul_lt_mul_of_pos_left (by linarith) hK
          have : K * l < A * l := mul_lt_mul_of_pos_right (by linarith) hl
          linarith
        rw [hY]; linarith
      have h3 : (t + p) * (K * B) < l * U := by
        have h4 : (t + p) * (K * B) ≤ 1 * (K * B) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_pos hK hB).le
        have h5 : U ≤ l * U := le_mul_of_one_le_left hU.le hl1.le
        linarith
      have h6 : U + (t + p) * (K * B) < C - K * B := by linarith
      have h7 := mul_le_mul_of_nonneg_left hM1 hb0.le
      have h8 : U + (t + p) ≤ (1 + (t + p)) * (C - K * B) := by nlinarith
      have h9 := mul_le_mul_of_nonneg_left h8 hl.le
      nlinarith

/-- Without the quotient `r = δ / v`. -/
private lemma key33 {A K l V n x X M δ β F : ℝ}
    (hK : 0 < K) (hl : 0 < l) (hV : 0 < V) (hn : 0 < n) (hβ : 0 < β)
    (hKA : K < A) (h31 : M * n < K * X) (hM : 0 < M)
    (h32 : F * (1 + K) * δ < l * (1 + β) * M) (h8 : A * l * (X + V) < x * V) :
    F * (1 + K) * δ * n < (1 + β) * x * V := by
  have h1 := mul_lt_mul_of_pos_right h32 hn
  have h2 := mul_lt_mul_of_pos_left h31 (mul_pos hl (show 0 < 1 + β by linarith))
  have hX : 0 < X := pos_of_mul_pos_right (lt_trans (mul_pos hM hn) h31) hK.le
  have h3 : K * l * X ≤ A * l * (X + V) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hKA.le hl.le) (by linarith) hX.le
      (mul_pos (lt_trans hK hKA) hl).le
  have h4 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h3 h8) (show 0 < 1 + β by linarith)
  nlinarith

private lemma key34 {B K V n x r δ β p : ℝ} (hK : 0 < K) (hV : 0 < V) (hp : 0 ≤ p) (hn : 1 ≤ n) (hr : 0 < r)
    (hrv : r * (V + p) = δ)
    (h33 : max 1 B * (1 + K) * δ * n < (1 + β) * x * V) (hrδ : 0 < δ) :
    B + B ^ 2 + r * ((n + V) ^ 2 - (n + V) + B * (n - 1))
      < B * (1 + B) + δ * (2 * n + V) + (1 + β) * x * n / (1 + K) := by
  have hrV : r * V ≤ δ := by rw [← hrv]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hF : n ^ 2 - n + B * (n - 1) ≤ max 1 B * n ^ 2 := by
    by_cases h : B ≤ 1
    · rw [max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ n - 1 by linarith)]
    · have h' : 1 < B := not_le.1 h
      rw [max_eq_right h'.le]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ B - 1 by linarith) (show 0 ≤ n by linarith))
        (show 0 ≤ n - 1 by linarith)]
  have hQ : r * (max 1 B * n ^ 2) < (1 + β) * x * n / (1 + K) := by
    rw [lt_div_iff₀ (by linarith)]
    have hv : 0 < V + p := by linarith
    have h1 : (r * max 1 B * n * (1 + K)) * (V + p) < (1 + β) * x * V := by
      have e : (r * max 1 B * n * (1 + K)) * (V + p) = max 1 B * (1 + K) * δ * n := by
        rw [← hrv]; ring
      rw [e]; exact h33
    have hpos : 0 < (1 + β) * x * V := lt_trans (by
      have : (0:ℝ) < max 1 B := lt_of_lt_of_le one_pos (le_max_left _ _)
      positivity) h33
    have h2 : 0 < (1 + β) * x := pos_of_mul_pos_left hpos hV.le
    have h3 : r * max 1 B * n * (1 + K) < (1 + β) * x := by
      refine lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 ?_) hv.le
      exact mul_le_mul_of_nonneg_left (by linarith) h2.le
    have h4 := mul_lt_mul_of_pos_right h3 (show 0 < n by linarith)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hF hr.le
  have h2 := mul_le_mul_of_nonneg_right hrV hV.le
  have h3 := mul_le_mul_of_nonneg_right hrV (show 0 ≤ 2 * n by linarith)
  nlinarith [mul_nonneg hr.le hV.le]

private lemma key35 {A K l U p δ β : ℝ}
    (hK : 0 < K) (hK1 : K < 1) (hl : 0 < l) (hU : 0 < U) (hU1 : U < 1) (hKA : K < A)
    (hp : p * (1 + l) = K * l) (hp0 : 0 < p) (hδ : 0 < δ) (hβ : 0 < β)
    (hUY : K * (l * (A + U)) < U)
    (h28 : (1 + K) * δ < l * (U + β)) :
    2 * δ * K < (δ + p) * (1 + β) := by
  have e : (δ + p) * (1 + β) = δ + p + δ * β + p * β := by ring
  have hpb : 0 < p * β := mul_pos hp0 hβ
  have hdb : 0 < δ * β := mul_pos hδ hβ
  by_cases h : 2 * K ≤ 1
  · have := mul_le_mul_of_nonneg_left h hδ.le
    nlinarith
  · have h2 : 0 < 2 * K - 1 := by linarith [not_le.1 h]
    have h3 : K * (1 + K) * l < 1 := by
      have h4 : K * (l * (K + U)) < U := by
        refine lt_of_le_of_lt ?_ hUY
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hl.le) hK.le
      have h5 : U * (1 + K) ≤ K + U := by nlinarith
      have h6 : K * l * (U * (1 + K)) ≤ K * l * (K + U) :=
        mul_le_mul_of_nonneg_left h5 (mul_pos hK hl).le
      have h7 : (K * (1 + K) * l) * U < 1 * U := by nlinarith
      exact lt_of_mul_lt_mul_right h7 hU.le
    have h4 : (2 * K - 1) * (1 + l) ≤ K * (1 + K) := by
      have hq : 0 < K * (1 + K) := mul_pos hK (by linarith)
      have h5 : (2 * K - 1) * (1 + l) * (K * (1 + K)) ≤ (2 * K - 1) * (K * (1 + K) + 1) := by
        have := mul_le_mul_of_nonneg_left h3.le h2.le
        nlinarith
      have h6 : (2 * K - 1) * (K * (1 + K) + 1) ≤ K * (1 + K) * (K * (1 + K)) := by
        have h7 : 0 < K ^ 4 - K + 1 := by
          have := pow_pos hK 4
          linarith
        nlinarith
      exact le_of_mul_le_mul_right (le_trans h5 h6) hq
    have h5 : (2 * K - 1) * l ≤ p * (1 + K) := by
      have h6 := mul_le_mul_of_nonneg_left h4 hp0.le
      have e1 : p * ((2 * K - 1) * (1 + l)) = K * ((2 * K - 1) * l) := by
        linear_combination (2 * K - 1) * hp
      have e2 : p * (K * (1 + K)) = K * (p * (1 + K)) := by ring
      exact le_of_mul_le_mul_left (by linarith) hK
    have h6 : (2 * K - 1) * ((1 + K) * δ) < (2 * K - 1) * (l * (1 + β)) := by
      refine mul_lt_mul_of_pos_left (lt_trans h28 ?_) h2
      exact mul_lt_mul_of_pos_left (by linarith) hl
    have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1 + β by linarith)
    have h8 : (2 * K - 1) * δ < p * (1 + β) := by
      refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ 1 + K by linarith)
      nlinarith
    nlinarith

private lemma key36 {A B K V U C n Y : ℝ}
    (hK : 0 < K) (hKA : K < A) (hB : 0 < B) (hV : 0 < V) (hY0 : 0 ≤ Y)
    (hU : A * (B + V + Y) < U) (hn : n < U + Y) (hC : U + Y ≤ C) :
    K * (n + B + V) + (1 + K) * Y < (1 + K) * C := by
  have h1 : K * (B + V + Y) ≤ A * (B + V + Y) :=
    mul_le_mul_of_nonneg_right hKA.le (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hC (show 0 ≤ 1 + K by linarith)
  have h3 := mul_lt_mul_of_pos_left hn hK
  nlinarith

/-- Cleared of denominators. -/
private lemma key37 {B K V Y c δ β p : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hV : 0 < V) (hδ : 0 < δ) (hp : 0 < p) (hβ : 0 < β)
    (hc : δ + p + B * K < c) (hsum : δ + β = B)
    (hcY : c < Y)
    (h27 : c * (1 + B + V) < Y * (1 + B - c)) :
    (K * B + δ + p) * (1 + β) + 2 * B * K * δ + δ * V < Y * (1 + β) := by
  have hBK : 0 < B * K := mul_pos hB hK
  have hc0 : 0 < c := by linarith
  have h1 : c * (V + c) < (Y - c) * (1 + B - c) := by nlinarith
  have h2 : 1 + B - c < 1 + β := by linarith
  have h3 : (Y - c) * (1 + B - c) ≤ (Y - c) * (1 + β) :=
    mul_le_mul_of_nonneg_left h2.le (by linarith)
  have h4 : δ * V ≤ c * V := mul_le_mul_of_nonneg_right (by linarith) hV.le
  have h5 : (δ + B * K) * (δ + B * K) ≤ c * c :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hc0.le
  have h6 : 2 * B * K * δ ≤ (δ + B * K) * (δ + B * K) := by
    nlinarith [sq_nonneg (δ - B * K), mul_pos hBK hδ]
  have h7 := mul_lt_mul_of_pos_right hc (show 0 < 1 + β by linarith)
  nlinarith

/-- The case `1 ≤ n`, after `key36` and `key37`. -/
private lemma final_ge {B K V C n x Y δ β p t Q : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hK1 : K < 1) (hV : 0 < V) (hn : 1 ≤ n) (hx : x = n + B)
    (hδ : 0 < δ) (hβ : 0 < β) (ht : 0 < t) (hC : 1 ≤ C) (hnC : n ≤ C)
    (hsum : δ + β = B)
    (h36 : K * (n + B + V) + (1 + K) * Y < (1 + K) * C)
    (h35 : 2 * δ * K < (δ + p) * (1 + β))
    (h37 : (K * B + δ + p) * (1 + β) + 2 * B * K * δ + δ * V < Y * (1 + β))
    (h34 : Q < B * (1 + B) + δ * (2 * n + V) + (1 + β) * x * n / (1 + K)) :
    Q < (1 + β) * (C * (n + t) / K + C - n) := by
  have hb1 : 0 < 1 + β := by linarith
  have h1 : (1 + β) * (x / (1 + K) + Y / K) < (1 + β) * (C / K) := by
    refine mul_lt_mul_of_pos_left ?_ hb1
    rw [div_add_div _ _ (by positivity) hK.ne', div_lt_div_iff₀ (by positivity) hK]
    have h2 : x * K + (1 + K) * Y < (1 + K) * C := by
      have := mul_pos hK hV
      rw [hx]; nlinarith
    exact (by
      have := mul_lt_mul_of_pos_right h2 hK
      nlinarith)
  have h2 : (1 + β) * B + 2 * δ + 2 * B * δ + δ * V / K < (1 + β) * (Y / K) := by
    rw [← mul_div_assoc, lt_div_iff₀ hK]
    have e : ((1 + β) * B + 2 * δ + 2 * B * δ + δ * V / K) * K
        = (1 + β) * B * K + 2 * δ * K + 2 * B * K * δ + δ * V := by
      field_simp
    rw [e]; nlinarith
  have h3 : (1 + β) * (x / (1 + K)) + ((1 + β) * B + 2 * δ + 2 * B * δ + δ * V / K)
      < (1 + β) * (C / K) := by
    rw [mul_add] at h1; linarith
  have h4 := mul_lt_mul_of_pos_left h3 (show 0 < n by linarith)
  have h5 : δ * V ≤ n * (δ * V / K) := by
    have h6 : δ * V ≤ δ * V / K := by
      rw [le_div_iff₀ hK]
      exact mul_le_of_le_one_right (mul_pos hδ hV).le hK1.le
    exact le_trans h6 (le_mul_of_one_le_left (div_nonneg (mul_pos hδ hV).le hK.le) hn)
  have h7 : B * (1 + B) ≤ n * ((1 + β) * B + 2 * B * δ) := by
    have h8 : B * (1 + B) ≤ (1 + β) * B + 2 * B * δ := by
      have := mul_pos hB hδ
      have e : B * (1 + B) = (1 + β) * B + B * δ := by rw [← hsum]; ring
      linarith
    refine le_trans h8 (le_mul_of_one_le_left ?_ hn)
    have := mul_pos hB hδ
    have := mul_pos hb1 hB
    linarith
  have h9 : n * ((1 + β) * (C / K)) ≤ (1 + β) * (C * (n + t) / K + C - n) := by
    have e : C * (n + t) / K = n * (C / K) + C * t / K := by field_simp
    have : 0 ≤ C * t / K := div_nonneg (mul_nonneg (by linarith) ht.le) hK.le
    have h10 : n * (C / K) ≤ C * (n + t) / K + C - n := by linarith
    have := mul_le_mul_of_nonneg_left h10 hb1.le
    linarith
  have e1 : (1 + β) * x * n / (1 + K) = n * ((1 + β) * (x / (1 + K))) := by ring
  nlinarith

private lemma key_x {B V c n Y : ℝ} (h6 : Y ≤ n + B) (hc1 : c < 1 + B)
    (h27 : c * (1 + B + V) < Y * (1 + B - c)) :
    c * (1 + B + (n + V + B)) < (n + B) * (1 + B) := by
  have h9 : Y * (1 + B - c) ≤ (n + B) * (1 + B - c) :=
    mul_le_mul_of_nonneg_right h6 (by linarith)
  have h10 := lt_of_lt_of_le h27 h9
  linear_combination h10

private lemma key38 {B K C n t c x z q : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hC : 1 ≤ C) (hn : 0 < n)
    (hq : 0 < q) (hz : z * (1 + B + q) = x * q) (h2 : c * (1 + B + q) < x * (1 + B))
    (hd0 : B * K < c - B + t) (hx : x = n + B) :
    z < x - c ∧ c - B + t < n + t - z ∧ B * K < n + t - z ∧
      C * (1 - n) + C * z / K ≤ C * (n + t) / K + C - n - B := by
  have hH : 0 < 1 + B + q := by linarith
  have h1 : z < x - c := by
    refine lt_of_mul_lt_mul_right ?_ hH.le
    nlinarith
  have h3 : c - B + t < n + t - z := by linarith
  have h4 : B * K < n + t - z := lt_trans hd0 h3
  refine ⟨h1, h3, h4, ?_⟩
  have e : C * (n + t) / K + C - n - B - (C * (1 - n) + C * z / K)
      = C * (n + t - z) / K + (C - 1) * n - B := by
    field_simp; ring
  have h5 : B ≤ C * (n + t - z) / K := by
    rw [le_div_iff₀ hK]
    have h6 : n + t - z ≤ C * (n + t - z) :=
      le_mul_of_one_le_left (lt_trans (mul_pos hB hK) h4).le hC
    linarith
  have h7 : 0 ≤ (C - 1) * n := by
    exact mul_nonneg (by linarith) hn.le
  linarith

private lemma key43 {D K f x z q X H : ℝ}
    (hK : 0 < K) (hf : 0 < f) (hx : 0 < x) (hz : 0 < z) (hq : 0 < q)
    (hD : D = x + f) (hH : H = D + x) (hzH : z * H = x * q) (hxq : x ≤ q) (hfD : f ≤ D)
    (hX : f + z / K ≤ X) :
    H * f ≤ (1 + K) * D * X := by
  have hD0 : 0 < D := by linarith
  have hH0 : 0 < H := by linarith
  have h1 : x ^ 2 * f ≤ 4 * D ^ 2 * z := by
    refine le_of_mul_le_mul_right ?_ hH0
    have e : 4 * D ^ 2 * z * H = x * (4 * D ^ 2 * q) := by
      linear_combination (4 * D ^ 2) * hzH
    rw [e]
    have h2 : x * f * H ≤ 4 * D ^ 2 * q := by
      have h3 : x * f ≤ q * D := mul_le_mul hxq hfD hf.le hq.le
      have h4 : H ≤ 2 * D := by linarith
      have h5 := mul_le_mul h3 h4 hH0.le (mul_pos hq hD0).le
      nlinarith [mul_pos hq (pow_pos hD0 2)]
    have := mul_le_mul_of_nonneg_left h2 hx.le
    nlinarith
  have h2 : x * f * K ≤ D * (K ^ 2 * f + z) := by
    have h3 : (x * f * K) ^ 2 ≤ (D * (K ^ 2 * f + z)) ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K ^ 2 * f by positivity)
      nlinarith [sq_nonneg (D * (K ^ 2 * f - z))]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h3
  have h5 : x * f ≤ D * (K * f + z / K) := by
    have e : D * (K * f + z / K) = D * (K ^ 2 * f + z) / K := by field_simp
    rw [e, le_div_iff₀ hK]; exact h2
  have h6 : D * (f + z / K) * (1 + K) ≤ D * X * (1 + K) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hD0.le) (by linarith)
  have e : D * (f + z / K) * (1 + K) = D * f + D * (K * f + z / K) + D * z := by
    field_simp; ring
  have h7 : 0 ≤ D * z := (mul_pos hD0 hz).le
  have e2 : H * f = D * f + x * f := by rw [hH]; ring
  nlinarith

private lemma key40 {A B K V U n x t δ β X M D : ℝ}
    (hK : 0 < K) (hK1 : K < 1) (hV : 0 < V) (hn : 0 < n) (ht : 0 < t)
    (hAK : t = A - K) (hX : 0 < X) (hδ : 0 < δ) (hβ : 0 < β) (hU : 0 < U)
    (hUw : U ≤ n + V) (hsum : δ + β = B) (hxD : x ≤ D) (hD : 0 < D)
    (h31 : M * n < K * X) (hM : 1 < (1 + K) * M)
    (h42 : δ * (1 + K) * D * A * (X + V) < x * (1 + t) * (U + β) * V)
    (p : ℝ) (hp : 0 < p) :
    δ * (n + V) ≤ (n + V + B) * (V + p) := by
  have hKt : K * (1 + t) ≤ A := by
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - K by linarith)]
  have h1 : (1 + t) * (M * n) < A * (X + V) := by
    have h2 := mul_lt_mul_of_pos_left h31 (show 0 < 1 + t by linarith)
    have h3 := mul_le_mul_of_nonneg_right hKt hX.le
    have h4 : 0 < A * V := mul_pos (by linarith) hV
    nlinarith
  have h5 : δ * D * M * n * (1 + K) < x * (U + β) * V := by
    have h6 := mul_lt_mul_of_pos_left h1 (show 0 < δ * (1 + K) * D by positivity)
    have h7 : (δ * D * M * n * (1 + K)) * (1 + t) < (x * (U + β) * V) * (1 + t) := by
      nlinarith
    exact lt_of_mul_lt_mul_right h7 (by linarith)
  have h8 : δ * D * n < x * (U + β) * V := by
    have h9 : δ * D * n * 1 ≤ δ * D * n * ((1 + K) * M) :=
      mul_le_mul_of_nonneg_left hM.le (by positivity)
    nlinarith
  have h10 : δ * n < (U + β) * V := by
    have h11 : x * (U + β) * V ≤ D * (U + β) * V := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxD (by linarith)) hV.le
    have h12 : (δ * n) * D < ((U + β) * V) * D := by nlinarith
    exact lt_of_mul_lt_mul_right h12 hD.le
  have h13 : (U + β) * V ≤ (n + V + β) * V :=
    mul_le_mul_of_nonneg_right (by linarith) hV.le
  have h14 : 0 ≤ (n + V + B) * p := by
    have : 0 < B := by linarith
    positivity
  have e : (n + V + B) * V = (n + V + β) * V + δ * V := by rw [← hsum]; ring
  nlinarith

/-- Cleared of denominators. -/
private lemma key41 {A B V x z q f H δ p T Us X D K v : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hp : 0 < p) (hq : 0 < q) (hf : 0 < f)
    (hH : 0 < H) (hT : 0 < T) (hUs : 0 < Us) (hx : 0 < x)
    (hv : v = V + p) (hB : 0 < B)
    (hfq : V * B ≤ f * q) (hzH : z * H = x * q)
    (h43 : H * f ≤ (1 + K) * D * (X + V))
    (h42 : δ * (1 + K) * D * A * (X + V) < x * T * Us * V) :
    δ * A * (f * q + p * B) < T * Us * z * v := by
  have h1 : V * (f * q + p * B) ≤ v * (f * q) := by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hfq hp.le]
  have hW : 0 < f * q + p * B := by positivity
  have h2 : δ * A * (H * f) * (f * q + p * B)
      ≤ δ * A * ((1 + K) * D * (X + V)) * (f * q + p * B) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h43 (mul_pos hδ hA).le) hW.le
  have h3 := mul_lt_mul_of_pos_right h42 hW
  have h4 : x * T * Us * (V * (f * q + p * B)) ≤ x * T * Us * (v * (f * q)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (δ * A * (f * q + p * B)) * (H * f) < (T * Us * v * x * q) * f := by nlinarith
  have h6 : (δ * A * (f * q + p * B)) * H < (T * Us * v * x * q) := by
    refine lt_of_mul_lt_mul_right ?_ hf.le
    nlinarith
  have h7 : (T * Us * v * x * q) = (T * Us * z * v) * H := by
    linear_combination (-(T * Us * v)) * hzH
  rw [h7] at h6
  exact lt_of_mul_lt_mul_right h6 hH.le

private lemma key48 {A B K V U C n l Y t : ℝ}
    (hK : 0 < K) (hK1 : K < 1) (hKA : K < A) (hB : 0 < B) (hV : 0 < V) (hn : 0 < n) (hU : 0 < U) (hC : 1 ≤ C) (ht : t = A - K)
    (hY : Y = l * (A + U)) (hYBK : B * K < Y)
    (h7 : U ≤ n + V) (hUA : A * B < U) (hBw : n + V < B)
    (h8 : A * l * (C * (n + t) / K + C - n - B + V) < (n + B) * V)
    (hX : 0 < C * (n + t) / K + C - n - B) :
    2 * A < 5 * (n + V) := by
  set w := n + V with hw
  set X := C * (n + t) / K + C - n - B with hXdef
  have hA : 0 < A := lt_trans hK hKA
  have h1 : (n + B) * V ≤ B * w := by
    have : n * V ≤ n * B := mul_le_mul_of_nonneg_left (by linarith) hn.le
    rw [hw]; nlinarith
  have h2 : A * K * (X + V) < w * (A + U) := by
    have h3 : A * (B * K) * (X + V) ≤ A * (l * (A + U)) * (X + V) := by
      rw [← hY]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYBK.le hA.le) (by linarith)
    have h4 := mul_lt_mul_of_pos_right (lt_of_lt_of_le h8 h1) (show 0 < A + U by linarith)
    have h5 : (A * K * (X + V)) * B < (w * (A + U)) * B := by nlinarith
    exact lt_of_mul_lt_mul_right h5 hB.le
  have h6 : A - K * B ≤ K * (X + V) := by
    have e : K * (X + V) - (A - K * B) = (C - 1) * (n + A) + (1 - K) * n + K * V := by
      rw [hXdef, ht]; field_simp; ring
    have h9 : 0 ≤ (C - 1) * (n + A) := mul_nonneg (by linarith) (by linarith)
    have h10 : 0 ≤ (1 - K) * n := mul_nonneg (by linarith) hn.le
    have h11 := mul_pos hK hV
    linarith
  have h12 : A * (A - K * B) < w * (A + w) := by
    have h13 := mul_le_mul_of_nonneg_left h6 hA.le
    have h14 : w * (A + U) ≤ w * (A + w) :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hw]; linarith)
    nlinarith
  have h15 : K * B < w := by
    have : K * B < A * B := mul_lt_mul_of_pos_right hKA hB
    linarith
  have h16 : A * (A - w) ≤ A * (A - K * B) := mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h17 : A ^ 2 < w ^ 2 + 2 * A * w := by nlinarith
  by_contra hcon
  have h18 : 0 ≤ (2 * A - 5 * w) * (2 * A + w) :=
    mul_nonneg (by linarith [not_lt.1 hcon]) (by rw [hw]; linarith)
  nlinarith [pow_pos (show 0 < w by rw [hw]; linarith) 2]

/-- Multiplied by `A`. -/
private lemma key45 {A B K U C t p β δ w : ℝ}
    (hK : 0 < K) (hK1 : K < 1) (hKA : K < A) (hB : 0 < B) (hw : 0 < w)
    (hC : 1 ≤ C) (ht : t = A - K) (ht0 : 0 < t) (hp : 0 < p) (hpK : p < K) (hU : 0 < U)
    (hβ : β = t + p) (hδ : δ = B - β) (hδ0 : 0 < δ) (hUw : U ≤ w)
    (hC' : U + (δ + p + B * K) < C)
    (h48 : w < B → 2 * A < 5 * w) :
    A * β ^ 2 < 4 * B * w * (A * (1 + β) * C - (1 + t) * K * (U + β)) := by
  have hA : 0 < A := lt_trans hK hKA
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβB : β < B := by linarith
  have hβA : β < A := by rw [hβ, ht]; linarith
  set E := A * (1 + β) * C - (1 + t) * K * (U + β) with hE
  have hKt : K * (1 + t) ≤ A := by
    nlinarith [mul_nonneg ht0.le (show 0 ≤ 1 - K by linarith)]
  have h46 : A * (1 - w) ≤ E := by
    have h1 : A * (1 + β) * 1 ≤ A * (1 + β) * C :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    have h3 : (1 + t) * K * (U + β) ≤ A * (U + β) := by
      rw [mul_comm (1 + t) K]
      exact mul_le_mul_of_nonneg_right hKt (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hUw hA.le
    nlinarith
  have h47 : A * (p + 3 * t / 4) < E := by
    have e : E = A * p * C + (1 + t) * (t * C + K * (C - U - β)) := by
      rw [hE, hβ, ht]; ring
    have h1 : t * (1 - K + K ^ 2) < t * C + K * (C - U - β) := by
      have h2 : δ - t + B * K < C - U - β := by rw [hβ]; linarith
      have h3 := mul_lt_mul_of_pos_left h2 hK
      have h4 : t ≤ t * C := le_mul_of_one_le_right ht0.le hC
      have h5 : K ^ 2 * t ≤ K ^ 2 * B :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
      have h6 := mul_pos hK hδ0
      nlinarith
    have h2 : 3 * t / 4 ≤ t * (1 - K + K ^ 2) := by
      nlinarith [mul_nonneg ht0.le (sq_nonneg (2 * K - 1))]
    have h3 : A * (3 * t / 4) ≤ (1 + t) * (3 * t / 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : (1 + t) * (3 * t / 4) < (1 + t) * (t * C + K * (C - U - β)) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h1) (by linarith)
    have h5 : A * p * 1 ≤ A * p * C := mul_le_mul_of_nonneg_left hC (mul_pos hA hp).le
    rw [e]; nlinarith
  have hE34 : A * (3 * β / 4) < E := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hA.le) h47
    rw [hβ]; linarith
  have hE0 : 0 < E := lt_trans (by positivity) hE34
  by_cases h13 : 1 ≤ 3 * w
  · have h1 : β ≤ 3 * B * w := by
      have := mul_le_mul_of_nonneg_left h13 hB.le
      linarith
    have h2 : A * β ^ 2 ≤ A * β * (3 * B * w) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_pos hA hβ0).le
      nlinarith
    have h3 := mul_lt_mul_of_pos_left hE34 (show 0 < 4 * B * w by positivity)
    nlinarith
  · have h13' : 3 * w < 1 := not_le.1 h13
    have h1 : A * (2 / 3) < E := by
      have := mul_lt_mul_of_pos_left (show (2:ℝ)/3 < 1 - w by linarith) hA
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 4 * B * w by positivity)
    refine lt_of_le_of_lt ?_ h2
    by_cases hBw : B ≤ w
    · have h3 : β ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβ0.le hβB.le 2
      have h4 : B ^ 2 ≤ B * w := by rw [sq]; exact mul_le_mul_of_nonneg_left hBw hB.le
      have h5 := mul_le_mul_of_nonneg_left (le_trans h3 h4) hA.le
      have h6 : 0 < A * B * w := by positivity
      nlinarith
    · have h3 := h48 (not_le.1 hBw)
      have h4 : β ^ 2 ≤ A * B := by
        rw [sq]; exact mul_le_mul hβA.le hβB.le hβ0.le hA.le
      have h5 := mul_le_mul_of_nonneg_left h4 hA.le
      have h6 : A ≤ 8 / 3 * w := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos hA hB).le
      nlinarith

/-- `e N < E z² / K`. -/
private lemma key49 {B K n t p β δ r w q z e Es d : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hw : 0 < w) (he : 0 < e) (he1 : e < 1) (hz : 0 < z)
    (hr : 0 < r) (hp : 0 < p) (hpn : p < n) (hβ : β = t + p) (hβ0 : 0 < β)
    (hrw : δ ≤ r * w)
    (hq : q = B + w) (h40 : r * w ≤ q) (hsum : δ + β = B)
    (hd : d = n + t - z) (hdBK : B * K < d)
    (h45 : β ^ 2 < 4 * B * w * Es) :
    e * ((z - n) * (q - r * w) - β * w - r * p * w - r * z * (n - p)) < Es * z ^ 2 / K := by
  set N := (z - n) * (q - r * w) - β * w - r * p * w - r * z * (n - p) with hN
  have hEs : 0 < Es :=
    pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg β) h45) (by positivity)
  have hR : 0 < Es * z ^ 2 / K := by positivity
  by_cases hN0 : N ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos he.le hN0) hR
  have hN0' : 0 < N := not_le.1 hN0
  have hzn : n < z := by
    by_contra hcon
    have h1 : (z - n) * (q - r * w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hcon]) (by linarith)
    have h2 : 0 < β * w := mul_pos hβ0 hw
    have h3 : 0 < r * p * w := by positivity
    have h4 : 0 ≤ r * z * (n - p) := mul_nonneg (mul_pos hr hz).le (by linarith)
    linarith
  have e1 : N = (z - n) * (B - r * w) - (d + p) * w - r * p * w - r * z * (n - p) := by
    rw [hN, hq, hd, hβ]; ring
  have h1 : (z - n) * (B - r * w) ≤ z * β := by
    have h2 : (z - n) * (B - r * w) ≤ (z - n) * β :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (z - n) * β ≤ z * β := mul_le_mul_of_nonneg_right (by linarith) hβ0.le
    linarith
  have h2 : N < z * β - B * K * w := by
    have h3 : B * K * w < (d + p) * w := mul_lt_mul_of_pos_right (by linarith) hw
    have h4 : 0 < r * p * w := by positivity
    have h5 : 0 ≤ r * z * (n - p) := mul_nonneg (mul_pos hr hz).le (by linarith)
    linarith
  have h3 : e * N < N := by
    have := mul_lt_mul_of_pos_right he1 hN0'
    linarith
  have h4 : 4 * B * K * w * N < β ^ 2 * z ^ 2 := by
    have h5 := mul_lt_mul_of_pos_left h2 (show 0 < 4 * B * K * w by positivity)
    nlinarith [sq_nonneg (β * z - 2 * B * K * w)]
  have h5 : β ^ 2 * z ^ 2 < 4 * B * w * Es * z ^ 2 :=
    mul_lt_mul_of_pos_right h45 (pow_pos hz 2)
  have h6 : N < Es * z ^ 2 / K := by
    rw [lt_div_iff₀ hK]
    refine lt_of_mul_lt_mul_left (a := 4 * B * w) ?_ (by positivity)
    nlinarith
  linarith

/-- The case `n < 1`: an identity and the assembly. -/
private lemma final_lt {B V C K A n t p β δ r z U s X : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hβ0 : 0 < β) (hC : 1 ≤ C) (hz : 0 < z) (hr : 0 < r)
    (he : n < 1) (hzs : z < s) (hrv : r * (V + p) = δ) (hsum : δ + β = B)
    (hzH : z * (1 + B + (n + V + B)) = (n + B) * (n + V + B))
    (h41 : δ * A * ((V + (1 - n)) * (n + V + B) + p * B) < (1 + t) * (U + β) * z * (V + p))
    (h49 : (1 - n) * ((z - n) * (n + V + B - r * (n + V)) - β * (n + V) - r * p * (n + V)
        - r * z * (n - p))
      < ((1 + β) * C - (1 + t) * (K / A) * (U + β)) * z ^ 2 / K)
    (h38 : C * (1 - n) + C * z / K ≤ X) (hv : 0 < V + p) :
    B + B ^ 2 * (1 + (1 - n) / s)
      + r * ((n + V) ^ 2 * (1 + (1 - n) / s) - (n + V) + B * (1 - n))
      < (1 + β) * (X + B) := by
  set e := 1 - n with he'
  set w := n + V with hw
  set q := n + V + B with hq
  have he0 : 0 < e := by rw [he']; linarith
  have hQz : B + B ^ 2 * (1 + e / s) + r * (w ^ 2 * (1 + e / s) - w + B * e)
      ≤ B + B ^ 2 + r * w * (w - 1) + e * ((B ^ 2 + r * w ^ 2) / z + r * B) := by
    have h1 : e / s ≤ e / z := div_le_div_of_nonneg_left he0.le hz hzs.le
    have h2 : 0 ≤ B ^ 2 + r * w ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg hr.le (sq_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e1 : e * ((B ^ 2 + r * w ^ 2) / z + r * B) = (B ^ 2 + r * w ^ 2) * (e / z) + e * r * B := by
      ring
    rw [e1]; nlinarith
  refine lt_of_le_of_lt hQz ?_
  set N := (z - n) * (q - r * w) - β * w - r * p * w - r * z * (n - p) with hN
  have h44 : B + B ^ 2 + r * w * (w - 1) + e * ((B ^ 2 + r * w ^ 2) / z + r * B)
      = B + β * B + (1 + β) * e + r * ((V + e) * q + p * B) + e * N / z := by
    have hβ : β = B - r * (V + p) := by rw [hrv]; linarith
    rw [hN, hβ]
    field_simp
    rw [he', hw, hq]
    linear_combination (-(1 - n)) * hzH
  have h41' : r * ((V + e) * q + p * B) < (1 + t) * (K / A) * (U + β) * z / K := by
    have e2 : (1 + t) * (K / A) * (U + β) * z / K = (1 + t) * (U + β) * z / A := by
      field_simp
    rw [e2, lt_div_iff₀ hA]
    have h1 : r * ((V + e) * q + p * B) * A * (V + p) < (1 + t) * (U + β) * z * (V + p) := by
      have e3 : r * ((V + e) * q + p * B) * A * (V + p)
          = δ * A * ((V + e) * q + p * B) := by rw [← hrv]; ring
      rw [e3]; exact h41
    exact lt_of_mul_lt_mul_right h1 hv.le
  have h49' : e * N / z < ((1 + β) * C - (1 + t) * (K / A) * (U + β)) * z / K := by
    rw [div_lt_iff₀ hz]
    refine lt_of_lt_of_eq h49 ?_
    ring
  have hsumE : (1 + t) * (K / A) * (U + β) * z / K
      + ((1 + β) * C - (1 + t) * (K / A) * (U + β)) * z / K = (1 + β) * (C * z / K) := by ring
  have h1 : (1 + β) * e ≤ (1 + β) * (C * e) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0.le hC) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h38 (show 0 ≤ 1 + β by linarith)
  rw [h44]
  nlinarith

/-- The nine numbers and the hypotheses (H1) to (H8). -/
structure ScalarNumbers (A B K l V U j n C : ℝ) : Prop where
  A_pos : 0 < A
  B_pos : 0 < B
  K_pos : 0 < K
  l_pos : 0 < l
  V_pos : 0 < V
  U_pos : 0 < U
  j_pos : 0 < j
  n_pos : 0 < n
  one_le_C : 1 ≤ C
  /-- (H1) `t > 0` -/
  t_pos : 0 < A - K
  /-- (H1) `δ > 0` -/
  delta_pos : A - K + K * l / (1 + l) < B
  /-- (H1) `h < 1` -/
  h_lt_one : l * (A + U) / (1 + j) < 1
  /-- (H1) `s > 0` -/
  s_pos : 0 < n + B - (1 + B) * (l * (A + U) / (1 + j))
  /-- (H1) `d₀ > B K` -/
  d0_gt : B * K < (1 + B) * (l * (A + U) / (1 + j)) - B + (A - K)
  /-- (H2) -/
  H2 : A * j < U
  /-- (H3) -/
  H3 : U * (C + l) ≤ C - A * l
  /-- (H4) -/
  H4 : B + V + l * (A + U) < j
  /-- (H5) -/
  H5a : A * l < n
  H5b : n < U + l * (A + U)
  H5c : n ≤ C
  /-- (H6) -/
  H6 : l * (A + U) ≤ n + B
  /-- (H7) -/
  H7 : U ≤ n + V
  /-- (H8) -/
  H8 : A * l * (C * (n + (A - K)) / K + C - n - B + V) < (n + B) * V

private lemma core {A B K l V U j n C t p c Y hh d0 s P Z : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hl : 0 < l) (hV : 0 < V) (hU : 0 < U) (hn : 0 < n) (hC : 1 ≤ C) (htdef : t = A - K) (ht0 : 0 < t)
    (hp : p * (1 + l) = K * l) (hp0 : 0 < p) (hdel : t + p < B)
    (hY : Y = l * (A + U)) (hhY : hh * (1 + j) = Y) (hh1 : hh < 1) (hcd : c = (1 + B) * hh)
    (hd0def : d0 = c - B + t) (hsdef : s = n + B - c) (hPdef : P = C * (n + t) / K + C - n)
    (hZdef : Z = min 1 (s / (1 + t - d0)))
    (hs : 0 < s) (hd0 : B * K < d0) (h2 : A * j < U) (h3 : U * (C + l) ≤ C - A * l)
    (h4 : B + V + Y < j) (h5a : A * l < n) (h5b : n < U + Y) (h5c : n ≤ C) (h6 : Y ≤ n + B)
    (h7 : U ≤ n + V) (h8' : A * l * (P - B + V) < (n + B) * V) :
    B + B ^ 2 / Z + (B - (t + p)) / (V + p) * ((n + V) ^ 2 / Z - (n + V) + B * |1 - n|)
      < (1 + (t + p)) * P := by
  have hR : 0 < 1 + l := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β, β = t + p := ⟨_, rfl⟩
  rw [← hβdef]
  obtain ⟨δ, hδeq⟩ : ∃ δ, δ = B - β := ⟨_, rfl⟩
  have hδdef : δ = B - (t + p) := by rw [hδeq, hβdef]
  rw [← hδeq]
  have hβ0 : 0 < β := by linarith
  have hβB : t + p < B := hdel
  have hδ0 : 0 < δ := by linarith
  have hsum : δ + β = B := by linarith
  have hKA : K < A := by linarith
  have hv0 : 0 < V + p := add_pos hV hp0
  have hpK : p < K := by
    refine lt_of_mul_lt_mul_right ?_ hR.le
    rw [hp]; exact mul_lt_mul_of_pos_left (by linarith) hK
  have hpAl : p < A * l := by
    have h1 : p ≤ p * (1 + l) := le_mul_of_one_le_right hp0.le (by linarith)
    rw [hp] at h1
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hKA hl)
  have hY0 : 0 < Y := by rw [hY]; exact mul_pos hl (add_pos hA hU)
  have hh0 : 0 < hh := pos_of_mul_pos_left (lt_of_lt_of_eq hY0 hhY.symm) (by linarith)
  have hc1 : c < 1 + B := by
    have := mul_lt_mul_of_pos_left hh1 (show 0 < 1 + B by linarith)
    rw [hcd]; linarith
  have h27 : c * (1 + B + V) < Y * (1 + B - c) := by rw [hcd]; exact key27 hB hh0 hhY h4
  have hcgt : B - (t + p) + p + B * K < c := by
    linarith
  have hBK : 0 < B * K := mul_pos hB hK
  have hc0 : 0 < c := by linarith
  have hcY : c < Y := by
    refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ 1 + B - c by linarith)
    refine lt_of_le_of_lt ?_ h27
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hU1 : U < 1 := U_lt_one hA hl hC h3
  have hCY : U + Y ≤ C := by rw [hY]; exact C_ge hU hU1 hC h3
  have hUA : A * (B + V + Y) < U := lt_trans (mul_lt_mul_of_pos_left h4 hA) h2
  have hUAB : A * B < U :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hA.le) hUA
  have hK1 : K < 1 :=
    K_lt_one hB hK hl hV hU1 htdef ht0 hp hY hβB (by linarith) hc1 h27
  have h28 : (1 + K) * δ < l * (U + β) - K * β :=
    by rw [hδdef, hβdef]; exact key28 (B := B) hY htdef hp (by linarith) hcY
  have hYp : Y - p = l * (U + (t + p)) := by
    rw [hY, htdef]; linear_combination (-1 : ℝ) * hp
  have h29 : (1 + K) * δ * (1 + B + V) < l * (1 + t) * (U + β) :=
    by rw [hδdef, hβdef]; exact key29 hK hp0 hβB ht0 hV hcgt (show 0 < c - B + t by linarith) hY0 h27 hYp
  have hMgt : U + B - t < C - K * B := M_gt (by linarith)
  have hMbig : 1 < (1 + K) * (C - K * B) := by
    refine M_big hK hC htdef hMgt (fun h1 => ?_)
    have hKBY : K * B < Y := by
      have : K * B = B * K := mul_comm _ _
      linarith
    have : A * 1 ≤ A * (B + V + Y) := mul_le_mul_of_nonneg_left (by linarith) hA.le
    linarith
  have hMpos : 0 < C - K * B :=
    pos_of_mul_pos_right (lt_trans one_pos hMbig) (by linarith)
  have hMB : 1 < B → B < C - K * B := by
    intro h1
    have h9 : A * 1 < A * B := mul_lt_mul_of_pos_left h1 hA
    have h10 : t * B < A * B := mul_lt_mul_of_pos_right (by linarith) hB
    have h11 : t ≤ t * B := le_mul_of_one_le_right ht0.le h1.le
    linarith
  have h31 : (C - K * B) * n < K * (P - B) := by rw [hPdef]; exact key31 hB hK ht0 hC hn h5c hMB
  have h32 : max 1 B * (1 + K) * δ < l * (1 + β) * (C - K * B) := by
    rw [hδdef, hβdef]; rw [hδdef, hβdef] at h28
    exact key32 hK hB hl hU hU1 hC hp0 ht0 htdef hβB hUAB hCY hY hcgt hcY hMB h28
  have h33 : max 1 B * (1 + K) * δ * n < (1 + β) * (n + B) * V :=
    key33 hK hl hV hn hβ0 hKA h31 hMpos h32 h8'
  obtain ⟨r, hr⟩ : ∃ r, r = δ / (V + p) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by rw [hr]; exact div_pos hδ0 hv0
  have hrv : r * (V + p) = δ := by rw [hr]; exact div_mul_cancel₀ _ hv0.ne'
  have hsd : 1 + t - d0 = s + (1 - n) := by rw [hd0def, hsdef]; ring
  have hden : 0 < 1 + t - d0 := by rw [hd0def]; linarith
  have hBKd : B * K < c - B + t := by linarith
  by_cases hn1 : 1 ≤ n
  · have hZ : Z = 1 := by
      rw [hZdef]; refine min_eq_left ?_
      rw [le_div_iff₀ hden]; linarith
    have habs : |1 - n| = n - 1 := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hZ, habs, div_one, div_one]
    have h34 := key34 (x := n + B) hK hV hp0.le hn1 hr0 hrv h33 hδ0
    have hUKY : K * Y < U := by
      have h9 : K * Y ≤ A * Y := mul_le_mul_of_nonneg_right hKA.le hY0.le
      have h10 : A * Y ≤ A * (B + V + Y) := mul_le_mul_of_nonneg_left (by linarith) hA.le
      linarith
    have h35 : 2 * δ * K < (δ + p) * (1 + β) := by
      have hKβ := mul_pos hK hβ0
      exact key35 hK hK1 hl hU hU1 hKA hp hp0 hδ0 hβ0 (by rw [← hY]; exact hUKY) (by linarith)
    have h36 := key36 hK hKA hB hV hY0.le hUA h5b hCY
    have h37 := key37 (β := β) (p := p) (δ := δ) hB hK hV hδ0 hp0 hβ0
      (by linarith) hsum hcY h27
    rw [hPdef]
    exact final_ge hB hK hK1 hV hn1 rfl hδ0 hβ0 ht0 hC h5c hsum h36 h35 h37 h34
  · have hn1' : n < 1 := not_le.1 hn1
    have habs : |1 - n| = 1 - n := abs_of_nonneg (by linarith)
    have hZ : Z = s / (s + (1 - n)) := by
      rw [hZdef, hsd]; refine min_eq_right ?_
      rw [div_le_one (by linarith)]; linarith
    have hinv : ∀ a : ℝ, a / Z = a * (1 + (1 - n) / s) := by
      intro a; rw [hZ]; field_simp
    rw [habs, hinv, hinv]
    obtain ⟨q, hq⟩ : ∃ q, q = n + V + B := ⟨_, rfl⟩
    have hq0 : 0 < q := by rw [hq]; positivity
    obtain ⟨z, hzdef⟩ : ∃ z, z = (n + B) * q / (1 + B + q) := ⟨_, rfl⟩
    have hH : 0 < 1 + B + q := by linarith
    have hz0 : 0 < z := by
      rw [hzdef]; exact div_pos (mul_pos (by linarith) hq0) hH
    have hzH : z * (1 + B + q) = (n + B) * q := by rw [hzdef]; exact div_mul_cancel₀ _ hH.ne'
    have h2' : c * (1 + B + q) < (n + B) * (1 + B) := by rw [hq]; exact key_x h6 hc1 h27
    obtain ⟨hzs, hdd, hdBK, h38⟩ :=
      key38 (C := C) (n := n) (t := t) (c := c) (x := n + B) (z := z) (q := q) (K := K)
        hB hK hC hn hq0 hzH h2' hBKd rfl
    have h38' : C * (1 - n) + C * z / K ≤ P - B := by rw [hPdef]; exact h38
    have hX : 0 < P - B := by
      have h9 : 0 ≤ C * (1 - n) := mul_nonneg (by linarith) (by linarith)
      have h10 : 0 < C * z / K := div_pos (mul_pos (by linarith) hz0) hK
      linarith
    have h42 : δ * (1 + K) * (1 + B + V) * A * (P - B + V)
        < (n + B) * (1 + t) * (U + β) * V := by
      have h9 := mul_lt_mul_of_pos_right h29 (show 0 < A * (P - B + V) from
        mul_pos hA (by linarith))
      have h10 := mul_lt_mul_of_pos_left h8' (show 0 < (1 + t) * (U + β) from
        mul_pos (by linarith) (by linarith))
      linear_combination h9 + h10
    have h40 : δ * (n + V) ≤ q * (V + p) := by
      rw [hq]; exact
      key40 (U := U) (x := n + B) (D := 1 + B + V) hK hK1 hV hn ht0 htdef hX hδ0 hβ0
        hU h7 hsum (by linarith) (by linarith) h31 hMbig h42 p hp0
    have h43 : (1 + B + q) * (V + (1 - n)) ≤ (1 + K) * (1 + B + V) * (P - B + V) := by
      refine key43 (x := n + B) (z := z) (q := q) hK (by linarith) (by linarith) hz0 hq0
        (by ring) (by rw [hq]; ring) hzH (by rw [hq]; linarith) (by linarith) ?_
      have h9 : z / K ≤ C * z / K :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left hz0.le hC) hK.le
      have h10 : 1 - n ≤ C * (1 - n) := le_mul_of_one_le_left (by linarith) hC
      linarith
    have h41 : δ * A * ((V + (1 - n)) * q + p * B) < (1 + t) * (U + β) * z * (V + p) := by
      refine key41 (V := V) (x := n + B) (H := 1 + B + q) (K := K) (D := 1 + B + V)
        (X := P - B) hδ0 hA hp0 hq0 (by linarith) hH
        (by linarith) (by linarith) (by linarith) rfl hB ?_ hzH h43 h42
      exact mul_le_mul (by linarith) (by rw [hq]; linarith) hB.le (by linarith)
    have hC' : U + (δ + p + B * K) < C := by
      have : δ + p + B * K < Y := lt_trans (by linarith) hcY
      linarith
    have hw0 : 0 < n + V := by linarith
    have h48 : n + V < B → 2 * A < 5 * (n + V) := fun hw =>
      key48 (U := U) (C := C) (l := l) (Y := Y) (t := t) hK hK1 hKA hB hV hn hU hC htdef hY
        (by linarith) h7 hUAB hw (by rw [← hPdef]; exact h8') (by rw [← hPdef]; exact hX)
    have h45A : A * β ^ 2 < 4 * B * (n + V) * (A * (1 + β) * C - (1 + t) * K * (U + β)) :=
      key45 (δ := δ) (p := p) hK hK1 hKA hB hw0 hC htdef ht0 hp0 hpK hU hβdef hδeq hδ0 h7 hC' h48
    have h45 : β ^ 2 < 4 * B * (n + V) * ((1 + β) * C - (1 + t) * (K / A) * (U + β)) := by
      have e : 4 * B * (n + V) * ((1 + β) * C - (1 + t) * (K / A) * (U + β))
          = 4 * B * (n + V) * (A * (1 + β) * C - (1 + t) * K * (U + β)) / A := by
        field_simp
      rw [e, lt_div_iff₀ hA, mul_comm]; exact h45A
    have hrw2 : r * (n + V) = δ + r * (n - p) := by rw [← hrv]; ring
    have hrw : δ ≤ r * (n + V) := by
      have : 0 ≤ r * (n - p) := mul_nonneg hr0.le (by linarith)
      linarith
    have h40' : r * (n + V) ≤ q := by
      refine le_of_mul_le_mul_right ?_ hv0
      have e : r * (n + V) * (V + p) = δ * (n + V) := by rw [← hrv]; ring
      rw [e]; exact h40
    have h49 := key49 (n := n) (t := t) (p := p) (β := β) (δ := δ) (r := r) (w := n + V) (q := q)
      (z := z) (e := 1 - n) (d := n + t - z) hB hK hw0 (by linarith) (by linarith) hz0 hr0 hp0
      (by linarith) hβdef hβ0 hrw (by rw [hq]; ring) h40' hsum rfl hdBK h45
    rw [show (1 + β) * P = (1 + β) * ((P - B) + B) by rw [sub_add_cancel]]
    have h := final_lt (B := B) (V := V) (C := C) (K := K) (A := A) (n := n) (t := t) (p := p)
      (β := β) (δ := δ) (r := r) (z := z) (U := U) (s := s) (X := P - B)
      hK hA hβ0 hC hz0 hr0 hn1' (by rw [hsdef]; exact hzs) hrv hsum (by rw [← hq]; exact hzH) (by rw [← hq]; exact h41) (by rw [← hq]; exact h49) h38' hv0
    exact h

/-- The inequality (16). -/
private theorem ScalarNumbers.strong {A B K l V U j n C : ℝ} (h : ScalarNumbers A B K l V U j n C) :
    let t := A - K
    let p := K * l / (1 + l)
    let β := t + p
    let δ := B - β
    let v := V + p
    let d0 := (1 + B) * (l * (A + U) / (1 + j)) - B + t
    let s := n + B - (1 + B) * (l * (A + U) / (1 + j))
    let P := C * (n + t) / K + C - n
    let Z := min 1 (s / (1 + t - d0))
    B + B ^ 2 / Z + δ / v * ((n + V) ^ 2 / Z - (n + V) + B * |1 - n|) < (1 + β) * P := by
  intro t p β δ v d0 s P Z
  obtain ⟨hA, hB, hK, hl, hV, hU, hj, hn, hC, ht, hdel, hh1, hs, hd0, h2, h3, h4, h5a, h5b,
    h5c, h6, h7, h8⟩ := h
  have hR : 0 < 1 + l := by linarith
  exact core (c := (1 + B) * (l * (A + U) / (1 + j))) (Y := l * (A + U))
    (hh := l * (A + U) / (1 + j)) hA hB hK hl hV hU hn hC rfl ht (div_mul_cancel₀ _ hR.ne')
    (div_pos (mul_pos hK hl) hR) hdel rfl (div_mul_cancel₀ _ (by linarith : (1:ℝ) + j ≠ 0)) hh1
    rfl rfl rfl rfl rfl hs hd0 h2 h3 h4 h5a h5b h5c h6 h7 h8

/-- The claim, in the polynomial-looking form. -/
theorem ScalarNumbers.claim {A B K l V U j n C : ℝ} (h : ScalarNumbers A B K l V U j n C) :
    let t := A - K
    let p := K * l / (1 + l)
    let β := t + p
    let δ := B - β
    let v := V + p
    let d0 := (1 + B) * (l * (A + U) / (1 + j)) - B + t
    let s := n + B - (1 + B) * (l * (A + U) / (1 + j))
    let P := C * (n + t) / K + C - n
    let Z := min 1 (s / (1 + t - d0))
    0 < Z * (P * ((1 + β) * v + p * δ) - B * v + δ * (n + V + B * (1 + t + s - d0)))
      - B ^ 2 * v - δ * ((n + V) ^ 2 + 2 * B * s) := by
  intro t p β δ v d0 s P Z
  have hstrong : B + B ^ 2 / Z + δ / v * ((n + V) ^ 2 / Z - (n + V) + B * |1 - n|)
      < (1 + β) * P := h.strong
  have hs : 0 < s := h.s_pos
  have hl : 0 < 1 + l := by linarith [h.l_pos]
  have hp : 0 < p := div_pos (mul_pos h.K_pos h.l_pos) hl
  have hv : 0 < v := add_pos h.V_pos hp
  have hδ : 0 < δ := sub_pos.2 h.delta_pos
  have hc : (1 + B) * (l * (A + U) / (1 + j)) < 1 + B := by
    have := mul_lt_mul_of_pos_left h.h_lt_one (show 0 < 1 + B by linarith [h.B_pos])
    rwa [mul_one] at this
  have hsd : 1 + t - d0 = s + (1 - n) := by
    change 1 + t - ((1 + B) * (l * (A + U) / (1 + j)) - B + t)
      = n + B - (1 + B) * (l * (A + U) / (1 + j)) + (1 - n)
    ring
  have hden : 0 < s + (1 - n) := by
    have : s + (1 - n) = 1 + B - (1 + B) * (l * (A + U) / (1 + j)) := by
      change n + B - (1 + B) * (l * (A + U) / (1 + j)) + (1 - n) = _; ring
    linarith
  have hZdef : Z = min 1 (s / (s + (1 - n))) := by rw [← hsd]
  have hZ : 0 < Z := by rw [hZdef]; exact lt_min one_pos (div_pos hs hden)
  have hP : 0 < P := by
    have h1 : 0 < C * (n + t) / K := div_pos (mul_pos (by linarith [h.one_le_C])
      (add_pos h.n_pos h.t_pos)) h.K_pos
    have h2 := h.H5c
    change 0 < C * (n + t) / K + C - n
    linarith
  -- the identity behind `|1 - n|`
  have hid : Z * |1 - n| = 2 * s - Z * (1 + t + s - d0) := by
    have e : 1 + t + s - d0 = 2 * s + (1 - n) := by linear_combination hsd
    rw [e]
    by_cases hn : 1 ≤ n
    · have h1 : Z = 1 := by
        rw [hZdef]; refine min_eq_left ?_
        rw [le_div_iff₀ hden]; linarith
      rw [h1, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ n - 1)]; ring
    · have h1 : Z = s / (s + (1 - n)) := by
        rw [hZdef]; refine min_eq_right ?_
        rw [div_le_one hden]; linarith [not_le.1 hn]
      rw [h1, abs_of_nonneg (by linarith [not_le.1 hn] : 0 ≤ 1 - n)]
      field_simp; ring
  have e : Z * (P * ((1 + β) * v + p * δ) - B * v + δ * (n + V + B * (1 + t + s - d0)))
      - B ^ 2 * v - δ * ((n + V) ^ 2 + 2 * B * s)
      = Z * v * ((1 + β) * P - (B + B ^ 2 / Z + δ / v * ((n + V) ^ 2 / Z - (n + V) + B * |1 - n|)))
        + Z * P * p * δ := by
    have h1 : |1 - n| = (2 * s - Z * (1 + t + s - d0)) / Z := by
      rw [eq_div_iff hZ.ne', mul_comm]; exact hid
    rw [h1]; field_simp; ring
  rw [e]
  have h1 := mul_pos (mul_pos hZ hv) (sub_pos.2 hstrong)
  have h2 := mul_pos (mul_pos (mul_pos hZ hP) hp) hδ
  linarith

/-- The hypotheses are satisfiable (a point with `n < 1`). -/
example : ScalarNumbers 0.001650001 0.0002788 0.00165 0.0027 0.117 0.114
    0.118 0.000034 1 := by
  constructor <;> norm_num

end PositiveSecondHeightInequality
