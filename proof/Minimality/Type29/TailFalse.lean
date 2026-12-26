module

public import Minimality.BoxCert
public import Minimality.Type29.G10Chain

/-!
# Type 29: the main side with `k < 1` has `g > 10`

The rows of `G10.Par.Hyp` in ratios of inner products are inequalities for `k`, `θ`, `z`, `h`, `T`, `v`, `y`, `ζ`, with `m = kθ`, `l = kθz`, `z = 1 / g`.
After `T`, `v` and `h` are eliminated, six polynomials in `k`, `θ`, `z`, `y` and `e = θζ` must be `≤ 0` (`rows`). For `1/10 ≤ z` a certificate shows that
this is impossible (`BoxCert.Tree.sound`; made by `search/box-certificate/type29-tail.cc`).
-/

@[expose] public section

namespace Minimality.H29.Tail

open BoxCert Compact.Local

section rows
variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 1] [OfNat R 2] [OfNat R 4] [OfNat R 10] [OfNat R 50]

/-- `1 - θ + θz`; the ratio `(k - m + l) / k`. -/
def P (θ z : R) : R := 1 - θ + θ * z
/-- `1 + l` -/
def S (k θ z : R) : R := 1 + k * θ * z
/-- `T (1 + l)² y ≤ Q`. -/
def Q (k θ z : R) : R := z * (k * θ) * P θ z
/-- The left side of the motion row, over `4θz`. -/
def B (θ z y : R) : R := y - θ * (1 - z)
/-- Its square is on the right side of the motion row. -/
def C (z e : R) : R := 1 + (2 * z - 1) * e
/-- `(m (θ - y) - …)`, the row of the far edge. -/
def far (k θ z y : R) : R := (θ - y) * (k * θ) - (1 - k) * (1 - θ) * y - (1 - k) * z * (k * θ) * (1 - y)
/-- The row (18) with `T ≤ z / (1 + l)²`. -/
def quad (k θ z : R) : R :=
  (1 - k) * P θ z * (S k θ z * S k θ z - Q k θ z) - z * (1 - θ) * S k θ z * (S k θ z - k * θ * P θ z)

/-- The polynomials that are `≤ 0`. -/
def rows (k θ z y e : R) : List R :=
  [ (1 - k) * S k θ z * (S k θ z * y - Q k θ z) -
      z * (k * θ) * ((1 - θ) * S k θ z - (1 - k) * P θ z) * (S k θ z - k * θ * P θ z),
    quad k θ z,
    far k θ z y,
    4 * B θ z y * (S k θ z * S k θ z * y - (1 - y) * Q k θ z) - (k * θ * z + y) * k * P θ z * y * (C z e * C z e),
    4 * θ * B θ z y * (S k θ z * (1 + k * e * z) * (k * e + (1 - k)) - (1 - y) * z * (1 - k + k * θ)) -
      (1 - k + k * θ) * (k * θ * z + y) * y * (C z e * C z e),
    k * (1 - θ) - y,
    θ - e,
    1 - 10 * z,
    1 - 50 * k ]
/-- The same for `θ (1 - z) ≥ y`, where the left side of the motion row is negative. -/
def rowsB (k θ z y : R) : List R :=
  [far k θ z y, k * (1 - θ) - y, B θ z y, S k θ z * S k θ z * y - (1 - y) * Q k θ z, quad k θ z, 1 - 50 * k]
end rows

/-- The certificate for `rows`. -/
def tree : Tree :=
  .split 0 (.split 1 (.leaf [75, 17, 0, 1, 0, 57, 0, 0, 0]) (.leaf [0, 326, 0, 0, 0, 0, 0, 1, 0])) (.split 1 (.split 3 (.split 3 (.leaf [0, 9, 0, 3,
    2, 33, 0, 0, 0]) (.split 0 (.split 2 (.leaf [25, 0, 0, 0, 0, 9, 0, 0, 0]) (.leaf [52, 0, 0, 29, 18, 78, 3, 0, 0])) (.split 2 (.split 2 (.split 2
    (.split 4 (.leaf [1034, 0, 0, 413, 0, 927, 80, 14, 0]) (.leaf [955, 0, 0, 382, 0, 857, 0, 13, 0])) (.split 4 (.leaf [138, 0, 0, 55, 0, 131, 11, 0,
    0]) (.leaf [153, 0, 0, 61, 0, 146, 0, 0, 0]))) (.leaf [152, 0, 0, 72, 0, 210, 4, 0, 0])) (.leaf [10, 0, 0, 22, 11, 36, 3, 0, 0])))) (.split 2
    (.leaf [0, 0, 0, 39, 0, 0, 5, 3, 0]) (.leaf [90, 0, 90, 82, 82, 0, 0, 0, 0]))) (.split 3 (.split 1 (.split 2 (.split 3 (.leaf [1, 5, 5, 0, 0, 6,
    0, 0, 0]) (.split 0 (.leaf [52, 0, 15, 0, 0, 12, 0, 0, 0]) (.split 3 (.leaf [34, 0, 42, 10, 0, 17, 0, 0, 0]) (.split 2 (.split 3 (.leaf [59, 0,
    72, 12, 0, 24, 1, 0, 0]) (.split 4 (.leaf [1209, 0, 2215, 587, 0, 80, 110, 19, 0]) (.leaf [1742, 0, 3304, 837, 0, 64, 34, 27, 0]))) (.leaf [90, 0,
    154, 48, 1, 23, 4, 0, 0]))))) (.split 4 (.split 0 (.leaf [47, 0, 0, 3, 29, 50, 67, 0, 0]) (.leaf [9, 0, 0, 0, 14, 15, 32, 0, 0])) (.split 2
    (.split 3 (.leaf [0, 13, 12, 0, 0, 25, 0, 0, 0]) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf [174, 0, 174, 44, 21, 108, 2, 0, 0]) (.leaf [0,
    81, 131, 13, 127, 67, 0, 0, 0])) (.leaf [13, 0, 57, 19, 5, 20, 0, 0, 0])) (.leaf [6, 0, 14, 9, 2, 0, 0, 0, 0])) (.leaf [6, 6, 29, 3, 3, 0, 0, 0,
    0]))) (.split 3 (.leaf [0, 48, 59, 17, 42, 126, 2, 0, 0]) (.leaf [0, 8, 14, 2, 22, 9, 3, 0, 0]))))) (.leaf [3, 3, 18, 0, 0, 0, 0, 0, 0])) (.split
    0 (.leaf [68, 0, 63, 12, 9, 0, 0, 0, 0]) (.split 2 (.split 3 (.split 3 (.split 2 (.split 1 (.split 4 (.leaf [0, 0, 2, 14, 0, 0, 27, 1, 0]) (.leaf
    [459, 0, 1039, 275, 0, 0, 14, 16, 0])) (.leaf [4, 0, 11, 0, 0, 0, 0, 0, 0])) (.leaf [9, 0, 21, 7, 0, 0, 1, 0, 0])) (.leaf [107, 0, 300, 94, 0, 0,
    14, 12, 0])) (.leaf [8, 0, 36, 12, 0, 0, 2, 3, 0])) (.leaf [1, 0, 7, 3, 2, 0, 1, 0, 0])))))

/-- The certificate for `rowsB`. -/
def treeB : Tree :=
  .split 0 (.split 2 (.leaf [51, 60, 0, 85, 101, 1]) (.leaf [0, 20, 5, 15, 15, 0]))
    (.split 2 (.leaf [3, 3, 0, 4, 2, 0]) (.leaf [9, 11, 6, 6, 4, 0]))

section
variable {k θ z y e : ℝ} (hk : 0 ≤ k ∧ k ≤ 1) (hθ : 0 < θ ∧ θ ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
include hk hθ hz hy

theorem rows_false (he : 0 ≤ e ∧ e ≤ 1) (h : ∀ a ∈ rows k θ z y e, a ≤ 0) : False := by
  refine hθ.1.not_ge (Tree.sound (g := rows (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (p := .var 1) (x := ⟨k, θ, z, y, e⟩) ?_ tree unit
    (by decide +kernel) ?_)
  · simpa [rows, quad, far, B, C, Q, S, P, Expr.val, V5.at] using h
  · have := hθ.1.le; intro i; fin_cases i <;> simp [unit, V5.at, *]

theorem rowsB_false (h : ∀ a ∈ rowsB k θ z y, a ≤ 0) : False := by
  refine hθ.1.not_ge (Tree.sound (g := rowsB (.var 0) (.var 1) (.var 2) (.var 3)) (p := .var 1) (x := ⟨k, θ, z, y, 0⟩) ?_ treeB unit
    (by decide +kernel) ?_)
  · simpa [rowsB, quad, far, B, Q, S, P, Expr.val, V5.at] using h
  · have := hθ.1.le; intro i; fin_cases i <;> simp [unit, V5.at, *]
end

/-- The row (18), with `T` and without `h`: `H = h + l`, `κ` is the ratio of the two products in it, and `c m P = 1 + l`. -/
theorem row18 {k θ z T ζ H κ : ℝ} (hk : 0 < k) (hk1 : k < 1) (hθ : 0 < θ) (hθ1 : θ < 1) (hz : 0 < z) (hz1 : z < 1) (hζ : 1 ≤ ζ)
    (hG : 0 ≤ k * θ * S k θ z - (1 - k + k * θ) * H) (hκ : κ * (k * θ * P θ z) ≤ S k θ z)
    (hH : k * (1 + θ * z) * θ * (k * θ * ζ + (1 - k)) ≤ (1 - k + k * θ) * H)
    (h : (1 - k) / T ≤ (k * θ * S k θ z - (1 - k + k * θ) * H) * (κ - ζ) + (1 - k) * (S k θ z + H * (ζ - 1))) :
    (1 - k) * P θ z * (1 / T - S k θ z) ≤ ((1 - θ) * S k θ z - (1 - k) * P θ z) * (S k θ z - k * θ * P θ z) := by
  have hP : 0 < P θ z := by unfold P; linarith [mul_pos hθ hz]
  have hm : 0 < k * θ := mul_pos hk hθ
  have hn : 0 < 1 - k := by linarith
  have hf : 0 < 1 - k + k * θ := by linarith
  have hmP := mul_pos hm hP
  have hS : P θ z ≤ S k θ z := by unfold P S; linarith [mul_pos hθ (sub_pos.2 hz1), mul_pos hm hz]
  obtain ⟨c, hc⟩ : ∃ c, c * (k * θ * P θ z) = S k θ z := ⟨S k θ z / (k * θ * P θ z), div_mul_cancel₀ _ hmP.ne'⟩
  have hκc : κ ≤ c := le_of_mul_le_mul_right (hκ.trans_eq hc.symm) hmP
  have hcm : 1 ≤ c * (k * θ) := le_of_mul_le_mul_right (by linarith : 1 * P θ z ≤ c * (k * θ) * P θ z) hP
  have hm1 : k * θ < 1 := by linarith [mul_pos hk (sub_pos.2 hθ1)]
  -- `n H ≤ (k + l) θ m (c - 1)`
  have h1 : (1 - k) * S k θ z ≤ (1 - k + k * θ) * (k * (1 + θ * z) * θ * (c - 1)) := by
    have a1 : (1 - k) * S k θ z ≤ (1 - k) * (1 + θ * z) :=
      mul_le_mul_of_nonneg_left (by unfold S; linarith [mul_pos (mul_pos hθ hz) hn]) hn.le
    have a2 : (1 - k) * (1 + θ * z) ≤ (1 - k + k * θ) * (1 - k * θ) * (1 + θ * z) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_pos hm (mul_pos hk (sub_pos.2 hθ1))]) (by positivity)
    have a3 : (1 - k + k * θ) * (1 + θ * z) * (1 - k * θ) ≤ (1 - k + k * θ) * (1 + θ * z) * (c * (k * θ) - k * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h2 : (1 - k) * H ≤ k * (1 + θ * z) * θ * (k * θ) * (c - 1) := by
    refine le_of_mul_le_mul_left ?_ hf
    linarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_nonneg hn.le hG]
  have hc1 : 0 ≤ c - 1 := by
    have : 0 ≤ (c - 1) * (k * θ) := by linarith
    exact nonneg_of_mul_nonneg_left this hm
  -- the row with `c`
  have h3 : (1 - k) * (1 / T - S k θ z) ≤ k * θ * ((1 - θ) * S k θ z - (1 - k) * P θ z) * (c - 1) := by
    have e1 : (1 - k) * (1 / T - S k θ z) = (1 - k) / T - (1 - k) * S k θ z := by ring
    have e2 : k * θ * ((1 - θ) * S k θ z - (1 - k) * P θ z) = k * θ * S k θ z - k * (1 + θ * z) * θ * (1 - k + k * θ) := by
      unfold S P; ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_left hκc hG, mul_le_mul_of_nonneg_right hH hc1, mul_nonneg (sub_nonneg.2 hζ) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 hζ) hG]
  have e3 : k * θ * ((1 - θ) * S k θ z - (1 - k) * P θ z) * (c - 1) * P θ z =
      ((1 - θ) * S k θ z - (1 - k) * P θ z) * (S k θ z - k * θ * P θ z) := by
    linear_combination ((1 - θ) * S k θ z - (1 - k) * P θ z) * hc
  linarith [mul_le_mul_of_nonneg_right h3 hP.le]

/-- The motion row is false for small `k`. -/
theorem small_false {k θ z y e : ℝ} (hk0 : 0 < k) (hk : k < 1 / 50) (hθ : 0 < θ) (hθ1 : θ < 1) (hz : 1 / 10 ≤ z) (hz1 : z < 1)
    (hy : 0 < y) (hdy : k * (1 - θ) < y) (he : 0 < e ∧ e ≤ 1) (hquad : quad k θ z ≤ 0) :
    0 < B θ z y ∧ (k * θ * z + y) * k * P θ z * y * (C z e * C z e) < 4 * B θ z y * (S k θ z * S k θ z * y - (1 - y) * Q k θ z) := by
  have hz0 : 0 < z := by linarith
  have hm : 0 < k * θ := mul_pos hk0 hθ
  have hU : 0 < 1 - θ := sub_pos.2 hθ1
  have hP : 0 < P θ z := by unfold P; linarith [mul_pos hθ hz0]
  have hP1 : P θ z ≤ 1 := by unfold P; linarith [mul_pos hθ (sub_pos.2 hz1)]
  have hS1 : 1 < S k θ z := by unfold S; linarith [mul_pos hm hz0]
  have hSS : 1 < S k θ z * S k θ z := by nlinarith only [hS1]
  have hm1 : k * θ ≤ k := mul_le_of_le_one_right hk0.le hθ1.le
  have hQ : 0 < Q k θ z := by unfold Q; positivity
  have hQm : Q k θ z ≤ k * θ := by
    unfold Q; exact (mul_le_of_le_one_right (by positivity) hP1).trans (mul_le_of_le_one_left hm.le hz1.le)
  have b1 : (1 - k) * P θ z * (1 - k * θ) ≤ z * (1 - θ) := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans hSS)
    unfold quad at hquad
    have a1 := mul_le_mul_of_nonneg_left (hQm.trans (le_mul_of_one_le_right hm.le hSS.le)) (mul_pos (by linarith : 0 < 1 - k) hP).le
    have a2 : 0 ≤ z * (1 - θ) * S k θ z * (k * θ * P θ z) := by positivity
    linarith
  have b2 : (1 - θ) * (1 - z) + θ * z ≤ 2 * k := by
    have a1 : P θ z * (k + k * θ) ≤ 1 * (2 * k) := mul_le_mul hP1 (by linarith) (by linarith) zero_le_one
    have a2 : P θ z = 1 - θ + θ * z := rfl
    linarith [mul_nonneg hP.le (mul_nonneg hk0.le hm.le)]
  have b0 := mul_pos hU (sub_pos.2 hz1)
  have b3 : θ ≤ 2 / 5 := by nlinarith only [b2, b0, hz, hθ, hk]
  have b4 : 1 - z ≤ 10 / 3 * k := by nlinarith only [b2, mul_pos hθ hz0, b3, hz1]
  have b5 : θ ≤ 11 / 5 * k := by nlinarith only [b2, b0, b4, hθ, hk]
  have b6 : 19 / 20 * k ≤ y := by nlinarith only [hdy, b5, hk, hk0]
  have b7 : k * θ ≤ 1 / 20 * y := by nlinarith only [b5, b6, hk, hk0]
  have b8 : 4 / 5 * y ≤ B θ z y := by
    unfold B; nlinarith only [mul_le_mul b5 b4 (sub_nonneg.2 hz1.le) (by positivity), b6, hk, hk0]
  have b9 : 19 / 20 * y ≤ S k θ z * S k θ z * y - (1 - y) * Q k θ z := by
    linarith only [mul_pos hy hQ, mul_lt_mul_of_pos_right hSS hy, hQm, b7]
  have b10 : C z e * C z e ≤ 4 := by
    have h1 : C z e ≤ 2 := by unfold C; nlinarith only [he.1, he.2, hz1]
    have h2 : 0 ≤ C z e := by unfold C; nlinarith only [he.1, he.2, hz0]
    nlinarith only [h1, h2]
  have b11 : (k * θ * z + y) * k * P θ z * y * (C z e * C z e) ≤ 21 / 20 * y * (1 / 50) * 1 * y * 4 := by
    have : k * θ * z ≤ k * θ := mul_le_of_le_one_right hm.le hz1.le
    have := mul_self_nonneg (C z e)
    gcongr; linarith
  have b12 := mul_le_mul b8 b9 (by positivity) (by linarith)
  exact ⟨by linarith, by linarith only [b11, b12, mul_pos hy hy]⟩

/-- **The inequalities are contradictory for `g ≤ 10`.** -/
theorem tail_false {k θ z h T v y j ζ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ : 0 < θ) (hθ1 : θ < 1) (hz : 1 / 10 ≤ z) (hz1 : z < 1)
    (hT : 0 < T) (hy : 0 < y) (hyj : y * j = 1) (hj : 1 < j) (hζ : 1 ≤ ζ) (hζθ : θ * ζ < 1) (hDv : k * P θ z ≤ v) (hdy : k * (1 - θ) < y)
    (hG : 0 ≤ k * θ * S k θ z - (1 - k + k * θ) * (h + k * θ * z))
    (c1 : k * (1 + θ * z) * θ * (k * θ * ζ + (1 - k)) ≤ (1 - k + k * θ) * (h + k * θ * z))
    (c2a : (S k θ z + (h + k * θ * z) * (j - 1)) * (k * θ * P θ z) ≤ S k θ z * v)
    (c2 : (1 - k) / T ≤ (k * θ * S k θ z - (1 - k + k * θ) * (h + k * θ * z)) * ((S k θ z + (h + k * θ * z) * (j - 1)) / v - ζ) +
      (1 - k) * (S k θ z + (h + k * θ * z) * (ζ - 1)))
    (c3a : T * (S k θ z * S k θ z) ≤ z) (c3b : T * (S k θ z * S k θ z * y) ≤ Q k θ z)
    (c3c : T * (S k θ z * (1 + k * (θ * ζ) * z) * (k * (θ * ζ) + (1 - k))) ≤ z * (1 - k + k * θ))
    (cv : v * (1 - (1 - y) * T) ≤ k * θ * z + y) (c4 : far k θ z y ≤ 0)
    (c5 : 4 * θ * z * B θ z y ≤ T * v * y * (C z (θ * ζ) * C z (θ * ζ))) : False := by
  have hz0 : 0 < z := by linarith
  have hn : 0 < 1 - k := by linarith
  have hU : 0 < 1 - θ := by linarith
  have hm : 0 < k * θ := mul_pos hk0 hθ
  have hP : 0 < P θ z := by unfold P; linarith [mul_pos hθ hz0]
  have hS1 : 1 < S k θ z := by unfold S; linarith [mul_pos hm hz0]
  have hSS : 1 < S k θ z * S k θ z := by nlinarith only [hS1]
  have hv : 0 < v := (mul_pos hk0 hP).trans_le hDv
  have hy1 : y < 1 := by linarith [mul_pos hy (sub_pos.2 hj)]
  have hT1 : T < 1 := by linarith [mul_lt_mul_of_pos_left hSS hT]
  have hQ : 0 < Q k θ z := by unfold Q; positivity
  have hC : 0 ≤ C z (θ * ζ) * C z (θ * ζ) := mul_self_nonneg _
  have he : θ ≤ θ * ζ := le_mul_of_one_le_right hθ.le hζ
  have r18 := row18 hk0 hk1 hθ hθ1 hz0 hz1 hζ hG (by rw [div_mul_eq_mul_div, div_le_iff₀ hv]; exact c2a) c1 c2
  have hnP := mul_pos hn hP
  have hquad : quad k θ z ≤ 0 := by
    have a1 : S k θ z * S k θ z / z ≤ 1 / T := by rw [div_le_div_iff₀ hz0 hT]; linarith
    have a2 := (mul_le_mul_of_nonneg_left (sub_le_sub_right a1 (S k θ z)) hnP.le).trans r18
    have a3 := mul_le_mul_of_nonneg_left a2 hz0.le
    have e1 : z * ((1 - k) * P θ z * (S k θ z * S k θ z / z - S k θ z)) = (1 - k) * P θ z * (S k θ z * S k θ z - z * S k θ z) := by
      field_simp
    rw [e1] at a3; unfold quad Q; linarith
  -- the motion row, with an upper bound `T ≤ q / p`
  have motion : ∀ {p q : ℝ}, 0 < q → T * p ≤ q → (B θ z y ≤ 0 → (1 - y) * q ≤ p) →
      4 * θ * z * B θ z y * (p - (1 - y) * q) ≤ q * (k * θ * z + y) * y * (C z (θ * ζ) * C z (θ * ζ)) := by
    intro p q hq hp hb
    have hR : 0 ≤ q * (k * θ * z + y) * y * (C z (θ * ζ) * C z (θ * ζ)) := by positivity
    rcases le_total (B θ z y) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0) (sub_nonneg.2 (hb h0))).trans hR
    · have hw : 0 < 1 - (1 - y) * T := by linarith [mul_lt_mul_of_pos_left hT1 (sub_pos.2 hy1)]
      have a1 := mul_le_mul_of_nonneg_right c5 hw.le
      have a2 := mul_le_mul_of_nonneg_left cv (by positivity : 0 ≤ T * y * (C z (θ * ζ) * C z (θ * ζ)))
      have a3 : 4 * θ * z * B θ z y * (T * p) ≤ 4 * θ * z * B θ z y * q := mul_le_mul_of_nonneg_left hp (by positivity)
      have a4 : 4 * θ * z * B θ z y * (1 - (1 - y) * T) ≤ T * y * (C z (θ * ζ) * C z (θ * ζ)) * (k * θ * z + y) := by linarith only [a1, a2]
      exact le_of_mul_le_mul_left (by linarith only [a3, mul_le_mul_of_nonneg_left a4 hq.le]) hT
  have hQe : Q k θ z = θ * z * (k * P θ z) := by unfold Q; ring
  have row4 : (B θ z y ≤ 0 → (1 - y) * Q k θ z ≤ S k θ z * S k θ z * y) → 4 * B θ z y * (S k θ z * S k θ z * y - (1 - y) * Q k θ z) ≤
      (k * θ * z + y) * k * P θ z * y * (C z (θ * ζ) * C z (θ * ζ)) := fun hb => by
    have := motion hQ c3b hb
    refine le_of_mul_le_mul_left ?_ (mul_pos hθ hz0)
    rw [hQe] at this ⊢; linarith
  have hk50 : 1 / 50 ≤ k := by
    by_contra! hk
    obtain ⟨b1, b2⟩ := small_false hk0 hk hθ hθ1 hz hz1 hy hdy ⟨hθ.trans_le he, hζθ.le⟩ hquad
    exact b2.not_ge (row4 fun h => absurd h b1.not_ge)
  refine rows_false ⟨hk0.le, hk1.le⟩ ⟨hθ, hθ1.le⟩ ⟨hz0.le, hz1.le⟩ ⟨hy.le, hy1.le⟩ ⟨(hθ.trans_le he).le, hζθ.le⟩ ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, hquad, c4, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · have a1 : S k θ z * S k θ z * y / Q k θ z ≤ 1 / T := by rw [div_le_div_iff₀ hQ hT]; linarith
    have a2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sub_le_sub_right a1 (S k θ z)) hnP.le).trans r18) hQ.le
    have e1 : Q k θ z * ((1 - k) * P θ z * (S k θ z * S k θ z * y / Q k θ z - S k θ z)) =
        P θ z * ((1 - k) * S k θ z * (S k θ z * y - Q k θ z)) := by field_simp
    have e2 : Q k θ z * (((1 - θ) * S k θ z - (1 - k) * P θ z) * (S k θ z - k * θ * P θ z)) =
        P θ z * (z * (k * θ) * ((1 - θ) * S k θ z - (1 - k) * P θ z) * (S k θ z - k * θ * P θ z)) := by unfold Q; ring
    rw [e1, e2] at a2
    linarith [le_of_mul_le_mul_left a2 hP]
  · refine sub_nonpos.2 (row4 fun hb => ?_)
    by_contra! h0
    refine rowsB_false ⟨hk0.le, hk1.le⟩ ⟨hθ, hθ1.le⟩ ⟨hz0.le, hz1.le⟩ ⟨hy.le, hy1.le⟩ ?_
    simp only [rowsB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨c4, by linarith, hb, by linarith, hquad, by linarith⟩
  · have hf : 0 < 1 - k + k * θ := by linarith
    have hke : k * θ ≤ k * (θ * ζ) := mul_le_mul_of_nonneg_left he hk0.le
    have := motion (mul_pos hz0 hf) c3c fun _ => by
      have a1 : 1 ≤ S k θ z * (1 + k * (θ * ζ) * z) :=
        one_le_mul_of_one_le_of_one_le hS1.le (by linarith [mul_pos (hm.trans_le hke) hz0])
      calc (1 - y) * (z * (1 - k + k * θ)) ≤ 1 * (1 * (1 - k + k * θ)) := by gcongr <;> linarith
        _ ≤ 1 * (k * (θ * ζ) + (1 - k)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by linarith)
    have := le_of_mul_le_mul_left (by linarith : z * (4 * θ * B θ z y * (S k θ z * (1 + k * (θ * ζ) * z) * (k * (θ * ζ) + (1 - k)) -
      (1 - y) * z * (1 - k + k * θ))) ≤ z * ((1 - k + k * θ) * (k * θ * z + y) * y * (C z (θ * ζ) * C z (θ * ζ)))) hz0
    linarith

open G10 Par in
/-- **`g > 10`.** -/
theorem z_lt {P : Par} (H : Hyp P) : P.z < 1 / 10 := by
  by_contra! hz
  obtain ⟨hlm, hmk, hD, -⟩ := Stub.lm_k H
  have hl := H.hl0
  have hm := hl.trans hlm
  have hk := H.hh0.trans H.hhk
  have hg := H.hg1
  have hw := Stub.w_pos H
  have hM := Stub.M_pos H
  have hB := Stub.B0_pos H
  have hζ := Stub.zeta_ge1 H
  have hT : 0 < P.T := div_pos hw hB
  have hv : 0 < P.v := div_pos (mul_pos hB hw) hM
  have hp : P.p = P.T * P.v := by unfold Par.p Par.T Par.v; field_simp
  have hy : 0 < P.y := div_pos hM H.hN0
  have hyj : P.y * P.j = 1 := by unfold Par.y Par.j; have := H.hN0; field_simp
  have hj : 1 < P.j := by
    have := mul_lt_mul_of_pos_right (Stub.y_lt1 H) (pos_of_mul_pos_right (hyj.symm ▸ one_pos) hy.le)
    linarith
  -- the letters of this file
  have em : P.m = P.k * P.th := by unfold Par.th; field_simp
  have el : P.l = P.k * P.th * P.z := by rw [← em]; unfold Par.m Par.z; field_simp
  have eS : P.S = S P.k P.th P.z := by rw [S, ← el]; rfl
  have eD : P.D = P.k * Tail.P P.th P.z := by
    rw [Tail.P, show P.k * (1 - P.th + P.th * P.z) = P.k - P.k * P.th + P.k * P.th * P.z by ring, ← el, ← em]; rfl
  have hθ : 0 < P.th := div_pos hm hk
  have hθ1 : P.th < 1 := (div_lt_one hk).2 hmk
  have hz1 : P.z < 1 := (div_lt_one (by linarith)).2 hg
  have hd : 1 - P.d = 1 - P.k + P.k * P.th := by rw [← em]; unfold Par.d; ring
  have hS : 0 < P.S := by unfold Par.S; linarith
  have hG : P.G = P.k * P.th * S P.k P.th P.z - (1 - P.k + P.k * P.th) * (P.h + P.k * P.th * P.z) := by
    rw [← eS, ← el, ← em]; unfold Par.G Par.n Par.S; ring
  have hζθ : P.th * P.zeta < 1 := by
    have := (lt_div_iff₀ hm).1 (Stub.eq7 H).2.2
    rw [em] at this
    exact lt_of_mul_lt_mul_left (by linarith : P.k * (P.th * P.zeta) < P.k * 1) hk.le
  have hK : P.K_ = S P.k P.th P.z + (P.h + P.k * P.th * P.z) * (P.j - 1) := by rw [← eS, ← el]; rfl
  refine tail_false (h := P.h) (T := P.T) (v := P.v) (y := P.y) (j := P.j) (ζ := P.zeta) hk H.hk1 hθ hθ1 hz hz1 hT hy hyj hj hζ hζθ
    ?_ ?_ (hG ▸ Stub.G_nonneg H) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← eD]; linarith [Stub.eq2a H, mul_pos (sub_pos.2 H.hhk) (Stub.alpha_pos H)]
  · have := Stub.eq10 H; unfold Par.d at this; rw [em] at this; linarith
  · have := P_S2.eq6' H
    rw [em, hd, el] at this
    refine le_of_mul_le_mul_left ?_ hk
    unfold Par.n at this; linarith
  · have := P_S4.Kv_le H
    rw [div_le_div_iff₀ hv (mul_pos hm hD), hK, eS, em, eD] at this
    exact le_of_mul_le_mul_left (by linarith) hk
  · have := P_S4.eq16 H
    rw [hG, hK, eS, el] at this; exact this
  · have := (Stub.eq8 H).1.trans (Stub.eq8 H).2
    rw [le_div_iff₀ (by positivity), eS] at this; linarith
  · have := (le_div_iff₀ (by positivity)).1 (Stub.eq15 H).1
    rw [eS, eD, el] at this
    exact le_of_mul_le_mul_left (by unfold Q; linarith) hk
  · have := (Stub.eq8 H).1
    have hlζ : 0 < 1 + P.l * P.zeta := by linarith [mul_pos hl (zero_lt_one.trans_le hζ)]
    have hmζ : 0 < P.m * P.zeta + P.n := by unfold Par.n; linarith [mul_pos hm (zero_lt_one.trans_le hζ), H.hk1]
    rw [le_div_iff₀ (by positivity), eS, hd, el, em] at this
    unfold Par.n at this; linarith
  · have h1 := Stub.eq2b H
    have h2 : 0 < P.δ * P.v / P.B0 := div_pos (mul_pos H.hδ0 hv) hB
    have h3 := mul_nonneg (sub_nonneg.2 (Stub.r_le_y H)) (sub_nonneg.2 (Stub.transv_pos H).2.2.le)
    have h4 := mul_nonneg (mul_nonneg hy.le (sub_nonneg.2 hζ)) (mul_pos hT hv).le
    rw [← el]; rw [hp] at h1 h3; linarith
  · have := P_S5.key20 H
    rw [em, el] at this
    refine nonpos_of_mul_nonpos_right (a := P.k) ?_ hk
    unfold far; unfold Par.n at this; linarith
  · have := P_S3.eq13 H
    unfold Par.q at this
    rw [em, el, hp] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos hk hk)
    unfold B C; linarith

end Minimality.H29.Tail
