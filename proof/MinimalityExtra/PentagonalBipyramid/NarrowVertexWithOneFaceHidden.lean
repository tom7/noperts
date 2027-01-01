module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithNoVisibleSide
public import MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
public import MinimalityExtra.PentagonalBipyramid.Statements4

@[expose] public section

/-!
# A narrow vertex with a face at the ring vertex `0` that is not seen

The classes are given by the signs of `X4 = (1-b) k + m (1-J-c)` (face `045`) and `Y4 = 1-c-k + J (m-b)` (face `046`), where negative means
hidden in the view from `3` to `2`.

- `OneFaceHidden.lemmaX`, `lemmaW`, `lemmaV`: the three facts behind the classes.
- `OneFaceHidden.both_above`: both faces hidden, `S₀ > 0`.
- `OneFaceHidden.classX`: `046` hidden, `045` not, `K ≤ 0`.
- `OneFaceHidden.classY_of_rest`: `045` hidden, `046` not, apart from the hypothesis `rest`.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces (vals235 vals346 det_ne valC)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace OneFaceHidden

/-! ## Numbers -/

theorem u_neg {a b m i d f : ℝ} (a1 : 1 < a) (m0 : 0 < m) (b0 : 0 < b) (L0 : d * m < b * f) (K : b * (1 - i) ≤ d * (a - 1)) :
    (1 - i) * m < f * (a - 1) := by
  refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
  have h := mul_le_mul_of_nonneg_right K m0.le
  have h' := mul_lt_mul_of_pos_right L0 (sub_pos.2 a1)
  linarith

/-- The class with the other face hidden: `b J + c ≤ 1`. -/
theorem label_bound {b m J c k : ℝ} (m0 : 0 < m) (k0 : 0 < k) (b1 : 1 ≤ b) (A : 1 - J - c < k)
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 1 - c - k + J * (m - b) < 0) : b * J + c ≤ 1 ∧ J * m < k := by
  have A0 : 0 ≤ 1 - J - c := by
    refine nonneg_of_mul_nonneg_right (a := m) ?_ m0
    linarith [mul_nonneg (sub_nonneg.2 b1) k0.le]
  have n1 : 0 < m - b + 1 := by
    by_contra h
    rcases b1.lt_or_eq with b1 | b1
    · have h1 := mul_lt_mul_of_pos_left A (sub_pos.2 b1)
      have h2 := mul_le_mul_of_nonneg_right (show m ≤ b - 1 by linarith) A0
      linarith
    · linarith
  have M : b * J + c ≤ 1 := by
    by_contra h
    have h1 : 1 - J - c - J * (b - 1) + J * m < k := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 b1)
    have h3 : 0 < (m - b + 1) * (J * (b - 1) - (1 - J - c)) := mul_pos n1 (by linarith [not_le.1 h])
    linarith
  refine ⟨M, ?_⟩
  linarith

/-- With `v ≥ 0` the apices would be high: `i (H + m) > 1`. -/
theorem v_neg_low {a b m i d f J c k H s0 : ℝ} (b0 : 0 < b) (b1 : b ≤ 1) (m0 : 0 < m) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (d0 : 0 < d) (s00 : 0 < s0) (s01 : s0 < 1)
    (ia : 1 < i * a) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 1 - c - k + J * (m - b) < 0) : 1 - f < i * (a - m) := by
  by_contra h
  have hk : k = 1 - J * H - c * s0 := by linarith
  have h1 : 1 < i * (H + m) := by linarith [not_lt.1 h, mul_pos d0 s00]
  have S : 0 < H + m := pos_of_mul_pos_right (a := i) (by linarith) i0.le
  have h2 : 1 < J * (H + m) := h1.trans (mul_lt_mul_of_pos_right iJ S)
  have J0 : 0 < J := i0.trans iJ
  have Y' : J * (H + m - b) < c * (1 - s0) := by rw [hk] at Y; linarith
  have X' : c * (m + (1 - b) * s0) ≤ (1 - b) * (1 - J * H) + m * (1 - J) := by rw [hk] at X; linarith
  have P : 0 < m + (1 - b) * s0 := add_pos_of_pos_of_nonneg m0 (mul_nonneg (sub_nonneg.2 b1) s00.le)
  have n0 : 0 < H + m - b := by
    have h3 : J * b < J * (H + m) := by
      have := mul_le_mul_of_nonneg_left b1 J0.le
      linarith
    linarith [lt_of_mul_lt_mul_left h3 J0.le]
  have h3 : J * (H + m - b) * (m + (1 - b) * s0) < (1 - s0) * ((1 - b) * (1 - J * H) + m * (1 - J)) := by
    have a1 := mul_lt_mul_of_pos_right Y' P
    have a2 := mul_le_mul_of_nonneg_left X' (sub_pos.2 s01).le
    linarith
  have h4 : (1 - s0) * ((1 - b) * (1 - J * H) + m * (1 - J)) * (H + m) ≤ (1 - s0) * m * (H + m - b) := by
    have a : ((1 - b) * (1 - J * H) + m * (1 - J)) * (H + m) ≤ m * (H + m - b) := by
      have := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ (1 - b) * H + m by
        rcases le_or_gt 0 H with H0 | H0
        · exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) H0) m0.le
        · have := mul_nonpos_of_nonneg_of_nonpos b0.le H0.le
          linarith)
      linarith
    have := mul_le_mul_of_nonneg_left a (sub_pos.2 s01).le
    linarith
  have h5 := mul_lt_mul_of_pos_right h3 S
  have h6 : J * (H + m) * ((H + m - b) * (m + (1 - b) * s0)) < (1 - s0) * m * (H + m - b) := by linarith
  have h7 := mul_le_mul_of_nonneg_right h2.le (mul_pos n0 P).le
  have h8 : (H + m - b) * (m + (1 - b) * s0) < (H + m - b) * ((1 - s0) * m) := by linarith
  have h9 := lt_of_mul_lt_mul_left h8 n0.le
  linarith [mul_nonneg (sub_nonneg.2 b1) s00.le, mul_pos m0 s00]

/-- `b ≥ 1`: `v < 0`. -/
theorem v_neg_high {a m i d f J c k H s0 : ℝ} (i0 : 0 < i) (iJ : i < J) (d0 : 0 < d) (s00 : 0 < s0) (c0 : 0 < c) (s01 : s0 < 1)
    (ia : 1 < i * a) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (km : J * m < k) : 1 - f < i * (a - m) := by
  by_contra h
  have J0 : 0 < J := i0.trans iJ
  have a0 : 0 < a := pos_of_mul_pos_right (a := i) (by linarith) i0.le
  have h1 : i * a ≤ i * (m + H) := by linarith [not_lt.1 h, mul_pos d0 s00]
  have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 i0) J0.le
  have h3 : i * a < J * a := mul_lt_mul_of_pos_right iJ a0
  linarith [mul_pos c0 s00]

/-- `Lf ≤ 0` still gives `c + k < 1`. -/
theorem ck_of_side {b i d f J c k H s0 : ℝ} (b0 : 0 < b) (c0 : 0 < c) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (di : d < i * b) (s00 : 0 < s0) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (M : b * J + c ≤ 1) (side : J * (f - d) ≤ (1 - i) * (1 - c - k)) : c + k < 1 := by
  by_contra h
  rw [not_lt] at h
  have J0 : 0 < J := i0.trans iJ
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have fd : f - d ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := J) (side.trans ?_) J0
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h1 : 1 ≤ i * H + d * (1 - s0) := by linarith
  have JH : J * H ≤ c * (1 - s0) := by linarith
  have iH : i * H ≤ c * (1 - s0) := by
    rcases le_or_gt 0 H with H0 | H0
    · exact (mul_le_mul_of_nonneg_right iJ.le H0).trans JH
    · exact (mul_neg_of_pos_of_neg i0 H0).le.trans (mul_pos c0 p0).le
  have h2 := mul_lt_mul_of_pos_right di p0
  have h3 := mul_le_mul_of_nonneg_right (show c ≤ 1 - b * J by linarith) p0.le
  have h4 := mul_pos (mul_pos b0 (sub_pos.2 iJ)) p0
  linarith

/-- **The test on the short edge at `b ≥ 1`**: `b ≥ 1`, `e < 0`, `Lf ≤ 0` and `b s0 > m` give `W1 > 0`. -/
theorem lemmaX {b m i d f J c k H s0 s1 : ℝ} (b1 : 1 ≤ b) (m0 : 0 < m) (c0 : 0 < c) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1)
    (d0 : 0 < d) (di : d < i * b) (s01 : s0 < 1) (H0 : 0 < H) (H1 : H < 1)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (mb : b * s1 < m) (M : b * J + c ≤ 1) (X : 0 ≤ (1 - b) * k + m * (1 - J - c))
    (side : J * (f - d) ≤ (1 - i) * (1 - c - k)) (z0 : m < b * s0) :
    c * m * H < b * (1 - k) * (H + m - b * s0) := by
  by_contra W1
  rw [not_lt] at W1
  have J0 : 0 < J := i0.trans iJ
  have b0 : 0 < b := zero_lt_one.trans_le b1
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have h0 : 0 < 1 - H := sub_pos.2 H1
  have s00 : 0 < s0 := pos_of_mul_pos_right (a := b) (m0.trans z0) b0.le
  have hk : k = 1 - J * H - c * s0 := by linarith
  have hf : f = 1 + d * s0 - i * H := by linarith
  have ib : i * b < 1 := by
    have := mul_lt_mul_of_pos_right iJ b0
    linarith
  have pd : (1 - i) * c * (1 - s0) ≤ J * (d * (1 - s0) - (1 - H)) := by
    have e : J * (f - d) - (1 - i) * (1 - c - k) = (1 - i) * c * (1 - s0) - J * (d * (1 - s0) - (1 - H)) := by
      rw [hf, hk]; ring
    linarith
  have dh : 1 - H < d * (1 - s0) := by
    have : 0 < J * (d * (1 - s0) - (1 - H)) :=
      lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.2 (iJ.trans J1)) c0) p0) pd
    linarith [pos_of_mul_pos_right this J0.le]
  have hbp : 1 - H < i * (b * (1 - s0)) := by
    have := mul_lt_mul_of_pos_right di p0
    linarith
  have A0 : 0 ≤ 1 - J - c := by
    have : J * 1 ≤ J * b := mul_le_mul_of_nonneg_left b1 J0.le
    linarith
  have mb1 : b - 1 ≤ m := by
    have e : (1 - b) * k = (1 - b) * (1 - J - c) - (b - 1) * (J * (1 - H)) - (b - 1) * (c * (1 - s0)) := by rw [hk]; ring
    have h1 := mul_nonneg (sub_nonneg.2 b1) (mul_pos J0 h0).le
    have h2 := mul_nonneg (sub_nonneg.2 b1) (mul_pos c0 p0).le
    rcases A0.lt_or_eq with A0 | A0
    · have : 0 ≤ (m - (b - 1)) * (1 - J - c) := by linarith
      linarith [nonneg_of_mul_nonneg_left this A0]
    · rcases b1.lt_or_eq with b1' | b1'
      · have h3 := mul_pos (sub_pos.2 b1') (mul_pos J0 h0)
        rw [e, ← A0, mul_zero, mul_zero] at X
        linarith
      · linarith
  have S0 : (1 - H) * (1 - i) < i * (H + m - b * s0) := by
    have h1 : b * (1 - s0) - (1 - H) ≤ H + m - b * s0 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 i0.le
    linarith
  have S0' : 0 < H + m - b * s0 :=
    pos_of_mul_pos_right (lt_of_le_of_lt (mul_pos h0 (sub_pos.2 (iJ.trans J1))).le S0) i0.le
  have z0' : 0 < b * s0 - m := sub_pos.2 z0
  have A : J * H * b * (H + m - b * s0) ≤ c * ((b * s0 - m) * (b * s0 - H)) := by
    have e : b * (1 - k) * (H + m - b * s0) - c * m * H = J * H * b * (H + m - b * s0) - c * ((b * s0 - m) * (b * s0 - H)) := by
      rw [hk]; ring
    linarith
  have bH : 0 < b * s0 - H := by
    have h1 : 0 < c * ((b * s0 - m) * (b * s0 - H)) := lt_of_lt_of_le (mul_pos (mul_pos (mul_pos J0 H0) b0) S0') A
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 c0.le) z0'.le
  have D1 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 (iJ.trans J1))) (mul_pos d0 (sub_pos.2 J1))
  have zD : (b * s0 - m) * (c * (1 - i) + d * (1 - J)) < b * ((J - i) * (1 - H)) := by
    have e : (s0 - s1) * (c * (1 - i) + d * (1 - J)) = (J - i) * (1 - H) := by
      rw [sub_mul, es, hf, hk]; ring
    have h := mul_lt_mul_of_pos_right (show b * s0 - m < b * (s0 - s1) by linarith) D1
    rw [mul_assoc b, e] at h
    exact h
  have cJ : c * (1 - i) ≤ J * (c * (1 - i) + d * (1 - J)) := by
    have h1 : (1 - i) * c ≤ J * d := by
      have h2 : (1 - i) * c * (1 - s0) ≤ J * d * (1 - s0) := by
        have := mul_pos J0 h0
        linarith
      exact le_of_mul_le_mul_right h2 p0
    have := mul_le_mul_of_nonneg_right h1 (sub_pos.2 J1).le
    linarith
  have B : H * (H + m - b * s0) * (1 - i) < (J - i) * (1 - H) * (b * s0 - H) := by
    have h1 := mul_le_mul_of_nonneg_right A D1.le
    have h2 := mul_lt_mul_of_pos_left zD (mul_pos c0 bH)
    have h3 : J * (c * (1 - i) + d * (1 - J)) * (H * (H + m - b * s0)) < c * ((J - i) * (1 - H) * (b * s0 - H)) := by
      refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right cJ (mul_pos H0 S0').le
    refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
    linarith
  have C : H * (1 - i) < i * (b * s0 - H) := by
    have h1 := mul_lt_mul_of_pos_left S0 (mul_pos H0 (sub_pos.2 (iJ.trans J1)))
    have h2 := mul_lt_mul_of_pos_left B i0
    have h3 : (J - i) * ((1 - H) * (b * s0 - H) * i) ≤ (1 - i) * ((1 - H) * (b * s0 - H) * i) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos (mul_pos h0 bH) i0).le
    have h4 : H * (1 - i) * ((1 - H) * (1 - i)) < i * (b * s0 - H) * ((1 - H) * (1 - i)) := by linarith
    exact lt_of_mul_lt_mul_right h4 (mul_pos h0 (sub_pos.2 (iJ.trans J1))).le
  have h1 := mul_lt_mul_of_pos_right ib p0
  linarith

/-- **The test on the short edge at `H ≥ s0`**: `K ≤ 0` enters as `1 - k < J a`. With `H ≥ s0` and `A3 ≤ 0`, `W2 > 0`. -/
theorem lemmaW {a b m J c k H s0 : ℝ} (b0 : 0 < b) (m0 : 0 < m) (J0 : 0 < J) (c0 : 0 < c) (a1 : 1 < a) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (ia : 1 - k < J * a) (Hs : s0 ≤ H) (mb : m < b) (z0 : m < b * s0)
    (Y : 0 ≤ 1 - c - k + J * (m - b)) (A3 : c * (a - 1 - m) ≤ b * (J + k - 1)) :
    c * m * (H + b * (1 - s0)) < b * (1 - k) * (H + m - b * s0) := by
  by_contra W2
  rw [not_lt] at W2
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have s00 : 0 < s0 := pos_of_mul_pos_right (a := b) (m0.trans z0) b0.le
  have H0 : 0 < H := s00.trans_le Hs
  have n0 : 0 < b - m := sub_pos.2 mb
  have t : c * (1 - s0) ≤ J * (H - (b - m)) := by linarith
  have nH : b - m < H := by
    have : 0 < J * (H - (b - m)) := lt_of_lt_of_le (mul_pos c0 p0) t
    linarith [pos_of_mul_pos_right this J0.le]
  have z' : 0 < b * s0 - m := sub_pos.2 z0
  have S0 : 0 < H + m - b * s0 := by linarith [mul_pos b0 p0]
  set z := b * s0 - m with hz
  set D := m * (b - m) - z * (H + m - b * s0) with hD
  have W : J * (b * H * (H + m - b * s0)) ≤ c * D := by
    have hk : k = 1 - J * H - c * s0 := by linarith
    have e : b * (1 - k) * (H + m - b * s0) - c * m * (H + b * (1 - s0)) = J * (b * H * (H + m - b * s0)) - c * D := by
      rw [hD, hz, hk]; ring
    linarith
  have P : 0 < b * H * (H + m - b * s0) := mul_pos (mul_pos b0 H0) S0
  have D0 : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos J0 P) W) c0.le
  have E : D ≤ b * H * s0 := by
    rcases le_or_gt (b - m) s0 with h | h
    · have h1 : b * s0 * s0 - z * (b * s0 - s0) - m * b * (1 - s0) ≤ b * H * s0 - D := by
        have e : (b * H * s0 - D) - (b * s0 * s0 - z * (b * s0 - s0) - m * b * (1 - s0)) = (b * s0 + z) * (H - s0) := by rw [hD, hz]; ring
        linarith [mul_nonneg (add_pos (mul_pos b0 s00) z').le (sub_nonneg.2 Hs)]
      have w : z ≤ s0 - b * (1 - s0) := by rw [hz]; linarith
      have key : 0 ≤ m * (s0 - b * (1 - s0)) + s0 * z * (2 - b) := by
        rcases le_or_gt b 2 with b2 | b2
        · exact add_nonneg (mul_nonneg m0.le (z'.le.trans w)) (mul_nonneg (mul_nonneg s00.le z'.le) (by linarith))
        · have h3 : s0 * (b - 2) ≤ m := by
            have := mul_le_mul_of_nonneg_left s01.le (show 0 ≤ b - 1 by linarith)
            have := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1 by norm_num)
            nlinarith
          have h4 := mul_le_mul_of_nonneg_left w m0.le
          have h5 := mul_le_mul_of_nonneg_right h3 z'.le
          linarith
      have e : b * s0 * s0 - z * (b * s0 - s0) - m * b * (1 - s0) = m * (s0 - b * (1 - s0)) + s0 * z * (2 - b) := by rw [hz]; ring
      linarith
    · have h1 : b * (b - m) * s0 - z * (b * s0 - (b - m)) - m * b * (1 - s0) ≤ b * H * s0 - D := by
        have e : (b * H * s0 - D) - (b * (b - m) * s0 - z * (b * s0 - (b - m)) - m * b * (1 - s0)) = (b * s0 + z) * (H - (b - m)) := by
          rw [hD, hz]; ring
        linarith [mul_nonneg (add_pos (mul_pos b0 s00) z').le (sub_pos.2 nH).le]
      have h2 : b * (b - m) * s0 - z * (b * s0 - (b - m)) - m * b * (1 - s0) = z * (b - m + b * (1 - s0)) := by rw [hz]; ring
      have h3 := mul_nonneg z'.le (add_nonneg n0.le (mul_nonneg b0.le p0.le))
      linarith
  set r := b * H * (H + m - b * s0) / D with hr
  have rD : r * D = b * H * (H + m - b * s0) := div_mul_cancel₀ _ D0.ne'
  have r0 : 0 < r := div_pos P D0
  have rC : J * r ≤ c := by
    refine le_of_mul_le_mul_right ?_ D0
    rw [mul_assoc, rD]; exact W
  have h1 : c * (z + a - 1) ≤ J * (b * (1 - H)) := by
    have e : b * (J + k - 1) + c * (b * s0) = J * (b * (1 - H)) := by linear_combination b * e1
    rw [hz]; linarith
  have h2 : r * (z + a - 1) ≤ b * (1 - H) := by
    have := mul_le_mul_of_nonneg_right rC (show 0 ≤ z + a - 1 by linarith)
    exact le_of_mul_le_mul_left (by linarith) J0
  have h3 : s0 * r - (1 - H) < a - 1 := by
    have h4 := mul_le_mul_of_nonneg_left rC s00.le
    have : J * (s0 * r) < J * (a - 1 + (1 - H)) := by linarith
    linarith [lt_of_mul_lt_mul_left this J0.le]
  have h4 : r * (z + s0 * r - (1 - H)) < b * (1 - H) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) r0) h2
  have h5 : (1 - s0) * r ≤ H - (b - m) := by
    have := mul_le_mul_of_nonneg_right rC p0.le
    exact le_of_mul_le_mul_left (by linarith) J0
  have h6 : H + m - b * s0 ≤ s0 * r := by
    refine le_of_mul_le_mul_right ?_ D0
    rw [mul_assoc, rD]
    have := mul_le_mul_of_nonneg_left E S0.le
    linarith
  have h7 := mul_le_mul_of_nonneg_right (show (1 - s0) * r ≤ r - (H + m - b * s0) by linarith) (show 0 ≤ 1 + r by linarith)
  have h8 : r * (1 + r - (H + m - b * s0)) - b * (1 - s0) < (1 - s0) * r * (2 + r) := by
    have e : (r * (s0 * r + 1 - (H + m - b * s0) - 2 * (1 - s0)) - b * (1 - s0)) - (r * (z + s0 * r - (1 - H)) - b * (1 - H))
        = -((H - s0) * (2 * r + b)) := by rw [hz]; ring
    linarith [mul_nonneg (sub_nonneg.2 Hs) (show 0 ≤ 2 * r + b by linarith)]
  have h9 : (H + m - b * s0) - b * (1 - s0) = H - (b - m) := by ring
  linarith

/-! ## The solids -/

/-- **The ring or the outline next to an apex edge**: `K ≤ 0`, `v < 0`, `e < 0` and `Lf > 0`. -/
theorem lemmaV (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1))
    (v : 1 - N.f < N.i * (N.a - N.m)) (e : N.i + N.f < 1 + N.d) (side : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d)) : Loc x := by
  rcases le_or_gt ((N.J + N.c - 1) * (N.a * N.i + N.f - N.i * N.m - 1)) (N.k * (N.i * N.b - N.d)) with Fv | Fv
  · exact NarrowB.ringQuad R L K v e side Fv
  have a1 := NarrowB.a_gt_one L K
  have u := u_neg a1 L.m0 L.b0 L.L0 K
  have E : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  have Jc : 1 < N.J + N.c := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (show N.J + N.c - 1 ≤ 0 by linarith) (show 0 ≤ N.a * N.i + N.f - N.i * N.m - 1 by linarith)
    linarith [mul_pos L.k0 E]
  have H1 := L.H1
  have o : N.c * (1 - N.f - N.i) < N.d * (N.J + N.k - 1) := by
    have e' : N.d * (N.J + N.k - 1) - N.c * (1 - N.f - N.i) = (1 - N.H) * (N.c * N.i + N.d * N.J) := by
      linear_combination N.d * L.e1 + N.c * L.e2
    have := mul_pos (sub_pos.2 H1) (add_pos (mul_pos L.c0 L.i0) (mul_pos L.d0 L.J0))
    linarith
  refine bipyramidOutlineNextToApexEdge51Locally x N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB R.pos.2.2.2.2.2.2.2
    L.J0 L.J1 Jc L.d0 L.k0 L.m0 L.i0 (by linarith) L.L0 e side o ?_ (by linarith)
  have h1 := mul_nonpos_of_nonneg_of_nonpos L.k0.le (show N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0 by linarith)
  have h2 := mul_pos (show 0 < N.J + N.c - 1 by linarith) (show 0 < N.f * (N.a - 1) - N.m * (1 - N.i) by linarith)
  linarith

/-- **Both faces not seen**, `S0 > 0`. -/
theorem both_above (R : N.Ring x U V) (L : N.Label) (notA : ¬ N.AltA) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.b * N.s0 < N.H + N.m) : Loc x := by
  refine J_sideAcross R L (not_lt.1 fun h => notA ⟨X, Y, S0.le, ?_⟩) X Y S0
  linarith

/-- **The face `046` seen and `045` not**, `K ≤ 0`. -/
theorem classX (R : N.Ring x U V) (L : N.Label) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c))
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) : Loc x := by
  have b0 := L.b0
  have J0 := L.J0
  have s01 := s0_lt_one_of_faces R L
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have a1 := NarrowB.a_gt_one L K
  have u := u_neg a1 L.m0 L.b0 L.L0 K
  have ia : 1 < N.i * N.a := by
    have h := K.trans_lt (mul_lt_mul_of_pos_right L.di (sub_pos.2 a1))
    have := lt_of_mul_lt_mul_left (a := N.b) (show N.b * (1 - N.i) < N.b * (N.i * (N.a - 1)) by linarith) b0.le
    linarith
  rcases le_or_gt 1 N.b with b1 | b1
  · have Ak : 1 - N.J - N.c < N.k := by linarith [mul_lt_of_lt_one_right L.c0 L.s11, L.R1]
    obtain ⟨M, km⟩ := label_bound L.m0 L.k0 b1 Ak X Y
    have v := v_neg_high L.i0 L.iJ L.d0 s00 L.c0 s01 ia L.e1 L.e2 km
    rcases le_or_gt (1 + N.d) (N.i + N.f) with e | e
    · exact J_ringEdge R L e u v
    rcases le_or_gt (N.J * (N.f - N.d)) ((1 - N.i) * (1 - N.c - N.k)) with side | side
    swap
    · exact lemmaV R L K v e side
    have ck := ck_of_side b0 L.c0 L.i0 L.iJ L.J1 L.di s00 s01 L.e1 L.e2 M side
    have mb : N.m < N.b := by
      have : N.J * (N.m - N.b) < 0 := by linarith
      linarith [neg_of_mul_neg_right this J0.le]
    rcases le_or_gt (N.b * N.s0) N.m with z | z0
    · exact NarrowB.visible R L mb ck z
    have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
    have W := lemmaX b1 L.m0 L.c0 L.i0 L.iJ L.J1 L.d0 L.di s01 H0 L.H1 L.e1 L.e2 L.es L.mb M X side z0
    exact J_shortEdge' R L e ck z0 W (.inl ⟨v, u⟩)
  rcases lt_or_ge N.s0 N.H with h | h
  · exact J_apexEdge45 R L b1 h
  have e : 1 + N.d ≤ N.i + N.f := by
    have h1 : N.i * (1 - N.s0) ≤ N.i * (1 - N.H) := mul_le_mul_of_nonneg_left (by linarith) L.i0.le
    have h2 : N.d * (1 - N.s0) ≤ N.i * (1 - N.s0) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_pos.2 s01).le
      exact (L.di.trans (mul_lt_of_lt_one_right L.i0 b1)).le
    linarith [L.e2]
  have v := v_neg_low b0 b1.le L.m0 L.i0 L.iJ L.J1 L.d0 s00 s01 ia L.e1 L.e2 X Y
  exact J_ringEdge R L e u v

/-- **The face `045` seen and `046` not**, `c + k < 1`, apart from the hypothesis `rest`: `K ≤ 0`, `N ≤ 0 ≤ v`, and `A3 < 0` or
`m = a, f = 1, i ≤ d`. -/
theorem classY_of_rest (R : N.Ring x U V) (L : N.Label) (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0)
    (Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b)) (mb : N.m ≤ N.b) (ck : N.c + N.k < 1)
    (rest : N.b * (1 - N.i) ≤ N.d * (N.a - 1) → N.m < N.b → N.m < N.b * N.s0 → N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0 →
      N.i * (N.a - N.m) ≤ 1 - N.f →
      (N.a < N.m ∧ N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1)) ∨ (N.a = N.m ∧ N.f = 1 ∧ N.i ≤ N.d) → Loc x) : Loc x := by
  rcases mb.lt_or_eq with mb | mb
  swap
  · exact TwoSeenApexFaces.locallyRupert_level R L mb ck
  have b0 := L.b0
  have J0 := L.J0
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
  rcases le_or_gt (N.b * N.s0) N.m with z | z0
  · exact NarrowB.visible R L mb ck z
  have S0 : 0 < N.H + N.m - N.b * N.s0 := by
    have h : N.J * (N.b - N.m) < N.J * N.H := by linarith [L.e1, mul_pos L.c0 (sub_pos.2 s01)]
    have := lt_of_mul_lt_mul_left h J0.le
    linarith [mul_pos b0 (sub_pos.2 s01)]
  rcases lt_or_ge (N.d * (N.a - 1)) (N.b * (1 - N.i)) with K | K
  · obtain ⟨F, hF⟩ : ∃ F : ℝ, F * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ L.k0.ne'⟩
    have XF : 1 - N.b + N.m * F ≤ 0 := by
      refine nonpos_of_mul_nonpos_left (b := N.k) ?_ L.k0
      have e : (1 - N.b + N.m * F) * N.k = (1 - N.b) * N.k + N.m * (1 - N.J - N.c) := by linear_combination N.m * hF
      exact e ▸ X.le
    exact TwoSeenApexFaces.of_twoViews R L (by linarith) H0 z0 hF (by linarith) S0 (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos H0.le XF) S0)
  have a1 := NarrowB.a_gt_one L K
  rcases lt_or_ge 0 (N.b * (1 - N.f) + N.d * (N.m - N.a)) with M | M
  · exact NarrowB.apexEdge R L (by linarith) ck M
  rcases le_or_gt (N.i * (N.a - N.m)) (1 - N.f) with v | v
  swap
  · have u := u_neg a1 L.m0 L.b0 L.L0 K
    rcases le_or_gt (1 + N.d) (N.i + N.f) with e | e
    · exact J_ringEdge R L e u v
    rcases lt_or_ge (N.c * N.m * N.H) (N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0)) with W | W
    · exact J_shortEdge' R L e ck z0 W (.inl ⟨v, u⟩)
    have D1 : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := Label.den L
    have side := NarrowB.ring_side b0 L.c0 L.k0 L.i0 L.iJ L.J1 L.di L.e1 L.e2 L.es (L.s10.trans L.s01) s01 H0 L.H1 L.mb D1
      (by linarith) z0 W
    exact lemmaV R L K v e side
  obtain ⟨am, am'⟩ := NarrowB.m_ge_a b0 L.di v M
  rcases am.lt_or_eq with am | am
  · rcases le_or_gt (N.b * (N.J + N.k - 1)) (N.c * (N.a - 1 - N.m)) with D | D
    · exact NarrowB.apexEdgeAtTwo R L am D
    · exact rest K mb z0 M v (.inl ⟨am, D⟩)
  have f1 : N.f = 1 := by
    have M0 : N.b * (1 - N.f) + N.d * (N.m - N.a) = 0 := by
      rcases M.lt_or_eq with M | M
      · exact absurd (am' M) (by rw [am]; exact lt_irrefl _)
      · exact M
    rw [am, sub_self, mul_zero, add_zero] at M0
    linarith [(mul_eq_zero.1 M0).resolve_left b0.ne']
  rcases lt_or_ge N.d N.i with di | di
  · exact NarrowB.parallel R L mb a1 K am.symm f1 di
  · exact rest K mb z0 M v (.inr ⟨am, f1, di⟩)

end OneFaceHidden

/-! ## From `HasBipyramidNumbers` -/

theorem bipyramid_locallyRupert_of_second_face_seen {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 1 - c - k + J * (m - b) < 0) (K : b * (1 - i) ≤ d * (a - 1)) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact OneFaceHidden.classX R L X Y K

/-- Both faces not seen, `S0 > 0`, outside alternative A. -/
theorem bipyramid_locallyRupert_of_both_faces_hidden_above {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (notA : ¬ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltA) (X : (1 - b) * k + m * (1 - J - c) < 0)
    (Y : 1 - c - k + J * (m - b) < 0) (S0 : b * s0 < H + m) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact OneFaceHidden.both_above R L notA X Y S0

end MinimalityExtra.PentagonalBipyramid
