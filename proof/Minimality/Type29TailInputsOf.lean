module

public import Minimality.Type29ThetaTails
public import Minimality.Type29WallQuadRow
public import Minimality.Type29WallTau
public import Minimality.Type29PerpV
public import Minimality.Type29WallM

/-!
# Type 29: the A203 reduced inputs `TailInputs` from the metric rows (k < 1)

Part (a), pure scalar.  Atoms (Astra A202/A203 notation): `m = g l`, `l = h/(a-h)`, `n = 1-k`, `d = k-m`,
`D = k-m+l`, `S = 1+l`, `δ = h τ`, `B0 = 1-δ+f`, `H0 = 1-δ+hf`, `K0 = k(1-δ)+hf`; metric ratios
`T = w/B0`, `v = B0 w/M`, `y = M/N`, `j = N/M = 1/y`, `ζ = x/w`, `α = L/M - 1`.

* `chain`: the A202 §1b chain (2)-(15) and A203 §1a comparisons, from the ratio rows `R1`-`R10`.
* `tail_of_explicit`: repackaging with `θ = m/k`, `z = l/m` as `ThetaTails.TailInputs`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.TailInputsOf

open Minimality.H29.ThetaTails

set_option maxHeartbeats 500000 in
/-- The A202 §1b / A203 §1a chain on ratio rows. -/
theorem chain {k m l h τ f r T v y j ζ α : ℝ}
    (hh : 0 < h) (hhk : h < k) (hk1 : k < 1) (hl : 0 < l) (hlm : l < m) (hmk : m < k)
    (hf : 0 < f) (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r < 1)
    (hb : h * f < l * (1 - h * τ))
    (hG : 0 < m * (1 + l) - (1 - (k - m)) * (h + l))
    (hT : 0 < T) (hv : 0 < v) (hy : 0 < y) (hyj : y * j = 1) (hζ : 1 ≤ ζ) (hα : 0 < α)
    (R1 : (k - m + l) + (k - h) * α ≤ v)
    (R2 : v * (1 + f) ≤ (1 - h * τ + f) * (l + r + (1 - r * ζ) * (T * v)))
    (R3 : α ≤ l * (j - 1) - (ζ - 1) * (T * v) * (1 + l * ζ))
    (R4 : T * h * (1 + l) * (1 + l * ζ) * (1 - h * τ + f) ≤ l * (1 - h * τ + h * f))
    (R5 : (k * (1 - h * τ) + h * f) * v * (m * ζ + (1 - k)) ≤
      h * (k - m + l) * (1 - h * τ + f) * (m * j + (1 - k)))
    (R6 : m ^ 2 * (j - 1) ≤ (1 - (k - m)) * (k - m) + k * (1 - k) * α)
    (R7 : T * (1 - h * τ + f) * (k * (1 + l)) * (m * ζ + (1 - k)) * (j - 1) ≤
      (k - m + l) * (m * j + (1 - k)) * (τ + (ζ - 1) * T * (1 - h * τ + f)))
    (R8 : (1 + l) * τ ≤ α * (1 - h * τ + f))
    (R9 : 4 * l * (k - (m - l) * j) ≤ T * v * (k - (m - 2 * l) * ζ) ^ 2)
    (R10a : r * j ≤ 1) (R10b : T * v * ζ < 1) :
    (k - m + l < v) ∧ (1 < j) ∧ (m * ζ < k) ∧ (k - m < y) ∧ (r ≤ y) ∧
    ((k + l) * y * v * (m * ζ + (1 - k)) < (h + l) * (k - m + l) * (m + (1 - k) * y)) ∧
    (m * (k - m + l) * (m + (1 - k) * y) ≤ k * y * (1 - (k - m)) * v) ∧
    (((1 + l) + (h + l) * (j - 1)) * m * (k - m + l) ≤ k * (1 + l) * v) ∧
    (T * (1 + l) ^ 2 * m ≤ l) ∧
    (T * k * (1 + l) ^ 2 * y ≤ l * (k - m + l)) ∧
    (T * m * (1 + l) * (1 + l * ζ) * (m * ζ + (1 - k)) ≤ l * (1 - (k - m))) ∧
    (v ≤ l + r + (1 - r * ζ) * (T * v)) ∧
    (m * (m - k * y) ≤ (1 - k) * (k - m) * y + k * (1 - k) * l * (1 - y)) ∧
    (4 * l * (k * y - (m - l)) ≤ T * v * y * (k - (m - 2 * l) * ζ) ^ 2) := by
  have hk : 0 < k := by linarith
  have hn : 0 < 1 - k := by linarith
  have hm : 0 < m := by linarith
  have hd : 0 < k - m := by linarith
  have hD : 0 < k - m + l := by linarith
  have hδ1 : 0 < 1 - h * τ := by
    by_contra hc; push Not at hc
    linarith [mul_nonpos_iff.2 (Or.inl ⟨hl.le, hc⟩), mul_pos hh hf]
  have hB0 : 0 < 1 - h * τ + f := by linarith
  have hhτ : 0 < h * τ := mul_pos hh hτ
  have hTv : 0 < T * v := mul_pos hT hv
  have hζ0 : 0 ≤ ζ - 1 := by linarith
  have hlζ : 0 < 1 + l * ζ := by have := mul_nonneg hl.le (by linarith : (0:ℝ) ≤ ζ); linarith
  have hmζ : m ≤ m * ζ := by have := mul_le_mul_of_nonneg_left hζ hm.le; linarith
  -- j > 1, y < 1
  have hj1 : 1 < j := by
    have h1 : 0 ≤ (ζ - 1) * (T * v) * (1 + l * ζ) :=
      mul_nonneg (mul_nonneg hζ0 hTv.le) hlζ.le
    by_contra hc; push Not at hc
    linarith [mul_nonpos_iff.2 (Or.inl ⟨hl.le, (by linarith : j - 1 ≤ 0)⟩)]
  have hy1 : y < 1 := by have := mul_pos hy (sub_pos.2 hj1); linarith
  have hDv : k - m + l < v := by linarith [mul_pos (sub_pos.2 hhk) hα]
  have hΨ : 0 < m * j + (1 - k) := by have := mul_lt_mul_of_pos_left hj1 hm; linarith
  have hΦ : 0 < m * ζ + (1 - k) := by linarith
  -- (C4): m (m j + n) D ≤ k (1 - d) v
  have hC4 : m * (m * j + (1 - k)) * (k - m + l) ≤ k * (1 - (k - m)) * v := by
    linarith [mul_le_mul_of_nonneg_left R6 hD.le,
      mul_le_mul_of_nonneg_left R1 (mul_nonneg hk.le (by linarith : (0:ℝ) ≤ 1 - (k - m))),
      mul_nonneg (mul_nonneg hk.le hα.le) hG.le]
  have hbf : h * (k + l) * (1 - h * τ + f) < (h + l) * (k * (1 - h * τ) + h * f) := by
    linarith [mul_pos (sub_pos.2 hhk) (sub_pos.2 hb)]
  have hK0 : 0 < k * (1 - h * τ) + h * f := by linarith [mul_pos hk hδ1, mul_pos hh hf]
  -- (6)
  have h6 : (k * (1 - h * τ) + h * f) * m * (m * ζ + (1 - k)) ≤
      h * k * (1 - h * τ + f) * (1 - (k - m)) := by
    have e1 := mul_le_mul_of_nonneg_left R5 hm.le
    have e2 := mul_le_mul_of_nonneg_left hC4 (mul_nonneg hh.le hB0.le)
    have : v * ((k * (1 - h * τ) + h * f) * m * (m * ζ + (1 - k))) ≤
        v * (h * k * (1 - h * τ + f) * (1 - (k - m))) := by linarith [e1, e2]
    exact le_of_mul_le_mul_left this hv
  -- (7)
  have h7 : (k + l) * (m * ζ + (1 - k)) < k * (1 + l) := by
    have e1 := mul_lt_mul_of_pos_left hbf (mul_pos hm hΦ)
    have e2 := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℝ) ≤ h + l)
    have e3 := mul_lt_mul_of_pos_left hG (mul_pos (mul_pos hh hk) hB0)
    have : (h * (1 - h * τ + f) * m) * ((k + l) * (m * ζ + (1 - k))) <
        (h * (1 - h * τ + f) * m) * (k * (1 + l)) := by linarith [e1, e2, e3]
    exact lt_of_mul_lt_mul_left this (mul_pos (mul_pos hh hB0) hm).le
  have hζk : m * ζ < k := by
    by_contra hc; push Not at hc
    linarith [mul_le_mul_of_nonneg_left hc (by linarith : (0:ℝ) ≤ k + l), mul_pos hl hn]
  have hK0h : h * (1 - h * τ + f) < k * (1 - h * τ) + h * f := by
    linarith [mul_pos (sub_pos.2 hhk) hδ1]
  have hζj : ζ < j := by
    have e1 : h * (1 - h * τ + f) * (k - m + l) < (k * (1 - h * τ) + h * f) * v :=
      mul_lt_mul'' hK0h hDv (mul_pos hh hB0).le hD.le
    have e2 := mul_lt_mul_of_pos_right e1 hΦ
    have : (h * (1 - h * τ + f) * (k - m + l) * m) * ζ < (h * (1 - h * τ + f) * (k - m + l) * m) * j := by
      linarith [e2, R5]
    exact lt_of_mul_lt_mul_left this (mul_pos (mul_pos (mul_pos hh hB0) hD) hm).le
  have hry : r ≤ y := by
    have e : r * (y * j) = r := by rw [hyj, mul_one]
    linarith [mul_le_mul_of_nonneg_left R10a hy.le]
  -- cv
  have hcv : v ≤ l + r + (1 - r * ζ) * (T * v) := by
    have : (1 - h * τ + f) * v ≤ (1 - h * τ + f) * (l + r + (1 - r * ζ) * (T * v)) := by
      linarith [mul_pos hv hhτ]
    exact le_of_mul_le_mul_left this hB0
  -- (8) c3c and c3a
  have h3c : T * m * (1 + l) * (1 + l * ζ) * (m * ζ + (1 - k)) ≤ l * (1 - (k - m)) := by
    have e1 := mul_le_mul_of_nonneg_left R4 (mul_nonneg (mul_nonneg hk.le hm.le) hΦ.le)
    have e2 : k * (1 - h * τ + h * f) ≤ k * (1 - h * τ) + h * f := by
      linarith [mul_pos (mul_pos hh hf) hn]
    have e3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg hl.le hm.le) hΦ.le)
    have e4 := mul_le_mul_of_nonneg_left h6 hl.le
    have : (h * k * (1 - h * τ + f)) * (T * m * (1 + l) * (1 + l * ζ) * (m * ζ + (1 - k))) ≤
        (h * k * (1 - h * τ + f)) * (l * (1 - (k - m))) := by linarith [e1, e3, e4]
    exact le_of_mul_le_mul_left this (mul_pos (mul_pos hh hk) hB0)
  have h3a : T * (1 + l) ^ 2 * m ≤ l := by
    have e1 : (1 + l) * (1 - (k - m)) ≤ (1 + l * ζ) * (m * ζ + (1 - k)) := by
      linarith [mul_nonneg (mul_nonneg hl.le hm.le) (mul_nonneg hζ0 hζ0), mul_nonneg hm.le hζ0,
        mul_nonneg (mul_nonneg hl.le hm.le) hζ0, mul_nonneg (mul_nonneg hl.le hn.le) hζ0]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ T * m * (1 + l))
    have : (1 - (k - m)) * (T * (1 + l) ^ 2 * m) ≤ (1 - (k - m)) * l := by linarith [e2, h3c]
    exact le_of_mul_le_mul_left this (by linarith)
  have hTS : T * (1 + l) < 1 := by
    by_contra hc; push Not at hc
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ (1 + l) * m), mul_pos hl hm]
  have hvS : v ≤ 1 + l := by
    by_contra hc; push Not at hc
    have h1rT : 0 < 1 - (1 - r) * T := by linarith [mul_pos hl hT, mul_pos hr0 hT]
    linarith [mul_nonneg (mul_nonneg hr0.le hζ0) hTv.le, mul_lt_mul_of_pos_right hc h1rT,
      mul_lt_mul_of_pos_left hTS (by linarith : (0:ℝ) < 1 - r)]
  have hDkS : k - m + l < k * (1 + l) := by linarith [mul_pos hk hl]
  -- (10) d < y
  have hdy : k - m < y := by
    by_contra hc; push Not at hc
    have S1 : (1 - h * τ + f) * (k - m) ≤ (1 - h * τ + f) * (y + (1 - y * ζ) * (T * v)) - k * v * τ := by
      linarith [mul_le_mul_of_nonneg_left R1 hB0.le, mul_le_mul_of_nonneg_left R8 (sub_pos.2 hhk).le,
        mul_nonneg (mul_nonneg (sub_pos.2 hhk).le (by linarith : (0:ℝ) ≤ 1 + l - v)) hτ.le,
        mul_nonneg hB0.le (mul_nonneg (by linarith : (0:ℝ) ≤ y - r) (by linarith : (0:ℝ) ≤ 1 - T * v * ζ))]
    have S2 := mul_le_mul_of_nonneg_right S1 (mul_pos hD hΨ).le
    have S3 := mul_le_mul_of_nonneg_left R7 (mul_pos hk hv).le
    have S4 : (1 - h * τ + f) * ((k - m - y) * ((k - m + l) * (m * j + (1 - k)))) ≤
        (1 - h * τ + f) * (T * v * ((1 - y * ζ) * (k - m + l) * (m * j + (1 - k)) -
          k ^ 2 * (1 + l) * (m * ζ + (1 - k)) * (j - 1) + k * (k - m + l) * (m * j + (1 - k)) * (ζ - 1))) := by
      linarith [S2, S3]
    have S5 := le_of_mul_le_mul_left S4 hB0
    have iden : (1 - y * ζ) * (k - m + l) * (m * j + (1 - k)) -
          k ^ 2 * (1 + l) * (m * ζ + (1 - k)) * (j - 1) + k * (k - m + l) * (m * j + (1 - k)) * (ζ - 1) =
        (j - ζ) * (y * (k - m + l) * (m * j + (1 - k)) - k ^ 2 * (1 + l) * (m + (1 - k))) +
          k * (ζ - 1) * ((k - m + l) - k * (1 + l)) * (m * j + (1 - k)) := by
      linear_combination (-(k - m + l) * (m * j + (1 - k))) * hyj
    rw [iden] at S5
    have eΨ : y * (m * j + (1 - k)) = m + (1 - k) * y := by linear_combination m * hyj
    have hyΨ : y * (m * j + (1 - k)) ≤ k * (m + (1 - k)) := by
      rw [eΨ]; linarith [mul_le_mul_of_nonneg_left hc hn.le]
    have P1 : (j - ζ) * (y * (k - m + l) * (m * j + (1 - k)) - k ^ 2 * (1 + l) * (m + (1 - k))) < 0 := by
      apply mul_neg_of_pos_of_neg (by linarith)
      linarith [mul_le_mul_of_nonneg_left hyΨ hD.le,
        mul_lt_mul_of_pos_left hDkS (mul_pos hk (by linarith : (0:ℝ) < m + (1 - k)))]
    have P2 : k * (ζ - 1) * ((k - m + l) - k * (1 + l)) * (m * j + (1 - k)) ≤ 0 := by
      have : k * (ζ - 1) * ((k - m + l) - k * (1 + l)) ≤ 0 :=
        mul_nonpos_iff.2 (Or.inl ⟨mul_nonneg hk.le hζ0, by linarith⟩)
      exact mul_nonpos_iff.2 (Or.inr ⟨this, hΨ.le⟩)
    have P3 := mul_neg_of_pos_of_neg hTv (by linarith [P1, P2] :
      (j - ζ) * (y * (k - m + l) * (m * j + (1 - k)) - k ^ 2 * (1 + l) * (m + (1 - k))) +
          k * (ζ - 1) * ((k - m + l) - k * (1 + l)) * (m * j + (1 - k)) < 0)
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - m - y) (mul_pos hD hΨ).le]
  -- (11) in product form
  have P11 : (1 + l) * T * (k * (1 + l)) * (m * ζ + (1 - k)) * (j - 1) ≤
      (k - m + l) * (m * j + (1 - k)) * (l * (j - 1) + (1 + l) * T * (ζ - 1) * (1 - v)) := by
    have e1 := mul_le_mul_of_nonneg_left R7 (by linarith : (0:ℝ) ≤ 1 + l)
    have hDΨ : 0 ≤ (k - m + l) * (m * j + (1 - k)) := (mul_pos hD hΨ).le
    have e2 := mul_le_mul_of_nonneg_left R8 hDΨ
    have e3 := mul_le_mul_of_nonneg_left R3 (mul_nonneg hDΨ hB0.le)
    have e4 : 0 ≤ (k - m + l) * (m * j + (1 - k)) * (1 - h * τ + f) * ((ζ - 1) * (T * v) * l * (ζ - 1)) :=
      mul_nonneg (mul_nonneg hDΨ hB0.le) (mul_nonneg (mul_nonneg (mul_nonneg hζ0 hTv.le) hl.le) hζ0)
    have : (1 - h * τ + f) * ((1 + l) * T * (k * (1 + l)) * (m * ζ + (1 - k)) * (j - 1)) ≤
        (1 - h * τ + f) * ((k - m + l) * (m * j + (1 - k)) * (l * (j - 1) + (1 + l) * T * (ζ - 1) * (1 - v))) := by
      linarith [e1, e2, e3, e4]
    exact le_of_mul_le_mul_left this hB0
  have hyζ : y * ζ ≤ 1 := by linarith [mul_lt_mul_of_pos_left hζj hy]
  have hE0 : (m * ζ + (1 - k)) * (j - 1) - (m * j + (1 - k)) * (ζ - 1) * (1 - y) -
      y * (m * j + (1 - k)) * (j - 1) = (j - 1) * (1 - k) * (1 - y * ζ) +
        (y * j - 1) * (m * ζ + (1 - k) * ζ - m * j - (1 - k)) := by ring
  have hE0' : (m * j + (1 - k)) * (ζ - 1) * (1 - y) ≤
      (j - 1) * ((m * ζ + (1 - k)) - y * (m * j + (1 - k))) := by
    have : (y * j - 1) = 0 := by linarith
    rw [this, zero_mul, add_zero] at hE0
    linarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ j - 1) hn.le) (by linarith : (0:ℝ) ≤ 1 - y * ζ)]
  -- the c'-bound
  have hc'hi : k - (m - 2 * l) * ζ ≤ 2 * (k - m + l) := by
    have : 0 ≤ (m * (k - m)) * (2 * (k - m + l) - (k - (m - 2 * l) * ζ)) := by
      linarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - m * ζ) (mul_pos hm hd).le,
        mul_nonneg (by linarith : (0:ℝ) ≤ m * ζ - m) (mul_pos (sub_pos.2 hlm) hd).le]
    by_contra hc; push Not at hc
    linarith [mul_neg_of_pos_of_neg (mul_pos hm hd) (by linarith : 2 * (k - m + l) - (k - (m - 2 * l) * ζ) < 0)]
  have hc'lo : 0 ≤ k - (m - 2 * l) * ζ := by
    have : 0 ≤ (k - m) * (m * (k - (m - 2 * l) * ζ)) := by
      linarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - m * ζ) (mul_pos hm (by linarith : (0:ℝ) < k - m + 2 * l)).le,
        mul_nonneg (by linarith : (0:ℝ) ≤ m * ζ - m) (mul_pos hl hk).le]
    by_contra hc; push Not at hc
    linarith [mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg hm hc)]
  have hc'sq : (k - (m - 2 * l) * ζ) ^ 2 ≤ 4 * (k - m + l) ^ 2 := by
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (k - m + l) - (k - (m - 2 * l) * ζ))
      (by linarith : (0:ℝ) ≤ 2 * (k - m + l) + (k - (m - 2 * l) * ζ))]
  -- (13): l (k y - q) ≤ T v y D^2
  have h13 : l * (k * y - (m - l)) ≤ T * v * y * (k - m + l) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left R9 hy.le
    have e2 := mul_le_mul_of_nonneg_left hc'sq (mul_nonneg hTv.le hy.le)
    have e3 : y * (4 * l * (k - (m - l) * j)) = 4 * l * (k * y - (m - l)) := by
      linear_combination (-(4 * l * (m - l))) * hyj
    linarith [e1, e2, e3]
  -- (14') D (1 - v) ≤ k S (1 - y)
  have key3b : (k - m + l) * (m * j + (1 - k)) * (ζ - 1) * (1 - v) ≤
      k * (1 + l) * ((j - 1) * ((m * ζ + (1 - k)) - y * (m * j + (1 - k)))) := by
    have hΨζ : 0 ≤ (m * j + (1 - k)) * (ζ - 1) := mul_nonneg hΨ.le hζ0
    have hfin : (k - m + l) * (1 - v) ≤ k * (1 + l) * (1 - y) →
        (k - m + l) * (m * j + (1 - k)) * (ζ - 1) * (1 - v) ≤
          k * (1 + l) * ((j - 1) * ((m * ζ + (1 - k)) - y * (m * j + (1 - k)))) := by
      intro h14
      have a1 := mul_le_mul_of_nonneg_left h14 hΨζ
      have a2 := mul_le_mul_of_nonneg_left hE0' (by positivity : (0:ℝ) ≤ k * (1 + l))
      linarith [a1, a2]
    apply hfin
    rcases le_or_gt y v with hvy | hvy
    · linarith [mul_le_mul_of_nonneg_right hDkS.le (by linarith : (0:ℝ) ≤ 1 - y),
        mul_nonneg hD.le (sub_nonneg.2 hvy)]
    · -- (12): T k S^2 v ≤ l D, then (14)
      have q2 : v * (m * j + (1 - k)) ≤ m + (1 - k) := by
        have eΨ : y * (m * j + (1 - k)) = m + (1 - k) * y := by linear_combination m * hyj
        linarith [mul_le_mul_of_nonneg_right hvy.le hΨ.le, mul_le_mul_of_nonneg_left hy1.le hn.le]
      have q3 : 0 ≤ (j - ζ) * (m + (1 - k) - v * (m * j + (1 - k))) :=
        mul_nonneg (by linarith) (by linarith)
      have q4 : (k - m + l) * ((m * j + (1 - k)) * (ζ - 1) * (1 - v)) ≤
          k * (1 + l) * ((m * j + (1 - k)) * (ζ - 1) * (1 - v)) :=
        mul_le_mul_of_nonneg_right hDkS.le (mul_nonneg hΨζ (by linarith))
      have k12 : (j - 1) * (m * j + (1 - k)) * (T * k * (1 + l) ^ 2 * v) ≤
          (j - 1) * (m * j + (1 - k)) * ((k - m + l) * l) := by
        linarith [P11, mul_le_mul_of_nonneg_left q4 (by positivity : (0:ℝ) ≤ (1 + l) * T),
          mul_le_mul_of_nonneg_left q3 (by positivity : (0:ℝ) ≤ (1 + l) * T * (k * (1 + l)))]
      have k12' := le_of_mul_le_mul_left k12 (mul_pos (by linarith) hΨ)
      have k12'' : T * v * y * k * (1 + l) ≤ l * (k - m + l) := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : y ≤ 1 + l) (by positivity : (0:ℝ) ≤ T * v * k * (1 + l))]
      have a1 : l * ((k * y - (m - l)) * (k * (1 + l))) ≤ l * (k - m + l) ^ 3 := by
        linarith [mul_le_mul_of_nonneg_left h13 (by positivity : (0:ℝ) ≤ k * (1 + l)),
          mul_le_mul_of_nonneg_left k12'' (sq_nonneg (k - m + l))]
      have a2 := le_of_mul_le_mul_left a1 hl
      have a3 : (k - m + l) ^ 2 ≤ k * (k - m + l) := by
        linarith [mul_nonneg hD.le (by linarith : (0:ℝ) ≤ m - l)]
      have a4 : 0 ≤ k * (k * (1 + l) * (1 - y) - (k - m + l) * (1 - (k - m + l))) := by
        linarith [mul_nonneg hD.le (by linarith [mul_pos hk hl] : (0:ℝ) ≤ k * l + k * (k - m + l) - (k - m + l) ^ 2)]
      have a5 : (k - m + l) * (1 - (k - m + l)) ≤ k * (1 + l) * (1 - y) := by
        by_contra hc; push Not at hc
        linarith [mul_neg_of_pos_of_neg hk (by linarith : k * (1 + l) * (1 - y) - (k - m + l) * (1 - (k - m + l)) < 0)]
      linarith [mul_le_mul_of_nonneg_left hDv.le hD.le]
  have h3b : T * k * (1 + l) ^ 2 * y ≤ l * (k - m + l) := by
    have a1 := mul_le_mul_of_nonneg_left key3b (by positivity : (0:ℝ) ≤ (1 + l) * T)
    have : (j - 1) * (m * j + (1 - k)) * (T * k * (1 + l) ^ 2 * y) ≤
        (j - 1) * (m * j + (1 - k)) * (l * (k - m + l)) := by linarith [P11, a1]
    exact le_of_mul_le_mul_left this (mul_pos (by linarith) hΨ)
  -- c1, c1b, c2a
  have eΨ : y * (m * j + (1 - k)) = m + (1 - k) * y := by linear_combination m * hyj
  have hc1 : (k + l) * y * v * (m * ζ + (1 - k)) < (h + l) * (k - m + l) * (m + (1 - k) * y) := by
    have e1 := mul_le_mul_of_nonneg_left R5 (mul_nonneg (by linarith : (0:ℝ) ≤ k + l) hy.le)
    have e2 := mul_lt_mul_of_pos_right hbf (mul_pos hD (by linarith [mul_pos hn hy] : (0:ℝ) < m + (1 - k) * y))
    have e3 : (k + l) * y * (h * (k - m + l) * (1 - h * τ + f) * (m * j + (1 - k))) =
        (k + l) * h * (k - m + l) * (1 - h * τ + f) * (m + (1 - k) * y) := by
      linear_combination ((k + l) * h * (k - m + l) * (1 - h * τ + f) * m) * hyj
    have : (k * (1 - h * τ) + h * f) * ((k + l) * y * v * (m * ζ + (1 - k))) <
        (k * (1 - h * τ) + h * f) * ((h + l) * (k - m + l) * (m + (1 - k) * y)) := by
      linarith [e1, e2, e3]
    exact lt_of_mul_lt_mul_left this hK0.le
  have hc1b : m * (k - m + l) * (m + (1 - k) * y) ≤ k * y * (1 - (k - m)) * v := by
    have e1 := mul_le_mul_of_nonneg_left hC4 hy.le
    have e2 : y * (m * (m * j + (1 - k)) * (k - m + l)) = m * (k - m + l) * (m + (1 - k) * y) := by
      linear_combination (m * (k - m + l) * m) * hyj
    linarith [e1, e2]
  have hc2a : ((1 + l) + (h + l) * (j - 1)) * m * (k - m + l) ≤ k * (1 + l) * v := by
    have e1 : ((1 + l) + (h + l) * (j - 1)) * (1 - (k - m)) ≤ (1 + l) * (m * j + (1 - k)) := by
      linarith [mul_nonneg hG.le (by linarith : (0:ℝ) ≤ j - 1)]
    have e2 := mul_le_mul_of_nonneg_left e1 (mul_pos hm hD).le
    have e3 := mul_le_mul_of_nonneg_left hC4 (by linarith : (0:ℝ) ≤ 1 + l)
    have : (1 - (k - m)) * (((1 + l) + (h + l) * (j - 1)) * m * (k - m + l)) ≤
        (1 - (k - m)) * (k * (1 + l) * v) := by linarith [e2, e3]
    exact le_of_mul_le_mul_left this (by linarith)
  -- c4, c5
  have hc4 : m * (m - k * y) ≤ (1 - k) * (k - m) * y + k * (1 - k) * l * (1 - y) := by
    have hαl : α ≤ l * (j - 1) := by
      linarith [mul_nonneg (mul_nonneg hζ0 hTv.le) hlζ.le]
    have e1 : m ^ 2 * (j - 1) ≤ (1 - (k - m)) * (k - m) + k * (1 - k) * (l * (j - 1)) := by
      linarith [mul_le_mul_of_nonneg_left hαl (mul_pos hk hn).le]
    have e2 := mul_le_mul_of_nonneg_left e1 hy.le
    have e3 : y * (m ^ 2 * (j - 1)) = m ^ 2 * (1 - y) := by linear_combination m ^ 2 * hyj
    have e4 : y * ((1 - (k - m)) * (k - m) + k * (1 - k) * (l * (j - 1))) =
        (1 - (k - m)) * (k - m) * y + k * (1 - k) * l * (1 - y) := by
      linear_combination (k * (1 - k) * l) * hyj
    linarith [e2, e3, e4]
  have hc5 : 4 * l * (k * y - (m - l)) ≤ T * v * y * (k - (m - 2 * l) * ζ) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left R9 hy.le
    have e3 : y * (4 * l * (k - (m - l) * j)) = 4 * l * (k * y - (m - l)) := by
      linear_combination (-(4 * l * (m - l))) * hyj
    linarith [e1, e3]
  exact ⟨hDv, hj1, hζk, hdy, hry, hc1, hc1b, hc2a, h3a, h3b, h3c, hcv, hc4, hc5⟩

/-! ## Repackaging as `ThetaTails.TailInputs` with `θ = m/k`, `z = l/m` -/

section conv
variable {k m l h y : ℝ}

lemma cm (hk : 0 < k) : ThetaTails.m k (m / k) = m := by
  unfold ThetaTails.m; field_simp
lemma cl (hk : 0 < k) (hm : 0 < m) : ThetaTails.l k (m / k) (l / m) = l := by
  unfold ThetaTails.l; field_simp
lemma cd (hk : 0 < k) : ThetaTails.d k (m / k) = k - m := by
  unfold ThetaTails.d ThetaTails.U; field_simp
lemma cD (hk : 0 < k) (hm : 0 < m) : ThetaTails.D k (m / k) (l / m) = k - m + l := by
  unfold ThetaTails.D ThetaTails.P ThetaTails.U; field_simp
lemma cS (hk : 0 < k) (hm : 0 < m) : ThetaTails.S k (m / k) (l / m) = 1 + l := by
  unfold ThetaTails.S; rw [cl hk hm]
lemma cH (hk : 0 < k) (hm : 0 < m) : ThetaTails.H k (m / k) (l / m) h = h + l := by
  unfold ThetaTails.H; rw [cl hk hm]
lemma cG (hk : 0 < k) (hm : 0 < m) :
    ThetaTails.G k (m / k) (l / m) h = m * (1 + l) - (1 - (k - m)) * (h + l) := by
  unfold ThetaTails.G; rw [cm hk, cS hk hm, cd hk, cH hk hm]
lemma cA0 (hk : 0 < k) : ThetaTails.A0 k (m / k) y = y * (1 - (k - m)) / (m + (1 - k) * y) := by
  unfold ThetaTails.A0; rw [cd hk, cm hk]; rfl
lemma cK (hk : 0 < k) (hm : 0 < m) :
    ThetaTails.K k (m / k) (l / m) h y = (1 + l) + (h + l) * (1 / y - 1) := by
  unfold ThetaTails.K; rw [cS hk hm, cH hk hm]

end conv

theorem tail_of_explicit {k m l h T v y ζ r : ℝ}
    (hh : 0 < h) (hhk : h < k) (hk1 : k < 1) (hm : 0 < m) (hmk : m < k) (hl : 0 < l) (hlm : l < m)
    (hT : 0 < T) (hv : 0 < v) (hy : 0 < y) (hy1 : y < 1) (hζ1 : 1 ≤ ζ) (hζk : m * ζ < k)
    (hr0 : 0 < r) (hry : r ≤ y) (hrz : r < 1 - l / m) (hDv : k - m + l ≤ v) (hdy : k - m < y)
    (hG : 0 < m * (1 + l) - (1 - (k - m)) * (h + l))
    (E1 : (k + l) * y * v * (m * ζ + (1 - k)) < (h + l) * (k - m + l) * (m + (1 - k) * y))
    (E1b : m * (k - m + l) * (m + (1 - k) * y) ≤ k * y * (1 - (k - m)) * v)
    (E2a : ((1 + l) + (h + l) * (1 / y - 1)) * m * (k - m + l) ≤ k * (1 + l) * v)
    (E2 : (1 - k) / T ≤ (m * (1 + l) - (1 - (k - m)) * (h + l)) *
      (((1 + l) + (h + l) * (1 / y - 1)) / v - ζ) + (1 - k) * ((1 + l) + (h + l) * (ζ - 1)))
    (E3a : T * (1 + l) ^ 2 * m ≤ l) (E3b : T * k * (1 + l) ^ 2 * y ≤ l * (k - m + l))
    (E3c : T * m * (1 + l) * (1 + l * ζ) * (m * ζ + (1 - k)) ≤ l * (1 - (k - m)))
    (Ecv : v ≤ l + r + (1 - r * ζ) * (T * v))
    (E4 : m * (m - k * y) ≤ (1 - k) * (k - m) * y + k * (1 - k) * l * (1 - y))
    (E5 : 4 * l * (k * y - (m - l)) ≤ T * v * y * (k - (m - 2 * l) * ζ) ^ 2) :
    TailInputs k (m / k) (l / m) h T v y ζ r := by
  have hk : 0 < k := by linarith
  have hn : 0 < 1 - k := by linarith
  have h1d : 0 < 1 - (k - m) := by linarith
  have hD : 0 < k - m + l := by linarith
  have hmny : 0 < m + (1 - k) * y := by linarith [mul_pos hn hy]
  have hlζ : 0 < 1 + l * ζ := by have := mul_nonneg hl.le (by linarith : (0:ℝ) ≤ ζ); linarith
  have hΦ : 0 < m * ζ + (1 - k) := by have := mul_le_mul_of_nonneg_left hζ1 hm.le; linarith
  refine ⟨hh, hhk, hk1, div_pos hm hk, (div_lt_one hk).2 hmk, div_pos hl hm, (div_lt_one hm).2 hlm, hT,
    ?_, ?_, hy1, hζ1, ?_, hr0, hry, hrz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cD hk hm]; exact hDv
  · rw [cd hk]; exact hdy
  · rw [one_div_div, lt_div_iff₀ hm]; linarith [mul_comm m ζ]
  · rw [cG hk hm]; exact hG
  · -- c1
    rw [cl hk hm, cA0 hk, cD hk hm, cm hk, cd hk, cH hk hm]
    simp only [ThetaTails.n]
    rw [← sub_pos]
    have e : h + l - (k + l) * (y * (1 - (k - m)) / (m + (1 - k) * y)) * (v / (k - m + l)) *
        (m * ζ + (1 - k)) / (1 - (k - m)) =
        ((h + l) * (k - m + l) * (m + (1 - k) * y) - (k + l) * y * v * (m * ζ + (1 - k))) /
          ((m + (1 - k) * y) * (k - m + l)) := by
      field_simp
    rw [e]; exact div_pos (by linarith) (mul_pos hmny hD)
  · -- c1b
    rw [cD hk hm, cA0 hk, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hk hmny]
    linarith [E1b]
  · -- c2a
    rw [cK hk hm, cS hk hm, cD hk hm, div_le_div_iff₀ hv (mul_pos (div_pos hm hk) hD),
      show m / k * (k - m + l) = (m * (k - m + l)) / k by ring, mul_div_assoc', div_le_iff₀ hk]
    linarith [E2a]
  · -- c2
    rw [cG hk hm, cK hk hm, cS hk hm, cH hk hm]; simp only [ThetaTails.n]; exact E2
  · rw [cS hk hm, le_div_iff₀ (by positivity), le_div_iff₀ hm]; linarith [E3a]
  · rw [cl hk hm, cD hk hm, cS hk hm, le_div_iff₀ (by positivity)]; linarith [E3b]
  · rw [cd hk, cS hk hm, cl hk hm, cm hk]
    simp only [ThetaTails.n]
    rw [le_div_iff₀ (mul_pos (mul_pos (by linarith) hlζ) hΦ), div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [E3c]
  · rw [cl hk hm]; exact Ecv
  · -- c4
    simp only [ThetaTails.t1, ThetaTails.U, ThetaTails.n]
    rw [← sub_nonneg]
    have e : (1 - k) / k * ((1 - m / k) / (m / k)) * y + (1 - k) * (l / m) * (1 - y) - (m / k - y) =
        ((1 - k) * (k - m) * y + k * (1 - k) * l * (1 - y) - m * (m - k * y)) / (k * m) := by
      field_simp
    rw [e]; exact div_nonneg (by linarith) (by positivity)
  · -- c5
    rw [← sub_nonneg]
    have e : T * v * y * (1 + (2 * (l / m) - 1) * (m / k) * ζ) ^ 2 / (4 * (m / k) * (l / m)) -
        (y - m / k * (1 - l / m)) =
        (T * v * y * (k - (m - 2 * l) * ζ) ^ 2 - 4 * l * (k * y - (m - l))) / (4 * k * l) := by
      field_simp; ring
    rw [e]; exact div_nonneg (by linarith) (by positivity)

/-! ## From the raw metric rows (Gram entries over `YY`) to `TailInputs`

Metric atoms (all divided by `YY`): `x = F.Y`, `w = R.Y`, `N = F.F`, `M = F.R`, `L = R.R` with
`F = (X + fY)/l`, `R = Z - X`.  `B = 1 - hτ + f` is `B0`.  The rows are the A202 §1a metric inputs. -/

theorem tail_raw {k m l h τ f r J μ x w N M L : ℝ}
    (hh : 0 < h) (hhk : h < k) (hk1 : k < 1) (hl : 0 < l) (hlm : l < m) (hmk : m < k)
    (hf : 0 < f) (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r < 1) (hrz : r < 1 - l / m)
    (hb : h * f < l * (1 - h * τ))
    (hG : 0 < m * (1 + l) - (1 - (k - m)) * (h + l))
    (hJ0 : 0 < J) (hJ1 : J < 1 + f)
    (hba : l * (1 - h * τ) < h * (1 + l) + h * f)
    (hμ : μ * (m * (1 + l) - (1 - (k - m)) * (h + l)) = l * (1 - k) * (1 - h * τ + f))
    -- metric rows
    (r1 : r * x + J ≤ w) (r2 : w ≤ x)
    (r3 : h * (1 + l) * (w + l * x) ≤ l * (1 - h * τ + h * f))
    (r4 : τ * w ≤ L - M)
    (r5 : (k - m + l) * M + (k - h) * (L - M) ≤ (1 - h * τ + f) * w)
    (r6 : (1 + f - J) * w ≤ (l + r) * M)
    (r7 : r * (l + r) * N - r * (1 + f - J) * x + J * (l + r) * x - J * (1 + f - J) ≤ 0)
    (r8 : L - M + (x - w) * w + l * (M - N + (x - w) * x) ≤ 0)
    (r9 : h * (1 + l) * (N - M) ≤ (1 - h * τ + h * f) * (x - w + τ) - h * (1 + l) * x * τ)
    (r10 : (k * (1 - h * τ) + h * f) * (m * x + (1 - k) * w) ≤ h * (k - m + l) * (m * N + (1 - k) * M))
    (r11 : m ^ 2 * N + (m * (1 - k) - k * m) * M - k * (1 - k) * L ≤ 0)
    (r12n : l * x - f ≤ 0 → l * (k * M - (m - l) * N) ≤ f * (k * w - (m - 2 * l) * x - f))
    (r12p : 0 ≤ l * x - f → k * M - (m - l) * N ≤ x * (k * w - (m - l) * x))
    (r14 : (1 + l) * τ * M ≤ (L - M) * (1 + f - τ))
    (r15 : -(h + l) * l * N - (1 - h) * l * M + (1 - h * τ + f) * l * x +
      μ * ((1 - h * τ + f) - (h + l) * x - (1 - h) * w) ≤ 0) :
    ∃ T v y ζ, TailInputs k (m / k) (l / m) h T v y ζ r := by
  have hk : 0 < k := hh.trans hhk
  have hn : 0 < 1 - k := sub_pos.mpr hk1
  have hm : 0 < m := hl.trans hlm
  have hδ1 : 0 < 1 - h * τ :=
    pos_of_mul_pos_right ((mul_pos hh hf).trans hb) hl.le
  have hB : 0 < 1 - h * τ + f := add_pos hδ1 hf
  set B := 1 - h * τ + f with hBdef
  set G := m * (1 + l) - (1 - (k - m)) * (h + l) with hGdef
  -- positivity of the metric atoms
  have hx : 0 < x := by
    have hx' : 0 < (1 - r) * x := by linarith only [r1, r2, hJ0]
    exact pos_of_mul_pos_right hx' (sub_nonneg.mpr hr1.le)
  have hw : 0 < w := (add_pos (mul_pos hr0 hx) hJ0).trans_le r1
  have hM : 0 < M :=
    pos_of_mul_pos_right ((mul_pos (by linarith only [hJ1]) hw).trans_le r6)
      (add_pos hl hr0).le
  have hNM : M < N := by
    have hxw := sub_nonneg.mpr r2
    have hgap : 0 < l * (N - M) := by
      linarith only [r4, r8, mul_pos hτ hw, mul_nonneg hxw hw.le,
        mul_nonneg hl.le (mul_nonneg hxw hx.le)]
    exact sub_pos.mp (pos_of_mul_pos_right hgap hl.le)
  have hN : 0 < N := hM.trans hNM
  -- ratio variables
  obtain ⟨ζ, rfl⟩ : ∃ ζ, x = ζ * w := ⟨x / w, by field_simp⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j * M := ⟨N / M, by field_simp⟩
  obtain ⟨α, rfl⟩ : ∃ α, L = (1 + α) * M := ⟨L / M - 1, by field_simp; ring⟩
  obtain ⟨T, rfl⟩ : ∃ T, w = T * B := ⟨w / B, by field_simp⟩
  obtain ⟨v, hvM⟩ : ∃ v, v * M = B * (T * B) := ⟨B * (T * B) / M, by field_simp⟩
  have hT : 0 < T := pos_of_mul_pos_left hw hB.le
  have hW := hw
  have hv : 0 < v := pos_of_mul_pos_left (hvM ▸ mul_pos hB hW) hM.le
  have hj : 1 < j := by
    apply lt_of_mul_lt_mul_right _ hM.le
    simpa only [one_mul] using hNM
  obtain ⟨y, hyj⟩ : ∃ y, y * j = 1 := ⟨1 / j, by field_simp⟩
  have hj0 : 0 < j := zero_lt_one.trans hj
  have hy : 0 < y := pos_of_mul_pos_left (hyj.symm ▸ zero_lt_one) hj0.le
  have hζ : 1 ≤ ζ := by
    apply le_of_mul_le_mul_right _ hW
    simpa only [one_mul] using r2
  have hα : 0 < α := by
    have hmul : 0 < α * M := by linarith only [r4, mul_pos hτ hW]
    exact pos_of_mul_pos_left hmul hM.le
  have hTv : 0 < T * v := mul_pos hT hv
  -- the ratio rows
  have R1 : (k - m + l) + (k - h) * α ≤ v := by
    refine le_of_mul_le_mul_right ?_ hM
    linarith [r5, hvM]
  have R2 : v * (1 + f) ≤ B * (l + r + (1 - r * ζ) * (T * v)) := by
    refine le_of_mul_le_mul_right ?_ hM
    have q1 := mul_le_mul_of_nonneg_left r1 hW.le
    have q2 := mul_le_mul_of_nonneg_left q1 hB.le
    have q3 := mul_le_mul_of_nonneg_left r6 hB.le
    have e : ((1 + f) - B * (1 - r * ζ) * T) * (v * M) = ((1 + f) - B * (1 - r * ζ) * T) * (B * (T * B)) := by
      rw [hvM]
    linarith [q2, q3, e]
  have R3 : α ≤ l * (j - 1) - (ζ - 1) * (T * v) * (1 + l * ζ) := by
    refine le_of_mul_le_mul_right ?_ hM
    have e : ((ζ - 1) * (1 + l * ζ) * T) * (v * M) = ((ζ - 1) * (1 + l * ζ) * T) * (B * (T * B)) := by
      rw [hvM]
    linarith [r8, e]
  have R4 : T * h * (1 + l) * (1 + l * ζ) * B ≤ l * (1 - h * τ + h * f) := by linarith [r3]
  have hΦ : 0 < m * ζ + (1 - k) := by have := mul_le_mul_of_nonneg_left hζ hm.le; linarith
  have R5 : (k * (1 - h * τ) + h * f) * v * (m * ζ + (1 - k)) ≤
      h * (k - m + l) * B * (m * j + (1 - k)) := by
    refine le_of_mul_le_mul_right ?_ hM
    have q := mul_le_mul_of_nonneg_left r10 hB.le
    have e : ((k * (1 - h * τ) + h * f) * (m * ζ + (1 - k))) * (v * M) =
        ((k * (1 - h * τ) + h * f) * (m * ζ + (1 - k))) * (B * (T * B)) := by rw [hvM]
    linarith [q, e]
  have R6 : m ^ 2 * (j - 1) ≤ (1 - (k - m)) * (k - m) + k * (1 - k) * α := by
    refine le_of_mul_le_mul_right ?_ hM
    linarith [r11]
  have R7 : T * B * (k * (1 + l)) * (m * ζ + (1 - k)) * (j - 1) ≤
      (k - m + l) * (m * j + (1 - k)) * (τ + (ζ - 1) * T * B) := by
    have hW1 : 0 ≤ (ζ - 1) * (T * B) + τ := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ ζ - 1) hW.le; linarith
    have r9' : h * (1 + l) * (j - 1) * M ≤ (1 - h * τ + h * f) * ((ζ - 1) * (T * B) + τ) := by
      have := mul_pos (mul_pos (mul_pos hh (by linarith : (0:ℝ) < 1 + l)) (mul_pos (by linarith : (0:ℝ) < ζ) hW)) hτ
      linarith [r9]
    have a := mul_le_mul_of_nonneg_left r9' (mul_pos (mul_pos hk hv) hΦ).le
    have b : k * (1 - h * τ + h * f) ≤ k * (1 - h * τ) + h * f := by
      linarith [mul_pos (mul_pos hh hf) hn]
    have c := mul_le_mul_of_nonneg_left b (mul_nonneg (mul_pos hv hΦ).le hW1)
    have d := mul_le_mul_of_nonneg_right R5 hW1
    have e : (h * (1 + l) * (j - 1) * k * (m * ζ + (1 - k))) * (v * M) =
        (h * (1 + l) * (j - 1) * k * (m * ζ + (1 - k))) * (B * (T * B)) := by rw [hvM]
    have : (h * B) * (T * B * (k * (1 + l)) * (m * ζ + (1 - k)) * (j - 1)) ≤
        (h * B) * ((k - m + l) * (m * j + (1 - k)) * (τ + (ζ - 1) * T * B)) := by
      linarith [a, c, d, e]
    exact le_of_mul_le_mul_left this (mul_pos hh hB)
  have R8 : (1 + l) * τ ≤ α * B := by
    have q : (1 + l) * τ * M ≤ α * (1 + f - τ) * M := by linarith [r14]
    have q' := le_of_mul_le_mul_right q hM
    have : 1 + f - τ ≤ B := by
      have : h * τ ≤ τ := mul_le_of_le_one_left hτ.le (by linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left this hα.le]
  have R9 : 4 * l * (k - (m - l) * j) ≤ T * v * (k - (m - 2 * l) * ζ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hM
    have e : ((k - (m - 2 * l) * ζ) ^ 2 * T) * (v * M) = ((k - (m - 2 * l) * ζ) ^ 2 * T) * (B * (T * B)) := by
      rw [hvM]
    rcases le_total (l * (ζ * (T * B)) - f) 0 with hν | hν
    · have q := r12n hν
      have sq := sq_nonneg ((k - (m - 2 * l) * ζ) * (T * B) - 2 * f)
      linarith [q, sq, e]
    · have q := r12p hν
      have q4 := mul_le_mul_of_nonneg_left q (by linarith : (0:ℝ) ≤ 4 * l)
      have sq := mul_nonneg (sq_nonneg (k - m * ζ)) (mul_self_nonneg (T * B))
      linarith [q4, sq, e]
  have R10a : r * j ≤ 1 := by
    have q := mul_le_mul_of_nonneg_left r1 (by linarith : (0:ℝ) ≤ 1 + f - J)
    have q2 := mul_pos (mul_pos hJ0 (by linarith : (0:ℝ) < l + r)) (mul_pos (by linarith : (0:ℝ) < ζ) hW)
    have : ((l + r) * M) * (r * j) ≤ ((l + r) * M) * 1 := by linarith [r7, r6]
    exact le_of_mul_le_mul_left this (mul_pos (by linarith) hM)
  have R10b : T * v * ζ < 1 := by
    have hZY : T * B + l * (ζ * (T * B)) < 1 + f := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc (mul_pos hh (by linarith : (0:ℝ) < 1 + l)).le
      linarith [r3]
    have hQY : 0 < 1 + f - J - (l + r) * (ζ * (T * B)) := by linarith [r1]
    have q := mul_pos hW hQY
    have e : ((l + r) * T * ζ) * (v * M) = ((l + r) * T * ζ) * (B * (T * B)) := by rw [hvM]
    have : (l + r) * ((T * v * ζ) * M) < (l + r) * (1 * M) := by linarith [r6]
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left this (by linarith)) hM.le
  have R11 : (1 - k) / T ≤ G * (((1 + l) + (h + l) * (1 / y - 1)) / v - ζ) +
      (1 - k) * ((1 + l) + (h + l) * (ζ - 1)) := by
    have hjy : 1 / y = j := by field_simp; linarith [hyj]
    rw [hjy, ← sub_nonneg]
    have e : G * (((1 + l) + (h + l) * (j - 1)) / v - ζ) + (1 - k) * ((1 + l) + (h + l) * (ζ - 1)) -
        (1 - k) / T = (G * (((1 + l) + (h + l) * (j - 1)) * M - ζ * B * (T * B)) +
          (1 - k) * ((1 + l) + (h + l) * (ζ - 1)) * B * (T * B) - (1 - k) * B * B) / (B * (T * B)) := by
      have hv' : v = B * (T * B) / M := by field_simp; linarith [hvM]
      rw [hv']; field_simp
    rw [e]
    apply div_nonneg _ (mul_pos hB hW).le
    have key : l * (G * (((1 + l) + (h + l) * (j - 1)) * M - ζ * B * (T * B)) +
          (1 - k) * ((1 + l) + (h + l) * (ζ - 1)) * B * (T * B) - (1 - k) * B * B) =
        -(G * (-(h + l) * l * (j * M) - (1 - h) * l * M + B * l * (ζ * (T * B)) +
          μ * (B - (h + l) * (ζ * (T * B)) - (1 - h) * (T * B)))) := by
      linear_combination (B - (h + l) * (ζ * (T * B)) - (1 - h) * (T * B)) * hμ
    have : 0 ≤ l * (G * (((1 + l) + (h + l) * (j - 1)) * M - ζ * B * (T * B)) +
          (1 - k) * ((1 + l) + (h + l) * (ζ - 1)) * B * (T * B) - (1 - k) * B * B) := by
      rw [key]; have := mul_nonpos_iff.2 (Or.inl ⟨hG.le, r15⟩); linarith
    by_contra hc; push Not at hc
    linarith [mul_neg_of_pos_of_neg hl hc]
  obtain ⟨hDv, -, hζk, hdy, hry, E1, E1b, E2a, E3a, E3b, E3c, Ecv, E4, E5⟩ :=
    chain hh hhk hk1 hl hlm hmk hf hτ hr0 hr1 hb hG hT hv hy hyj hζ hα R1 R2 R3 R4 R5 R6 R7 R8 R9 R10a R10b
  have hjy : 1 / y = j := by field_simp; linarith [hyj]
  have hy1 : y < 1 := by have := mul_pos hy (sub_pos.2 hj); linarith
  refine ⟨T, v, y, ζ, tail_of_explicit hh hhk hk1 hm hmk hl hlm hT hv hy hy1 hζ hζk hr0 hry hrz hDv.le hdy hG
    E1 E1b (by rw [hjy]; exact E2a) R11 E3a E3b E3c Ecv E4 E5⟩

/-! ## Part (b): the geometric wrapper

Basis `F = (X + f Y)/l`, `R = Z - X`, `Y` with `X = x4-x1`, `Y = x5-x1`, `Z = x3-x1`; every row of the root walls is
rewritten as an inner product of two combinations `tiC F R Y p q u = p F + q R + u Y`, expanded with `ti_inner`,
and divided by `YY = Y.Y`. -/

section geom

open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

/-- `p F + q R + u Y`. -/
def tiC (F R Y : ℝ³) (p q u : ℝ) : ℝ³ := p • F + q • R + u • Y

lemma tiC_sub (F R Y : ℝ³) (p q u p' q' u' : ℝ) :
    tiC F R Y p q u - tiC F R Y p' q' u' = tiC F R Y (p - p') (q - q') (u - u') := by
  unfold tiC; module
lemma tiC_sub_Y (F R Y : ℝ³) (p q u : ℝ) : tiC F R Y p q u - Y = tiC F R Y p q (u - 1) := by
  unfold tiC; module
lemma ti_Y_sub (F R Y : ℝ³) (p q u : ℝ) : Y - tiC F R Y p q u = tiC F R Y (-p) (-q) (1 - u) := by
  unfold tiC; module
lemma tiC_lin (F R Y : ℝ³) (α β p q u p' q' u' : ℝ) :
    α • tiC F R Y p q u - β • tiC F R Y p' q' u' =
      tiC F R Y (α * p - β * p') (α * q - β * q') (α * u - β * u') := by
  unfold tiC; module
lemma ti_smulY_sub (F R Y : ℝ³) (α β p q u : ℝ) :
    α • Y - β • tiC F R Y p q u = tiC F R Y (-(β * p)) (-(β * q)) (α - β * u) := by
  unfold tiC; module
lemma tiC_add_Y (F R Y : ℝ³) (β p q u : ℝ) : tiC F R Y p q u + β • Y = tiC F R Y p q (u + β) := by
  unfold tiC; module
lemma ti_inner (F R Y : ℝ³) (p q u p' q' u' : ℝ) :
    ⟪tiC F R Y p q u, tiC F R Y p' q' u'⟫ = p * p' * ⟪F, F⟫ + (p * q' + q * p') * ⟪F, R⟫ + q * q' * ⟪R, R⟫ +
      (p * u' + u * p') * ⟪F, Y⟫ + (q * u' + u * q') * ⟪R, Y⟫ + u * u' * ⟪Y, Y⟫ := by
  unfold tiC
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm F R, real_inner_comm F Y, real_inner_comm R Y]; ring
lemma ti_inner_Y (F R Y : ℝ³) (p q u : ℝ) :
    ⟪tiC F R Y p q u, Y⟫ = p * ⟪F, Y⟫ + q * ⟪R, Y⟫ + u * ⟪Y, Y⟫ := by
  unfold tiC; simp only [inner_add_left, real_inner_smul_left]
lemma ti_Y_inner (F R Y : ℝ³) (p q u : ℝ) :
    ⟪Y, tiC F R Y p q u⟫ = p * ⟪F, Y⟫ + q * ⟪R, Y⟫ + u * ⟪Y, Y⟫ := by
  rw [real_inner_comm]; exact ti_inner_Y F R Y p q u
lemma ti_norm {A B YY : ℝ} (hY : 0 < YY) (h : A * YY ≤ B * YY) : A ≤ B := le_of_mul_le_mul_right h hY

variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 8000000 in
/-- **`tailInputs_ofT`**: on the main side, off both ties, with `1 < s` and `k < 1`, the A203 §1a reduced inputs
hold with `θ = g l / k`, `z = 1/g` (`g = 1+c-k`, `l = h/(a-h)`), `r = (s-1) l`. -/
theorem tailInputs_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (h14 : WallA185.Wall14NN N) (hK2S : Consolidate.WallK2SNT N)
    (hWM : WallM.WallMN1T N) (hUU : WallH4U.WallUUN N) (hCR : CoreRows.CoreRowsNT N)
    (hPV : PerpV.WallPerpVNT N) (hTau : WallTau.WallTauNT N) (hQR : WallQuadRow.WallQuadRowNT N)
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hk1 : N.h2 < 1) :
    ∃ T v y ζ r, ThetaTails.TailInputs N.h2
      ((1 + -N.a2 - N.h2) * (N.h0 / (-N.a0 - N.h0)) / N.h2) (1 / (1 + -N.a2 - N.h2)) N.h0 T v y ζ r := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -, c8, c9, -, c11, c12, c13, -⟩ := hCR hs hq hJ hm1ne
  obtain ⟨-, p2, -, -⟩ := hPV hs hq hJ hm1ne
  have QR := hQR hs hq hJ hm1ne
  have htauv := hTau hs hq hJ hm1ne hk1
  have hOB : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
  set a := -N.a0 with ha_def; set b := N.b0 with hb_def; set h := N.h0 with hh_def
  set c := -N.a2 with hc_def; set e := -N.b2 with he_def; set k := N.h2 with hk_def
  set s := N.s with hs_def; set t := N.t with ht_def
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  obtain ⟨hgn1, hgn2⟩ := hGN hs hq hJ
  obtain ⟨hK, hK2⟩ := hK2S hs hq hJ hm1ne
  obtain ⟨hKb, -, -⟩ := hK2 hk1
  have hck : k < c := by
    have h1' : 0 < (s - 1) * e := mul_pos (sub_pos.2 hs) H.he
    have h2' : 0 < t * (c - k) := by linarith only [hgn1, h1']
    linarith only [pos_of_mul_pos_right h2' H.ht.le]
  have hg : 0 < 1 + c - k := by linarith only [hck]
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith only [hq]) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 := WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  have h4' : h * (1 + c) ≤ k * a := by linarith only [hK, H.hh]
  have hδ := hWM hs hq hJ hm1ne hck.le h4' (hUU hs hq hJ)
  have hba : b < a := by
    have : k * b < k * a := by linarith [mul_pos H.hh H.he, mul_pos H.hh H.hc]
    exact lt_of_mul_lt_mul_left this H.hk.le
  -- Astra scalars
  have hah : 0 < a - h := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = h / (a - h) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = e / (1 + c - k) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (1 - b - (a - h) * f) / h := ⟨_, rfl⟩
  have hal : (a - h) * l = h := by rw [hl]; field_simp
  have hgf : (1 + c - k) * f = e := by rw [hf]; field_simp
  have hh0 : h ≠ 0 := H.hh.ne'
  have hhτ : h * τ = 1 - b - (a - h) * f := by rw [hτ]; field_simp
  have hl0 : 0 < l := by rw [hl]; exact div_pos H.hh hah
  have hf0 : 0 < f := by rw [hf]; exact div_pos H.he hg
  have eal : a * l = h * (1 + l) := by linear_combination hal
  have hτ0 : 0 < τ := by
    have e1 : (1 + c - k) * ((a - h) * f) = (a - h) * e := by rw [← hgf]; ring
    have : 0 < (1 + c - k) * (h * τ) := by rw [hhτ]; linarith [hδ, e1]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right this hg.le) H.hh.le
  have hlm : l < (1 + c - k) * l := by linarith [mul_pos (sub_pos.2 hck) hl0]
  have hmk : (1 + c - k) * l < k := by
    have : ((1 + c - k) * l) * (a - h) < k * (a - h) := by
      have e : ((1 + c - k) * l) * (a - h) = (1 + c - k) * h := by linear_combination (1 + c - k) * hal
      rw [e]; linarith [hK]
    exact lt_of_mul_lt_mul_right this hah.le
  have hr0 : 0 < (s - 1) * l := mul_pos (by linarith) hl0
  have hr1 : (s - 1) * l < 1 := by
    have : ((s - 1) * l) * (a - h) < 1 * (a - h) := by
      have e : ((s - 1) * l) * (a - h) = (s - 1) * h := by linear_combination (s - 1) * hal
      rw [e]; linarith [hgn2]
    exact lt_of_mul_lt_mul_right this hah.le
  have hrz : (s - 1) * l < 1 - l / ((1 + c - k) * l) := by
    have eq0 : l / ((1 + c - k) * l) = 1 / (1 + c - k) := by field_simp
    rw [eq0]
    have key : (s - 1) * l * (1 + c - k) < c - k := by
      rcases lt_or_ge (k * s) c with hc1 | hc2
      · have := mul_lt_mul_of_pos_left hmk (by linarith : (0:ℝ) < s - 1)
        linarith
      · have w14 := (h14 hs hq hJ hc2).1
        have hflt : l * t < f := by
          have e2 : (1 + c - k) * ((a - h) * (f - l * t)) = e * (a - h) - h * t * (1 + c - k) := by
            linear_combination (a - h) * hgf - (t * (1 + c - k)) * hal
          have : 0 < (1 + c - k) * ((a - h) * (f - l * t)) := by rw [e2]; exact w14
          have := pos_of_mul_pos_right (pos_of_mul_pos_right this hg.le) hah.le
          linarith
        have a1 := mul_lt_mul_of_pos_left hflt (mul_pos (by linarith : (0:ℝ) < s - 1) hg)
        have a2 : (s - 1) * (1 + c - k) * f = (s - 1) * e := by rw [mul_assoc, hgf]
        have : ((s - 1) * l * (1 + c - k)) * t < (c - k) * t := by linarith [hgn1]
        exact lt_of_mul_lt_mul_right this H.ht.le
    have : 1 - 1 / (1 + c - k) = (c - k) / (1 + c - k) := by field_simp; ring
    rw [this, lt_div_iff₀ hg]; exact key
  have hb' : h * f < l * (1 - h * τ) := by
    rw [hhτ]; have e : l * ((a - h) * f) = h * f := by linear_combination f * hal
    linarith [mul_pos hl0 H.hb]
  have eG : (1 + c - k) * l * (1 + l) - (1 - (k - (1 + c - k) * l)) * (h + l) =
      l * (c * (1 - h) - a * (1 - k)) := by linear_combination (1 - k) * hal
  have hG : 0 < (1 + c - k) * l * (1 + l) - (1 - (k - (1 + c - k) * l)) * (h + l) := by
    rw [eG]; exact mul_pos hl0 (by linarith [hq])
  have hJ0 : 0 < t - (s - 1) * f := by
    have e : (1 + c - k) * ((s - 1) * f) = (s - 1) * e := by rw [← hgf]; ring
    have : 0 < (1 + c - k) * (t - (s - 1) * f) := by linarith [hgn1, H.ht]
    exact pos_of_mul_pos_right this hg.le
  have hJ1 : t - (s - 1) * f < 1 + f := by linarith [mul_pos (sub_pos.2 hs) hf0]
  have hbaA : l * (1 - h * τ) < h * (1 + l) + h * f := by
    rw [hhτ]; have e : l * ((a - h) * f) = h * f := by linear_combination f * hal
    have := mul_lt_mul_of_pos_left hba hl0
    linarith [eal]
  set lam := (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h)) with hlam
  have hDen : 0 < -(a * (1 - k) - c * (1 - h)) := by linarith [hq]
  have hlamD : lam * (c * (1 - h) - a * (1 - k)) = b * (1 - k) + e * (1 - h) := by
    rw [hlam, div_mul_eq_mul_div, div_eq_iff hDen.ne']; ring
  have hμ : (lam - f) * ((1 + c - k) * l * (1 + l) - (1 - (k - (1 + c - k) * l)) * (h + l)) =
      l * (1 - k) * (1 - h * τ + f) := by
    rw [eG]; linear_combination l * hlamD - (l * (1 - h)) * hgf + (l * (1 - k)) * hhτ
  -- tau < 1 + f (WallTau)
  have hτlt : τ < 1 + f := by
    unfold vDG3 at htauv
    have e1 : (1 + c - k) * (h * τ) = (1 + c - k) * (1 - b) - (a - h) * e := by rw [hhτ, ← hgf]; ring
    have e2 : (1 + c - k) * (h * f) = h * e := by rw [← hgf]; ring
    have : (1 + c - k) * (h * τ) < (1 + c - k) * (h * (1 + f)) := by linarith [e1, e2, htauv]
    have := lt_of_mul_lt_mul_left this hg.le
    exact lt_of_mul_lt_mul_left (by linarith : h * τ < h * (1 + f)) H.hh.le
  -- vectors
  have hx0 : x 0 - x 1 = -a • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hx2 : x 2 - x 1 = -c • (x 4 - x 1) - e • (x 5 - x 1) + k • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hx6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by
    rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  obtain ⟨F, hF⟩ : ∃ F : ℝ³, l • F = (x 4 - x 1) + f • (x 5 - x 1) :=
    ⟨(1 / l) • ((x 4 - x 1) + f • (x 5 - x 1)), by rw [smul_smul, mul_one_div_cancel hl0.ne', one_smul]⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ³, R = (x 3 - x 1) - (x 4 - x 1) := ⟨_, rfl⟩
  have hFi : ∀ i, l * F i = (x 4 i - x 1 i) + f * (x 5 i - x 1 i) := fun i => by
    have := congrArg (fun v : ℝ³ => v i) hF
    simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hRi : ∀ i, R i = (x 3 i - x 1 i) - (x 4 i - x 1 i) := fun i => by
    rw [hR]; simp only [PiLp.sub_apply]
  have v0 : x 0 - x 1 = tiC F R (x 5 - x 1) (-h) h (1 - h * τ) := by
    rw [hx0]; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-h) * hRi i + (a - h) * hFi i - F i * hal + (x 5 i - x 1 i) * hhτ
  have v2 : x 2 - x 1 = tiC F R (x 5 - x 1) (-((1 + c - k) * l - l)) k (-f) := by
    rw [hx2]; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-k) * hRi i + (c - k) * hFi i + (x 5 i - x 1 i) * hgf
  have v3 : x 3 - x 1 = tiC F R (x 5 - x 1) l 1 (-f) := by
    ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-1) * hRi i + (-1) * hFi i
  have v4 : x 4 - x 1 = tiC F R (x 5 - x 1) l 0 (-f) := by
    ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-1) * hFi i
  have v6 : x 6 - x 1 = tiC F R (x 5 - x 1) (s * l) 0 (t - s * f) := by
    rw [hx6]; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-s) * hFi i
  -- Gram atoms over YY
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hYYne := hYY.ne'
  obtain ⟨Nn, hNn⟩ : ∃ v, ⟪F, F⟫ = v * ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨⟪F, F⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  obtain ⟨Mn, hMn⟩ : ∃ v, ⟪F, R⟫ = v * ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨⟪F, R⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  obtain ⟨Ln, hLn⟩ : ∃ v, ⟪R, R⟫ = v * ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨⟪R, R⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  obtain ⟨xn, hxn⟩ : ∃ v, ⟪F, x 5 - x 1⟫ = v * ⟪x 5 - x 1, x 5 - x 1⟫ :=
    ⟨⟪F, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  obtain ⟨wn, hwn⟩ : ∃ v, ⟪R, x 5 - x 1⟫ = v * ⟪x 5 - x 1, x 5 - x 1⟫ :=
    ⟨⟪R, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  -- differences
  have d34 : x 3 - x 4 = tiC F R (x 5 - x 1) (l - l) (1 - 0) (-f - -f) := by
    rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, v3, v4, tiC_sub]
  have d36 : x 3 - x 6 = tiC F R (x 5 - x 1) (l - s * l) (1 - 0) (-f - (t - s * f)) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, v3, v6, tiC_sub]
  have d05 : x 0 - x 5 = tiC F R (x 5 - x 1) (-h) h (1 - h * τ - 1) := by
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, v0, tiC_sub_Y]
  have d02 : x 0 - x 2 = tiC F R (x 5 - x 1) (-h - -((1 + c - k) * l - l)) (h - k) (1 - h * τ - -f) := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, v0, v2, tiC_sub]
  have d56 : x 5 - x 6 = tiC F R (x 5 - x 1) (-(s * l)) (-0) (1 - (t - s * f)) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, v6, ti_Y_sub]
  have d46 : x 4 - x 6 = tiC F R (x 5 - x 1) (l - s * l) (0 - 0) (-f - (t - s * f)) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, v4, v6, tiC_sub]
  have d23 : x 2 - x 3 = tiC F R (x 5 - x 1) (-((1 + c - k) * l - l) - l) (k - 1) (-f - -f) := by
    rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, v2, v3, tiC_sub]
  have d24 : x 2 - x 4 = tiC F R (x 5 - x 1) (-((1 + c - k) * l - l) - l) (k - 0) (-f - -f) := by
    rw [show x 2 - x 4 = (x 2 - x 1) - (x 4 - x 1) by abel, v2, v4, tiC_sub]
  have d03 : x 0 - x 3 = tiC F R (x 5 - x 1) (-h - l) (h - 1) (1 - h * τ - -f) := by
    rw [show x 0 - x 3 = (x 0 - x 1) - (x 3 - x 1) by abel, v0, v3, tiC_sub]
  -- the rows
  rw [d36, ti_inner_Y, hxn, hwn] at c2
  have r1 : (s - 1) * l * xn + (t - (s - 1) * f) ≤ wn := ti_norm hYY (by linarith only [c2])
  have hTT : TT x a h c e k = tiC F R (x 5 - x 1) (-(h * (1 + c - k))) (h * (1 + c - k)) 0 := by
    unfold TT; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(h * (1 + c - k))) * hRi i - ((1 + c - k) * F i) * hal +
      ((1 + c - k) * (a - h)) * hFi i + ((a - h) * (x 5 i - x 1 i)) * hgf
  rw [hTT, ti_Y_inner, hxn, hwn] at c1
  have r2 : wn ≤ xn := by
    have q := ti_norm hYY (show (h * (1 + c - k)) * (wn - xn) * ⟪x 5 - x 1, x 5 - x 1⟫ ≤
      0 * ⟪x 5 - x 1, x 5 - x 1⟫ by linarith [c1])
    by_contra hc; push Not at hc
    linarith [mul_pos (mul_pos H.hh hg) (sub_pos.2 hc)]
  rw [v3, ti_inner_Y, hxn, hwn] at c12
  have r3 : h * (1 + l) * (wn + l * xn) ≤ l * (1 - h * τ + h * f) := by
    have q3 : a * (l * xn + 1 * wn + -f) ≤ b := ti_norm hYY (by linarith only [c12])
    have q := mul_le_mul_of_nonneg_left q3 hl0.le
    have e1 : l * (a * (l * xn + 1 * wn + -f)) = h * (1 + l) * (l * xn + 1 * wn + -f) := by
      rw [← eal]; ring
    have e2 : l * b = l * (1 - h * τ) - h * f := by linear_combination l * hhτ - f * hal
    linarith [q, e1, e2]
  rw [d05, d34, ti_inner, hNn, hMn, hLn, hxn, hwn] at c3
  have r4 : τ * wn ≤ Ln - Mn := by
    have q : h * (τ * wn) * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ h * (Ln - Mn) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      linarith [c3]
    exact le_of_mul_le_mul_left (ti_norm hYY q) H.hh
  rw [d02, d34, ti_inner, hNn, hMn, hLn, hxn, hwn] at c4
  have r5 : (k - (1 + c - k) * l + l) * Mn + (k - h) * (Ln - Mn) ≤ (1 - h * τ + f) * wn :=
    ti_norm hYY (by linarith only [c4])
  rw [d56, d34, ti_inner, hNn, hMn, hLn, hxn, hwn] at hCP
  have r6 : (1 + f - (t - (s - 1) * f)) * wn ≤ (l + (s - 1) * l) * Mn := ti_norm hYY (by linarith only [hCP])
  rw [d46, d56, ti_inner, hNn, hMn, hLn, hxn, hwn] at hOB
  have r7 : (s - 1) * l * (l + (s - 1) * l) * Nn - (s - 1) * l * (1 + f - (t - (s - 1) * f)) * xn +
      (t - (s - 1) * f) * (l + (s - 1) * l) * xn - (t - (s - 1) * f) * (1 + f - (t - (s - 1) * f)) ≤ 0 :=
    ti_norm hYY (by linarith only [hOB])
  have hz : ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = -h * xn + h * wn + (1 - h * τ) := by
    rw [v0, ti_inner_Y, hxn, hwn]; field_simp
  have hV : (1 / h) • (x 0 - x 1 - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1)) =
      tiC F R (x 5 - x 1) (-1) 1 (xn - wn) := by
    rw [hz, v0]; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  rw [hV, v3, ti_inner, hNn, hMn, hLn, hxn, hwn] at c11
  have r8 : Ln - Mn + (xn - wn) * wn + l * (Mn - Nn + (xn - wn) * xn) ≤ 0 := ti_norm hYY (by linarith only [c11])
  rw [hV, hz, v4, ti_inner, ti_inner_Y, hNn, hMn, hLn, hxn, hwn] at p2
  have r9 : h * (1 + l) * (Nn - Mn) ≤ (1 - h * τ + h * f) * (xn - wn + τ) - h * (1 + l) * xn * τ := by
    have q : a * h * (-(l * (Mn - Nn + (xn - wn) * xn))) ≤ h * (xn - wn + τ) * (b - a * (l * xn - f)) :=
      ti_norm hYY (by linarith only [p2])
    have e1 : a * h * (-(l * (Mn - Nn + (xn - wn) * xn))) = -(h * (h * (1 + l) * (Mn - Nn + (xn - wn) * xn))) := by
      rw [← eal]; ring
    have e2 : b - a * (l * xn - f) = (1 - h * τ + h * f) - h * (1 + l) * xn := by
      linear_combination hhτ - xn * hal
    rw [e1, e2] at q
    have q' : h * (-(h * (1 + l) * (Mn - Nn + (xn - wn) * xn))) ≤
        h * ((xn - wn + τ) * ((1 - h * τ + h * f) - h * (1 + l) * xn)) := by linarith [q]
    have := le_of_mul_le_mul_left q' H.hh
    linarith [this]
  rw [d23] at c9; unfold QQ at c9
  rw [v0, v2, tiC_lin, ti_inner, hNn, hMn, hLn, hxn, hwn] at c9
  have r10 : (k * (1 - h * τ) + h * f) * ((1 + c - k) * l * xn + (1 - k) * wn) ≤
      h * (k - (1 + c - k) * l + l) * ((1 + c - k) * l * Nn + (1 - k) * Mn) := ti_norm hYY (by linarith only [c9])
  have c13' := c13 hk1
  rw [d24, d23, ti_inner, hNn, hMn, hLn, hxn, hwn] at c13'
  have r11 : ((1 + c - k) * l) ^ 2 * Nn + ((1 + c - k) * l * (1 - k) - k * ((1 + c - k) * l)) * Mn -
      k * (1 - k) * Ln ≤ 0 := ti_norm hYY (by linarith only [c13'])
  have hnu : ⟪x 4 - x 1, x 5 - x 1⟫ = (l * xn - f) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
    rw [v4, ti_inner_Y, hxn, hwn]; ring
  have r12n : l * xn - f ≤ 0 → l * (k * Mn - ((1 + c - k) * l - l) * Nn) ≤
      f * (k * wn - ((1 + c - k) * l - 2 * l) * xn - f) := fun hν => by
    have q := c5 (by rw [hnu]; exact mul_nonpos_iff.2 (Or.inr ⟨hν, hYY.le⟩))
    rw [v2, v4, ti_inner, hNn, hMn, hLn, hxn, hwn] at q
    exact ti_norm hYY (by linarith [q])
  have r12p : 0 ≤ l * xn - f → k * Mn - ((1 + c - k) * l - l) * Nn ≤
      xn * (k * wn - ((1 + c - k) * l - l) * xn) := fun hν => by
    have q := c6 (by rw [hnu]; exact mul_nonneg hν hYY.le)
    rw [hnu, v4, ti_smulY_sub, v2, ti_inner, hNn, hMn, hLn, hxn, hwn] at q
    have q2 : (l * (k * Mn - ((1 + c - k) * l - l) * Nn - xn * (k * wn - ((1 + c - k) * l - l) * xn))) *
        (⟪x 5 - x 1, x 5 - x 1⟫ * ⟪x 5 - x 1, x 5 - x 1⟫) ≤ 0 * (⟪x 5 - x 1, x 5 - x 1⟫ * ⟪x 5 - x 1, x 5 - x 1⟫) := by
      linarith [q]
    have q3 := le_of_mul_le_mul_right q2 (mul_pos hYY hYY)
    by_contra hc; push Not at hc
    linarith [mul_pos hl0 (sub_pos.2 hc)]
  -- DG quadrilateral row
  have hfof : WallQuadRow.f_of c e k = f := by unfold WallQuadRow.f_of WallQuadRow.g_of; rw [hf]
  have htauof : WallQuadRow.tau_of a b h c e k = τ := by
    unfold WallQuadRow.tau_of WallQuadRow.del_of WallQuadRow.g_of; rw [hτ, hf]; ring
  have QR' := QR (by rw [htauof, hfof]; exact hτlt)
  dsimp only at QR'
  have hs1 : s - 1 ≠ 0 := by linarith
  have hE : WallQuadRow.E_of c e k s = (s - 1) * f := by
    unfold WallQuadRow.E_of WallQuadRow.u_of WallQuadRow.g_of WallQuadRow.eps_of; rw [hf]; field_simp
  have hFH : (s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1) =
      tiC F R (x 5 - x 1) ((s - 1) * l) 0 0 := by
    rw [hE, v4]; ext i
    simp only [tiC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfτ : 0 < 1 + f - τ := by linarith
  have hRstar : WallQuadRow.Rstar_of a b h c e k s = (1 + f + l * τ) / ((s - 1) * l * (1 + f - τ)) := by
    unfold WallQuadRow.Rstar_of WallQuadRow.R_of WallQuadRow.r_of WallQuadRow.eps_of
    rw [hfof, htauof, hl]
    have : 1 + f - τ ≠ 0 := hfτ.ne'
    field_simp
  rw [hFH, d34, hRstar, ti_inner, ti_inner, hNn, hMn, hLn, hxn, hwn] at QR'
  have hden : 0 < (s - 1) * l * (1 + f - τ) := mul_pos hr0 hfτ
  rw [div_mul_eq_mul_div, div_le_iff₀ hden] at QR'
  have r14 : (1 + l) * τ * Mn ≤ (Ln - Mn) * (1 + f - τ) := by
    have q : ((s - 1) * l * ⟪x 5 - x 1, x 5 - x 1⟫) * ((1 + l) * τ * Mn) ≤
        ((s - 1) * l * ⟪x 5 - x 1, x 5 - x 1⟫) * ((Ln - Mn) * (1 + f - τ)) := by linarith [QR']
    exact le_of_mul_le_mul_left q (mul_pos hr0 hYY)
  -- Wall18
  have c8' := c8 hk1
  rw [d03, v4, tiC_add_Y, ti_inner, hNn, hMn, hLn, hxn, hwn] at c8'
  have r15 : -(h + l) * l * Nn - (1 - h) * l * Mn + (1 - h * τ + f) * l * xn +
      (lam - f) * ((1 - h * τ + f) - (h + l) * xn - (1 - h) * wn) ≤ 0 := ti_norm hYY (by linarith only [c8'])
  obtain ⟨T, v, y, ζ, hTI⟩ := tail_raw (k := k) (m := (1 + c - k) * l) (l := l) (h := h) (τ := τ) (f := f)
    (r := (s - 1) * l) (J := t - (s - 1) * f) (μ := lam - f) (x := xn) (w := wn) (N := Nn) (M := Mn) (L := Ln)
    H.hh hhk hk1 hl0 hlm hmk hf0 hτ0 hr0 hr1 hrz hb' hG hJ0 hJ1 hbaA hμ r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    r12n r12p r14 r15
  refine ⟨T, v, y, ζ, (s - 1) * l, ?_⟩
  have e2 : l / ((1 + c - k) * l) = 1 / (1 + c - k) := by field_simp
  rw [e2] at hTI; rw [← hl]; exact hTI

/-- **`tailInputs_of`**: on the main side, off both ties, with `1 < s` and `k < 1`, the A203 §1a reduced inputs
hold with `θ = g l / k`, `z = 1/g` (`g = 1+c-k`, `l = h/(a-h)`), `r = (s-1) l`. -/
theorem tailInputs_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N)
    (hGN : WallA185.WallGNN N) (h14 : WallA185.Wall14NN N) (hK2S : Consolidate.WallK2SN N)
    (hWM : WallM.WallMN N) (hUU : WallH4U.WallUUN N) (hCR : CoreRows.CoreRowsN N)
    (hPV : PerpV.WallPerpVN N) (hTau : WallTau.WallTauN N) (hQR : WallQuadRow.WallQuadRowN N)
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (htcse : N.t * -N.a2 ≠ N.s * -N.b2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hk1 : N.h2 < 1) :
    ∃ T v y ζ r, ThetaTails.TailInputs N.h2
      ((1 + -N.a2 - N.h2) * (N.h0 / (-N.a0 - N.h0)) / N.h2) (1 / (1 + -N.a2 - N.h2)) N.h0 T v y ζ r :=
  tailInputs_ofT N hN hD ht hMH hA hOS hGN h14 (fun a b c => hK2S a b c htcse)
    (fun a b c d e f g => hWM a b c d e f g htcse) hUU (fun a b c => hCR a b c htcse)
    (fun a b c => hPV a b c htcse) (fun a b c => hTau a b c htcse) (fun a b c => hQR a b c htcse) hs hq hJ hm1ne hk1

end geom

end Minimality.H29.TailInputsOf

