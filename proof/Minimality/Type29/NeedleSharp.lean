module

public import Minimality.Type29.G10ChainB
public import Minimality.Type29.NeedleG10B
public import Minimality.Type29.NeedleFacts

@[expose] public section

set_option autoImplicit false

/-! # Real-number estimates for the region `k < 1`, `10 ≤ g` of type 29 -/

namespace G10.Motion

/-- `T ≤ 1.06 l`. -/
private theorem T_le {k l y D T : ℝ} (hk : 949 / 1000 < k) (hl : 0 < l) (hy : 469 / 1000 < y) (hly : l < 101 / 1000 * y)
    (hDy : D ≤ y + l) (h : T * (k * (1 + l) ^ 2 * y) ≤ l * D) : T ≤ 106 / 100 * l := by
  have hy0 : 0 < y := by linarith
  have h0 : 0 < k * (1 + l) ^ 2 * y := by positivity
  refine le_of_mul_le_mul_right (h.trans ?_) h0
  have h1 : D ≤ 106 / 100 * (949 / 1000 * (1 + l) ^ 2 * y) := by
    nlinarith [mul_pos hl (sub_pos.2 hy), mul_pos (mul_pos hl hl) hy0]
  have h2 : 949 / 1000 * ((1 + l) ^ 2 * y) ≤ k * ((1 + l) ^ 2 * y) := mul_le_mul_of_nonneg_right hk.le (by positivity)
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ 106 / 100 * (k * (1 + l) ^ 2 * y))) hl.le
  linarith

private theorem m_le {k m l y n : ℝ} (hk : 949 / 1000 < k) (hk1 : k < 1) (hl : 0 < l) (hy : 469 / 1000 < y) (hy1 : y < 1)
    (hmk : m < k) (hn : n * m ≤ 51 / 100 * l)
    (h20 : m * (m - k * y) ≤ n * ((k - m) * y + k * l * (1 - y))) : m ≤ k * y + 65 / 100 * l := by
  by_contra hc
  push Not at hc
  have hky : 0 < k * y := by nlinarith
  have hm : 0 < m := by linarith
  have hR : 0 ≤ (k - m) * y + k * l * (1 - y) := by
    have := mul_pos (sub_pos.2 hmk) (show 0 < y by linarith)
    have := mul_pos (mul_pos (show 0 < k by linarith) hl) (sub_pos.2 hy1)
    linarith
  have h1 := mul_le_mul_of_nonneg_left h20 hm.le
  have h2 := mul_le_mul_of_nonneg_right hn hR
  have h3 : m ^ 2 * (65 / 100 * l) ≤ m ^ 2 * (m - k * y) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h4 : 65 / 100 * m ^ 2 ≤ 51 / 100 * ((k - m) * y + k * l * (1 - y)) := by
    refine le_of_mul_le_mul_left ?_ hl; linarith
  have h5 : (k * y) ^ 2 + 13 / 10 * l * (k * y) ≤ m ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hc.le 2
    linarith [sq_nonneg l]
  have h6 := mul_lt_mul_of_pos_right hc (show 0 < y by linarith)
  have h7 : 445 / 1000 ≤ k * y := by nlinarith
  have h8 : 0 ≤ k * y * (65 / 100 * (k * y) - 51 / 100 * (1 - y)) := mul_nonneg hky.le (by nlinarith)
  have h9 := mul_le_mul_of_nonneg_left h7 hl.le
  have h10 : k * l * (1 - y) ≤ l * (1 - y) := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 hk1.le) hl.le) (sub_nonneg.2 hy1.le); linarith
  have h11 := mul_lt_mul_of_pos_left hy hl
  linarith

/-- The factor of `G` in the row (16). -/
private theorem GK_le {k m l y n h : ℝ} (hkn : n = 1 - k) (hk : 949 / 1000 < k) (hk1 : k < 1) (hl : 0 < l)
    (hy : 469 / 1000 < y) (hy1 : y < 1) (hly : l < 101 / 1000 * y) (hm : 0 < m) (hm1 : m ≤ k * y + 65 / 100 * l)
    (hh : k * y - 232 / 1000 * l ≤ h) (hh1 : h < 1) :
    m * (1 - h) * (y * (n + m) + (h + l) * (1 - y)) ≤
      (k * y + 65 / 100 * l) * (1 - k * y + 232 / 1000 * l) * (y * (1 + 152 / 100 * l)) := by
  obtain ⟨s, hs⟩ : ∃ s, h = k * y - 232 / 1000 * l + s := ⟨h - (k * y - 232 / 1000 * l), by ring⟩
  have hs0 : 0 ≤ s := by linarith
  have hy0 : 0 < y := by linarith
  have hky : 445 / 1000 ≤ k * y := by nlinarith
  have h1h : 0 ≤ 1 - h := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = y + l * (768 / 1000 - 118 / 1000 * y) := ⟨_, rfl⟩
  have hA1 : A ≤ y * (1 + 152 / 100 * l) := by
    have := mul_nonneg hl.le (sub_nonneg.2 hy.le); rw [hA]; linarith
  have e1 : y * (n + m) + (h + l) * (1 - y) ≤ A + s * (1 - y) := by
    have := mul_le_mul_of_nonneg_left hm1 hy0.le
    rw [hs, hA, hkn]; linarith
  have hA0 : y ≤ A := by
    have := mul_nonneg hl.le (show 0 ≤ 768 / 1000 - 118 / 1000 * y by linarith); rw [hA]; linarith
  have e2 : (1 - h) * (A + s * (1 - y)) ≤ (1 - k * y + 232 / 1000 * l) * A := by
    have g1 : (1 - k * y + 232 / 1000 * l) * (1 - y) ≤ 58 / 100 * (531 / 1000) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have g2 := mul_nonneg hs0 (show 0 ≤ A - (1 - k * y + 232 / 1000 * l) * (1 - y) by linarith)
    have g3 := mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 hy1.le)
    rw [hs]; linarith
  have e3 : (1 - h) * (y * (n + m) + (h + l) * (1 - y)) ≤ (1 - k * y + 232 / 1000 * l) * (y * (1 + 152 / 100 * l)) :=
    (mul_le_mul_of_nonneg_left e1 h1h).trans (e2.trans (mul_le_mul_of_nonneg_left hA1 (by linarith)))
  have e4 : 0 ≤ (1 - k * y + 232 / 1000 * l) * (y * (1 + 152 / 100 * l)) :=
    mul_nonneg (by linarith) (by positivity)
  have := mul_le_mul hm1 e3 (mul_nonneg h1h (by
    have : 0 ≤ (h + l) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ y * (n + m) := mul_nonneg hy0.le (by linarith)
    linarith)) (by linarith)
  linarith

private theorem n_poly {l y : ℝ} (hl : 0 ≤ l) (hy : 469 / 1000 ≤ y) (hy1 : y ≤ 1) (hly : l ≤ 101 / 1000 * y) :
    ((1 - 66 / 100 * l) * y + 65 / 100 * l) * (1 - (1 - 66 / 100 * l) * y + 232 / 1000 * l) * (1 + 152 / 100 * l) ≤
      66 / 100 * (1 - 66 / 100 * l) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 469 / 1000 + t := ⟨y - 469 / 1000, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hu : 0 ≤ 47369 / 1000000 + 101 / 1000 * t - l := by linarith
  nlinarith [mul_nonneg hl hu, mul_nonneg ht hu, mul_nonneg ht hl, mul_nonneg ht ht, mul_nonneg (mul_nonneg hl hl) hu,
    mul_nonneg (mul_nonneg hl ht) hu, mul_nonneg hl hl, mul_nonneg (mul_nonneg hl hl) ht, mul_nonneg (mul_nonneg ht ht) hl,
    mul_nonneg (mul_nonneg hl hl) hl]

private theorem n_poly' {l y : ℝ} (hl : 0 ≤ l) (hy : 469 / 1000 ≤ y) (hy1 : y ≤ 1) (hl1 : l ≤ 394 / 10000) :
    ((1 - 63 / 100 * l) * y + 65 / 100 * l) * (1 - (1 - 63 / 100 * l) * y + 232 / 1000 * l) * (1 + 152 / 100 * l) ≤
      63 / 100 * (1 - 63 / 100 * l) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 469 / 1000 + t := ⟨y - 469 / 1000, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hu : 0 ≤ 394 / 10000 - l := by linarith
  nlinarith [mul_nonneg hl hu, mul_nonneg ht hu, mul_nonneg ht hl, mul_nonneg ht ht, mul_nonneg (mul_nonneg hl hl) hu,
    mul_nonneg (mul_nonneg hl ht) hu, mul_nonneg hl hl, mul_nonneg (mul_nonneg hl hl) ht, mul_nonneg (mul_nonneg ht ht) hl,
    mul_nonneg (mul_nonneg hl hl) hl]

/-- From the value at `n = c l` to all larger `n`. -/
private theorem n_le_of {l y n c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hl : 0 < l) (hy : 469 / 1000 < y) (hy1 : y < 1)
    (hly : l < 101 / 1000 * y) (hn1 : n ≤ 51 / 1000)
    (hp : ((1 - c * l) * y + 65 / 100 * l) * (1 - (1 - c * l) * y + 232 / 1000 * l) * (1 + 152 / 100 * l) ≤
      c * (1 - c * l) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)))
    (h : n * (1 - n) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)) ≤
      l * (((1 - n) * y + 65 / 100 * l) * (1 - (1 - n) * y + 232 / 1000 * l) * (1 + 152 / 100 * l))) : n ≤ c * l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ : ∃ s, n = c * l + s := ⟨n - c * l, by ring⟩
  have hs0 : 0 < s := by linarith
  have hcl : 0 ≤ c * l := mul_nonneg hc hl.le
  have hl1 : l ≤ 101 / 1000 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hp hl.le
  have hW : 34 / 100 ≤ (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)) := by
    have a1 : 106 / 100 * l * (1 + l) ≤ 11671 / 10000 * l := by
      have := mul_le_mul_of_nonneg_left hl1 hl.le; linarith
    have a2 : 41 / 100 ≤ y - 106 / 100 * l * (1 + l) := by linarith
    have a3 : 1 ≤ (1 + l) ^ 2 := one_le_pow₀ (by linarith)
    have := mul_le_mul a3 a2 (by norm_num) (by positivity); linarith
  -- left sides
  have h2 : n * (1 - n) - c * l * (1 - c * l) = s * (1 - n - c * l) := by rw [hs]; ring
  have h3 : 30 / 100 * s ≤ s * (1 - n - c * l) * ((1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l))) := by
    have := mul_le_mul (show 89 / 100 ≤ 1 - n - c * l by linarith) hW (by norm_num) (by linarith)
    have := mul_le_mul_of_nonneg_left this hs0.le
    linarith
  -- right sides
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - c * l) * y := ⟨_, rfl⟩
  have hX' : (1 - n) * y = X - s * y := by rw [hs, hX]; ring
  have hcl1 : c * l ≤ 101 / 1000 := by have := mul_le_mul_of_nonneg_right hc1 hl.le; linarith
  have hX0 : 4 / 10 ≤ X := by
    have := mul_le_mul_of_nonneg_right hcl1 (show 0 ≤ y by linarith); rw [hX]; linarith
  have hX1 : X ≤ 1 := by
    have := mul_nonneg hcl (show 0 ≤ y by linarith); rw [hX]; linarith
  have h4 : ((1 - n) * y + 65 / 100 * l) * (1 - (1 - n) * y + 232 / 1000 * l) ≤
      (X + 65 / 100 * l) * (1 - X + 232 / 1000 * l) + s * (y * (12 / 10)) := by
    rw [hX']
    have := mul_nonneg (mul_nonneg hs0.le (show 0 ≤ y by linarith)) (show 0 ≤ 12 / 10 + (1 - 2 * X) - 418 / 1000 * l by linarith)
    have := mul_nonneg (mul_nonneg hs0.le (show 0 ≤ y by linarith)) (mul_nonneg hs0.le (show 0 ≤ y by linarith))
    linarith
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + 152 / 100 * l by linarith)) hl.le
  have h6 : l * (s * (y * (12 / 10)) * (1 + 152 / 100 * l)) ≤ 15 / 100 * s := by
    have a1 : y * (1 + 152 / 100 * l) ≤ 1 * (1154 / 1000) := mul_le_mul hy1.le (by linarith) (by linarith) (by norm_num)
    have a2 : l * (y * (1 + 152 / 100 * l)) ≤ 101 / 1000 * (1154 / 1000) :=
      mul_le_mul hl1 (by linarith) (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_left a2 hs0.le
    linarith
  rw [← hX] at h1
  have h7 : n * (1 - n) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l)) =
      l * (c * (1 - c * l) * (1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l))) +
        s * (1 - n - c * l) * ((1 + l) ^ 2 * (y - 106 / 100 * l * (1 + l))) := by rw [← h2]; ring
  linarith

/-- `y - Y` is of second order. -/
private theorem dY_le {p s l y T v e : ℝ} (hl : 0 < l) (hy : 469 / 1000 < y) (hly : l < 101 / 1000 * y) (hy1 : y < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 0 ≤ p) (hpT : p = T * v) (hT : T ≤ 106 / 100 * l) (hv0 : 0 ≤ v)
    (hv : v * (1 - T) ≤ l + y) (he : e * (y - s ^ 2 * p) = y * (p * (s * (1 - s)))) :
    e ≤ (2655 / 10000 + 85 / 100 * l) * l * (y + l) := by
  have hl1 : l ≤ 101 / 1000 := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : p * (1 - 106 / 100 * l) ≤ 106 / 100 * l * (l + y) := by
    have a1 : v * (1 - 106 / 100 * l) ≤ l + y := by
      have := mul_nonneg hv0 (sub_nonneg.2 hT); linarith
    have a2 : p ≤ 106 / 100 * l * v := by rw [hpT]; exact mul_le_mul_of_nonneg_right hT hv0
    have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ 1 - 106 / 100 * l by linarith)
    have a4 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 106 / 100 * l by linarith)
    linarith
  have h2 : 106 / 100 * l * (l + y) ≤ 1168 / 1000 * l * y := by
    have := mul_pos hl (sub_pos.2 hly); nlinarith
  have hs2 : s ^ 2 * p ≤ p := by
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hs0 hs1) hp0; linarith
  have hq : 0 < 1 - 106 / 100 * l := by linarith
  have h3 : y * (1 - 2228 / 1000 * l) ≤ (y - s ^ 2 * p) * (1 - 106 / 100 * l) := by
    have := mul_le_mul_of_nonneg_right hs2 hq.le; linarith
  have h4 : 0 < y * (1 - 2228 / 1000 * l) := mul_pos hy0 (by linarith)
  have h5 : 0 < (y - s ^ 2 * p) * (1 - 106 / 100 * l) := h4.trans_le h3
  have hss : s * (1 - s) ≤ 1 / 4 := by linarith [sq_nonneg (s - 1 / 2)]
  refine le_of_mul_le_mul_right ?_ h5
  have h6 : e * ((y - s ^ 2 * p) * (1 - 106 / 100 * l)) ≤ y * (265 / 1000 * l * (l + y)) := by
    have : e * ((y - s ^ 2 * p) * (1 - 106 / 100 * l)) = y * ((s * (1 - s)) * (p * (1 - 106 / 100 * l))) := by
      rw [← mul_assoc, he]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hy0.le
    have := mul_le_mul hss h1 (mul_nonneg hp0 hq.le) (by norm_num)
    linarith
  have hX : 0 ≤ l * (y + l) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2655 / 10000 + 85 / 100 * l) * l * (y + l) by positivity)
  have h8 : 265 / 1000 ≤ (2655 / 10000 + 85 / 100 * l) * (1 - 2228 / 1000 * l) := by nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hy0.le hX)
  linarith

/-- The common end of the two contradictions below. Here `a` stands for the constant times `l + r`. -/
private theorem core {k m l y Y a c : ℝ} (hk : 949 / 1000 < k) (hk1 : k < 1) (hl : 0 < l) (hl1 : l ≤ 101 / 1000)
    (hY0 : 0 < Y) (hYy : Y ≤ y) (hy1 : y < 1) (hmk : m < k) (hc : 0 ≤ c) (hc1 : c ≤ 66 / 100) (ha : 0 ≤ a)
    (hAX : k * Y - m + l ≤ a * (Y * (k - m) ^ 2)) (hq : m - l ≤ k * Y) (hn : 1 - k ≤ c * l) (hdy : k - m < y)
    (h20 : m * (m - k * y) ≤ (1 - k) * ((k - m) * y + k * l * (1 - y)))
    (hδ : y - Y ≤ (2655 / 10000 + 85 / 100 * l) * l * (y + l)) (hm : k * Y ≤ m)
    (hQ : 1 / 2 - 8 / 10 * l ≤ Y → a * (Y * (1 - Y) ^ 2) ≤ 52 / 100 * l)
    (hP : 1 / 2 - 8 / 10 * l ≤ Y → 0 < 1 - Y - 48 / 100 * l →
      a * Y * (1 - Y - 48 / 100 * l) ^ 2 * (Y + 48 / 100 * l) +
        c * l * ((1 - Y - 48 / 100 * l) * (Y + (2665 / 10000 + l) * l * (Y + l)) + l * (1 - Y)) +
        (2665 / 10000 + l) * l * (Y + l) * (Y + 48 / 100 * l) < l * (Y + 48 / 100 * l)) : False := by
  have hd : 0 < k - m := by linarith
  have hY1 : 0 ≤ 1 - Y := by linarith
  have hk0 : 0 < k := by linarith
  have hYl : 0 < Y + l := by linarith
  -- `y - Y` in terms of `Y`
  have hδ' : y ≤ Y + (2665 / 10000 + l) * l * (Y + l) := by
    obtain ⟨β, hβ⟩ : ∃ β, β = 2655 / 10000 + 85 / 100 * l := ⟨_, rfl⟩
    rw [← hβ] at hδ
    have hβ1 : β ≤ 36 / 100 := by linarith
    have hβl : β * l ≤ 36 / 100 * (101 / 1000) := mul_le_mul hβ1 hl1 hl.le (by norm_num)
    have g1 : (y - Y) * (1 - β * l) ≤ β * (l * (Y + l)) := by linarith
    have g2 : β ≤ (2665 / 10000 + l) * (1 - β * l) := by
      have := mul_nonneg hl.le (show 0 ≤ 36 / 100 - β by linarith)
      have := mul_nonneg hl.le (mul_nonneg hl.le (show 0 ≤ 36 / 100 - β by linarith))
      have := mul_nonneg hl.le (sub_nonneg.2 hl1)
      linarith
    have g3 := mul_le_mul_of_nonneg_right g2 (mul_pos hl hYl).le
    have : (y - Y) * (1 - β * l) ≤ (2665 / 10000 + l) * l * (Y + l) * (1 - β * l) := by linarith
    have := le_of_mul_le_mul_right this (by linarith)
    linarith
  -- the lower bound for `Y`
  have hYlb : 1 / 2 - 8 / 10 * l ≤ Y := by
    by_contra hcon
    push Not at hcon
    have g1 : (1 - c * l) * (1 - Y) ≤ k * (1 - Y) := mul_le_mul_of_nonneg_right (by linarith) hY1
    have g2 : c * l * (1 - Y) ≤ 66 / 100 * l * (1 - Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hl.le) hY1
    have g3 : (2665 / 10000 + l) * l * (Y + l) ≤ (2665 / 10000 + l) * l * (1 / 2 + 2 / 10 * l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have g4 := mul_pos (show 0 < 1 - 66 / 100 * l by linarith) (sub_pos.2 hcon)
    have g5 := mul_nonneg hl.le (sub_nonneg.2 hl1)
    have g6 := mul_nonneg hl.le g5
    linarith
  have hQ := hQ hYlb
  have hdk : k - m ≤ k * (1 - Y) := by linarith
  have hd1 : k - m ≤ 1 - Y := by
    have := mul_le_mul_of_nonneg_right hk1.le hY1; linarith
  have e1 : k * Y - m + l ≤ 52 / 100 * l := by
    refine hAX.trans (le_trans ?_ hQ)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd1 2) hY0.le) ha
  obtain ⟨E, hE⟩ : ∃ E, E = 1 - Y - 48 / 100 * l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Y + 48 / 100 * l := ⟨_, rfl⟩
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = (2665 / 10000 + l) * l * (Y + l) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδe]; positivity
  have hd2 : k - m ≤ E := by
    have := mul_le_mul_of_nonneg_right hk1.le hY1; rw [hE]; linarith
  have hE0 : 0 < E := hd.trans_le hd2
  have hV0 : 0 < V := by rw [hV]; linarith
  have hEV : E + V = 1 := by rw [hE, hV]; ring
  have hP := hP hYlb (hE ▸ hE0)
  rw [← hE, ← hV, ← hδe] at hP
  rw [← hδe] at hδ'
  have hkV : k * V ≤ m := by
    have := mul_le_mul_of_nonneg_right hk1.le hl.le; rw [hV]; linarith
  have hm0 : 0 < m := (mul_pos hk0 hV0).trans_le hkV
  have e2 : k * Y - m + l ≤ a * Y * E ^ 2 := by
    refine hAX.trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd2 2) hY0.le) ha
    linarith
  have hy0 : 0 < y := by linarith
  have e3 : ((k - m) * y + k * l * (1 - y)) * V ≤ m * (E * y + l * (1 - y)) := by
    have g1 : (k - m) * V ≤ m * E := by
      have : m * E = m - m * V := by rw [show E = 1 - V by linarith]; ring
      rw [this]; linarith
    have g2 := mul_le_mul_of_nonneg_right g1 hy0.le
    have g3 := mul_le_mul_of_nonneg_right hkV (mul_nonneg hl.le (show 0 ≤ 1 - y by linarith))
    linarith
  have hB0 : 0 ≤ (k - m) * y + k * l * (1 - y) :=
    add_nonneg (mul_nonneg hd.le hy0.le) (mul_nonneg (mul_nonneg hk0.le hl.le) (by linarith))
  have e4 : (m - k * y) * V ≤ c * l * (E * y + l * (1 - y)) := by
    refine le_of_mul_le_mul_left ?_ hm0
    have g1 := mul_le_mul_of_nonneg_right h20 hV0.le
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hB0) hV0.le
    have g3 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hc hl.le)
    linarith
  have e5 : E * y + l * (1 - y) ≤ E * (Y + δ) + l * (1 - Y) := by
    have g1 := mul_le_mul_of_nonneg_left hδ' hE0.le
    have g2 := mul_le_mul_of_nonneg_left hYy hl.le
    linarith
  have e6 := mul_le_mul_of_nonneg_left e5 (mul_nonneg hc hl.le)
  have e7 := mul_le_mul_of_nonneg_right e2 hV0.le
  have e8 : k * (y - Y) ≤ δ := by
    have := mul_le_mul_of_nonneg_right hk1.le (sub_nonneg.2 hYy); linarith
  have e9 := mul_le_mul_of_nonneg_right e8 hV0.le
  linarith

private theorem poly2 {l Y : ℝ} (hl : 0 < l) (hl1 : l ≤ 394 / 10000) (hY : 1 / 2 - 8 / 10 * l ≤ Y)
    (hE : 0 < 1 - Y - 48 / 100 * l) :
    3894 / 1000 * l * Y * (1 - Y - 48 / 100 * l) ^ 2 * (Y + 48 / 100 * l) +
        63 / 100 * l * ((1 - Y - 48 / 100 * l) * (Y + (2665 / 10000 + l) * l * (Y + l)) + l * (1 - Y)) +
        (2665 / 10000 + l) * l * (Y + l) * (Y + 48 / 100 * l) < l * (Y + 48 / 100 * l) := by
  suffices h : 3894 / 1000 * Y * (1 - Y - 48 / 100 * l) ^ 2 * (Y + 48 / 100 * l) +
        63 / 100 * ((1 - Y - 48 / 100 * l) * (Y + (2665 / 10000 + l) * l * (Y + l)) + l * (1 - Y)) +
        (2665 / 10000 + l) * (Y + l) * (Y + 48 / 100 * l) < Y + 48 / 100 * l by
    have := mul_lt_mul_of_pos_left h hl; linarith
  obtain ⟨s, hs⟩ : ∃ s, Y = 1 / 2 - 8 / 10 * l + s := ⟨Y - (1 / 2 - 8 / 10 * l), by ring⟩
  have hs0 : 0 ≤ s := by linarith
  have hu : 0 ≤ 394 / 10000 - l := by linarith
  subst hs
  nlinarith [mul_nonneg hl.le hu, mul_nonneg hs0 hu, mul_nonneg hs0 hl.le, mul_nonneg hs0 hs0, mul_nonneg hs0 hE.le,
    mul_nonneg (mul_nonneg hs0 hs0) hE.le, mul_nonneg (mul_nonneg hs0 hl.le) hu, mul_nonneg (mul_nonneg hl.le hl.le) hu,
    mul_nonneg (mul_nonneg hs0 hs0) hl.le, mul_nonneg (mul_nonneg hs0 hs0) (sq_nonneg s), mul_nonneg (mul_nonneg hs0 hE.le) hl.le,
    mul_nonneg hs0 (sq_nonneg (s - 3 / 10))]

private theorem poly1 {l Y : ℝ} (hl : 394 / 10000 ≤ l) (hl1 : l ≤ 101 / 1000) (hY : 1 / 2 - 8 / 10 * l ≤ Y)
    (hE : 0 < 1 - Y - 48 / 100 * l) :
    293 / 1000 * (l + Y) * Y * (1 - Y - 48 / 100 * l) ^ 2 * (Y + 48 / 100 * l) +
        66 / 100 * l * ((1 - Y - 48 / 100 * l) * (Y + (2665 / 10000 + l) * l * (Y + l)) + l * (1 - Y)) +
        (2665 / 10000 + l) * l * (Y + l) * (Y + 48 / 100 * l) < l * (Y + 48 / 100 * l) := by
  obtain ⟨s, hs⟩ : ∃ s, Y = 1 / 2 - 8 / 10 * l + s := ⟨Y - (1 / 2 - 8 / 10 * l), by ring⟩
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨t, ht⟩ : ∃ t, l = 394 / 10000 + t := ⟨l - 394 / 10000, by ring⟩
  have ht0 : 0 ≤ t := by linarith
  have hu : 0 ≤ 616 / 10000 - t := by linarith
  subst hs
  subst ht
  nlinarith [mul_nonneg ht0 hu, mul_nonneg hs0 hu, mul_nonneg hs0 ht0, mul_nonneg hs0 hs0, mul_nonneg hs0 hE.le,
    mul_nonneg (mul_nonneg hs0 hs0) hE.le, mul_nonneg (mul_nonneg hs0 ht0) hu, mul_nonneg (mul_nonneg ht0 ht0) hu,
    mul_nonneg (mul_nonneg hs0 hs0) ht0, mul_nonneg (mul_nonneg hs0 hs0) (sq_nonneg s), mul_nonneg (mul_nonneg hs0 hE.le) ht0,
    mul_nonneg hs0 (sq_nonneg (s - 3 / 10))]

private theorem quad2 {l Y : ℝ} (hl : 0 < l) (hl1 : l ≤ 394 / 10000) (hY : 1 / 2 - 8 / 10 * l ≤ Y) (hY1 : Y ≤ 1) :
    3894 / 1000 * l * (Y * (1 - Y) ^ 2) ≤ 52 / 100 * l := by
  have h : 3894 / 1000 * (Y * (1 - Y) ^ 2) ≤ 52 / 100 := by
    nlinarith [mul_nonneg (show 0 ≤ Y - 468 / 1000 by linarith) (sub_nonneg.2 hY1),
      mul_nonneg (mul_nonneg (show 0 ≤ Y - 468 / 1000 by linarith) (sub_nonneg.2 hY1)) (show 0 ≤ Y by linarith)]
  have := mul_le_mul_of_nonneg_left h hl.le; linarith

private theorem quad1 {l Y : ℝ} (hl : 394 / 10000 ≤ l) (hl1 : l ≤ 101 / 1000) (hY : 1 / 2 - 8 / 10 * l ≤ Y) (hY1 : Y ≤ 1) :
    293 / 1000 * (l + Y) * (Y * (1 - Y) ^ 2) ≤ 52 / 100 * l := by
  have h1 : Y * (1 - Y) ^ 2 ≤ 1482 / 10000 := by
    nlinarith [mul_nonneg (sq_nonneg (Y - 1 / 3)) (show 0 ≤ 4 / 3 - Y by linarith)]
  have h2 : Y * (Y * (1 - Y) ^ 2) ≤ 1 / 16 := by
    have : Y * (1 - Y) ≤ 1 / 4 := by linarith [sq_nonneg (Y - 1 / 2)]
    have := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ Y by linarith) (sub_nonneg.2 hY1)) this 2
    linarith
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ l by linarith)
  linarith

/-- `k Y ≤ m`, first case. -/
private theorem m_ge2 {k m l Y : ℝ} (hk1 : k < 1) (hl : 0 < l) (hl1 : l ≤ 394 / 10000)
    (hY1 : Y ≤ 1) (hm : 38 / 100 * k < m) (hmk : m < k)
    (hAX : k * Y - m + l ≤ 3894 / 1000 * l * (Y * (k - m) ^ 2)) : k * Y ≤ m := by
  have hd : k - m ≤ 62 / 100 := by linarith
  have h2 : (k - m) ^ 2 ≤ 3844 / 10000 := by
    have := pow_le_pow_left₀ (sub_pos.2 hmk).le hd 2; linarith
  have key : Y * (k - m) ^ 2 ≤ 1 / 4 := by
    rcases le_total Y (65 / 100) with h | h
    · have := mul_le_mul h h2 (sq_nonneg _) (by norm_num); linarith
    · have g1 : Y * (k - m) ^ 2 ≤ 3844 / 10000 := by
        have := mul_le_mul hY1 h2 (sq_nonneg _) (by norm_num); linarith
      have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 3894 / 1000 * l by linarith)
      have g3 := mul_le_mul_of_nonneg_right hk1.le (sub_nonneg.2 hY1)
      have g4 : k - m ≤ 38 / 100 := by linarith
      have g5 := pow_le_pow_left₀ (sub_pos.2 hmk).le g4 2
      have := mul_le_mul hY1 g5 (sq_nonneg _) (by norm_num); linarith
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ 3894 / 1000 * l by linarith)
  linarith

/-- `k Y ≤ m`, second case. -/
private theorem m_ge1 {k m l Y : ℝ} (hk1 : k < 1) (hl : 394 / 10000 ≤ l)
    (hY0 : 0 < Y) (hY1 : Y ≤ 1) (hm : 38 / 100 * k < m) (hmk : m < k)
    (hAX : k * Y - m + l ≤ 293 / 1000 * (l + Y) * (Y * (k - m) ^ 2)) : k * Y ≤ m := by
  have hd0 := (sub_pos.2 hmk).le
  have hd : k - m ≤ 62 / 100 := by linarith
  have h2 : (k - m) ^ 2 ≤ 3844 / 10000 := by
    have := pow_le_pow_left₀ hd0 hd 2; linarith
  have g3 := mul_le_mul_of_nonneg_right hk1.le (sub_nonneg.2 hY1)
  have hc : 0 ≤ 293 / 1000 * (l + Y) * Y := by positivity
  have step : ∀ b : ℝ, (k - m) ^ 2 ≤ b → 293 / 1000 * (l + Y) * (Y * (k - m) ^ 2) ≤ 293 / 1000 * (l + Y) * Y * b := by
    intro b hb; have := mul_le_mul_of_nonneg_left hb hc; linarith
  have hY2 : ∀ b : ℝ, Y ≤ b → (l + Y) * Y ≤ l * b + b ^ 2 := by
    intro b hb
    have := mul_le_mul_of_nonneg_left hb (show 0 ≤ l by linarith)
    have := pow_le_pow_left₀ hY0.le hb 2
    linarith
  have s1 := step _ h2
  rcases le_total Y (55 / 100) with h | h
  · have := hY2 _ h; linarith
  have a1 := hY2 _ hY1
  have g4 : k - m ≤ 1 - Y + 1127 / 10000 * ((l + Y) * Y) - l := by linarith
  rcases le_total Y (78 / 100) with h' | h'
  · have g5 : k - m ≤ 45 / 100 := by nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    have s2 := step _ (pow_le_pow_left₀ hd0 g5 2)
    have := hY2 _ h'; linarith
  · have g5 : k - m ≤ 32 / 100 := by linarith
    have s2 := step _ (pow_le_pow_left₀ hd0 g5 2)
    linarith

/-! ### The estimates for the parameters -/

open G10.Par Minimality.H29.NeedleMotion
variable {P : Par}

/-- `y - Y` is of second order, for the parameters. -/
private theorem dY_par (H : Hyp P) (hz : P.z ≤ 1 / 10) (hT : P.T ≤ 106 / 100 * P.l) :
    P.y - P.Yp ≤ (2655 / 10000 + 85 / 100 * P.l) * P.l * (P.y + P.l) := by
  have hM := Stub.M_pos H
  have hw := Stub.w_pos H
  have hN := H.hN0
  have hB0 := Stub.B0_pos H
  obtain ⟨-, hk, hy⟩ := Stub3.a_n H hz
  have hy1 := Stub.y_lt1 H
  have hly := (Stub3.a_ratio H hz).1
  rw [div_lt_iff₀ (by linarith)] at hly
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  have hζ1 := Stub.zeta_ge1 H
  have hζj := Stub.zeta_lt_j H
  have hyj : P.y * P.j = 1 := by unfold Par.y Par.j; field_simp
  have hs1 : P.y * P.zeta ≤ 1 := by
    have := mul_lt_mul_of_pos_left hζj (show 0 < P.y by linarith); linarith
  have hv0 : 0 ≤ P.v := by unfold Par.v; positivity
  have hT1 : P.T < 1 := by linarith [H.hl0]
  refine dY_le (p := P.p) (s := P.y * P.zeta) (T := P.T) (v := P.v) H.hl0 hy hly hy1
    (mul_nonneg (by linarith) (by linarith)) hs1 (Stub2.p_lt1 H hz).1.le
    (by unfold Par.p Par.T Par.v; field_simp) hT hv0 ?_ ?_
  · exact (le_div_iff₀ (sub_pos.2 hT1)).1 (G10.P_S5.a_v H hz)
  · have hNp' : P.N - P.x ^ 2 ≠ 0 := hNp.ne'
    unfold Par.Yp Par.Mp Par.Np Par.y Par.zeta Par.p
    field_simp
    ring

/-- `n ≤ 0.66 l`, and `n ≤ 0.63 l` for small `l`: the row (16). -/
private theorem n_par (H : Hyp P) (hz : P.z ≤ 1 / 10) (hT : P.T ≤ 106 / 100 * P.l) :
    P.n ≤ 66 / 100 * P.l ∧ (P.l ≤ 394 / 10000 → P.n ≤ 63 / 100 * P.l) := by
  have hl := H.hl0
  have hh := H.hh0
  have hk1 := H.hk1
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  obtain ⟨hnz, hk, hy⟩ := Stub3.a_n H hz
  have hy1 := Stub.y_lt1 H
  have hy0 : 0 < P.y := by linarith
  have hk0 : 0 < P.k := by linarith
  have hm0 : 0 < P.m := hl.trans hlm
  have hly := (Stub3.a_ratio H hz).1
  rw [div_lt_iff₀ hy0] at hly
  have hh1 : P.h < 1 := H.hhk.trans hk1
  have hn0 : 0 < P.n := by unfold Par.n; linarith
  have hB0 := Stub.B0_pos H
  have hw := Stub.w_pos H
  have hT0 : 0 < P.T := by unfold Par.T; positivity
  have hlz : P.l = P.m * P.z := by
    have : P.g ≠ 0 := by linarith [H.hg1]
    simp only [Par.m, Par.z]; field_simp
  have hnm : P.n * P.m ≤ 51 / 100 * P.l := by
    have := mul_le_mul_of_nonneg_right hnz.le hm0.le; rw [hlz]; linarith
  have hm1 : P.m ≤ P.k * P.y + 65 / 100 * P.l := m_le hk hk1 hl hy hy1 hmk hnm (P_S5.key20 H)
  have hth : 38 / 100 * P.k < P.m := by
    have := Stub3.a_th H hz; unfold Par.th at this; exact (lt_div_iff₀ hk0).1 this
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  have hkY : P.k * P.Yp ≤ P.h := by
    unfold Par.Yp; rw [← mul_div_assoc]; exact (div_le_iff₀ hNp).2 (kMp_le_hNp H hz)
  have hh2 : P.k * P.y - 232 / 1000 * P.l ≤ P.h := by
    have h1 := mul_le_mul_of_nonneg_left (Stub3.a_Yp H hz).2.le hk0.le
    have hz0 : 0 < P.z := pos_of_mul_pos_right (hlz ▸ hl) hm0.le
    have h2 := mul_lt_mul_of_pos_right hth hz0
    have h3 := mul_pos hk0 hz0
    linarith
  -- the row
  have hyj : P.y * P.j = 1 := by
    have := Stub.M_pos H
    have := H.hN0
    unfold Par.y Par.j; field_simp
  have hB1 : P.y * P.B1 = 1 - P.y := by unfold Par.B1; linarith
  have hB1' : 0 < P.B1 := pos_of_mul_pos_right (hB1 ▸ sub_pos.2 hy1) hy0.le
  have hG := Stub.G_pos H
  have hv0 : 0 < P.v := by have := Stub.M_pos H; unfold Par.v; positivity
  have hDv : P.D ≤ P.v := by
    have := mul_nonneg (sub_nonneg.2 H.hhk.le) (Stub.alpha_pos H).le; linarith [Stub.eq2a H]
  have hS : P.S = 1 + P.l := rfl
  have hK0 : 0 ≤ P.K_ := by
    have : 0 ≤ (P.h + P.l) * P.B1 := by positivity
    simp only [Par.K_]; linarith
  have h16 := P_S4.eq16 H
  have a1 : P.K_ / P.v ≤ P.K_ / P.D := div_le_div_of_nonneg_left hK0 hD0 hDv
  have a2 : P.G * (P.K_ / P.v - P.zeta) ≤ P.G * (P.K_ / P.D - 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Stub.zeta_ge1 H]) hG.le
  have a3 : P.y * (P.S + (P.h + P.l) * P.eta) ≤ P.S := by
    have g1 : P.eta ≤ P.B1 := by unfold Par.eta Par.B1; linarith [Stub.zeta_lt_j H]
    have g2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg hy0.le (add_pos hh hl).le)
    have g3 : P.y * (P.h + P.l) * P.B1 = (P.h + P.l) * (1 - P.y) := by rw [← hB1]; ring
    have g4 := mul_nonneg (sub_nonneg.2 hh1.le) (sub_nonneg.2 hy1.le)
    rw [g3] at g2; rw [hS]; linarith
  rw [div_le_iff₀ hT0] at h16
  have a4 : P.y * P.n ≤ P.T * (P.G * (P.K_ / P.D - 1) * P.y) + P.n * P.T * P.S := by
    have g1 := mul_le_mul_of_nonneg_left h16 hy0.le
    have g2 := mul_le_mul_of_nonneg_left a2 (mul_pos hy0 hT0).le
    have g3 := mul_le_mul_of_nonneg_left a3 (mul_pos hn0 hT0).le
    linarith
  have hKD : 0 ≤ P.y * (P.K_ - P.D) := by
    refine mul_nonneg hy0.le ?_
    have : 0 ≤ (P.h + P.l) * P.B1 := by positivity
    simp only [Par.K_]; rw [hS]; linarith
  have hDe : P.D = P.k - P.m + P.l := rfl
  have hyK : P.y * (P.K_ - P.D) = P.y * (P.n + P.m) + (P.h + P.l) * (1 - P.y) := by
    rw [← hB1, hDe, show P.K_ = P.S + (P.h + P.l) * P.B1 from rfl]
    simp only [Par.n, Par.S]; ring
  have h15 : P.T * (P.k * P.S ^ 2 * P.y) ≤ P.l * P.D := by
    have hS0 : 0 < P.S := by rw [hS]; linarith
    exact (le_div_iff₀ (by positivity)).1 (Stub.eq15 H).1
  have a5 : P.n * (P.y - P.T * P.S) * (P.k * P.S ^ 2 * P.y) ≤ P.l * (P.G * (P.y * (P.K_ - P.D))) := by
    have g0 : 0 ≤ P.k * P.S ^ 2 * P.y := by positivity
    have g1 := mul_le_mul_of_nonneg_right (show P.n * (P.y - P.T * P.S) ≤ P.T * (P.G * (P.K_ / P.D - 1) * P.y) by linarith) g0
    have g2 : 0 ≤ P.G * (P.K_ / P.D - 1) * P.y := by
      have : P.G * (P.K_ / P.D - 1) * P.y = P.G * (P.y * (P.K_ - P.D)) / P.D := by field_simp
      rw [this]; exact div_nonneg (mul_nonneg hG.le hKD) hD0.le
    have g3 := mul_le_mul_of_nonneg_right h15 g2
    have g4 : P.l * P.D * (P.G * (P.K_ / P.D - 1) * P.y) = P.l * (P.G * (P.y * (P.K_ - P.D))) := by field_simp
    linarith
  have a6 : P.G ≤ P.m * (1 - P.h) := by
    have : 0 ≤ P.n * (P.h + P.l) := by positivity
    unfold Par.G; linarith
  have a7 := GK_le (n := P.n) rfl hk hk1 hl hy hy1 hly hm0 hm1 hh2 hh1
  rw [← hyK] at a7
  have a8 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a6 hKD).trans a7) hl.le
  have a9 : P.y - 106 / 100 * P.l * (1 + P.l) ≤ P.y - P.T * P.S := by
    have := mul_le_mul_of_nonneg_right hT (show 0 ≤ P.S by rw [hS]; linarith); rw [hS] at this ⊢; linarith
  have key : P.n * (1 - P.n) * (1 + P.l) ^ 2 * (P.y - 106 / 100 * P.l * (1 + P.l)) ≤
      P.l * (((1 - P.n) * P.y + 65 / 100 * P.l) * (1 - (1 - P.n) * P.y + 232 / 1000 * P.l) * (1 + 152 / 100 * P.l)) := by
    refine le_of_mul_le_mul_left ?_ hy0
    have g1 := mul_le_mul_of_nonneg_left a9 (show 0 ≤ P.n * (P.k * P.S ^ 2 * P.y) by positivity)
    rw [show (1 : ℝ) - P.n = P.k by unfold Par.n; ring]
    rw [hS] at g1 a5
    linarith
  have hn1 : P.n ≤ 51 / 1000 := by linarith
  exact ⟨n_le_of (by norm_num) (by norm_num) hl hy hy1 hly hn1 (n_poly hl.le hy.le hy1.le hly.le) key,
    fun hl1 => n_le_of (by norm_num) (by norm_num) hl hy hy1 hly hn1 (n_poly' hl.le hy.le hy1.le hl1) key⟩

/-- **The ranges of `l`, `r` and `w` in the region `k < 1`, `10 ≤ g`.** -/
theorem sharp_ranges (H : Hyp P) (hz : P.z ≤ 1 / 10)
    (hE : (1 - P.t) * P.a ≤ (1 + P.r / P.l) * (P.b + P.h)) :
    P.l ≤ 394 / 10000 ∧ P.l ≤ 79 / 1000 * P.r ∧ P.w ≤ 43 / 1000 ∧ P.w ≤ 111 / 100 * P.l := by
  have B := needleBounds H hz hE
  have hl := H.hl0
  have hk1 := H.hk1
  have hw0 := B.w_pos
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  obtain ⟨-, hk, hy⟩ := Stub3.a_n H hz
  have hy1 := Stub.y_lt1 H
  have hk0 : 0 < P.k := by linarith
  have hly := (Stub3.a_ratio H hz).1
  rw [div_lt_iff₀ (by linarith)] at hly
  have hdy : P.k - P.m < P.y := Stub.eq10 H
  obtain ⟨hNp, hMp, -⟩ := Stub.transv_pos H
  have hDe : P.D = P.k - P.m + P.l := rfl
  have hqe : P.q = P.m - P.l := rfl
  have hT : P.T ≤ 106 / 100 * P.l := by
    refine T_le hk hl hy hly (D := P.D) (by linarith) ?_
    have hS0 : 0 < P.S := by unfold Par.S; linarith
    have hy0 : 0 < P.y := by linarith
    exact (le_div_iff₀ (by positivity)).1 (Stub.eq15 H).1
  obtain ⟨hn1, hn2⟩ := n_par H hz hT
  have hδ := dY_par H hz hT
  have hth : 38 / 100 * P.k < P.m := by
    have := Stub3.a_th H hz; unfold Par.th at this; exact (lt_div_iff₀ hk0).1 this
  have hYy := (Stub3.a_Yp H hz).1
  have hq := (Stub3.a_26 H hz).le
  have hYM : P.Mp = P.Yp * P.Np := by unfold Par.Yp; field_simp
  have hY0 : 0 < P.Yp := div_pos hMp hNp
  have hr := H.hr0
  have ha : 0 < P.l + P.r := by linarith
  have hrY : P.r ≤ P.Yp := by
    refine le_of_mul_le_mul_right ?_ hNp
    rw [← hYM]
    refine le_of_mul_le_mul_left ?_ ha
    linarith [B.rN_le, B.M_ge]
  -- `w` against `l`
  have hwT : P.w = P.T * P.B0 := by have := Stub.B0_pos H; unfold Par.T; field_simp
  have hf : P.f ≤ 676 / 1000 * P.w := by
    have h1 : 324 / 1000 < P.q := by
      have h2 : P.l ≤ P.m * (1 / 10) := by
        have : P.l = P.m * P.z := by
          have : P.g ≠ 0 := by linarith [H.hg1]
          simp only [Par.m, Par.z]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_left hz (hl.trans hlm).le
      linarith
    have h2 := mul_le_mul h1.le B.w_le_x hw0.le (by linarith)
    have h3 := mul_lt_mul_of_pos_right hk1 hw0
    linarith [(Stub3.a_27 H hz).2.1]
  have hwl : ∀ ω : ℝ, P.w ≤ ω → P.w ≤ 106 / 100 * P.l * (1 + 676 / 1000 * ω) := by
    intro ω hω
    have hT0 : 0 ≤ P.T := by have := Stub.B0_pos H; unfold Par.T; positivity
    have h1 : P.B0 ≤ 1 + 676 / 1000 * ω := by unfold Par.B0; linarith [H.hδ0]
    rw [hwT]; exact mul_le_mul hT h1 (Stub.B0_pos H).le (by linarith)
  have hw1 := hwl _ B.w_le
  have hwω : P.l ≤ 394 / 10000 → P.w ≤ 43 / 1000 := by
    intro h
    have := hwl (435 / 10000) (by linarith)
    linarith
  -- the row `0 ≤ -A·X`
  have hAX0 : 4 * (P.l * (P.k * P.Yp - P.q)) * (1 - P.w) ≤ (P.k - P.m) ^ 2 * P.w * ((P.l + P.r) * P.Yp) := by
    refine le_of_mul_le_mul_right ?_ hNp
    have g1 : 4 * (P.l * (P.k * P.Mp - P.q * P.Np)) ≤ (P.k - P.m) ^ 2 * P.w * P.w := by
      have h4 := pow_le_pow_left₀ (show 0 ≤ (P.k * P.w - P.q * P.x - P.f) - P.nu by
        linarith [(Stub3.a_27 H hz).2.1, B.ν_nonpos]) B.η_sub_ν_le 2
      have h5 : P.k - P.l - P.q = P.k - P.m := by rw [hqe]; ring
      rw [h5] at h4
      linarith [B.AX, sq_nonneg ((P.k * P.w - P.q * P.x - P.f) + P.nu)]
    have g2 : P.w * (1 - P.w) ≤ (P.l + P.r) * P.Mp := by
      have := mul_le_mul_of_nonneg_right (sub_le_sub_left B.y_le_w 1) hw0.le; linarith [B.M_ge]
    have g3 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ 1 - P.w by linarith [B.w_le])
    have g4 := mul_le_mul_of_nonneg_left g2 (mul_nonneg (sq_nonneg (P.k - P.m)) hw0.le)
    rw [hYM] at g3 g4
    linarith
  have hAX : ∀ ω c : ℝ, P.w ≤ ω → ω < 1 → 0 ≤ c → 106 / 100 * (1 + 676 / 1000 * ω) ≤ 4 * c * (1 - ω) →
      P.k * P.Yp - P.m + P.l ≤ c * (P.l + P.r) * (P.Yp * (P.k - P.m) ^ 2) := by
    intro ω c hω hω1 hc hcc
    have hX : 0 ≤ (P.k - P.m) ^ 2 * ((P.l + P.r) * P.Yp) := by positivity
    have g1 := mul_le_mul_of_nonneg_left (hwl ω hω) hX
    have g2 := mul_le_mul_of_nonneg_left hcc (mul_nonneg hX hl.le)
    have g3 := mul_le_mul_of_nonneg_left (sub_le_sub_left hω 1) (mul_nonneg hl.le (sub_nonneg.2 hq))
    refine le_of_mul_le_mul_right ?_ (mul_pos hl (sub_pos.2 hω1))
    rw [hqe] at g3 hAX0
    linarith
  have h20 := P_S5.key20 H
  have hl1 : P.l ≤ 101 / 1000 := by linarith
  have hY1 : P.Yp ≤ 1 := by linarith
  have hA : P.l ≤ 394 / 10000 := by
    by_contra hcon
    push Not at hcon
    have h1 := hAX _ (293 / 1000) B.w_le (by norm_num) (by norm_num) (by norm_num)
    have h2 : P.k * P.Yp - P.m + P.l ≤ 293 / 1000 * (P.l + P.Yp) * (P.Yp * (P.k - P.m) ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) ?_); positivity
    exact core hk hk1 hl hl1 hY0 (by linarith) hy1 hmk (by norm_num) le_rfl (by positivity) h2 (by linarith)
      (by simpa [Par.n] using hn1) hdy h20 hδ (m_ge1 hk1 hcon.le hY0 hY1 hth hmk h2)
      (fun h => quad1 hcon.le hl1 h hY1) (fun h h' => poly1 hcon.le hl1 h h')
  refine ⟨hA, ?_, hwω hA, by linarith⟩
  by_contra hcon
  push Not at hcon
  have h1 := hAX _ (285 / 1000) (hwω hA) (by norm_num) (by norm_num) (by norm_num)
  have h2 : P.k * P.Yp - P.m + P.l ≤ 3894 / 1000 * P.l * (P.Yp * (P.k - P.m) ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) ?_); positivity
  exact core hk hk1 hl hl1 hY0 (by linarith) hy1 hmk (by norm_num) (by norm_num) (by positivity) h2 (by linarith)
    (by simpa [Par.n] using hn2 hA) hdy h20 hδ (m_ge2 hk1 hl hA hY1 hth hmk h2)
    (fun h => quad2 hl hA h hY1) (fun h h' => poly2 hl hA h h')

/-- `r ≥ 0.3067`. -/
theorem r_ge' (H : Hyp P) (hz : P.z ≤ 1 / 10)
    (hE : (1 - P.t) * P.a ≤ (1 + P.r / P.l) * (P.b + P.h)) : 3067 / 10000 ≤ P.r := by
  have B := needleBounds H hz hE
  obtain ⟨-, hlr, hw, -⟩ := sharp_ranges H hz hE
  have hl := H.hl0
  have hr := H.hr0
  have hh := H.hh0
  obtain ⟨-, hk, -⟩ := Stub3.a_n H hz
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  by_contra hcon
  push Not at hcon
  have ha : 0 < P.l + P.r := by linarith
  -- `q` is large
  have h1 : (P.k - P.q) * (957 / 1000) ≤ (P.l + P.r) * (10034 / 10000) := by
    refine le_of_mul_le_mul_right ?_ B.w_pos
    have g1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
    have hDq : 0 ≤ P.k - P.q := by linarith [B.lq_le]
    have g2 := mul_le_mul_of_nonneg_left B.M_ge hDq
    have g3 := mul_le_mul_of_nonneg_left B.OA ha.le
    have g4 := mul_nonneg ha.le g1
    have g5 := mul_le_mul_of_nonneg_left (show 957 / 1000 ≤ 1 - (P.nu + P.r * P.x + P.J) by linarith [B.y_le_w])
      (mul_nonneg hDq B.w_pos.le)
    have g6 := mul_le_mul_of_nonneg_left (show (1 - P.δ - P.h * P.x + P.h * P.w) - (P.k * P.w - P.q * P.x - P.f) ≤ 10034 / 10000 by
      linarith [B.z_le, (Stub3.a_27 H hz).2.1]) (mul_nonneg ha.le B.w_pos.le)
    linarith
  have hq : 59 / 100 ≤ P.q := by linarith
  have hh2 : P.q ≤ P.h := by
    refine le_of_mul_le_mul_right ?_ hNp
    have h2 := (Stub3.a_26 H hz).le
    unfold Par.Yp at h2
    rw [← mul_div_assoc, le_div_iff₀ hNp] at h2
    exact h2.trans (kMp_le_hNp H hz)
  -- the row `(1 - t) a ≤ s (b + h)`
  have hφ : 0 < P.f / P.l := div_pos H.hf0 hl
  have hJw : P.J ≤ 43 / 1000 := by
    have := mul_pos hr (Stub.x_pos H); linarith [H.hQZ]
  have e1 : (1 - P.J - P.r * (P.f / P.l)) * (P.h * (1 + P.l)) ≤
      (P.l + P.r) * (1 - P.δ - P.h * (P.f / P.l) + P.h) := by
    have h1 := mul_le_mul_of_nonneg_left hE hl.le
    have h2 : P.l * ((1 - P.t) * P.a) = (1 - P.J - P.r * (P.f / P.l)) * (P.h * (1 + P.l)) := by
      simp only [Par.t, Par.a, Par.S]; field_simp; ring
    have h3 : P.l * ((1 + P.r / P.l) * (P.b + P.h)) =
        (P.l + P.r) * (1 - P.δ - P.h * (P.f / P.l) + P.h) := by
      simp only [Par.b]; field_simp
    linarith
  have e2 : (1 - P.J) * (P.h * (1 + P.l)) ≤ (P.l + P.r) * (1 + P.h) := by
    have h1 := mul_nonneg (mul_pos (mul_pos hφ hh) hl).le (sub_nonneg.2 H.hr1.le)
    have h2 := mul_pos ha H.hδ0
    linarith
  have hhS : 0 < P.h * (1 + P.l) := mul_pos hh (by linarith)
  have e3 := mul_le_mul_of_nonneg_right hJw hhS.le
  have e4 := mul_le_mul_of_nonneg_right (show P.l + P.r ≤ 331 / 1000 by linarith) (show 0 ≤ 1 + P.h by linarith)
  have e5 := mul_pos hh hl
  linarith

end G10.Motion
