module

public import MathlibSubset

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.JGKCore

set_option maxHeartbeats 1000000 in
/-- A149 (16) with (17)-(20).  `X = 1 - i`; `m` is `mu126`. -/
private theorem cap16 {l X j k Y B M c0 c1 R0 z m : ℝ}
    (hi : 0 ≤ 1 - X) (hk : 0 ≤ k) (hX : 0 < X) (hXY : 0 < X * Y - k ^ 2)
    (hh0 : 0 < j - k) (hh1 : j - k < 1) (hB0 : 0 < B) (hB1 : B ≤ 1) (hl : 0 < l)
    (hM : l + (1 + l) * (1 - B) < M)
    (hc0 : c0 = (M + B) + 1 - (1 - X) * (M + 1))
    (hm : m * (X * Y - k ^ 2) = (Y + k) * (1 - X) + (X + k) * j)
    (hc1 : c1 = (M + B) + 1 - (M + 1) * m / (1 + m))
    (hR0 : R0 = (M + B) ^ 2 + l * B ^ 2 - (1 - X) * M ^ 2 + 2 * j * B - 2 * k * (M + B) + Y)
    (hz : z = (M + B) + l * B + (j - k)) :
    0 < c1 ∧ c1 ≤ c0 ∧
      c0 * c1 * z - c0 * R0 ≤
        c1 * ((1 + l) * (M + B) - l * (1 - B) * M - (j - k) * (M + B)) := by
  have hj : 0 < j := by linarith
  have hY : 0 < Y := by
    by_contra h; push Not at h
    linarith only [hXY, mul_nonpos_of_nonneg_of_nonpos hX.le h, sq_nonneg k]
  have hB1' : 0 ≤ 1 - B := by linarith
  have hM0 : 0 < M := by linarith only [hM, hl, mul_nonneg (by linarith only [hh0, hh1, hl] : (0:ℝ) ≤ 1 + l) hB1']
  have hW : 0 < M + 1 := by linarith
  have hN : 0 ≤ (Y + k) * (1 - X) + (X + k) * j :=
    add_nonneg (mul_nonneg (by linarith) hi) (mul_nonneg (by linarith) hj.le)
  have hm0 : 0 ≤ m := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hXY
    linarith
  have hc0pos : 0 < c0 := by rw [hc0]; linarith only [mul_pos hX hW, hB0]
  have hc1e : c1 = B + (M + 1) / (1 + m) := by
    rw [hc1]; field_simp; ring
  have hc1pos : 0 < c1 := by rw [hc1e]; positivity
  have e1 : c1 * (1 + m) = ((M + B) + 1) * (1 + m) - (M + 1) * m := by
    rw [hc1]; field_simp
  have e2 : (1 + m) * (X * Y - k ^ 2) = Y + (X * (j - k) + k) + k * (j - k) := by
    linear_combination hm
  have e4 : (c0 - c1) * (1 + m) = (M + 1) * (X * m - (1 - X)) := by
    linear_combination (1 + m) * hc0 - e1
  have e3 : (c0 - c1) * (Y + (X * (j - k) + k) + k * (j - k))
      = (M + 1) * ((X + k) * (X * (j - k) + k)) := by
    linear_combination (-(c0 - c1)) * e2 + (X * Y - k ^ 2) * e4 + (M + 1) * X * hm
  have hU : 0 < X * (j - k) + k := by linarith only [mul_pos hX hh0, hk]
  have hP : 0 < Y + (X * (j - k) + k) + k * (j - k) := by
    linarith only [hY, hU, mul_nonneg hk hh0.le]
  have hF : 0 < (X + k) * (X * (j - k) + k) := mul_pos (by linarith) hU
  have hc01 : c1 ≤ c0 := by
    by_contra h; push Not at h
    have : (c0 - c1) * (Y + (X * (j - k) + k) + k * (j - k)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hP
    have h5 := mul_pos hW hF
    linarith [e3]
  refine ⟨hc1pos, hc01, ?_⟩
  -- notation
  obtain ⟨U, hUd⟩ : ∃ U, U = X * (j - k) + k := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = U + k * (j - k) := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = (X + k) * U := ⟨_, rfl⟩
  obtain ⟨Wd, hWd⟩ : ∃ Wd, Wd = M + 1 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 * c0 = Wd * F := ⟨Wd * F / c0, by field_simp⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam * c0 = Wd * (c0 - X - k) := ⟨Wd * (c0 - X - k) / c0, by field_simp⟩
  have hFpos : 0 < F := by rw [hFd, hUd]; exact hF
  have hUpos : 0 < U := by rw [hUd]; exact hU
  have hWdp : 0 < Wd := by rw [hWd]; exact hW
  have ha1p : 0 < a1 := by
    have : 0 < a1 * c0 := by rw [ha1]; exact mul_pos hWdp hFpos
    exact (mul_pos_iff_of_pos_right hc0pos).1 this
  have hP' : Y + T = Y + (X * (j - k) + k) + k * (j - k) := by rw [hTd, hUd]; ring
  -- P0 = Y + d1
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = Y + T - a1 := ⟨_, rfl⟩
  have hP0c : P0 * c0 = (Y + T) * c1 := by
    have : (c0 - c1) * (Y + T) = Wd * F := by rw [hP', hWd, hFd, hUd]; exact e3
    rw [hP0]; linear_combination this - ha1
  have hP0pos : 0 < P0 := by
    have : 0 < P0 * c0 := by rw [hP0c]; exact mul_pos (by rw [hP']; exact hP) hc1pos
    exact (mul_pos_iff_of_pos_right hc0pos).1 this
  have H1 : (c0 - c1) * P0 = c1 * a1 := by
    have h3 : (c0 - c1) * (Y + T) = Wd * F := by rw [hP', hWd, hFd, hUd]; exact e3
    have : ((c0 - c1) * P0 - c1 * a1) * c0 = 0 := by
      linear_combination (c0 - c1) * hP0c + c1 * h3 - c1 * ha1
    rcases mul_eq_zero.1 this with h | h
    · linarith only [h]
    · exact absurd h hc0pos.ne'
  -- identity (18) in multiplied form
  obtain ⟨Rb, hRb⟩ : ∃ Rb, Rb = R0 - Y := ⟨_, rfl⟩
  have hc0X : c0 = X * (M + 1) + B := by rw [hc0]; ring
  have hPhi : c0 * (Rb - (T - a1)) * 1
      = Wd * (c0 - X - k) ^ 2 + B * (c0 * (M - 1 + (1 + l) * B + 2 * (j - k)) + (X + k) * (1 - (j - k))) := by
    have hd : c0 * (T - a1) = c0 * T - Wd * F := by linear_combination (-1) * ha1
    have : c0 * (Rb - (T - a1)) = c0 * Rb - c0 * T + Wd * F := by linear_combination (-1) * hd
    rw [mul_one, this, hRb, hR0, hFd, hTd, hUd, hWd, hc0X]
    ring
  have hbr : 0 ≤ M - 1 + (1 + l) * B + 2 * (j - k) := by
    linarith only [hh0, hl, hM]
  have hPhi' : Wd * (c0 - X - k) ^ 2 ≤ c0 * (Rb - (T - a1)) := by
    rw [mul_one] at hPhi
    rw [hPhi]
    have : 0 ≤ B * (c0 * (M - 1 + (1 + l) * B + 2 * (j - k)) + (X + k) * (1 - (j - k))) := by
      apply mul_nonneg hB0.le
      apply add_nonneg (mul_nonneg hc0pos.le hbr)
      exact mul_nonneg (by linarith only [hk, hX]) (by linarith only [hh1])
    linarith only [this]
  have hFU : U ^ 2 ≤ F := by
    rw [hFd]
    have h1 : U ≤ X + k := by
      have := mul_nonneg hX.le (by linarith only [hh1] : (0:ℝ) ≤ 1 - (j - k))
      rw [hUd]; linarith only [this]
    have h2 : F - U ^ 2 = U * (X + k - U) := by rw [hFd]; ring
    have := mul_nonneg hUpos.le (sub_nonneg.2 h1)
    linarith only [this]
  have G1 : U ^ 2 * lam ^ 2 ≤ a1 * (Rb - (T - a1)) := by
    have hc2 : 0 < c0 ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hc2
    have e5 : a1 * (Rb - (T - a1)) * c0 ^ 2 = (a1 * c0) * (c0 * (Rb - (T - a1))) := by ring
    have e6 : U ^ 2 * lam ^ 2 * c0 ^ 2 = U ^ 2 * (Wd * (c0 - X - k)) ^ 2 := by
      rw [← hlam]; ring
    rw [e5, e6, ha1]
    have h7 : 0 ≤ Wd * (c0 - X - k) ^ 2 := by positivity
    have : U ^ 2 * (Wd * (c0 - X - k)) ^ 2 = Wd * (U ^ 2 * (Wd * (c0 - X - k) ^ 2)) := by ring
    rw [this]
    have : Wd * F * (c0 * (Rb - (T - a1))) = Wd * (F * (c0 * (Rb - (T - a1)))) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hWdp.le
    exact mul_le_mul hFU hPhi' h7 hFpos.le
  have hlam2 : 2 * U * lam = 2 * U * Wd - 2 * a1 := by
    have : (2 * U * lam - (2 * U * Wd - 2 * a1)) * c0 = 0 := by
      have : 2 * U * lam * c0 = 2 * U * (Wd * (c0 - X - k)) := by rw [← hlam]; ring
      have h2 : 2 * a1 * c0 = 2 * Wd * F := by linear_combination 2 * ha1
      linear_combination 2 * U * hlam + 2 * ha1 + 2 * Wd * hFd
    rcases mul_eq_zero.1 this with h | h
    · linarith only [h]
    · exact absurd h hc0pos.ne'
  -- square step S
  have hS : (2 * U * Wd - T) * P0 ≤ Y * P0 + a1 * R0 := by
    have hR : R0 = Y + Rb := by linarith only [hRb]
    have hT : 2 * U * Wd - T = 2 * U * lam + a1 - (T - a1) := by linarith only [hlam2]
    have hY' : Y = P0 - (T - a1) := by linarith only [hP0]
    have : Y * P0 + a1 * R0 - (2 * U * Wd - T) * P0
        = (P0 - U * lam) ^ 2 + (a1 * (Rb - (T - a1)) - U ^ 2 * lam ^ 2) := by
      rw [hT, hR]
      have : Y = P0 - (T - a1) := hY'
      rw [this]; ring
    linarith only [G1, this, sq_nonneg (P0 - U * lam)]
  have h20 : c1 * (2 * U * Wd - T - Y) ≤ (c0 - c1) * R0 := by
    have : P0 * ((c0 - c1) * R0 - c1 * (2 * U * Wd - T - Y)) ≥ 0 := by
      have : P0 * ((c0 - c1) * R0 - c1 * (2 * U * Wd - T - Y))
          = c1 * (Y * P0 + a1 * R0 - (2 * U * Wd - T) * P0) := by
        linear_combination R0 * H1
      rw [this]
      exact mul_nonneg hc1pos.le (by linarith only [hS])
    by_contra h; push Not at h
    linarith only [this, mul_pos hP0pos (sub_pos.2 h)]
  -- identity for c0 z - R0
  have K : c0 * z - R0 = ((1 + l) * (M + B) - l * (1 - B) * M + (j - k) * (M + (1 - B)) + 2 * k * M)
      - Y - (1 - X) * ((M + 1) * z - M ^ 2) := by
    rw [hc0, hz, hR0]; ring
  have K2 : ((1 + l) * (M + B) - l * (1 - B) * M + (j - k) * (M + (1 - B)) + 2 * k * M)
      - (1 - X) * ((M + 1) * z - M ^ 2) - 2 * U * Wd + T
      = (1 + l) * (M + B) - l * (1 - B) * M - (j - k) * (M + B)
        - (k * (1 - (j - k)) + (1 - X) * ((1 - (j - k)) * M + (1 + l) * B * (M + 1))) := by
    rw [hz, hTd, hUd, hWd]; ring
  have hnn : 0 ≤ k * (1 - (j - k)) + (1 - X) * ((1 - (j - k)) * M + (1 + l) * B * (M + 1)) := by
    apply add_nonneg (mul_nonneg hk (by linarith only [hh1]))
    apply mul_nonneg hi
    apply add_nonneg (mul_nonneg (by linarith only [hh1]) hM0.le)
    positivity
  have : c0 * c1 * z - c0 * R0 = c1 * (c0 * z - R0) - (c0 - c1) * R0 := by ring
  rw [this, K]
  have K3 := congrArg (HMul.hMul c1) K2
  linarith only [h20, K3, mul_nonneg hc1pos.le hnn]

/-- A149 3a: `i W ≤ l δ` and `R0 ≥ E D`. -/
private theorem metric3a {l i j k Y B M : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hk : 0 ≤ k) (hj : 0 ≤ j) (hg : 0 < l - i) (hY : 0 < Y)
    (hB0 : 0 < B) (hB1 : B ≤ 1) (hM : 0 < M) (hkl : k < l)
    (cap7 : (M + B) * ((Y + j) * i + (l - i + j) * k) ≤ (1 - B) * ((l - i) * Y - j ^ 2)) :
    i * (M + 1) ≤ l * (1 - B) ∧
      (M + B) * ((M + B) - l * (1 - B)) ≤
        (M + B) ^ 2 + l * B ^ 2 - i * M ^ 2 + 2 * j * B - 2 * k * (M + B) + Y := by
  have hE : 0 < M + B := by linarith
  have hδ : 0 ≤ 1 - B := by linarith
  have t1 : 0 ≤ (M + B) * j * (i + k) := by positivity
  have t2 : 0 ≤ (1 - B) * j ^ 2 := by positivity
  have capA : (M + B) * (Y * i + (l - i) * k) ≤ (1 - B) * ((l - i) * Y) := by linarith only [cap7, t1, t2]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ * Y = k * (M + B) := ⟨k * (M + B) / Y, by field_simp⟩
  have hκ0 : 0 ≤ κ := by
    by_contra h; push Not at h
    linarith only [hκ, mul_neg_of_neg_of_pos h hY, mul_nonneg hk hE.le]
  have hA : (M + B) * i ≤ (l - i) * ((1 - B) - κ) := by
    have e : Y * ((l - i) * ((1 - B) - κ)) - Y * ((M + B) * i)
        = (1 - B) * ((l - i) * Y) - (M + B) * (Y * i + (l - i) * k) := by
      linear_combination (-(l - i)) * hκ
    have : Y * ((M + B) * i) ≤ Y * ((l - i) * ((1 - B) - κ)) := by linarith
    exact le_of_mul_le_mul_left this hY
  have hκδ : κ ≤ 1 - B := by
    have h0 : 0 ≤ (l - i) * ((1 - B) - κ) := le_trans (mul_nonneg hE.le hi) hA
    have := nonneg_of_mul_nonneg_right h0 hg
    linarith
  have hδκ : 0 ≤ (1 - B) - κ := by linarith
  have hB' : i * ((M + B) + (1 - B) - κ) ≤ l * ((1 - B) - κ) := by linarith only [hA]
  have hiW : i * (M + 1) ≤ l * (1 - B) := by
    linarith only [hB', mul_nonneg hκ0 hg.le]
  refine ⟨hiW, ?_⟩
  have hiM : i * M ^ 2 ≤ l * ((1 - B) - κ) * (M + B) := by
    have h1 : i * M ^ 2 ≤ i * (M + B) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hi
      exact pow_le_pow_left₀ hM.le (by linarith only [hB0]) 2
    have h2 : i * (M + B) ^ 2 = (i * (M + B)) * (M + B) := by ring
    have h3 : (M + B) * i ≤ l * ((1 - B) - κ) := by
      linarith only [hA, mul_nonneg hi hδκ]
    have h4 : (i * (M + B)) * (M + B) ≤ (l * ((1 - B) - κ)) * (M + B) :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    linarith
  have h2k : 2 * k * (M + B) - Y ≤ k * κ * (M + B) := by
    have e : Y * (k * κ * (M + B) + Y - 2 * k * (M + B)) = (Y - k * (M + B)) ^ 2 := by
      linear_combination (k * (M + B)) * hκ
    have : 0 ≤ Y * (k * κ * (M + B) + Y - 2 * k * (M + B)) := by rw [e]; positivity
    have := nonneg_of_mul_nonneg_right this hY
    linarith
  linarith only [hiM, h2k, mul_nonneg hκ0 (mul_nonneg hE.le (sub_nonneg.2 hkl.le)), mul_nonneg hl.le (mul_nonneg hB0.le hB0.le), mul_nonneg hj hB0.le]

/-- `Δ W ≥ l D`. -/
theorem delta_W {l i B M : ℝ} (hl : 0 < l)
    (hiW : i * (M + 1) ≤ l * (1 - B)) :
    l * ((M + B) - l * (1 - B)) ≤ ((l - i) * (1 - i) - i ^ 2) * (M + 1) := by
  linarith only [mul_le_mul_of_nonneg_left hiW (by linarith : (0:ℝ) ≤ 1 + l)]

private theorem F27 {l h B M A1 B1 : ℝ} (hl : 0 < l) (hh0 : 0 < h) (hh1 : h < 1)
    (hB0 : 0 < B) (hB1 : B ≤ 1) (hM : l + h + (1 + l) * (1 - B) < M)
    (hA1 : A1 * (M + 1) = M * ((M + B) - l * (1 - B) + 1))
    (hB1d : B1 * M = (M + B) * ((M + B) + l * B)) :
    (M + 1) * (1 + l) * ((1 + l) * (M + B) - l * (1 - B) * M) - h * (1 + l) ^ 2 * B
      ≤ (M + 1) * ((1 + l) ^ 2 * A1 + (1 - h) * (B1 - A1)) := by
  have hδ : 0 ≤ 1 - B := by linarith
  have hM0 : 0 < M := by linarith only [hM, hl, hh0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hδ]
  have hW : 0 < M + 1 := by linarith
  have hBl : (M + B) + (1 + l) * B ≤ B1 := by
    apply le_of_mul_le_mul_right _ hM0
    rw [hB1d]; linarith only [mul_nonneg (sq_nonneg B) (by linarith : (0:ℝ) ≤ 1 + l)]
  have hEA : ((M + B) - A1) * (M + 1) = l * (1 - B) * M + B := by linear_combination (-1) * hA1
  have hT : 0 ≤ (M + 1) * (B1 - A1) - ((M + 1) * (1 + l) * B + (l * (1 - B) * M + B)) := by
    linarith only [mul_nonneg hW.le (sub_nonneg.2 hBl), hEA]
  have t1 : 0 ≤ (1 - h) * ((M + 1) * (B1 - A1) - ((M + 1) * (1 + l) * B + (l * (1 - B) * M + B))) :=
    mul_nonneg (by linarith) hT
  have hlM : 0 ≤ M - l := by linarith only [hM, hh0, hl, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hδ]
  have t2 : 0 ≤ l * (1 - B) * M * ((1 + l) * (M - l) + (1 - h)) := by
    apply mul_nonneg (by positivity)
    linarith only [hh1, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hlM]
  have t3 : 0 ≤ B * (1 - h) * ((1 + l) * (M - l) + 1) := by
    apply mul_nonneg (mul_nonneg hB0.le (by linarith only [hh1]))
    linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hlM]
  have hε : (1 + l) ^ 2 * (A1 * (M + 1)) = (1 + l) ^ 2 * (M * ((M + B) - l * (1 - B) + 1)) := by
    rw [hA1]
  linarith only [t1, t2, t3, hε]

private theorem F28' {l h μ B M : ℝ} (hl : 0 < l) (hh0 : 0 < h) (hB1 : B ≤ 1)
    (hM : l + h + (1 + l) * (1 - B) < M) (hhμ : h ≤ l * μ) (hμ0 : 0 < μ)
    (hμM : μ * (M + 2) < M) :
    (μ + h) * ((M + B) - l * (1 - B) + 1) ≤ (1 + l) * (M + 1) := by
  have hδ : 0 ≤ 1 - B := by linarith
  have hD1 : 0 < (M + B) - l * (1 - B) + 1 := by
    linarith only [hM, hh0, hl, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hδ]
  have a1 : μ + h ≤ (1 + l) * μ := by linarith only [hhμ]
  have a2 : (M + B) - l * (1 - B) + 1 ≤ (M + 1) + 1 := by linarith only [hB1, mul_nonneg hl.le hδ]
  have a3 : μ * ((M + 1) + 1) ≤ M + 1 := by linarith only [hμM]
  have b1 : (μ + h) * ((M + B) - l * (1 - B) + 1) ≤ (1 + l) * μ * ((M + B) - l * (1 - B) + 1) :=
    mul_le_mul_of_nonneg_right a1 hD1.le
  have b2 : (1 + l) * μ * ((M + B) - l * (1 - B) + 1) ≤ (1 + l) * μ * ((M + 1) + 1) :=
    mul_le_mul_of_nonneg_left a2 (by positivity)
  have b3 : (1 + l) * (μ * ((M + 1) + 1)) ≤ (1 + l) * (M + 1) :=
    mul_le_mul_of_nonneg_left a3 (by linarith)
  linarith only [b1, b2, b3]

set_option maxHeartbeats 1000000 in
private theorem cmp {l h μ B M ν B1 aL bL S : ℝ} (hl : 0 < l) (hh0 : 0 < h) (hh1 : h < 1)
    (hB0 : 0 < B) (hB1 : B ≤ 1) (hμ0 : 0 < μ) (hhμ : h ≤ l * μ) (hμM : μ * (M + 2) < M)
    (hM : l + h + (1 + l) * (1 - B) < M)
    (hν : ν * (M + 1) = (M + B) - l * (1 - B) + 1)
    (hB1d : B1 * M = (M + B) * ((M + B) + l * B))
    (haL : aL * (M + 1) = l * (l + h) * ((M + B) - l * (1 - B) + 1) * (1 + μ) * (M - μ))
    (hbL : bL * (M - μ) = (1 - h) * ((M + B) + l * B + h) * (M + B) * (1 + μ))
    (hS : S = l * (1 - h) * M * ν * (1 + μ)) :
    (1 + l) * ((1 + l) * (M + B) - l * (1 - B) * M - h * (M + B)) < aL + bL + 2 * S ∧
      S ^ 2 ≤ aL * bL ∧ 0 ≤ S := by
  have hδ : 0 ≤ 1 - B := by linarith
  have hM0 : 0 < M := by linarith only [hM, hl, hh0, mul_nonneg (by linarith only [hl, hh0, hh1] : (0:ℝ) ≤ 1 + l) hδ]
  have hW : 0 < M + 1 := by linarith
  have hMμ : 0 < M - μ := by linarith only [hμM, hμ0, mul_pos hμ0 hM0]
  have hD1 : 0 < (M + B) - l * (1 - B) + 1 := by
    linarith only [hl, hh0, hM]
  have hν0 : 0 < ν := by
    have : 0 < ν * (M + 1) := by rw [hν]; exact hD1
    exact (mul_pos_iff_of_pos_right hW).1 this
  have hlM : l < M := by linarith only [hM, hh0, mul_nonneg (by linarith only [hl, hh0, hh1] : (0:ℝ) ≤ 1 + l) hδ]
  have hQM : l + h < M := by linarith only [hM, mul_nonneg (by linarith only [hl, hh0, hh1] : (0:ℝ) ≤ 1 + l) hδ]
  have haL' : aL = l * (l + h) * ν * (1 + μ) * (M - μ) := by
    apply mul_right_cancel₀ hW.ne'
    linear_combination haL - (l * (l + h) * (1 + μ) * (M - μ)) * hν
  have hz : (M + B) + l * B ≤ (M + B) + l * B + h := by linarith
  have hb : (1 - h) * B1 ≤ bL := by
    have e1 : (1 - h) * B1 * ((M - μ) * M) = (1 - h) * (M - μ) * ((M + B) * ((M + B) + l * B)) := by
      linear_combination (1 - h) * (M - μ) * hB1d
    have e2 : bL * ((M - μ) * M) = (1 - h) * ((M + B) + l * B + h) * (M + B) * (1 + μ) * M := by
      linear_combination M * hbL
    have p1 : ((M + B) + l * B) * (M - μ) ≤ ((M + B) + l * B + h) * ((1 + μ) * M) :=
      mul_le_mul hz (by linarith only [hμ0, mul_pos hμ0 hM0]) hMμ.le (by positivity)
    have p2 : 0 ≤ (1 - h) * (M + B) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left p1 p2
    apply le_of_mul_le_mul_right _ (mul_pos hMμ hM0)
    rw [e1, e2]; linarith only [this]
  -- first square plus cross term
  have hK : ν * (M * ((l + h) * ((l + h) + 2 * (1 - h)) - h * (1 + μ))) < aL + 2 * S := by
    rw [haL', hS]
    have e : l * (l + h) * ν * (1 + μ) * (M - μ) + 2 * (l * (1 - h) * M * ν * (1 + μ))
        - ν * (M * ((l + h) * ((l + h) + 2 * (1 - h)) - h * (1 + μ)))
        = ν * (l * (1 + μ) * μ * (M - (l + h)) + M * (l * μ - h) * ((l + h) + 2 * (1 - h) - 1 - μ)) := by
      ring
    have t1 : 0 < l * (1 + μ) * μ * (M - (l + h)) := by
      apply mul_pos (by positivity); linarith
    have t2 : 0 ≤ M * (l * μ - h) * ((l + h) + 2 * (1 - h) - 1 - μ) := by
      apply mul_nonneg (mul_nonneg hM0.le (by linarith))
      have hμ1 : μ < 1 := by
        by_contra hn; push Not at hn
        linarith only [mul_le_mul_of_nonneg_right hn (by linarith only [hM0] : (0:ℝ) ≤ M + 2), hμM]
      linarith only [hhμ, mul_nonneg (by linarith only [hl] : (0:ℝ) ≤ 1 + l) (by linarith only [hμ1] : (0:ℝ) ≤ 1 - μ)]
    have : 0 < ν * (l * (1 + μ) * μ * (M - (l + h)) + M * (l * μ - h) * ((l + h) + 2 * (1 - h) - 1 - μ)) :=
      mul_pos hν0 (by linarith)
    linarith
  have hA1 : (M * ν) * (M + 1) = M * ((M + B) - l * (1 - B) + 1) := by
    linear_combination M * hν
  have hF27 := F27 (A1 := M * ν) (B1 := B1) hl hh0 hh1 hB0 hB1 hM hA1 hB1d
  have hF28 := F28' hl hh0 hB1 hM hhμ hμ0 hμM
  have hnu : M * h * (h + μ) * (ν * (M + 1)) = M * h * (h + μ) * ((M + B) - l * (1 - B) + 1) := by
    rw [hν]
  have hLB : 0 ≤ h * ((1 + l) * (B * (M - l))) := by
    apply mul_nonneg hh0.le (mul_nonneg (by linarith) (mul_nonneg hB0.le (by linarith)))
  have hf28M : M * h * ((μ + h) * ((M + B) - l * (1 - B) + 1)) ≤ M * h * ((1 + l) * (M + 1)) :=
    mul_le_mul_of_nonneg_left hF28 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (M + 1) * (1 + l) * ((1 + l) * (M + B) - l * (1 - B) * M - h * (M + B))
        < (M + 1) * (aL + bL + 2 * S) := by
      have h2 : (M + 1) * ((1 - h) * B1 + ν * (M * ((l + h) * ((l + h) + 2 * (1 - h)) - h * (1 + μ))))
          < (M + 1) * (aL + bL + 2 * S) := by
        apply mul_lt_mul_of_pos_left _ hW; linarith
      linarith [h2, hF27, hnu, hf28M, hLB]
    have := lt_of_mul_lt_mul_left (by linarith : (M + 1) * ((1 + l) * ((1 + l) * (M + B) - l * (1 - B) * M - h * (M + B))) < (M + 1) * (aL + bL + 2 * S)) hW.le
    exact this
  · have hMν : M ^ 2 * ν ≤ ((M + B) + l * B + h) * (M + B) := by
      apply le_of_mul_le_mul_right _ hW
      have e : M ^ 2 * ν * (M + 1) = M ^ 2 * ((M + B) - l * (1 - B) + 1) := by
        linear_combination M ^ 2 * hν
      rw [e]
      have s1 : 0 ≤ M ^ 2 * (l * (1 - B)) := by positivity
      have s2 : 0 ≤ B * ((M + B) * M + (M + B) + M) := by positivity
      have s3 : 0 ≤ (M + B) * (M + 1) * (l * B + h) := by positivity
      have e2 : ((M + B) + l * B + h) * (M + B) * (M + 1) - M ^ 2 * ((M + B) - l * (1 - B) + 1)
          = (M + B) * (M + 1) * (l * B + h) + B * ((M + B) * M + (M + B) + M) + M ^ 2 * (l * (1 - B)) := by
        ring
      linarith
    have q1 : l * (1 - h) ≤ l + h := by
      have e : l + h - l * (1 - h) = h * (1 + l) := by ring
      have := mul_pos hh0 (by linarith : (0:ℝ) < 1 + l)
      linarith
    have q2 : 0 ≤ l * (1 - h) := mul_nonneg hl.le (by linarith)
    have q3 : l * (1 - h) * (l * (1 - h)) * (M ^ 2 * ν) ≤ l * (1 - h) * (l + h) * (((M + B) + l * B + h) * (M + B)) := by
      have a : l * (1 - h) * (l * (1 - h)) ≤ l * (1 - h) * (l + h) := mul_le_mul_of_nonneg_left q1 q2
      have : 0 ≤ M ^ 2 * ν := by positivity
      calc l * (1 - h) * (l * (1 - h)) * (M ^ 2 * ν) ≤ l * (1 - h) * (l + h) * (M ^ 2 * ν) :=
            mul_le_mul_of_nonneg_right a this
        _ ≤ _ := mul_le_mul_of_nonneg_left hMν (by positivity)
    have hab : aL * bL = l * (l + h) * ν * (1 + μ) * ((1 - h) * ((M + B) + l * B + h) * (M + B) * (1 + μ)) := by
      rw [haL']; linear_combination (l * (l + h) * ν * (1 + μ)) * hbL
    rw [hab, hS]
    have : ν * (1 + μ) ^ 2 * (l * (1 - h) * (l + h) * (((M + B) + l * B + h) * (M + B))
        - l * (1 - h) * (l * (1 - h)) * (M ^ 2 * ν)) ≥ 0 :=
      mul_nonneg (by positivity) (by linarith only [q3])
    have e : ν * (1 + μ) ^ 2 * (l * (1 - h) * (l + h) * (((M + B) + l * B + h) * (M + B))
        - l * (1 - h) * (l * (1 - h)) * (M ^ 2 * ν))
        = l * (l + h) * ν * (1 + μ) * ((1 - h) * ((M + B) + l * B + h) * (M + B) * (1 + μ))
          - (l * (1 - h) * M * ν * (1 + μ)) ^ 2 := by ring
    linarith only [this]
  · rw [hS]
    have : 0 ≤ 1 - h := by linarith
    positivity

theorem gram_id {l i j k Y B M μ R0 z G0 det Δ : ℝ} (hΔ : Δ = (l - i) * (1 - i) - i ^ 2)
    (hμ : μ * Δ = j + l * k)
    (hR0 : R0 = (M + B) ^ 2 + l * B ^ 2 - i * M ^ 2 + 2 * j * B - 2 * k * (M + B) + Y)
    (hz : z = (M + B) + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i)) :
    G0 * Δ = Δ ^ 2 * (M - μ) ^ 2 + (1 + l) * det := by
  have h1 : Δ ^ 2 * (M - μ) ^ 2 = (Δ * M - (j + l * k)) ^ 2 := by
    have : Δ * (M - μ) = Δ * M - (j + l * k) := by linear_combination -hμ
    rw [← this]; ring
  rw [h1]
  subst hG0 hR0 hz hdet hΔ
  ring

set_option maxHeartbeats 2000000 in
theorem final_disc {l i j k Y B M μ m M1 c0 c1 R0 z G0 det T1 : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hk : 0 ≤ k) (hg : 0 < l - i)
    (hΔ : 0 < (l - i) * (1 - i) - i ^ 2) (hXY : 0 < (1 - i) * Y - k ^ 2)
    (hdet : 0 < det)
    (hdetd : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hh0 : 0 < j - k) (hh1 : j - k < 1) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (cap7 : (M + B) * ((Y + j) * i + (l - i + j) * k) ≤ (1 - B) * ((l - i) * Y - j ^ 2))
    (hkl : k < l)
    (hμ : μ * ((l - i) * (1 - i) - i ^ 2) = j + l * k) (hμM : μ * (M + 2) < M)
    (hM : l + (j - k) + (1 + l) * (1 - B) < M)
    (hc0 : c0 = (M + B) + 1 - i * (M + 1))
    (hm : m * ((1 - i) * Y - k ^ 2) = (Y + k) * i + ((1 - i) + k) * j)
    (hc1 : c1 = (M + B) + 1 - (M + 1) * m / (1 + m))
    (hR0 : R0 = (M + B) ^ 2 + l * B ^ 2 - i * M ^ 2 + 2 * j * B - 2 * k * (M + B) + Y)
    (hz : z = (M + B) + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hM1 : M1 * (1 + μ) = M - μ)
    (hT1 : T1 = (1 + l) * (c1 * z - R0) * M1 * ((M + B) - l * (1 - B))
        - c1 * (l + (j - k)) * G0 - (1 - (j - k)) * z * R0) :
    T1 < 0 ∨ T1 ^ 2 < 4 * (c1 * (l + (j - k)) * G0) * ((1 - (j - k)) * z * R0) := by
  obtain ⟨h, hh⟩ : ∃ h, h = j - k := ⟨_, rfl⟩
  rw [← hh] at hh0 hh1 hM hz hT1 ⊢
  have hX : 0 < 1 - i := by
    by_contra hc; push Not at hc
    linarith [mul_nonpos_of_nonneg_of_nonpos hg.le hc, sq_nonneg i]
  have hj : 0 < j := by linarith
  have hY : 0 < Y := by
    by_contra hc; push Not at hc
    linarith [mul_nonpos_of_nonneg_of_nonpos hX.le hc, sq_nonneg k]
  have hδ : 0 ≤ 1 - B := by linarith
  have hM0 : 0 < M := by linarith [mul_nonneg (by linarith only [hl, hh1, hh0] : (0:ℝ) ≤ 1 + l) hδ]
  have hW : 0 < M + 1 := by linarith
  have hE : 0 < M + B := by linarith
  obtain ⟨hc1p, hc01, hcap⟩ := cap16 (l := l) (X := 1 - i) (j := j) (k := k) (Y := Y) (B := B)
    (M := M) (c0 := c0) (c1 := c1) (R0 := R0) (z := z) (m := m)
    (by linarith) hk hX hXY (by linarith) (by linarith) hB0 hB1 hl
    (by linarith [mul_nonneg hl.le hδ])
    (by rw [hc0]; ring) (by rw [hm]; ring) hc1
    (by rw [hR0]; ring) (by rw [hz, hh])
  obtain ⟨hiW, hRED⟩ := metric3a hl hi hk hj.le hg hY hB0 hB1 hM0 hkl cap7
  obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = (l - i) * (1 - i) - i ^ 2 := ⟨_, rfl⟩
  rw [← hΔd] at hΔ hμ
  have hΔW := delta_W (B := B) (M := M) hl hiW
  rw [← hΔd] at hΔW
  have hgram := gram_id hΔd hμ hR0 (by rw [hz, hh]) hG0 hdetd
  have hμ0 : 0 < μ := by
    have : 0 < μ * Δ := by rw [hμ]; linarith [mul_nonneg hl.le hk]
    exact (mul_pos_iff_of_pos_right hΔ).1 this
  have hΔl : Δ ≤ l := by rw [hΔd]; linarith [mul_nonneg hl.le hi]
  have hhμ : h ≤ l * μ := by
    have : μ * Δ ≤ μ * l := mul_le_mul_of_nonneg_left hΔl hμ0.le
    linarith [mul_nonneg hl.le hk]
  have hMμ : 0 < M - μ := by linarith [mul_pos hμ0 hM0]
  have hM1p : 0 < M1 := by
    have : 0 < M1 * (1 + μ) := by rw [hM1]; exact hMμ
    exact (mul_pos_iff_of_pos_right (by linarith)).1 this
  obtain ⟨D, hD⟩ : ∃ D, D = (M + B) - l * (1 - B) := ⟨_, rfl⟩
  rw [← hD] at hRED hΔW hT1
  have hDp : 0 < D := by rw [hD]; linarith
  have hc0D : D + 1 ≤ c0 := by rw [hc0, hD]; linarith [hiW]
  have hc0pos : 0 < c0 := by linarith
  have hz0 : 0 < z := by rw [hz]; linarith [mul_pos hl hB0]
  rw [← hR0] at hRED
  rw [← hh] at hcap
  have hR0p : 0 < R0 := lt_of_lt_of_le (mul_pos hE hDp) hRED
  -- G0 bounds
  have hG0Δ : Δ * (M - μ) ^ 2 ≤ G0 := by
    have h1 : Δ * (Δ * (M - μ) ^ 2) ≤ Δ * G0 := by
      have : 0 ≤ (1 + l) * det := by positivity
      linarith [hgram]
    exact le_of_mul_le_mul_left h1 hΔ
  have hG0W : l * D * (M - μ) ^ 2 ≤ G0 * (M + 1) := by
    have a1 : Δ * (M - μ) ^ 2 * (M + 1) ≤ G0 * (M + 1) := mul_le_mul_of_nonneg_right hG0Δ hW.le
    have a2 : l * D * (M - μ) ^ 2 ≤ Δ * (M + 1) * (M - μ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [a1, a2]
  have hG0p : 0 < G0 := lt_of_lt_of_le (by positivity) hG0Δ
  -- cmp
  obtain ⟨ν, hν⟩ : ∃ ν, ν * (M + 1) = D + 1 := ⟨(D + 1) / (M + 1), by field_simp⟩
  obtain ⟨B1, hB1d⟩ : ∃ B1, B1 * M = (M + B) * ((M + B) + l * B) :=
    ⟨(M + B) * ((M + B) + l * B) / M, by field_simp⟩
  have hν0 : 0 < ν := by
    have : 0 < ν * (M + 1) := by rw [hν]; linarith
    exact (mul_pos_iff_of_pos_right hW).1 this
  obtain ⟨aL, haLd⟩ : ∃ aL, aL = l * (l + h) * ν * (1 + μ) * (M - μ) := ⟨_, rfl⟩
  obtain ⟨bL, hbLd⟩ : ∃ bL, bL = (1 - h) * z * (M + B) * (1 + μ) / (M - μ) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = l * (1 - h) * M * ν * (1 + μ) := ⟨_, rfl⟩
  have hcmp := cmp (l := l) (h := h) (μ := μ) (B := B) (M := M) (ν := ν) (B1 := B1)
    (aL := aL) (bL := bL) (S := S) hl hh0 hh1 hB0 hB1 hμ0 hhμ hμM hM
    (by rw [hν, hD]) hB1d
    (by rw [haLd]; linear_combination (l * (l + h) * (1 + μ) * (M - μ)) * hν + (l * (l + h) * (1 + μ) * (M - μ)) * hD)
    (by rw [hbLd, hz]; field_simp) hSd
  obtain ⟨hlt, hSq, hS0⟩ := hcmp
  -- phi
  obtain ⟨φ, hφ⟩ : ∃ φ, φ * (c1 * M1 * D) = c0 :=
    ⟨c0 / (c1 * M1 * D), by field_simp⟩
  have hφp : 0 < φ := by
    have : 0 < φ * (c1 * M1 * D) := by rw [hφ]; exact hc0pos
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  -- T' <= L Xi
  have hTp : φ * ((1 + l) * (c1 * z - R0) * M1 * D)
      ≤ (1 + l) * ((1 + l) * (M + B) - l * (1 - B) * M - h * (M + B)) := by
    apply le_of_mul_le_mul_left _ hc1p
    have e : c1 * (φ * ((1 + l) * (c1 * z - R0) * M1 * D))
        = (1 + l) * (c0 * c1 * z - c0 * R0) := by
      linear_combination ((1 + l) * (c1 * z - R0)) * hφ
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hcap (by linarith only [hl, hh1, hh0] : (0:ℝ) ≤ 1 + l)]
  -- a' >= aL
  have haa : aL ≤ φ * (c1 * (l + h) * G0) := by
    have hMD : 0 < M1 * D := mul_pos hM1p hDp
    apply le_of_mul_le_mul_right _ hMD
    have e1 : φ * (c1 * (l + h) * G0) * (M1 * D) = c0 * (l + h) * G0 := by
      linear_combination ((l + h) * G0) * hφ
    rw [e1, haLd]
    have e2 : l * (l + h) * ν * (1 + μ) * (M - μ) * (M1 * D) = (l + h) * ν * (l * D * (M - μ) ^ 2) := by
      have : (1 + μ) * M1 = M - μ := by linarith only [hM1]
      calc l * (l + h) * ν * (1 + μ) * (M - μ) * (M1 * D)
          = l * (l + h) * ν * (M - μ) * D * ((1 + μ) * M1) := by ring
        _ = _ := by rw [this]; ring
    rw [e2]
    have f1 : ν * (l * D * (M - μ) ^ 2) ≤ (D + 1) * G0 := by
      have := mul_le_mul_of_nonneg_left hG0W hν0.le
      have e : ν * (G0 * (M + 1)) = (D + 1) * G0 := by linear_combination G0 * hν
      linarith only [this, e]
    have f2 : (D + 1) * G0 ≤ c0 * G0 := mul_le_mul_of_nonneg_right hc0D hG0p.le
    have hlh : 0 < l + h := by linarith only [hl, hh0]
    linarith only [mul_le_mul_of_nonneg_left (le_trans f1 f2) hlh.le]
  -- b' >= bL
  have hbb : bL ≤ φ * ((1 - h) * z * R0) := by
    have hcM : 0 < c1 * M1 * D := by positivity
    apply le_of_mul_le_mul_right _ hcM
    have e1 : φ * ((1 - h) * z * R0) * (c1 * M1 * D) = c0 * ((1 - h) * z * R0) := by
      linear_combination ((1 - h) * z * R0) * hφ
    rw [e1]
    have e2 : bL * M1 = (1 - h) * z * (M + B) := by
      have : bL * (M - μ) = (1 - h) * z * (M + B) * (1 + μ) := by
        rw [hbLd]; field_simp
      have h3 : (bL * M1 - (1 - h) * z * (M + B)) * (1 + μ) = 0 := by
        linear_combination bL * hM1 + this
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith only [h4]
      · exact absurd h4 (by positivity)
    have e3 : bL * (c1 * M1 * D) = (1 - h) * z * (M + B) * (c1 * D) := by
      linear_combination (c1 * D) * e2
    rw [e3]
    have j1 : c1 * ((M + B) * D) ≤ c0 * R0 := by
      exact mul_le_mul hc01 hRED (by positivity) hc0pos.le
    have j2 : 0 ≤ (1 - h) * z := mul_nonneg (by linarith only [hh1]) hz0.le
    linarith only [mul_le_mul_of_nonneg_left j1 j2]
  have hbL0 : 0 ≤ bL := by
    rw [hbLd]
    have : 0 ≤ 1 - h := by linarith only [hh1]
    positivity
  have hS2 : 0 ≤ S := hS0
  have hlt2 : φ * T1 < 2 * S := by
    have : φ * T1 = φ * ((1 + l) * (c1 * z - R0) * M1 * D) - φ * (c1 * (l + h) * G0)
        - φ * ((1 - h) * z * R0) := by rw [hT1]; ring
    linarith only [hlt, hTp, haa, hbb, this]
  by_cases hneg : T1 < 0
  · exact Or.inl hneg
  · right
    push Not at hneg
    have hpT : 0 ≤ φ * T1 := mul_nonneg hφp.le hneg
    have h1 : (φ * T1) ^ 2 < (2 * S) ^ 2 := by
      have e : (2 * S) ^ 2 - (φ * T1) ^ 2 = (2 * S - φ * T1) * (2 * S + φ * T1) := by ring
      have := mul_pos (sub_pos.2 hlt2) (by linarith only [hlt2, hpT] : 0 < 2 * S + φ * T1)
      linarith only [this]
    have h2 : aL * bL ≤ (φ * (c1 * (l + h) * G0)) * (φ * ((1 - h) * z * R0)) :=
      mul_le_mul haa hbb hbL0 (by positivity)
    have h3 : φ ^ 2 * T1 ^ 2 < φ ^ 2 * (4 * (c1 * (l + h) * G0) * ((1 - h) * z * R0)) := by
      have e1 : (φ * T1) ^ 2 = φ ^ 2 * T1 ^ 2 := by ring
      have e2 : (φ * (c1 * (l + h) * G0)) * (φ * ((1 - h) * z * R0))
          = φ ^ 2 * ((c1 * (l + h) * G0) * ((1 - h) * z * R0)) := by ring
      have e3 : (2 * S) ^ 2 = 4 * S ^ 2 := by ring
      linarith only [hSq, h1, h2]
    exact lt_of_mul_lt_mul_left h3 (by positivity)


end Minimality.LeafB.JGKCore
