module

public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeightInequality

/-!
# Three more inequalities between the letters of `ScalarNumbers`

The first and the second condition of the test (`PositiveSecondHeight.Side`), and the case `w < B`.
-/

@[expose] public section

namespace PositiveSecondHeightInequality

/-- `w < B` and `n < 1` leave no room for `s < K B`: three inequalities without a common solution. -/
private theorem no_small_s {B w V U K : ℝ} (hB : 0 < B) (hV : 0 < V) (hVw : V ≤ w) (hwB : w < B) (hUw : U ≤ w)
    (hK : 0 < K) (hK1 : K < 1) (L : B + w < K * (1 + 2 * B + w))
    (P : K * ((B + V) * (1 + K * B) + B * (1 - K) * (1 + B + V)) < U * (1 + K * B))
    (Q : (1 - K) * (1 + B + V) * K < V * (K + U)) : False := by
  have hw : 0 < w := lt_of_lt_of_le hV hVw
  nlinarith [mul_pos hK hB, mul_pos hV hK, mul_pos (mul_pos hK hB) (sub_pos.2 hK1), mul_pos hV (sub_pos.2 hwB),
    mul_pos hK (sub_pos.2 hK1), mul_pos hB (sub_pos.2 hK1)]

/-- The first condition: `B² < Z ((1 + B) P - B)`. -/
private theorem side_one {B K w x s e X : ℝ} (hB : 0 < B) (hK : 0 < K) (hw : K * B < w) (hx : B ≤ x) (hx0 : x * (B + w) < s * (1 + 2 * B + w))
    (he0 : 0 < e) (he1 : e < 1) (hX : K * e + s ≤ K * X) : B ^ 2 * e < s * (1 + B) * X := by
  have hw0 : 0 < w := lt_trans (mul_pos hK hB) hw
  have hH : 0 < 1 + 2 * B + w := by linarith
  have h1 : B * (B + w) < s * (1 + 2 * B + w) := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by linarith)) hx0
  have hs : 0 < s := pos_of_mul_pos_left (lt_trans (mul_pos hB (by linarith)) h1) hH.le
  -- the key polynomial inequality
  have h2 : B * K * (1 + 2 * B + w) ^ 2 < (1 + B) * (B + w) * (K * (1 + 2 * B + w) + B * (B + w)) := by
    have key : K * (1 + 2 * B + w) * (B ^ 2 - w) < B * (1 + B) * (B + w) ^ 2 := by
      rcases le_or_gt (B ^ 2) w with h | h
      · have : K * (1 + 2 * B + w) * (B ^ 2 - w) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le hH.le) (by linarith)
        have : 0 < B * (1 + B) * (B + w) ^ 2 := by positivity
        linarith
      · have h3 : w * (1 + 2 * B + w) < (1 + B) * (B + w) ^ 2 := by
          nlinarith [mul_pos hB hw0, mul_pos (mul_pos hB hB) hB, mul_pos (mul_pos hB hB) hw0, mul_pos (mul_pos hB hw0) hw0]
        have h4 : (K * B) * ((1 + 2 * B + w) * (B ^ 2 - w)) < w * ((1 + 2 * B + w) * (B ^ 2 - w)) :=
          mul_lt_mul_of_pos_right hw (mul_pos hH (by linarith))
        have h5 : w * ((1 + 2 * B + w) * (B ^ 2 - w)) ≤ (w * (1 + 2 * B + w)) * B ^ 2 := by
          have : 0 ≤ w * (1 + 2 * B + w) * w := by positivity
          linarith
        have h6 := mul_lt_mul_of_pos_right h3 (show 0 < B ^ 2 by positivity)
        have h7 : B * (K * (1 + 2 * B + w) * (B ^ 2 - w)) < B * (B * (1 + B) * (B + w) ^ 2) := by linarith
        exact lt_of_mul_lt_mul_left h7 hB.le
    linarith
  -- with `s₀ = B (B + w) / (1 + 2 B + w) < s`
  obtain ⟨z, hz⟩ : ∃ z, z * (1 + 2 * B + w) = B * (B + w) := ⟨_, div_mul_cancel₀ _ hH.ne'⟩
  have z0 : 0 < z := pos_of_mul_pos_left (hz ▸ mul_pos hB (by linarith)) hH.le
  have zs : z < s := lt_of_mul_lt_mul_right (hz ▸ h1) hH.le
  have h8 : B ^ 2 * K < z * (1 + B) * (K + z) := by
    have e1 : z * (1 + B) * (K + z) * (1 + 2 * B + w) ^ 2 = B * ((1 + B) * (B + w) * (K * (1 + 2 * B + w) + B * (B + w))) := by
      linear_combination ((1 + B) * (K * (1 + 2 * B + w) + z * (1 + 2 * B + w) + B * (B + w))) * hz
    have h9 := mul_lt_mul_of_pos_left h2 hB
    exact lt_of_mul_lt_mul_right (show B ^ 2 * K * (1 + 2 * B + w) ^ 2 < z * (1 + B) * (K + z) * (1 + 2 * B + w) ^ 2 by
      rw [e1]; linarith) (sq_nonneg _)
  have h10 : z * (1 + B) * (K * e + z) < s * (1 + B) * (K * X) := by
    have a1 : z * (1 + B) < s * (1 + B) := mul_lt_mul_of_pos_right zs (by linarith)
    exact mul_lt_mul a1 (by linarith) (add_pos (mul_pos hK he0) z0) (mul_nonneg hs.le (by linarith))
  have h11 : (B ^ 2 * K) * e ≤ z * (1 + B) * (K * e + z) := by
    have a1 := mul_le_mul_of_nonneg_right h8.le he0.le
    have a2 : 0 ≤ z * (1 + B) * z * (1 - e) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h12 : K * (B ^ 2 * e) < K * (s * (1 + B) * X) := by linarith
  exact lt_of_mul_lt_mul_left h12 hK.le

/-- The second condition for `n < 1`, multiplied by `s + e`: `N₁ > 0`. -/
private theorem side_two {B K t n s e w X : ℝ} (hB : 0 < B) (hK : 0 < K) (ht : 0 < t) (hn : 0 < n)
    (he : e = 1 - n) (he0 : 0 < e) (hs : 0 < s) (hnw : n < w) (hw : K * B < w) (hsK : w < B → K * B ≤ s)
    (hX : K * e + s ≤ K * X) (hX1 : B ≤ 1 → (n + t) + K * (e - B) ≤ K * X)
    (hX2 : 1 < B → (n + t) + K * ((B - 2) * n) ≤ K * X) :
    0 < (n + t) * ((w - B) * e + (w - 1) * s) + (1 + t) * s * X + 2 * B * e * s := by
  have X0 : e < X := by
    have : K * e < K * X := by linarith
    exact lt_of_mul_lt_mul_left this hK.le
  have nt : 0 < n + t := by linarith
  rcases le_or_gt B w with big | small
  · have h1 : (n + t) * (1 - w) < (1 + t) * X := by
      rcases le_or_gt 1 w with h | h
      · have : (n + t) * (1 - w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos nt.le (by linarith)
        linarith [mul_pos (show 0 < 1 + t by linarith) (lt_trans he0 X0)]
      · exact mul_lt_mul'' (by linarith) (by linarith) nt.le (by linarith)
    have h2 := mul_lt_mul_of_pos_left h1 hs
    have h3 : 0 ≤ (n + t) * ((w - B) * e) := mul_nonneg nt.le (mul_nonneg (by linarith) he0.le)
    have h4 : 0 ≤ 2 * B * e * s := by positivity
    linarith
  · have sK := hsK small
    have h1 : K * ((B - w) * e) ≤ (1 - K) * s * e := by
      have a1 : K * (B - w) ≤ (1 - K) * (K * B) := by
        have := mul_le_mul_of_nonneg_left hw.le hK.le
        linarith
      have a2 := mul_le_mul_of_nonneg_left sK (show 0 ≤ 1 - K by
        have : K * B < B := lt_trans hw small
        have : K < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hB.le
        linarith)
      have := mul_le_mul_of_nonneg_right (a1.trans a2) he0.le
      linarith
    have h2 : (n + t) * e < K * ((1 + t) * X + 2 * B * e) := by
      have tX : 0 < K * t * X := mul_pos (mul_pos hK ht) (lt_trans he0 X0)
      have hKB : 0 < K * B := mul_pos hK hB
      have nn : K * (n * n) ≤ n * n := by
        have : K < 1 := lt_of_mul_lt_mul_right (by rw [one_mul]; exact lt_trans hw small) hB.le
        exact mul_le_of_le_one_left (mul_nonneg hn.le hn.le) this.le
      have n1 : n < 1 := by linarith
      rcases le_or_gt B 1 with b1 | b1
      · have a := hX1 b1
        have q : 0 ≤ (1 - n) * (1 + 2 * B) - B + n * n := by
          rcases le_or_gt B (1 / 2) with h | h
          · nlinarith [sq_nonneg (n - (B + 1 / 2))]
          · nlinarith [mul_nonneg (sub_nonneg.2 n1.le) (show 0 ≤ 2 * B - n by linarith)]
        have q' : 0 ≤ K * (e * (1 + 2 * B) - B) + n * (n + t) := by
          have q1 := mul_nonneg hK.le q
          have := mul_nonneg hn.le ht.le
          rw [he]; linarith
        have : (n + t) * e = (n + t) - n * (n + t) := by rw [he]; ring
        linarith
      · have a := hX2 b1
        have q : 0 ≤ (B - 2) * n + 2 * B * e + n * n := by
          have := mul_nonneg (show 0 ≤ 2 - n by linarith) (show 0 ≤ B - n by linarith)
          rw [he]; nlinarith
        have q' : 0 ≤ K * ((B - 2) * n + 2 * B * e) + n * (n + t) := by
          have q1 := mul_nonneg hK.le q
          have := mul_nonneg hn.le ht.le
          linarith
        have : (n + t) * e = (n + t) - n * (n + t) := by rw [he]; ring
        linarith
    have h3 : K * ((n + t) * ((B - w) * e + (1 - w) * s)) < K * ((1 + t) * s * X + 2 * B * e * s) := by
      have a1 := mul_le_mul_of_nonneg_left h1 nt.le
      have a2 := mul_lt_mul_of_pos_left h2 hs
      have a3 : 0 ≤ (n + t) * s * K * (w - n) := by
        have : 0 ≤ w - n := by linarith
        positivity
      have a4 : (n + t) * s * (1 - K) * e + (n + t) * s * K * (1 - n) = s * ((n + t) * e) := by rw [he]; ring
      linarith
    have h4 := lt_of_mul_lt_mul_left h3 hK.le
    linarith

private lemma K_lt_one' {A B K l V U p t c Y : ℝ}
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

/-- The two conditions for the nine numbers, at `Z = min 1 (s / (1 + t - d₀))`. -/
theorem ScalarNumbers.sides {A B K l V U j n C : ℝ} (h : ScalarNumbers A B K l V U j n C) :
    let t := A - K
    let d0 := (1 + B) * (l * (A + U) / (1 + j)) - B + t
    let s := n + B - (1 + B) * (l * (A + U) / (1 + j))
    let P := C * (n + t) / K + C - n
    let Z := min 1 (s / (1 + t - d0))
    0 < Z ∧ 0 < Z * ((1 + B) * P - B) - B ^ 2 ∧
      0 < (n + t) * (n + V - Z) + (1 + t) * Z * (P - B) + B * (1 - Z) * (s - d0) := by
  intro t d0 s P Z
  obtain ⟨hA, hB, hK, hl, hV, hU, hj, hn, hC, ht, hdel, hh1, hs, hd0, h2, h3, h4, h5a, h5b, h5c, h6, h7, h8⟩ := h
  obtain ⟨Y, hY⟩ : ∃ Y, Y = l * (A + U) := ⟨_, rfl⟩
  obtain ⟨hh, hhd⟩ : ∃ hh, hh = l * (A + U) / (1 + j) := ⟨_, rfl⟩
  have hhY : hh * (1 + j) = Y := by rw [hhd, hY]; exact div_mul_cancel₀ _ (by linarith : (1:ℝ) + j ≠ 0)
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + B) * hh := ⟨_, rfl⟩
  rw [← hY] at h4 h5b h6
  rw [← hhd] at hh1 hs hd0
  have ed0 : d0 = c - B + t := by rw [hc, hhd]
  have es : s = n + B - c := by rw [hc, hhd]
  have hs' : 0 < s := by rw [es, hc]; exact hs
  have hd0' : B * K < c - B + t := by rw [hc]; exact hd0
  have ht0 : 0 < t := ht
  have htA : t = A - K := rfl
  have h8' : A * l * (P - B + V) < (n + B) * V := h8
  have hY0 : 0 < Y := by rw [hY]; exact mul_pos hl (add_pos hA hU)
  have hh0 : 0 < hh := pos_of_mul_pos_left (lt_of_lt_of_eq hY0 hhY.symm) (by linarith)
  have c0 : 0 < c := by rw [hc]; exact mul_pos (by linarith) hh0
  have c1 : c < 1 + B := by
    have := mul_lt_mul_of_pos_left hh1 (show 0 < 1 + B by linarith)
    rw [hc]; linarith
  have cV : c * (1 + B + V) < Y * (1 + B - c) := by
    have e2 : Y * (1 + B - c) - c * (1 + B + V) = (1 + B) * hh * (j - (B + V + Y)) := by
      rw [hc, ← hhY]; ring
    have := mul_pos (mul_pos (show 0 < 1 + B by linarith) hh0) (sub_pos.2 h4)
    linarith
  have hU1 : U < 1 := by
    have h1 : U * (C + l) < 1 * (C + l) := by
      have := mul_pos hA hl
      linarith
    exact lt_of_mul_lt_mul_right h1 (by linarith)
  have hUA : A * (B + V + Y) < U := lt_trans (mul_lt_mul_of_pos_left h4 hA) h2
  have hKA : K < A := by linarith
  have hUKB : K * B < n + V := by
    have a1 : K * B ≤ A * B := mul_le_mul_of_nonneg_right hKA.le hB.le
    have a2 : A * B ≤ A * (B + V + Y) := mul_le_mul_of_nonneg_left (by linarith) hA.le
    linarith
  have K1 : K < 1 := by
    refine K_lt_one' (p := K * l / (1 + l)) hB hK hl hV hU1 htA ht0 (div_mul_cancel₀ _ (by linarith : (1:ℝ) + l ≠ 0)) hY hdel ?_ c1 cV
    have : B * K = K * B := mul_comm _ _
    have p0 : 0 < K * l / (1 + l) := div_pos (mul_pos hK hl) (by linarith)
    have d1 : B * K + B - t < c := by linarith
    have : t + K * l / (1 + l) < B := hdel
    linarith
  have hPK : K * (P - B) = C * (n + t) + K * (C - n - B) := by
    change K * (C * (n + t) / K + C - n - B) = _
    field_simp; ring
  have nt : s + B * K < n + t := by rw [es]; linarith
  have hnt0 : 0 < n + t := by linarith
  have hCnt : n + t ≤ C * (n + t) := le_mul_of_one_le_left hnt0.le hC
  have hKX : K * (1 - n) + s ≤ K * (P - B) := by
    have h1 := mul_le_mul_of_nonneg_left nt.le (show 0 ≤ C by linarith)
    have h2 : s ≤ C * s := le_mul_of_one_le_left hs'.le hC
    have h3 : 0 ≤ (C - 1) * (1 + B) * K := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hK.le
    rw [hPK]; linarith
  have hsd : 1 + t - d0 = s + (1 - n) := by rw [ed0, es]; ring
  have hden : 0 < 1 + t - d0 := by rw [ed0]; linarith
  have Z0 : 0 < Z := lt_min one_pos (div_pos hs' hden)
  refine ⟨Z0, ?_⟩
  by_cases n1 : 1 ≤ n
  · have hZ : Z = 1 := by
      refine min_eq_left ?_
      rw [le_div_iff₀ hden]; linarith
    have X0 : 0 < P - B := by
      have h1 : 0 < K * (P - B) := by
        rw [hPK]
        have a1 := mul_le_mul_of_nonneg_left h5c (show 0 ≤ C - K by linarith)
        have a2 : 0 < C * t := mul_pos (by linarith) ht0
        have a3 : 0 ≤ K * (C - 1) := mul_nonneg hK.le (by linarith)
        have a4 : 0 < K * (B + 1) := mul_pos hK (by linarith)
        have a5 : 0 ≤ (1 - K) * (B * K) := mul_nonneg (by linarith) (by positivity)
        have a6 : 0 < n * (C - K) := mul_pos hn (by linarith)
        have a7 : K * B < C := by
          have : K * B < n + V := hUKB
          have a8 : U + Y ≤ C := by
            have h9 : U * C ≤ 1 * C := mul_le_mul_of_nonneg_right hU1.le (by linarith)
            have h10 : U * C + Y ≤ C := by rw [hY]; linarith
            have h11 : U * 1 ≤ U * C := mul_le_mul_of_nonneg_left hC hU.le
            linarith
          have a9 : K * B ≤ A * B := mul_le_mul_of_nonneg_right hKA.le hB.le
          have a10 : A * B ≤ A * (B + V + Y) := mul_le_mul_of_nonneg_left (by linarith) hA.le
          linarith
        have a12 : 1 * (C - K) ≤ n * (C - K) := mul_le_mul_of_nonneg_right n1 (by linarith)
        have a13 : K * B * 1 ≤ C := by rw [mul_one]; exact a7.le
        have a14 : 0 ≤ K * (C - 1) := a3
        -- `K (P - B) = C t + n (C - K) + K (C - B)`
        have a15 : K * B < C := a7
        have a16 : (K * B) * (1 - K) ≤ C * (1 - K) := mul_le_mul_of_nonneg_right a7.le (by linarith)
        linarith
      exact pos_of_mul_pos_right h1 hK.le
    rw [hZ]
    have e : (1:ℝ) * ((1 + B) * P - B) - B ^ 2 = (1 + B) * (P - B) := by ring
    refine ⟨by rw [e]; exact mul_pos (by linarith) X0, ?_⟩
    have h1 : 0 ≤ (n + t) * (n + V - 1) := mul_nonneg hnt0.le (by linarith)
    have h2 : 0 < (1 + t) * 1 * (P - B) := by rw [mul_one]; exact mul_pos (by linarith) X0
    rw [sub_self, mul_zero, zero_mul]; linarith
  · have n1' : n < 1 := not_le.1 n1
    obtain ⟨e, he⟩ : ∃ e, e = 1 - n := ⟨_, rfl⟩
    have e0 : 0 < e := by rw [he]; linarith
    have hse : 0 < s + e := by linarith
    have hZ : Z = s / (s + e) := by
      change min 1 (s / (1 + t - d0)) = _
      rw [hsd, ← he]; refine min_eq_right ?_
      rw [div_le_one hse]; linarith
    have esum : e + s = 1 + B - c := by rw [he, es]; ring
    have hx0 : (n + B) * (B + (n + V)) < s * (1 + 2 * B + (n + V)) := by
      have h1 : Y * (1 + B - c) ≤ (n + B) * (1 + B - c) := mul_le_mul_of_nonneg_right h6 (by linarith)
      have h2 := lt_of_lt_of_le cV h1
      rw [es]; linarith
    rw [← he] at hKX
    have s1 := side_one (e := e) hB hK hUKB (show B ≤ n + B by linarith) hx0 e0 (by rw [he]; linarith) hKX
    have hsK : n + V < B → K * B ≤ s := by
      intro wB
      by_contra hc'
      have small : s < K * B := not_le.1 hc'
      have x0 : 0 < n + B := by linarith
      have KBx : K * B ≤ K * (n + B) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      have cx : (n + B) * (1 - K) ≤ c := by
        rw [es] at small; linarith
      have cB : B * (1 - K) ≤ c :=
        le_trans (mul_le_mul_of_nonneg_right (show B ≤ n + B by linarith) (by linarith)) cx
      have L : B + (n + V) < K * (1 + 2 * B + (n + V)) := by
        have h1 : B * (B + (n + V)) ≤ (n + B) * (B + (n + V)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 := mul_lt_mul_of_pos_right small (show 0 < 1 + 2 * B + (n + V) by linarith)
        have h3 : B * (B + (n + V)) < B * (K * (1 + 2 * B + (n + V))) := by linarith
        exact lt_of_mul_lt_mul_left h3 hB.le
      have P1 : K * ((B + V) * (1 + K * B) + B * (1 - K) * (1 + B + V)) < U * (1 + K * B) := by
        have h1 : B * (1 - K) * (1 + B + V) ≤ c * (1 + B + V) := mul_le_mul_of_nonneg_right cB (by linarith)
        have h2 : Y * (1 + B - c) ≤ Y * (1 + K * B) := mul_le_mul_of_nonneg_left (by linarith) hY0.le
        have h3 : B * (1 - K) * (1 + B + V) < Y * (1 + K * B) := lt_of_le_of_lt h1 (lt_of_lt_of_le cV h2)
        have h4 : K * (B + V + Y) < U :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKA.le (by linarith)) hUA
        have KB0 : 0 < 1 + K * B := by have := mul_pos hK hB; linarith
        have h5 := mul_lt_mul_of_pos_right h4 KB0
        have h6' := mul_lt_mul_of_pos_left h3 hK
        linarith
      have Q1 : (1 - K) * (1 + B + V) * K < V * (K + U) := by
        obtain ⟨D, hD⟩ : ∃ D, D = s + K * (e + V) := ⟨_, rfl⟩
        have D0 : 0 < D := by rw [hD]; have := mul_pos hK (add_pos e0 hV); linarith
        have DX : D ≤ K * (P - B + V) := by rw [hD]; linarith
        have h1 : A * l * D < (n + B) * V * K := by
          have a1 := mul_le_mul_of_nonneg_left DX (mul_pos hA hl).le
          have a2 := mul_lt_mul_of_pos_right h8' hK
          linarith
        have h2 : l * D < (n + B) * V := by
          have a1 : (n + B) * V * K ≤ (n + B) * V * A := mul_le_mul_of_nonneg_left hKA.le (mul_pos x0 hV).le
          have a2 : A * (l * D) < A * ((n + B) * V) := by linarith
          exact lt_of_mul_lt_mul_left a2 hA.le
        have h3 : Y * D < (n + B) * V * (K + U) := by
          have a1 := mul_lt_mul_of_pos_left h2 hU
          rw [hY]; linarith
        have h4 : c * (1 + B + V) * D < (n + B) * V * (K + U) * (e + s) := by
          have a1 := mul_lt_mul_of_pos_right cV D0
          have a2 := mul_lt_mul_of_pos_right h3 (show 0 < e + s by linarith)
          rw [← esum] at a1
          linarith
        have h5 : K * (e + s) ≤ D := by
          have : K * s ≤ s := mul_le_of_le_one_left hs'.le K1.le
          have := mul_pos hK hV
          rw [hD]; linarith
        have h6' : (n + B) * (1 - K) * (1 + B + V) * (K * (e + s)) ≤ c * (1 + B + V) * D :=
          mul_le_mul (mul_le_mul_of_nonneg_right cx (by linarith)) h5 (mul_pos hK (by linarith)).le
            (mul_nonneg c0.le (by linarith))
        have h7 : ((n + B) * (e + s)) * ((1 - K) * (1 + B + V) * K) < ((n + B) * (e + s)) * (V * (K + U)) := by
          linarith
        exact lt_of_mul_lt_mul_left h7 (mul_pos x0 (by linarith)).le
      exact no_small_s hB hV (by linarith) wB h7 hK K1 L P1 Q1
    have hX1 : B ≤ 1 → (n + t) + K * (e - B) ≤ K * (P - B) := by
      intro _
      have h1 : 0 ≤ (C - 1) * (n + t + K) := mul_nonneg (by linarith) (by linarith)
      rw [hPK, he]; linarith
    have hX2 : 1 < B → (n + t) + K * ((B - 2) * n) ≤ K * (P - B) := by
      intro b1
      have C1 : B + K * B < C := by
        have a1 : A * 1 < A * B := mul_lt_mul_of_pos_left b1 hA
        have a2 : A * B ≤ A * (B + V + Y) := mul_le_mul_of_nonneg_left (by linarith) hA.le
        have cY : c < Y := by
          have a3 : c * (1 + B - c) ≤ c * (1 + B + V) := mul_le_mul_of_nonneg_left (by linarith) c0.le
          exact lt_of_mul_lt_mul_right (lt_of_le_of_lt a3 cV) (by linarith)
        have a4 : U + Y ≤ C := by
          have h9 : U * C ≤ 1 * C := mul_le_mul_of_nonneg_right hU1.le (by linarith)
          have h10 : U * C + Y ≤ C := by rw [hY]; linarith
          have h11 : U * 1 ≤ U * C := mul_le_mul_of_nonneg_left hC hU.le
          linarith
        have : B * K = K * B := mul_comm _ _
        linarith
      have h1 : (B - 1) * n ≤ (C - 1) * (n + t) := by
        have a0 : 0 ≤ K * B := by positivity
        exact mul_le_mul (by linarith) (by linarith) hn.le (by linarith)
      have h2 : K * (K * B - n) ≤ K * (C - n - B) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      have h3 : 0 ≤ (1 - K) * ((B - 1) * n) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hn.le)
      have h4 : 0 ≤ K * (K * B) := by positivity
      rw [hPK]; linarith
    have s2 := side_two (e := e) (s := s) (w := n + V) (X := P - B) hB hK ht0 hn he e0 hs'
      (by linarith) hUKB hsK hKX hX1 hX2
    have X0 : 0 < P - B := by
      have h1 : 0 < K * (P - B) := by have := mul_pos hK e0; linarith
      exact pos_of_mul_pos_right h1 hK.le
    have ee : s / (s + e) * ((1 + B) * P - B) - B ^ 2 = (s * (1 + B) * (P - B) - B ^ 2 * e) / (s + e) := by
      field_simp; ring
    have esd : s - d0 = 2 * s - (n + t) := by rw [ed0, es]; ring
    have en : (n + t) * (n + V - s / (s + e)) + (1 + t) * (s / (s + e)) * (P - B) + B * (1 - s / (s + e)) * (s - d0)
        = ((n + t) * ((n + V - B) * e + (n + V - 1) * s) + (1 + t) * s * (P - B) + 2 * B * e * s) / (s + e) := by
      rw [esd]; field_simp; ring
    rw [hZ]
    exact ⟨by rw [ee]; exact div_pos (by linarith) hse, by rw [en]; exact div_pos s2 hse⟩

/-- The hypotheses of `side_one` and `side_two` are satisfiable (`B = K = t = 1/2`, `w = 1`, `n = 1/2`, `s = 1`). -/
example : ∃ B K t n s e w x X : ℝ, 0 < B ∧ 0 < K ∧ 0 < t ∧ 0 < n ∧ e = 1 - n ∧ 0 < e ∧ e < 1 ∧ 0 < s ∧ n < w ∧ K * B < w ∧ (w < B → K * B ≤ s) ∧
    B ≤ x ∧ x * (B + w) < s * (1 + 2 * B + w) ∧ K * e + s ≤ K * X ∧ (B ≤ 1 → (n + t) + K * (e - B) ≤ K * X) ∧
    (1 < B → (n + t) + K * ((B - 2) * n) ≤ K * X) :=
  ⟨1/2, 1/2, 1/2, 1/2, 1, 1/2, 1, 1, 10, by norm_num⟩

end PositiveSecondHeightInequality
