module

public import MinimalityExtra.OneWrongSign.SecondAlternativeCertificate

/-!
# The second alternative (`σ ≤ α ν` and `wq`) implies `0 < F.V`

`small` is the polynomial inequality in the letters `p, q, r, t, L, n, H`; `target_pos` is the reduction.
Steps of the reduction, with `b = M + w - u`, `t = s / M`, `n = NN / (S + NN)`, `a = q - t`:
1. If `b ≤ 0`, then `RQ` and `aRQ` force `s = w = 0`, `u = M`, `H = 0`, and the target is at least `q`.
2. If `b > 0`, then `PQ` gives `p < M`, `B0` gives `0 < α` and `D < L`, and `sD` gives `α ≤ a / (1 - t)`.
3. `X`, `wq` and `σ ≤ α ν` give `n ≤ p`, `n ≤ q`, `n ≤ L` and the bound for `H`.
4. `RP` removes `C`; the target increases if `α` is replaced by `a / (1 - t)` and `u` by `0`.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.Alt2

/-- The numerator of the small lemma: `p L (1 - n) (1 - t) G`. -/
noncomputable def num (p q r t L n H : ℝ) : ℝ :=
  p * L * (1 - n) * (1 - q) * (L - r - q) + p * r * (1 - q) * (1 - L) * (L - n * t)
    + q * p * L * (1 - n) * (1 - t) - p * (q - t) * (q + H) * (1 - L) * (L - n * t)
    - (1 - t) * L * (1 - n) * (H * (1 - L - p) + (1 - r) * t * (1 - L))
    - (1 - t) * r * n * (1 - L) * (L - t)

/-- The small lemma, with a quantitative lower bound. -/
theorem small {p q r t L n H : ℝ} (hn : 0 ≤ n) (hnp : n ≤ p) (hnq : n ≤ q) (hnL : n ≤ L)
    (hpM : p ≤ 1 - L) (ht : 0 ≤ t) (htq : t ≤ q) (hH : 0 ≤ H) (htr : t + H ≤ r) (hZ : p + q + r ≤ 1)
    (hDL : r - H ≤ L)
    (hB : r * (1 - L - p) * (1 - t) ≤ p * (q - t) * (L - (r - H)))
    (hQ : 0 ≤ (L - r - q) * L * (1 - n) + r * (1 - L) * (L - n * t))
    (h5 : H * (1 - t - n * (1 - q)) ≤ (p - n) * (r * (1 - t) + (q - t) * (1 - r))) :
    p * (q - t) * (1 - L - p) ^ 2 * L ≤ 4 * num p q r t L n H := by
  have h := Small.main (n := n) (P := p - n) (t := t) (e := r - H - t) (H := H) (a := q - t)
    (m := 1 - L - p) (p := p) (M := 1 - L) (L := L) (r := r) (q := q) hn (by linarith) ht (by linarith)
    hH (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [show t + (r - H - t) = r - H by ring]; linarith)
    hQ (by linarith)
  unfold num
  linarith

/-- Step 1: `b ≤ 0` is the degenerate case. -/
theorem degenerate {p q r D H M C s u w : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H) (hDH : D + H = r) (hC : 0 < C) (hs : 0 ≤ s)
    (hsM : s < M) (hw : 0 ≤ w)
    (RQ : r * C ≤ (1 - r) * (M - s + w) - p * (M + w - u) - r * w)
    (hX : (M - s + w) * ((1 - D) * u + D * w) ≤ (D * M - s) * (C + w)) (hb : M + w - u ≤ 0) :
    s = 0 ∧ w = 0 ∧ u = M ∧ H = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, u = M + w + j := ⟨u - M - w, by ring⟩
  have hj : 0 ≤ j := by linarith
  have hBp : 0 < M - s := by linarith
  have hBw : 0 < M - s + w := by linarith
  have hD1 : 0 < 1 - D := by linarith
  have hu : 0 ≤ (1 - D) * (M + w + j) + D * w :=
    add_nonneg (mul_nonneg hD1.le (by linarith)) (mul_nonneg hD hw)
  have hCw : 0 < C + w := by linarith
  have hE : 0 ≤ D * M - s := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.mp h) hCw
    have := mul_nonneg hBw.le hu
    linarith
  have h1 : r * (C + w) ≤ (1 - r) * (M - s + w) + p * j := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hE
  have h3 := mul_le_mul_of_nonneg_left hX hr.le
  -- the sum of nonnegative terms that has to vanish
  have k1 : 0 ≤ (M - s) * (M - s + w) * H := by positivity
  have k2 : 0 ≤ (r - D * r + (1 - D) * (1 - r)) * s * (M - s + w) := by
    have : 0 ≤ r - D * r := by nlinarith
    have : 0 ≤ (1 - D) * (1 - r) := mul_nonneg hD1.le (by linarith)
    positivity
  have k3 : 0 ≤ r * w * (M - s + w) := by positivity
  have hpD : 0 < r * (1 - D) - p * D := by nlinarith [mul_pos hr hq, mul_nonneg hp.le hH, mul_nonneg hr.le hH]
  have k4 : 0 ≤ (r * (1 - D) - p * D) * (M - s) * j := by positivity
  have k5 : 0 ≤ (r * (1 - D) * w + p * (1 - D) * s) * j := by positivity
  have key : (M - s) * (M - s + w) * H + (r - D * r + (1 - D) * (1 - r)) * s * (M - s + w)
      + r * w * (M - s + w) + (r * (1 - D) - p * D) * (M - s) * j
      + (r * (1 - D) * w + p * (1 - D) * s) * j ≤ 0 := by
    subst hDH
    linarith
  have z1 : (M - s) * (M - s + w) * H = 0 := by linarith
  have z2 : (r - D * r + (1 - D) * (1 - r)) * s * (M - s + w) = 0 := by linarith
  have z3 : r * w * (M - s + w) = 0 := by linarith
  have z4 : (r * (1 - D) - p * D) * (M - s) * j = 0 := by linarith
  have hc : 0 < r - D * r + (1 - D) * (1 - r) := by nlinarith [mul_pos hr hD1, mul_pos hD1 (show 0 < 1 - r by linarith)]
  have w0 : w = 0 := by simpa [hr.ne', hBw.ne'] using z3
  have s0 : s = 0 := by simpa [hc.ne', hBw.ne'] using z2
  have H0 : H = 0 := by simpa [hBp.ne', hBw.ne'] using z1
  have j0 : j = 0 := by simpa [hpD.ne', hBp.ne'] using z4
  exact ⟨s0, w0, by rw [w0, j0]; ring, H0⟩

/-- The second alternative.  The hypotheses are rows of the solid; `ang : σ w ≤ u` is not used. -/
theorem target_pos {p q r D H α ν σ L M C s u w : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H) (hDH : D + H = r) (hα : 0 ≤ α)
    (hν : 0 ≤ ν) (hσ : 0 ≤ σ) (eH : H = (1 - D) * σ + r * ν)
    (hL : 0 < L) (hM : 0 < M) (hLM : L + M = 1) (hC : 0 < C) (hs : 0 ≤ s) (hsM : s < M)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (QP : q ≤ (1 - r) * L + r * (w - u))
    (PQ : (1 - r) * L + r * (w - u) ≤ 1 - p - r)
    (RP : r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u)
    (RQ : r * C ≤ (1 - r) * (M - s + w) - p * (M + w - u) - r * w)
    (B0 : r * (M - p) ≤ p * α * (L - D))
    (aRQ : (1 - D) * ((C + w) * s + (M - s + w) * u) ≤ D * ((M - s) * C - w ^ 2))
    (sD : (1 - α) * s ≤ (q - α) * M)
    (X : (1 - p * (1 - σ)) * (M * u + L * w) ≤ (p * (1 - σ) - ν) * (L * M - s))
    (alt : σ ≤ α * ν)
    (wq : (1 - q) * (M * u + L * w) ≤ q * (L * M - s)) :
    0 < (1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
      - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C) := by
  have hX : (M - s + w) * ((1 - D) * u + D * w) ≤ (D * M - s) * (C + w) := by linarith
  have hD1 : 0 < 1 - D := by linarith
  rcases le_or_gt (M + w - u) 0 with hb | hb
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := degenerate hp hq hr hZ hD hH hDH hC hs hsM hw RQ hX hb
    have h1 : α * ((1 - r) * 0 + r * 0 + 0 * u - (1 - D) * u + 0 * 0 + r * C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by
        have : D = r := by linarith
        subst this; linarith)
    have h2 : ((1 - r) * 0 + r * 0 + 0 * u) / p = 0 := by simp
    rw [h2]; linarith
  -- signs
  have hm : 0 < M - p := by
    have := mul_pos hr hb
    have : L = 1 - M := by linarith
    subst this; linarith
  have hαL : 0 < α * (L - D) := by
    have := mul_pos hr hm
    have : 0 < p * (α * (L - D)) := by linarith
    exact (pos_iff_pos_of_mul_pos this).mp hp
  have hα0 : 0 < α := lt_of_le_of_ne hα (by rintro rfl; simp at hαL)
  have hLD : 0 < L - D := (pos_iff_pos_of_mul_pos hαL).mp hα0
  have hsD : s ≤ D * M := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (show D * M - s < 0 by linarith) (show 0 < C + w by linarith)
    have h2 : 0 ≤ (M - s + w) * ((1 - D) * u + D * w) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hD1.le hu) (mul_nonneg hD hw))
    linarith
  -- the ratio `t`
  obtain ⟨t, rfl⟩ : ∃ t, s = t * M := ⟨s / M, by field_simp⟩
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left hs hM
  have htD : t ≤ D := le_of_mul_le_mul_right hsD hM
  have ht1 : 0 < 1 - t := by linarith
  have hαA : α * (1 - t) ≤ q - t := by
    have : (α * (1 - t)) * M ≤ (q - t) * M := by linarith
    exact le_of_mul_le_mul_right this hM
  have ha : 0 < q - t := lt_of_lt_of_le (mul_pos hα0 ht1) hαA
  have hS : 0 < M * (L - t) := mul_pos hM (by linarith)
  have hNN : 0 ≤ M * u + L * w := by positivity
  -- the ratio `n`
  obtain ⟨n, hn⟩ : ∃ n, n * (M * (L - t) + (M * u + L * w)) = M * u + L * w :=
    ⟨(M * u + L * w) / (M * (L - t) + (M * u + L * w)), div_mul_cancel₀ _ (by positivity)⟩
  have hK : 0 < M * (L - t) + (M * u + L * w) := by linarith
  have hn0 : 0 ≤ n := nonneg_of_mul_nonneg_left (by rw [hn]; exact hNN) hK
  have hinc : n ≤ p * (1 - σ) - ν * (1 - n) := by
    refine le_of_mul_le_mul_right ?_ hK
    have : ν * (1 - n) * (M * (L - t) + (M * u + L * w)) = ν * (M * (L - t)) := by
      linear_combination (-ν) * hn
    linarith
  have hnq : n ≤ q := le_of_mul_le_mul_right (by rw [hn]; linarith) hK
  have hn1 : 0 < 1 - n := by linarith
  have hnp : n ≤ p := by
    have := mul_nonneg hν hn1.le
    have := mul_nonneg hp.le hσ
    linarith
  have hn' : (1 - n) * (M * u + L * w) = n * (M * (L - t)) := by linear_combination (-1) * hn
  -- `b` is largest at `u = 0`
  have hbn : (M + w - u) * (L * (1 - n)) = M * (L - n * t) - u * (1 - n) := by
    have : M = 1 - L := by linarith
    subst this; linear_combination hn'
  have hnL : n ≤ L := by
    by_contra h
    have h := not_le.mp h
    have h0 : (M + w - u) * (1 - n) ≤ M := by
      refine le_of_mul_le_mul_right ?_ hL
      have := mul_nonneg hu hn1.le
      have := mul_nonneg hM.le (mul_nonneg hn0 ht)
      linarith
    have h1 := mul_le_mul_of_nonneg_left h0 hr.le
    have h2 : n ≤ L - r + r * (M + w - u) := by
      have : M = 1 - L := by linarith
      subst this; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hn1.le
    have h4 : 0 < (n - L) * (1 - n - r) := mul_pos (by linarith) (by linarith)
    have : M = 1 - L := by linarith
    subst this; linarith
  -- the incidence bound for `H`
  have h5 : H * (1 - t - n * (1 - q)) ≤ (p - n) * (r * (1 - t) + (q - t) * (1 - r)) := by
    have g1 : 0 ≤ (q - t) * ν - (1 - t) * σ := by
      have := mul_le_mul_of_nonneg_left alt ht1.le
      have := mul_le_mul_of_nonneg_right hαA hν
      linarith
    have g2 : 0 ≤ (1 - n) * (1 - D) - p * r := by
      have : (1 - p) * (1 - r) ≤ (1 - n) * (1 - D) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hn1.le
      linarith
    have g3 : 0 ≤ r * (1 - t) + (q - t) * (1 - D) := by positivity
    have g4 : 0 ≤ (p * (1 - σ) - ν * (1 - n) - n) * (r * (1 - t) + (q - t) * (1 - D)) :=
      mul_nonneg (by linarith) g3
    have g5 := mul_nonneg g2 g1
    have eD : D = r - H := by linarith
    have e : (p - n) * (r * (1 - t) + (q - t) * (1 - r)) - H * (1 - t - n * (1 - q))
        = (p * (1 - σ) - ν * (1 - n) - n) * (r * (1 - t) + (q - t) * (1 - D))
          + ((1 - n) * (1 - D) - p * r) * ((q - t) * ν - (1 - t) * σ) := by
      have eH' : H - (1 - D) * σ - r * ν = 0 := by linarith
      have eD' : r - H - D = 0 := by linarith
      linear_combination (-((1 - t) * (1 - n) + p * (q - t))) * eH' - (p - n) * (q - t) * eD'
    linarith
  have hB : r * (1 - L - p) * (1 - t) ≤ p * (q - t) * (L - (r - H)) := by
    have h1 := mul_le_mul_of_nonneg_right B0 ht1.le
    have h2 := mul_le_mul_of_nonneg_right hαA (mul_nonneg hp.le hLD.le)
    have eM : 1 - L = M := by linarith
    have eD : r - H = D := by linarith
    rw [eM, eD]; linarith
  have hQ : 0 ≤ (L - r - q) * L * (1 - n) + r * (1 - L) * (L - n * t) := by
    have h1 : 0 ≤ (L - r + r * (M + w - u) - q) * (L * (1 - n)) := by
      refine mul_nonneg ?_ (by positivity)
      have : M = 1 - L := by linarith
      subst this; linarith
    have h2 : 0 ≤ r * (u * (1 - n)) := by positivity
    have h3 : r * ((M + w - u) * (L * (1 - n))) = r * (M * (L - n * t) - u * (1 - n)) := by rw [hbn]
    have eM : 1 - L = M := by linarith
    rw [eM]; linarith
  have key := small hn0 hnp hnq hnL (by linarith) ht (by linarith) hH (by linarith) hZ (by linarith)
    hB hQ h5
  have hpos : 0 < num p q r t L n H := by
    have : 0 < p * (q - t) * (1 - L - p) ^ 2 * L := by
      have : 0 < 1 - L - p := by linarith
      positivity
    linarith
  -- `f p (1 - t) L (1 - n)` is at least `num` plus a nonnegative multiple of `u`
  set W := (1 - r) * (t * M) + r * w + H * M - (1 - D) * u + H * w + r * C with eW
  set V := (q + H) * (M + w - u) + ((1 - r) * L + r * (w - u) - q) with eV
  have hWV : W ≤ V := by
    have eD : D = r - H := by linarith
    have : M = 1 - L := by linarith
    rw [eW, eV]; subst eD this; linarith
  have hV : 0 ≤ V := add_nonneg (mul_nonneg (by linarith) hb.le) (by linarith)
  have hαW : (1 - t) * (α * W) ≤ (q - t) * V := by
    have h1 := mul_le_mul_of_nonneg_left hWV (mul_nonneg hα ht1.le)
    have h2 := mul_le_mul_of_nonneg_right hαA hV
    linarith
  set Y := (1 - r) * L + r * (w - u) + H with eY
  set N := (1 - r) * (t * M) + r * w + H * M with eN
  have hLn : 0 < L * (1 - n) := mul_pos hL hn1
  have hU : 0 ≤ (1 - n) * u * (r * (1 - t) * M - p * r * (1 - q) + p * (q - t) * (q + H)) := by
    have h1 : p * (1 - q) ≤ M * (1 - t) := mul_le_mul (by linarith) (by linarith) (by linarith) hM.le
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : 0 ≤ p * (q - t) * (q + H) := by positivity
    exact mul_nonneg (by positivity) (by linarith)
  have hid : (p * (1 - t) * Y - (1 - t) * N - p * ((q - t) * V)) * (L * (1 - n))
      = num p q r t L n H
        + (1 - n) * u * (r * (1 - t) * M - p * r * (1 - q) + p * (q - t) * (q + H)) := by
    have eM : M = 1 - L := by linarith
    have hw' : L * (1 - n) * w = n * (M * (L - t)) - (1 - n) * (M * u) := by linear_combination hn'
    rw [eY, eN, eV]; unfold num; subst eM
    linear_combination (p * (1 - t) * r - (1 - t) * r - p * (q - t) * (q + H + r)) * hw'
  have h1 : 0 < p * (1 - t) * Y - (1 - t) * N - p * ((q - t) * V) := by
    refine pos_of_mul_pos_left ?_ hLn.le
    rw [hid]; linarith
  have h2 : 0 < (Y - N / p - α * W) * (p * (1 - t)) := by
    have e : (Y - N / p - α * W) * (p * (1 - t)) = p * (1 - t) * Y - (1 - t) * N - p * ((1 - t) * (α * W)) := by
      field_simp
    have := mul_le_mul_of_nonneg_left hαW hp.le
    rw [e]; linarith
  exact pos_of_mul_pos_left h2 (by positivity)

/-- The hypotheses of `target_pos`, and the unused row `ang`, hold at a point with `H > 0`. -/
example : ∃ p q r D H α ν σ L M C s u w : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r ≤ 1 ∧ 0 ≤ D ∧ 0 < H ∧
    D + H = r ∧ 0 ≤ α ∧ 0 ≤ ν ∧ 0 ≤ σ ∧ H = (1 - D) * σ + r * ν ∧ 0 < L ∧ 0 < M ∧ L + M = 1 ∧ 0 < C ∧
    0 ≤ s ∧ s < M ∧ 0 ≤ u ∧ 0 ≤ w ∧ q ≤ (1 - r) * L + r * (w - u) ∧
    (1 - r) * L + r * (w - u) ≤ 1 - p - r ∧
    r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u ∧
    r * C ≤ (1 - r) * (M - s + w) - p * (M + w - u) - r * w ∧
    r * (M - p) ≤ p * α * (L - D) ∧
    (1 - D) * ((C + w) * s + (M - s + w) * u) ≤ D * ((M - s) * C - w ^ 2) ∧
    (1 - α) * s ≤ (q - α) * M ∧
    (1 - p * (1 - σ)) * (M * u + L * w) ≤ (p * (1 - σ) - ν) * (L * M - s) ∧ σ ≤ α * ν ∧
    (1 - q) * (M * u + L * w) ≤ q * (L * M - s) ∧ σ * w ≤ u := by
  refine ⟨41 / 100, 3 / 10, 1 / 20, 3 / 100, 1 / 50, 21 / 100, 8 / 25, 2 / 485, 11 / 20, 9 / 20, 123 / 50, 1 / 100,
    1 / 4000, 1 / 20, ?_⟩
  norm_num

end MinimalityExtra.WrongSign.Alt2
