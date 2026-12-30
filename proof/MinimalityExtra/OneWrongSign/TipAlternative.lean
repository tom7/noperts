module

public import MinimalityExtra.OneWrongSign.TipElimination
public import MinimalityExtra.OneWrongSign.SixLetterLemma
public import MinimalityExtra.OneWrongSign.SecondAlternative

/-!
# The tip alternative: `0 < F.V`

`F.V` is the number whose sign decides the case of one wrong sign (`RowsImplyPositiveProduct.lean`). `Tip.target_pos` is the tip alternative (`α ν ≤ σ` with the rows `tip` and `corner`). Steps:
1. If `M + w - u ≤ 0`, then `s = w = H = 0`, `u = M` (`Alt2.degenerate`), and the target is at least `q`.
2. Otherwise `p < M`, `0 < α < 1`, `s ≤ D M`. All lengths are divided by `M`.
3. `Tip.core`: If the target is not positive, then six inequalities in `p, α, s / M, D - s / M, H, w / M` hold.
4. `Tip.small`: These inequalities are contradictory.

`target_pos` joins this with `Alt2.target_pos`.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.Tip

/-- The tip alternative.  `corner` is `(q - n) (M / p - 1) ≤ α C` with `n = NN / (S + NN)`, `NN = M u + L w`,
`S = L M - s`, without denominators. -/
theorem target_pos {p q r D H α ν σ L M C s u w : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H) (hDH : D + H = r) (hα : 0 ≤ α)
    (hν : 0 ≤ ν) (hσ : 0 ≤ σ) (eH : H = (1 - D) * σ + r * ν)
    (hM : 0 < M) (hLM : L + M = 1) (hC : 0 < C) (hs : 0 ≤ s) (hsM : s < M)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (QP : q ≤ (1 - r) * L + r * (w - u))
    (PQ : (1 - r) * L + r * (w - u) ≤ 1 - p - r)
    (RP : r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u)
    (RQ : r * C ≤ (1 - r) * (M - s + w) - p * (M + w - u) - r * w)
    (B0 : r * (M - p) ≤ p * α * (L - D))
    (aRQ : (1 - D) * ((C + w) * s + (M - s + w) * u) ≤ D * ((M - s) * C - w ^ 2))
    (sD : (1 - α) * s ≤ (q - α) * M)
    (X : (1 - p * (1 - σ)) * (M * u + L * w) ≤ (p * (1 - σ) - ν) * (L * M - s))
    (ang : σ * w ≤ u)
    (alt : α * ν ≤ σ)
    (tip : (1 - p * (1 - σ)) * (α * (C + w) + u - s) ≤ (1 - ν) * (p * L - s + p * α * u + α * (1 - p) * w))
    (corner : (q * (L * M - s + (M * u + L * w)) - (M * u + L * w)) * (M - p)
      ≤ p * α * C * (L * M - s + (M * u + L * w))) :
    0 < (1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
      - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C) := by
  have hX : (M - s + w) * ((1 - D) * u + D * w) ≤ (D * M - s) * (C + w) := by linarith
  have hD1 : 0 < 1 - D := by linarith
  rcases le_or_gt (M + w - u) 0 with hb | hb
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := Alt2.degenerate hp hq hr hZ hD hH hDH hC hs hsM hw RQ hX hb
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
  have hsD : s ≤ D * M := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (show D * M - s < 0 by linarith) (show 0 < C + w by linarith)
    have h2 : 0 ≤ (M - s + w) * ((1 - D) * u + D * w) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hD1.le hu) (mul_nonneg hD hw))
    linarith
  -- the ratios
  obtain ⟨t, rfl⟩ : ∃ t, s = t * M := ⟨s / M, by field_simp⟩
  obtain ⟨i, rfl⟩ : ∃ i, u = i * M := ⟨u / M, by field_simp⟩
  obtain ⟨j, rfl⟩ : ∃ j, w = j * M := ⟨w / M, by field_simp⟩
  obtain ⟨c, rfl⟩ : ∃ c, C = c * M := ⟨C / M, by field_simp⟩
  obtain ⟨l, hl⟩ : ∃ l, l * M = p := ⟨p / M, by field_simp⟩
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left hs hM
  have hi : 0 ≤ i := nonneg_of_mul_nonneg_left hu hM
  have hj : 0 ≤ j := nonneg_of_mul_nonneg_left hw hM
  have htD : t ≤ D := le_of_mul_le_mul_right hsD hM
  have ht1 : 0 < 1 - t := by linarith
  have hl0 : 0 < l := by
    have : 0 < l * M := by rw [hl]; exact hp
    exact (pos_iff_pos_of_mul_pos this).mpr hM
  have hl1 : l < 1 := by
    have : l * M < 1 * M := by linarith
    exact lt_of_mul_lt_mul_right this hM.le
  have hq0 : α + (1 - α) * t ≤ q := by
    have : (α + (1 - α) * t) * M ≤ q * M := by linarith
    exact le_of_mul_le_mul_right this hM
  have hα1 : α < 1 := by
    have : (1 - α) * (1 - t) ≥ 1 - q := by linarith
    have : 0 < (1 - α) * (1 - t) := by linarith
    linarith [(pos_iff_pos_of_mul_pos this).mpr ht1]
  have hL : l * L = l - p := by
    have : L = 1 - M := by linarith
    rw [this]; linarith
  have hM2 : 0 < l * M := by rw [hl]; exact hp
  by_contra hF
  have hF := not_lt.mp hF
  -- the target in units of `M`
  have hF' : (1 - D) * l - p * (1 - r) + p * r * (j - i) - (H + (1 - r) * t + r * j)
      - α * p * ((H + (1 - r) * t + r * j) - (1 - D) * i + H * j + r * c) ≤ 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos hl0.le hF
    have h2 : l * (((1 - r) * (t * M) + r * (j * M) + H * M) / p) = (1 - r) * t + r * j + H := by
      rw [← hl]; field_simp
    have h3 : l * (α * ((1 - r) * (t * M) + r * (j * M) + H * M - (1 - D) * (i * M) + H * (j * M) + r * (c
      * M)))
        = α * p * ((1 - r) * t + r * j + H - (1 - D) * i + H * j + r * c) := by rw [← hl]; ring
    have h4 : l * ((1 - r) * L + r * (j * M - i * M) + H) = (1 - r) * (l - p) + p * r * (j - i) + l * H := by
      rw [← hL, ← hl]; ring
    have h5 : l * ((1 - r) * L + r * (j * M - i * M) + H - ((1 - r) * (t * M) + r * (j * M) + H * M) / p
        - α * ((1 - r) * (t * M) + r * (j * M) + H * M - (1 - D) * (i * M) + H * (j * M) + r * (c * M)))
        = (1 - r) * (l - p) + p * r * (j - i) + l * H - ((1 - r) * t + r * j + H)
          - α * p * ((1 - r) * t + r * j + H - (1 - D) * i + H * j + r * c) := by
      rw [← h3, ← h2, ← h4]; ring
    rw [h5] at h1
    have : 1 - D = 1 - r + H := by linarith
    rw [this] at h1 ⊢; linarith
  have B0' : r * (1 - l) ≤ α * ((1 - D) * l - p) := by
    refine le_of_mul_le_mul_right ?_ hM
    have e1 : α * ((1 - D) * l - p) * M = p * α * (L - D) := by
      have : ((1 - D) * l - p) * M = p * (L - D) := by
        have : L = 1 - M := by linarith
        rw [this]; linear_combination (1 - D) * hl
      linear_combination α * this
    have e2 : r * (1 - l) * M = r * (M - p) := by linear_combination (-r) * hl
    rw [e1, e2]; exact B0
  have QP' : q * l ≤ (1 - r) * (l - p) + p * r * (j - i) := by
    have := mul_le_mul_of_nonneg_left QP hl0.le
    have e1 : l * ((1 - r) * L + r * (j * M - i * M)) = (1 - r) * (l - p) + p * r * (j - i) := by
      rw [← hL, ← hl]; ring
    rw [e1] at this; linarith
  have PQ' : l ≤ (1 - r) - r * (j - i) := by
    refine le_of_mul_le_mul_right ?_ hM
    have : L = 1 - M := by linarith
    subst this; linarith
  have RP' : p * r * c ≤ (1 - q - r) * (l - p - p * t + p * i) + p * q * (j - t) - p * r * i := by
    have := mul_le_mul_of_nonneg_left RP hl0.le
    have e1 : l * ((1 - q - r) * (L - t * M + i * M) + q * (j * M - t * M) - r * (i * M))
        = (1 - q - r) * (l - p - p * t + p * i) + p * q * (j - t) - p * r * i := by
      have : (1 - q - r) * (l - p - p * t + p * i) = (1 - q - r) * (l * L - l * M * t + l * M * i) := by rw
        [hL, hl]
      rw [this, ← hl]; ring
    have e2 : l * (r * (c * M)) = p * r * c := by rw [← hl]; ring
    rw [e1, e2] at this; exact this
  have aRQ' : (1 - t + j) * ((1 - D) * i + D * j) ≤ (D - t) * (c + j) := by
    refine le_of_mul_le_mul_right (a := M * M) ?_ (mul_pos hM hM)
    linarith
  have eS : l * (L * M - t * M) = M * ((1 - t) * l - p) := by linear_combination M * hL
  have eN : l * (M * (i * M) + L * (j * M)) = M * (p * i + (l - p) * j) := by
    linear_combination (M * i) * hl + (M * j) * hL
  have X' : (1 - p * (1 - σ)) * (p * i + (l - p) * j) ≤ (p * (1 - σ) - ν) * ((1 - t) * l - p) := by
    refine le_of_mul_le_mul_left ?_ hM
    have h1 := mul_le_mul_of_nonneg_left X hl0.le
    have e1 : l * ((1 - p * (1 - σ)) * (M * (i * M) + L * (j * M)))
        = (1 - p * (1 - σ)) * (M * (p * i + (l - p) * j)) := by rw [← eN]; ring
    have e2 : l * ((p * (1 - σ) - ν) * (L * M - t * M)) = (p * (1 - σ) - ν) * (M * ((1 - t) * l - p)) := by
      rw [← eS]; ring
    rw [e1, e2] at h1; linarith
  have ang' : σ * j ≤ i := by
    refine le_of_mul_le_mul_right ?_ hM
    linarith
  have tip' : (1 - p * (1 - σ)) * (α * (c + j) + i - t)
      ≤ (1 - ν) * (l - p - t + p * α * i + α * (1 - p) * j) := by
    refine le_of_mul_le_mul_right ?_ hM
    have e1 : (1 - ν) * (p * L - t * M + p * α * (i * M) + α * (1 - p) * (j * M))
        = (1 - ν) * (l - p - t + p * α * i + α * (1 - p) * j) * M := by
      have : p * L = (l - p) * M := by rw [← hL, ← hl]; ring
      rw [this]; ring
    rw [e1] at tip; linarith
  have cor' : (q * ((1 - t) * l - p + (p * i + (l - p) * j)) - (p * i + (l - p) * j)) * (1 - l)
      ≤ p * α * c * ((1 - t) * l - p + (p * i + (l - p) * j)) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hM hM)
    have h1 := mul_le_mul_of_nonneg_left corner hl0.le
    have e1 : l * ((q * (L * M - t * M + (M * (i * M) + L * (j * M))) - (M * (i * M) + L * (j * M))) * (M -
      p))
        = M * M * ((q * ((1 - t) * l - p + (p * i + (l - p) * j)) - (p * i + (l - p) * j)) * (1 - l)) := by
      have : M - p = M * (1 - l) := by linear_combination hl
      rw [this]; linear_combination (q * eS + (q - 1) * eN) * (M * (1 - l))
    have e2 : l * (p * α * (c * M) * (L * M - t * M + (M * (i * M) + L * (j * M))))
        = M * M * (p * α * c * ((1 - t) * l - p + (p * i + (l - p) * j))) := by
      linear_combination (p * α * c * M) * (eS + eN)
    rw [e1, e2] at h1; exact h1
  obtain ⟨gB, gX, gPX, gP, gC, gG⟩ := core (D := D) (H := H) (d := D - t) (q0 := α + (1 - α) * t)
    (h := H + (1 - r) * t)
    (A := H + (1 - r) * t + r * j) hp hr hα0 hα1 ht (by linarith) hH hσ hν hi hj (by ring) hDH.symm eH
    rfl rfl rfl rfl rfl rfl rfl rfl hq hq0 hZ alt hl1 ang' B0' QP' PQ' RP' aRQ' X' tip' cor' hF'
  exact absurd (small hp hα0 hα1 ht (by linarith) hH hj hr (by ring) hDH.symm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (by linarith) gB gX gPX gP gC) (not_lt.mpr gG)

end MinimalityExtra.WrongSign.Tip

/-- Both alternatives: `σ ≤ α ν` with the row `wq`, or `α ν ≤ σ` with the rows `ang`, `tip` and `corner`. -/
theorem MinimalityExtra.WrongSign.target_pos {p q r D H α ν σ L M C s u w : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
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
    (alt : (σ ≤ α * ν ∧ (1 - q) * (M * u + L * w) ≤ q * (L * M - s)) ∨
      (α * ν ≤ σ ∧ σ * w ≤ u ∧
        (1 - p * (1 - σ)) * (α * (C + w) + u - s) ≤ (1 - ν) * (p * L - s + p * α * u + α * (1 - p) * w) ∧
        (q * (L * M - s + (M * u + L * w)) - (M * u + L * w)) * (M - p)
          ≤ p * α * C * (L * M - s + (M * u + L * w)))) :
    0 < (1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
      - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C) := by
  rcases alt with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Alt2.target_pos hp hq hr hZ hD hH hDH hα hν hσ eH hL hM hLM hC hs hsM hu hw QP PQ RP RQ B0 aRQ sD
      X h1 h2
  · exact Tip.target_pos hp hq hr hZ hD hH hDH hα hν hσ eH hM hLM hC hs hsM hu hw QP PQ RP RQ B0 aRQ sD X
      h2 h1 h3 h4
      
/-- All hypotheses of `Tip.target_pos` hold at a point with `H, ν, s, u, w > 0`. -/
example : ∃ p q r D H α ν σ L M C s u w : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r ≤ 1 ∧ 0 ≤ D ∧ 0 < H ∧
    D + H = r ∧ 0 ≤ α ∧ 0 < ν ∧ 0 ≤ σ ∧ H = (1 - D) * σ + r * ν ∧ 0 < L ∧ 0 < M ∧ L + M = 1 ∧ 0 < C ∧
    0 < s ∧ s < M ∧ 0 < u ∧ 0 < w ∧ q ≤ (1 - r) * L + r * (w - u) ∧
    (1 - r) * L + r * (w - u) ≤ 1 - p - r ∧
    r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u ∧
    r * C ≤ (1 - r) * (M - s + w) - p * (M + w - u) - r * w ∧
    r * (M - p) ≤ p * α * (L - D) ∧
    (1 - D) * ((C + w) * s + (M - s + w) * u) ≤ D * ((M - s) * C - w ^ 2) ∧
    (1 - α) * s ≤ (q - α) * M ∧
    (1 - p * (1 - σ)) * (M * u + L * w) ≤ (p * (1 - σ) - ν) * (L * M - s) ∧ σ * w ≤ u ∧ α * ν ≤ σ ∧
    (1 - p * (1 - σ)) * (α * (C + w) + u - s) ≤ (1 - ν) * (p * L - s + p * α * u + α * (1 - p) * w) ∧
    (q * (L * M - s + (M * u + L * w)) - (M * u + L * w)) * (M - p)
      ≤ p * α * C * (L * M - s + (M * u + L * w)) := by
  refine ⟨7 / 20, 13 / 40, 9 / 40, 11 / 200, 17 / 100, 31 / 100, 9 / 100, 599 / 3780, 21 / 40, 19 / 40, 2 / 3,
    1 / 100, 7 / 400, 33 / 400, ?_⟩
  norm_num
