module

public import Mathlib.Tactic

/-!
# The product is positive if the guard of one altitude fails

Numbers `p, q, r, D, H, α` of the shape and `L, M, C, s, u, w` of the metric, with `L + M = 1`: the squared lengths of
the three edges at the tip are `L - s`, `M - s`, `C`, and their products are `-s`, `-u`, `-w`. The target is the product
of `(X - R) / x` and `(Z - Q) / K` as in `MinimalityExtra.WrongSign.target_pos`.

`GuardFails.target_pos`: the target is positive if `(1 - p + p α) (M - s + w) < p (1 - α) (C + w)`. This holds if the altitude in the
plane of `Q` and `R` has the wrong side at the normal with the wrong sign. Of the other rows only `QP`, `RP`, `wq`,
`s ≤ D M` and `u ≤ w` are used.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.GuardFails

/-- The target times `p` is a sum of a multiple of the row `RP`, a multiple of the row `G`, and a term without `C`. -/
theorem split {p q r D H α L M C s u w : ℝ} (hp : p ≠ 0) (hDH : D + H = r) (hLM : L + M = 1) :
    p * ((1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
        - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C))
      = p * (((1 - q - r) * (L - s + u) + q * (w - s) - r * u) - r * C)
        + r * (p * (1 - α) * (C + w) - (1 - p + p * α) * (M - s + w))
        + (p * ((q + H) * L - (q + H + D * (1 - α)) * (w - u) - (1 - α) * u) + (1 - p * (1 - α)) * (D * M - s)) := by
  obtain rfl : L = 1 - M := by linarith
  subst hDH
  field_simp
  ring

/-- `q ≤ L`. -/
theorem q_le {q r L M s u w : ℝ} (hq : 0 < q) (hr : 0 < r) (hqr : q + r < 1) (hL : 0 < L) (hM : 0 < M) (hLM : L + M = 1)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (QP : q ≤ (1 - r) * L + r * (w - u))
    (wq : (1 - q) * (M * u + L * w) ≤ q * (L * M - s)) : q ≤ L := by
  by_contra! h
  have h1 : (1 - q) * (w - u) ≤ q * M := by
    refine le_of_mul_le_mul_left ?_ hL
    have : (1 - q) * (M * u + L * w) = (1 - q) * u + L * ((1 - q) * (w - u)) := by
      have : M = 1 - L := by linarith
      rw [this]; ring
    have := mul_nonneg (show 0 ≤ 1 - q by linarith) hu
    have := mul_nonneg hq.le hs
    linarith
  -- `(1 - q) (q - L) ≤ r (1 - q) (w - u - L) ≤ r (q - L)`
  have h2 := mul_le_mul_of_nonneg_left QP (show 0 ≤ 1 - q by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hr.le
  have h4 := mul_pos (show 0 < 1 - q - r by linarith) (sub_pos.2 h)
  have : M = 1 - L := by linarith
  subst this
  linarith

/-- The bound for the first case: the coefficient of `w - u` is the larger one. `t = 1 - α`. -/
theorem first {p q r D H t L M e : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDH : D + H = r) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hM : 0 < M) (hLM : L + M = 1) (hqL : q ≤ L) (he : 0 ≤ e) :
    0 ≤ (1 - q) * (p * (q + H) * L ^ 2) - p * q * (q + H + D * t) * (M * (L - D) + e) + (1 - q) * (1 - p * t) * e * L := by
  have hL : 0 < L := hq.trans_le hqL
  have pt : p * t ≤ p := by nlinarith
  -- the coefficient of `e`
  have c1 : 0 ≤ (1 - q) * (1 - p * t) - p * (q + H + D * t) := by
    have h1 : 0 ≤ p * (1 - t) * (1 - q + D) := mul_nonneg (mul_nonneg hp.le (by linarith)) (by linarith)
    have h2 : p * r ≤ r := by nlinarith
    subst hDH
    linarith
  have c2 : 0 ≤ (1 - q) * (1 - p * t) * L - p * q * (q + H + D * t) := by
    have h1 := mul_nonneg hq.le c1
    have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 1 - q by linarith) (show 0 ≤ 1 - p * t by linarith)) (sub_nonneg.2 hqL)
    linarith
  have c3 := mul_nonneg c2 he
  -- the rest
  have k0 : 0 ≤ q + H + D * t := by have := mul_nonneg hD ht; linarith
  have rest : 0 ≤ (1 - q) * ((q + H) * L ^ 2) - q * (q + H + D * t) * (M * (L - D)) := by
    rcases le_total D L with h | h
    · have DM : D * M ≤ L := by nlinarith
      have a1 : 0 ≤ (L - q) * (L - D * M) := mul_nonneg (by linarith) (by linarith)
      have a2 : 0 ≤ L * (L - q) + q * D * M := add_nonneg (mul_nonneg hL.le (by linarith)) (by positivity)
      have a3 : D * t * (M * (L - D)) ≤ D * M * L := by
        have b1 : D * t * (M * (L - D)) ≤ D * 1 * (M * (L - D)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 hD) (mul_nonneg hM.le (by linarith))
        have b2 : 0 ≤ D * M * D := by positivity
        linarith
      have a4 := mul_nonneg hH a2
      have a5 := mul_le_mul_of_nonneg_left a3 hq.le
      have a6 := mul_nonneg hq.le a1
      have e1 : (1 - q) * ((q + H) * L ^ 2) - q * (q + H + D * t) * (M * (L - D))
          = (q + H) * (L * (L - q) + q * D * M) - q * (D * t * (M * (L - D))) := by
        have : M = 1 - L := by linarith
        rw [this]; ring
      rw [e1]; linarith
    · have a1 : 0 ≤ q * (q + H + D * t) * (M * (D - L)) := mul_nonneg (mul_nonneg hq.le k0) (mul_nonneg hM.le (by linarith))
      have a2 : 0 ≤ (1 - q) * ((q + H) * L ^ 2) := mul_nonneg (by linarith) (by positivity)
      linarith
  have := mul_nonneg hp.le rest
  linarith

/-- The bound for the second case. -/
theorem second {p q r D H t L M e : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hM : 0 < M) (hLM : L + M = 1) (hqL : q ≤ L) (he : 0 ≤ e) :
    0 ≤ (1 - q) * (p * (q + H) * L) - p * q * t * (M * (L - D) + e) + (1 - q) * (1 - p * t) * e := by
  have hL : 0 < L := hq.trans_le hqL
  have pt : p * t ≤ p := by nlinarith
  have c1 := mul_nonneg (show 0 ≤ 1 - q - p * t by linarith) he
  have c2 : t * (M * (L - D)) ≤ (1 - q) * L := by
    have h1 : t * (M * (L - D)) ≤ t * (M * L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hM.le) ht
    have h2 : t * (M * L) ≤ 1 * (M * L) := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have h3 : M * L ≤ (1 - q) * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
    linarith
  have c3 := mul_le_mul_of_nonneg_left c2 (mul_pos hp hq).le
  have c4 : 0 ≤ (1 - q) * (p * H * L) := mul_nonneg (by linarith) (by positivity)
  linarith

/-- The term without `C` is not negative. -/
theorem rest_nonneg {p q r D H t L M s u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDH : D + H = r) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hM : 0 < M) (hLM : L + M = 1) (hqL : q ≤ L) (hsD : s ≤ D * M)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (wq : (1 - q) * (u + L * v) ≤ q * (L * M - s)) :
    0 ≤ p * ((q + H) * L - (q + H + D * t) * v - t * u) + (1 - p * t) * (D * M - s) := by
  have hL : 0 < L := hq.trans_le hqL
  have q1 : 0 < 1 - q := by linarith
  have he : 0 ≤ D * M - s := by linarith
  have k0 : 0 ≤ q + H + D * t := by have := mul_nonneg hD ht; linarith
  rcases le_total (t * L) (q + H + D * t) with h | h
  · have F := first hp hq hr hZ hD hH hDH ht ht1 hM hLM hqL he
    have g1 := mul_le_mul_of_nonneg_left wq (mul_nonneg hp.le k0)
    have g2 := mul_nonneg (mul_nonneg (mul_nonneg hp.le q1.le) hu) (sub_nonneg.2 h)
    refine nonneg_of_mul_nonneg_right (a := (1 - q) * L) ?_ (mul_pos q1 hL)
    linarith
  · have F := second hp hq hr hZ hD hH ht ht1 hM hLM hqL he
    have g1 := mul_le_mul_of_nonneg_left wq (mul_nonneg hp.le ht)
    have g2 := mul_nonneg (mul_nonneg (mul_nonneg hp.le q1.le) hv) (sub_nonneg.2 h)
    refine nonneg_of_mul_nonneg_right (a := 1 - q) ?_ q1
    linarith

/-- **The target is positive if the guard fails** (`G`). -/
theorem target_pos {p q r D H α L M C s u w : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hZ : p + q + r ≤ 1) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDH : D + H = r) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 < L) (hM : 0 < M) (hLM : L + M = 1) (hs : 0 ≤ s) (hsD : s ≤ D * M)
    (hu : 0 ≤ u) (huw : u ≤ w)
    (QP : q ≤ (1 - r) * L + r * (w - u))
    (RP : r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u)
    (wq : (1 - q) * (M * u + L * w) ≤ q * (L * M - s))
    (G : (1 - p + p * α) * (M - s + w) < p * (1 - α) * (C + w)) :
    0 < (1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
      - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C) := by
  have hqL := q_le hq hr (by linarith) hL hM hLM hs hu QP wq
  have wq' : (1 - q) * (u + L * (w - u)) ≤ q * (L * M - s) := by
    have : u + L * (w - u) = M * u + L * w := by
      have : M = 1 - L := by linarith
      rw [this]; ring
    rwa [this]
  have R := rest_nonneg hp hq hr hZ hD hH hDH (t := 1 - α) (by linarith) (by linarith) hM hLM hqL hsD hu (sub_nonneg.2 huw) wq'
  refine (pos_iff_pos_of_mul_pos (a := p) ?_).1 hp
  rw [split (q := q) hp.ne' hDH hLM]
  have g1 := mul_nonneg hp.le (sub_nonneg.2 RP)
  have g2 := mul_pos hr (sub_pos.2 G)
  linarith

/-- The hypotheses of `target_pos` can hold together. -/
example : ∃ p q r D H α L M C s u w : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ H ∧ D + H = r ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 < L ∧ 0 < M ∧
    L + M = 1 ∧ 0 < s ∧ s ≤ D * M ∧ 0 < u ∧ u ≤ w ∧ q ≤ (1 - r) * L + r * (w - u) ∧
    r * C ≤ (1 - q - r) * (L - s + u) + q * (w - s) - r * u ∧ (1 - q) * (M * u + L * w) ≤ q * (L * M - s) ∧
    (1 - p + p * α) * (M - s + w) < p * (1 - α) * (C + w) := by
  refine ⟨1 / 2, 1 / 4, 1 / 50, 1 / 100, 1 / 100, 1 / 100, 1 / 2, 1 / 2, 4, 1 / 1000, 1 / 1000, 1 / 500, ?_⟩
  norm_num

end MinimalityExtra.WrongSign.GuardFails
