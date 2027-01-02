module

public import Mathlib.Tactic

/-!
# Three edges at a tip with one short edge: the inequalities

The edges are `(1, 0, 0)`, `(-t, a, 0)`, `(-r, -b, h)`, where the first is the longest one and the third has at most one fifth of its length. The side between the
ends of the first two has length `s`, and the altitude over this side is at least `√(h ^ 2 + v ^ 2)` with `v = (a + b) / s`. The theorem `numbers` says that one of the two
ways to put the box with the sides `a + b` and `h` between these two chords works.
-/

@[expose] public section

namespace MinimalityExtra.ShortTipEdge

variable {v h H s a b t : ℝ}

/-- The box fits if the side `h` is along the altitude. -/
theorem fits (v1 : v < 1) (H0 : 0 ≤ H) (hH : h ^ 2 + v ^ 2 ≤ H ^ 2) (k : h ^ 2 * (1 - (1 - v) ^ 2) < (1 - v) ^ 2 * v ^ 2) : h < (1 - v) * H := by
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (sub_nonneg.2 v1.le) H0) ?_
  have h1 := mul_le_mul_of_nonneg_left hH (sq_nonneg (1 - v))
  rw [mul_pow]
  linarith

theorem cubic_middle (v0 : 1 / 10 ≤ v) (v1 : v ≤ 73 / 100) : 1 / 25 * (2 - v) < v * (1 - v) ^ 2 := by
  have e : v * (1 - v) ^ 2 - 1 / 25 * (2 - v) = (v - 1 / 10) * (v ^ 2 - 19 / 10 * v + 17 / 20) + 1 / 200 := by ring
  have h1 : -(1 / 200) < (v - 1 / 10) * (v ^ 2 - 19 / 10 * v + 17 / 20) := by
    rcases le_total v (18 / 25) with c | c
    · have h2 : 0 ≤ v ^ 2 - 19 / 10 * v + 17 / 20 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.2 v0) h2]
    · have h2 : -(1 / 200) ≤ v ^ 2 - 19 / 10 * v + 17 / 20 := by nlinarith
      nlinarith
  linarith

theorem cubic_large (v1 : v ≤ 1) : (1 / 25 - (7071 / 5000 * v - 1) ^ 2) * (2 - v) < v * (1 - v) ^ 2 := by
  have h1 := mul_nonneg (sub_nonneg.2 v1) (sq_nonneg (v - 381 / 500))
  nlinarith [sq_nonneg (v - 381 / 500)]

/-- The case where `v` is not small. -/
theorem first_way (v0 : 1 / 10 ≤ v) (b0 : 0 ≤ b) (bh : b ^ 2 + h ^ 2 ≤ 1 / 25) (vb : 2 * v ^ 2 ≤ (1 + b) ^ 2) (H0 : 0 ≤ H) (hH : h ^ 2 + v ^ 2 ≤ H ^ 2) :
    h < (1 - v) * H := by
  have b1 : b ≤ 1 / 5 := by nlinarith [sq_nonneg h]
  have vb' : 7071 / 5000 * v ≤ 1 + b := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg v]
  have v1 : v < 1 := by linarith
  have v2 : 0 ≤ v * (2 - v) := mul_nonneg (by linarith) (by linarith)
  refine fits v1 H0 hH ?_
  rcases le_total v (73 / 100) with c | c
  · have h1 := mul_lt_mul_of_pos_left (cubic_middle v0 c) (by linarith : 0 < v)
    have h2 := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg b] : h ^ 2 ≤ 1 / 25) v2
    linarith
  · have h1 := mul_lt_mul_of_pos_left (cubic_large v1.le) (by linarith : 0 < v)
    have h3 : (7071 / 5000 * v - 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_right (by linarith : h ^ 2 ≤ 1 / 25 - (7071 / 5000 * v - 1) ^ 2) v2
    linarith

/-- One of the two ways works. Here `z = a + b = v * s`. -/
theorem numbers (a0 : 0 ≤ a) (t0 : 0 ≤ t) (b0 : 0 ≤ b) (h0 : 0 ≤ h) (at1 : a ^ 2 + t ^ 2 ≤ 1) (bh : b ^ 2 + h ^ 2 ≤ 1 / 25) (s0 : 0 < s)
    (hs : s ^ 2 = (1 + t) ^ 2 + a ^ 2) (H0 : 0 < H) (hH : h ^ 2 * s ^ 2 + (a + b) ^ 2 ≤ H ^ 2 * s ^ 2) :
    (a + b) * H + h * s < s * H ∨ h * H + (a + b) * s < s * H := by
  obtain ⟨v, hv⟩ : ∃ v, v = (a + b) / s := ⟨_, rfl⟩
  have vs : v * s = a + b := by rw [hv]; exact div_mul_cancel₀ _ s0.ne'
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have hH' : h ^ 2 + v ^ 2 ≤ H ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos s0 2)
    rw [add_mul, ← mul_pow v, vs]
    exact hH
  have a1 : a ≤ 1 := by nlinarith [sq_nonneg t]
  have t1 : t ≤ 1 := by nlinarith [sq_nonneg a]
  have b1 : b ≤ 1 / 5 := by nlinarith [sq_nonneg h]
  have h1 : h ≤ 1 / 5 := by nlinarith [sq_nonneg b]
  have s1 : 1 ≤ s := by nlinarith
  have s2 : s ≤ 2 := by nlinarith
  rw [← vs]
  rcases le_total (1 / 10) v with c | c
  · left
    have vb : 2 * v ^ 2 ≤ (1 + b) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (pow_pos s0 2)
      have e1 : 2 * v ^ 2 * s ^ 2 = 2 * (a + b) ^ 2 := by rw [← vs]; ring
      have e2 : (1 + b) ^ 2 * (1 + a ^ 2) ≤ (1 + b) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left (by rw [hs]; nlinarith) (sq_nonneg _)
      have e3 : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
      have e4 : 0 ≤ 2 * b * (1 - a) ^ 2 := by positivity
      rw [e1]
      linarith
    have := mul_lt_mul_of_pos_right (first_way c b0 bh vb H0.le hH') s0
    linarith
  · rcases le_total h (41 / 20 * v) with d | d
    · left
      have h2 : h ≤ 9 / 10 * H := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have := pow_le_pow_left₀ h0 d 2
        nlinarith [sq_nonneg v]
      have h3 : v * H + h < H := by
        rcases v0.eq_or_lt with e | e
        · rw [← e]; linarith
        · refine lt_of_le_of_ne (by nlinarith) fun h4 => ?_
          have h5 : h = 9 / 10 * H := le_antisymm h2 (by nlinarith)
          have := pow_le_pow_left₀ h0 d 2
          rw [h5] at this hH'
          nlinarith [pow_pos e 2]
      have := mul_lt_mul_of_pos_right h3 s0
      linarith
    · right
      have h2 : v ≤ 11 / 25 * H := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have := pow_le_pow_left₀ (by positivity) d 2
        nlinarith [sq_nonneg v]
      have h3 : v * s * s ≤ 11 / 25 * H * s * s := by gcongr
      have h4 : h * H ≤ 1 / 5 * H := by gcongr
      have h5 : 1 / 5 + 11 / 25 * s * s < s := by nlinarith
      have := mul_lt_mul_of_pos_right h5 H0
      linarith

/-- The same with the length `L` of the longest edge. -/
theorem numbers_scaled {L : ℝ} (L0 : 0 < L) (a0 : 0 ≤ a) (t0 : 0 ≤ t) (b0 : 0 ≤ b) (h0 : 0 ≤ h) (at1 : a ^ 2 + t ^ 2 ≤ L ^ 2) (bh : 25 * (b ^ 2 + h ^ 2) ≤ L ^ 2)
    (s0 : 0 < s) (hs : s ^ 2 = (L + t) ^ 2 + a ^ 2) (H0 : 0 < H) (hH : h ^ 2 * s ^ 2 + (L * (a + b)) ^ 2 ≤ H ^ 2 * s ^ 2) :
    (a + b) * H + h * s < s * H ∨ h * H + (a + b) * s < s * H := by
  have L2 := pow_pos L0 2
  have n := L0.ne'
  have key := numbers (a := a / L) (t := t / L) (b := b / L) (h := h / L) (s := s / L) (H := H / L) (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [div_pow, div_pow, ← add_div, div_le_one L2]; exact at1)
    (by rw [div_pow, div_pow, ← add_div, div_le_iff₀ L2]; linarith) (by positivity)
    (by rw [div_pow, hs]; field_simp) (by positivity) (by
      have e1 : (h / L) ^ 2 * (s / L) ^ 2 + (a / L + b / L) ^ 2 = (h ^ 2 * s ^ 2 + (L * (a + b)) ^ 2) / L ^ 4 := by field_simp
      have e2 : (H / L) ^ 2 * (s / L) ^ 2 = H ^ 2 * s ^ 2 / L ^ 4 := by field_simp
      rw [e1, e2]; gcongr)
  refine key.imp (fun k => ?_) fun k => ?_
  all_goals
    have k' := mul_lt_mul_of_pos_right k L2
    field_simp at k'
    linarith

/-- Two sides with the common corner `l`, where `l` and `m` are the ends of the short one. -/
theorem sides {l m n : ℝ} (l0 : 0 < l) (m0 : 0 < m) (n0 : 0 < n) (h1 : n < 5 * l) (h2 : n < 5 * m) (h : (17 / 4) ^ 2 * (l ^ 2 + m ^ 2) ≤ (l + n) ^ 2) : False := by
  rcases le_total l m with c | c
  · have a := pow_lt_pow_left₀ (by linarith : l + n < 6 * l) (by positivity) two_ne_zero
    have b := pow_le_pow_left₀ l0.le c 2
    nlinarith [pow_pos l0 2]
  · have a := pow_lt_pow_left₀ (by linarith : l + n < l + 5 * m) (by positivity) two_ne_zero
    nlinarith [pow_pos m0 2, mul_nonneg m0.le (sub_nonneg.2 c), sq_nonneg (l - m)]

end MinimalityExtra.ShortTipEdge
