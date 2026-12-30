module

public import Mathlib.Tactic

/-!
# The corner case: inequalities between the numbers of a solid
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.LowF

/-- `c p < J` and the row of `J (f - d) ≤ (1 - i) (1 - c - k)`, with `d p = 1 - i`, `w = c s - (1 - J - k)`. -/
theorem fd_row {J c k i d f s p w : ℝ} (d0 : 0 < d) (hp : d * p = 1 - i) (hw : w = c * s - (1 - J - k))
    (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (J1 : J < 1) (fd : J * (f - d) ≤ (1 - i) * (1 - c - k)) :
    p * (w + c * (1 - J) * (1 - s)) ≤ J * (1 - J) * (1 - s) := by
  refine le_of_mul_le_mul_left ?_ d0
  have h := mul_le_mul_of_nonneg_left fd (sub_pos.2 J1).le
  rw [← hp] at h es
  subst hw
  linarith [congrArg (J * ·) es]

theorem cp_lt {J c s p w : ℝ} (p0 : 0 < p) (w0 : 0 < w) (J1 : J < 1) (s1 : s < 1) (h : p * (w + c * (1 - J) * (1 - s)) ≤ J * (1 - J) * (1 - s)) : c * p < J := by
  refine lt_of_mul_lt_mul_left (a := (1 - J) * (1 - s)) ?_ (mul_pos (sub_pos.2 J1) (sub_pos.2 s1)).le
  linarith [mul_pos p0 w0]

/-- `b s < 1`. -/
theorem bs_lt {s p b n A : ℝ} (b0 : 0 < b) (p0 : 0 < p) (h1 : A < b * p) (h2 : b ^ 2 * s * p ≤ n) (h3 : n < A) : b * s < 1 := by
  refine lt_of_mul_lt_mul_left (a := b * p) ?_ (mul_pos b0 p0).le
  linarith

/-- `H > 0`. -/
theorem H_pos {J c k s s0 H p w b m A : ℝ} (b0 : 0 < b) (c0 : 0 < c) (J0 : 0 < J) (hw : w = c * s - (1 - J - k)) (e1 : J * H + c * s0 + k = 1) (cp : c * p < J)
    (h1 : A < b * p) (h3 : b * w < c * (A - (m - b * s))) (A3 : b * s0 ≤ H + m) : 0 < H := by
  by_contra! q
  have h4 : b * (c * s0) < b * (c * p - w + c * s) := by
    have := mul_lt_mul_of_pos_left h1 c0
    have := mul_le_mul_of_nonneg_left A3 c0.le
    have := mul_nonneg c0.le (neg_nonneg.2 q)
    linarith
  have h5 := lt_of_mul_lt_mul_left h4 b0.le
  linarith [mul_nonneg J0.le (neg_nonneg.2 q)]

/-- The main consequence of `(b J + c) s0 > 1`. -/
theorem w_large {J c k i d f s s0 H p w b : ℝ} (i0 : 0 < i) (c0 : 0 < c) (d0 : 0 < d) (J0 : 0 < J) (iJ : i < J) (J1 : J < 1) (hp : d * p = 1 - i) (w0 : 0 < w)
    (hw : w = c * s - (1 - J - k)) (di : d < i * b) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (g : 1 < (b * J + c) * s0) :
    (1 - J) * (J * (1 - b * s) + k) < w * (b * p * J) := by
  have h0 := sub_pos.2 J1
  have C0 : 0 < c * i + J * d := add_pos (mul_pos c0 i0) (mul_pos J0 d0)
  have E : (s0 - s) * ((1 - J) * (c * i + J * d)) = (J - i) * w := by
    subst hw
    linear_combination (-J) * es + i * (1 - J) * e1 - J * (1 - J) * e2
  have G : J * (1 - b * s) + k - w < (b * J + c) * (s0 - s) := by subst hw; linarith
  refine lt_of_mul_lt_mul_left (a := c * i + J * d) ?_ C0.le
  have G1 := mul_lt_mul_of_pos_left G (mul_pos h0 C0)
  have G2 := congrArg ((b * J + c) * ·) E
  have bp : 0 < b * p * i + i - 1 := by
    have : 0 < p := pos_of_mul_pos_right (hp ▸ sub_pos.2 (iJ.trans J1)) d0.le
    linarith [mul_pos this (sub_pos.2 di)]
  have G3 : 0 ≤ w * (J * (c * (b * p * i + i - 1) + (1 - J) * (i * b - d))) :=
    (mul_pos w0 (mul_pos J0 (add_pos (mul_pos c0 bp) (mul_pos h0 (sub_pos.2 di))))).le
  have G4 : (c * i + J * d) * (w * (b * p * J)) = w * (b * p * J * c * i + b * J ^ 2 * (1 - i)) := by rw [← hp]; ring
  rw [G4]
  linarith

/-- `m G < a - 1` in the form without `G`: `m (b p - A) < A (b p (1 + y) - n)`, `y = w / (1 - J)`. -/
theorem u_neg {J k s p w b n A y : ℝ} (b0 : 0 < b) (p0 : 0 < p) (J0 : 0 < J) (J1 : J < 1) (k0 : 0 < k) (s0 : 0 < s) (hy : (1 - J) * y = w)
    (β1 : b * s < 1)
    (h2 : b ^ 2 * s * p ≤ n) (h3 : n < A) (h8 : (1 - J) * (J * (1 - b * s) + k) < w * (b * p * J)) :
    (n + b * s) * (b * p - A) < A * (b * p * (1 + y) - n) := by
  have B0 := mul_pos b0 p0
  have β0 := mul_pos b0 s0
  have h9 : J * (1 - b * s) + k < y * (b * p * J) := lt_of_mul_lt_mul_left (a := 1 - J) (by rw [← mul_assoc, hy]; exact h8) (sub_pos.2 J1).le
  have h10 : 1 - b * s < b * p * y := lt_of_mul_lt_mul_left (a := J) (by linarith) J0.le
  have y0 : b * s * (b * p) ≤ A := by linarith
  have h11 := mul_lt_mul_of_pos_left h10 (mul_pos β0 B0)
  have h12 : 0 < y := by
    refine pos_of_mul_pos_left ?_ (mul_pos B0 J0).le
    exact (add_pos (mul_pos J0 (sub_pos.2 β1)) k0).trans h9
  have h13 := mul_le_mul_of_nonneg_right y0 (mul_pos B0 h12).le
  have h14 := mul_le_mul_of_nonneg_left y0 β0.le
  have h15 := mul_nonneg B0.le (sub_nonneg.2 h3.le)
  linarith

/-- The third inequality of the outline: `K (b (1 - k) - c m) < (b f - d m) (b J - c (a - 1))`, divided by `d`. -/
theorem outline3 {J c p w b n A y : ℝ} (w0 : 0 < w) (b0 : 0 < b) (p0 : 0 < p) (y0 : 0 < y) (c0 : 0 < c) (cp : c * p < J)
    (h1 : A < b * p) (h3 : n < A) :
    (b * p - A) * (b * J - b * w - c * n) < (b * p * (1 + y) - n) * (b * J - c * A) := by
  have X : c * (b * p - A) < b * J - c * A := by linarith [mul_lt_mul_of_pos_left cp b0]
  have r := sub_pos.2 h3
  have e1 := mul_lt_mul_of_pos_left X (add_pos (mul_pos (mul_pos b0 p0) y0) r)
  have e2 := mul_pos (mul_pos (mul_pos (mul_pos b0 p0) y0) c0) (sub_pos.2 h1)
  have e3 := mul_pos (sub_pos.2 h1) (mul_pos b0 w0)
  linarith

/-- The core of the far view. -/
theorem core {J k β b B q m w : ℝ} (J0 : 0 < J) (J1 : J < 1) (k0 : 0 < k) (kh : k ≤ 1 - J) (β0 : 0 < β) (β1 : β < 1) (βb : β ≤ b) (B0 : 0 < B) (mb : m ≤ b)
    (hm : β * (1 + B) ≤ m) (q0 : 1 - β ≤ q) (q1 : q ≤ (1 - β) * (1 + B)) (h8 : (1 - J) * (J * (1 - β) + k) < w * (B * J)) :
    (m + q) * k * (β * J - w) ≤ ((b - 1) * k + m * J) * (w * (b + q) + β * k) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, q = (1 - β) * (1 + ρ) := ⟨q / (1 - β) - 1, by field_simp [(sub_pos.2 β1).ne']; ring⟩
  have h0 := sub_pos.2 J1
  have β2 := sub_pos.2 β1
  have b0 := β0.trans_le βb
  have ρ0 : 0 ≤ ρ := by
    have : 0 ≤ (1 - β) * ρ := by linarith
    exact nonneg_of_mul_nonneg_right this β2
  have ρ1 : ρ ≤ B := by have := le_of_mul_le_mul_left q1 β2; linarith
  have m0 : 0 < m := (mul_pos β0 (by linarith)).trans_le hm
  set q := (1 - β) * (1 + ρ) with hq
  have qp : 0 < q := mul_pos β2 (by linarith)
  -- `Q (1 - J)`
  have Q1 : B * J * β * (1 + ρ) ≤ m * (b * J + q * J + (1 - J)) + b * (1 - J) * (b + q - 1) := by
    have a1 : 0 ≤ b * (1 - J) * (b + q - 1) := mul_nonneg (mul_pos b0 h0).le (by rw [hq]; nlinarith [mul_nonneg β2.le ρ0])
    have a2 : β * (1 + B) * (b * J + q * J + (1 - J)) ≤ m * (b * J + q * J + (1 - J)) := mul_le_mul_of_nonneg_right hm (by positivity)
    have a3 : B * J * (1 + ρ) ≤ (1 + B) * (b * J + q * J + (1 - J)) := by
      have a4 : 0 ≤ (1 + ρ) * (b - β * (1 + B)) := mul_nonneg (by linarith) (by linarith)
      have a5 : 0 ≤ (B - ρ) * b := mul_nonneg (by linarith) b0.le
      have a6 : 0 ≤ J * ((1 + ρ) * (b - β * (1 + B)) + (B - ρ) * b + (1 + ρ)) := mul_nonneg J0.le (by linarith)
      have a7 : 0 ≤ (1 + B) * (1 - J) := mul_nonneg (by linarith) h0.le
      rw [hq]; linarith
    have := mul_le_mul_of_nonneg_left a3 β0.le
    linarith
  have Q0 : 0 ≤ (b + q) * ((b - 1) * k + m * J) + (m + q) * k := by
    have a1 : (1 - J) * ((b + q) * ((b - 1) * k + m * J) + (m + q) * k) = k * (m * (b * J + q * J + (1 - J)) + b * (1 - J) * (b + q - 1)) + (1 - J - k) * ((b + q) * m * J) := by ring
    refine nonneg_of_mul_nonneg_right (a := 1 - J) ?_ h0
    rw [a1]
    have : 0 ≤ B * J * β * (1 + ρ) := by positivity
    exact add_nonneg (mul_nonneg k0.le (this.trans Q1)) (mul_nonneg (by linarith) (by positivity))
  have E0 : 0 < J * (1 - β) + k := by positivity
  -- times `B J`
  have key : 0 ≤ B * J * (w * ((b + q) * ((b - 1) * k + m * J) + (m + q) * k) - β * k * (k + q * J)) := by
    have a1 := mul_le_mul_of_nonneg_right h8.le Q0
    have a2 : k * (m * (b * J + q * J + (1 - J)) + b * (1 - J) * (b + q - 1)) ≤ (1 - J) * ((b + q) * ((b - 1) * k + m * J) + (m + q) * k) := by
      have : 0 ≤ (1 - J - k) * ((b + q) * m * J) := mul_nonneg (by linarith) (by positivity)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 E0.le
    have a4 := mul_le_mul_of_nonneg_left Q1 (mul_pos E0 k0).le
    have a5 : 0 ≤ B * J * β * k * (k * ρ) := by positivity
    have a6 : (J * (1 - β) + k) * (1 + ρ) = k + q * J + k * ρ := by rw [hq]; ring
    have a7 := congrArg (B * J * β * k * ·) a6
    linarith
  have key' := nonneg_of_mul_nonneg_right key (mul_pos B0 J0)
  have : 0 ≤ β * b * k ^ 2 := by positivity
  linarith

/-- The inequality of the far view: `(c s - w) (1 - s) b (N J - g) < w (J + g) (N + b + q)`, `g = c + k - 1`, if `N` is smaller than the bound of the outline. -/
theorem far_ineq {J c k s b B q m w N g : ℝ} (c1 : 1 ≤ c) (s0 : 0 < s) (s1 : s < 1) (w0 : 0 < w) (J0 : 0 < J) (J1 : J < 1) (k0 : 0 < k) (kh : k ≤ 1 - J) (b0 : 0 < b) (β1 : b * s < 1) (B0 : 0 < B)
    (mb : m ≤ b) (km : k < J * m) (hm : b * s * (1 + B) ≤ m) (q0 : 1 - b * s ≤ q) (q1 : q ≤ (1 - b * s) * (1 + B)) (h8 : (1 - J) * (J * (1 - b * s) + k) < w * (B * J))
    (hw : w = c * s - (1 - J - k)) (hg : g = c + k - 1) (N0 : 0 < N) (hN : g ≤ N * J) (h : N * ((b - 1) * k + m * (J + c - 1)) < (m + q) * k) :
    (c * s - w) * (1 - s) * (b * (N * J - g)) < w * (J + g) * (N + b + q) := by
  have β0 := mul_pos b0 s0
  have C := core J0 J1 k0 kh β0 β1 (by nlinarith) B0 mb hm q0 q1 h8
  have m0 : 0 < m := pos_of_mul_pos_right (k0.trans km) J0.le
  have D1 : 0 < (b - 1) * k + m * J := by linarith [mul_pos b0 k0]
  have q2 : 0 < q := by linarith
  have T : b * s * (N * J - g) ≤ w * (N + b + q) := by
    have r0 : 0 ≤ w * (b + q) + b * s * k := by positivity
    rcases le_or_gt (b * s * J) w with a | a
    · have := mul_le_mul_of_nonneg_left a N0.le
      have : 0 ≤ b * s * g := mul_nonneg β0.le (by linarith)
      have : 0 < w * (b + q) := by positivity
      linarith
    · refine le_of_mul_le_mul_left (a := (b - 1) * k + m * J) ?_ D1
      have a1 : N * ((b - 1) * k + m * J) ≤ (m + q) * k := by
        have : 0 ≤ N * (m * (c - 1)) := mul_nonneg N0.le (mul_nonneg m0.le (by linarith))
        linarith
      have a2 := mul_le_mul_of_nonneg_right a1 (sub_pos.2 a).le
      have a3 : 0 ≤ ((b - 1) * k + m * J) * (b * s * (g - k)) := mul_nonneg D1.le (mul_nonneg β0.le (by linarith))
      linarith
  have cσ : J + g = c * (1 - s) + w := by subst hw hg; ring
  have p1 : 0 ≤ N * J - g := by linarith
  have a1 := mul_le_mul_of_nonneg_left T (mul_nonneg (by linarith : (0:ℝ) ≤ c) (sub_pos.2 s1).le)
  have a2 : 0 ≤ w * (1 - s) * (b * (N * J - g)) := by have := sub_pos.2 s1; positivity
  have a3 : 0 < w * w * (N + b + q) := by positivity
  rw [cσ]
  linarith

end MinimalityExtra.PentagonalBipyramid.LowF
