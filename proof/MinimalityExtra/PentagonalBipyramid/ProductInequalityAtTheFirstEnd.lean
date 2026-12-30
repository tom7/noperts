module

public import MinimalityExtra.PentagonalBipyramid.ProductInequalityLetters

/-!
# `E ≥ 16/9` when `La ≥ J f`

`Base.start_bound`: under the hypotheses of the last case with `La ≥ J f`, the number `E` is at least `16/9`.
First a lemma on five numbers `n a t Δ s` and `E` (`sixteen_ninths`), then the five facts for the letters.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.ProductBound

namespace Start

noncomputable def A1 (n a t : ℝ) : ℝ := n * (1 / (1 + t)) + t / (1 + t) * (1 / (1 + a)) * (n + 1 + n / (n + 1)) + 1 / (1 + a) * t / a
noncomputable def A2 (n t : ℝ) : ℝ := 1 / (1 + t) + 1 / (n + 1)

/-! ### The inequality of the two means -/

theorem means {D A B q C X : ℝ} (D0 : 0 < D) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h : (1 + D) / D * (A + D * B) ≤ X)
    (q2 : q ^ 2 ≤ A * B) (hC : C ≤ A + B + 2 * q) : C ≤ X := by
  have e : (1 + D) / D * (A + D * B) = A + B + (A / D + D * B) := by
    have := D0.ne'
    field_simp; ring
  have s0 : 0 ≤ A / D + D * B := add_nonneg (div_nonneg A0 D0.le) (mul_nonneg D0.le B0)
  have e2 : A / D * (D * B) = A * B := by
    have := D0.ne'
    field_simp
  have h4 : (2 * q) ^ 2 ≤ (A / D + D * B) ^ 2 := by
    have := sq_nonneg (A / D - D * B)
    linear_combination this + 4 * q2 - 4 * e2
  have := le_of_sq_le_sq h4 s0
  linarith

theorem means' {D A B C X : ℝ} (D0 : 0 < D) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h : (1 + D) / D * (A + D * B) ≤ X)
    (hC : (C - A - B) ^ 2 ≤ 4 * (A * B)) : C ≤ X := by
  refine means (q := Real.sqrt (A * B)) D0 A0 B0 h (Real.sq_sqrt (mul_nonneg A0 B0)).le ?_
  have h1 : (C - A - B) ^ 2 ≤ (2 * Real.sqrt (A * B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg A0 B0)]; linarith
  have := le_of_sq_le_sq h1 (by positivity)
  linarith

/-- The lower bounds of the two parts may replace the two parts. -/
theorem lower {D A B A' B' X : ℝ} (D0 : 0 < D) (hA : A ≤ A') (hB : B ≤ B') (h : (1 + D) / D * (A' + D * B') ≤ X) :
    (1 + D) / D * (A + D * B) ≤ X := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) D0.le)) h
  exact add_le_add hA (mul_le_mul_of_nonneg_left hB D0.le)

/-- `s > s₀` when `(1-s)²/s` is below its value at `s₀`. -/
theorem s_gt {s s0 R : ℝ} (s0' : 0 < s) (s1 : s0 < 1) (h : (1 - s) ^ 2 / s < R) (h0 : R ≤ (1 - s0) ^ 2 / s0) : s0 < s := by
  by_contra hc
  have hc := not_lt.1 hc
  have p0 : 0 < s0 := s0'.trans_le hc
  refine (h.trans_le h0).not_ge ?_
  rw [div_le_div_iff₀ p0 s0']
  have h1 : (1 - s0) ^ 2 ≤ (1 - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact mul_le_mul h1 hc s0'.le (sq_nonneg _)

theorem finish {s s0 C E X : ℝ} (s00 : 0 ≤ s0) (ss : s0 ≤ s) (C0 : 0 ≤ C) (hX : C ≤ X) (hE : s * X ≤ E) (k : 16 / 9 ≤ s0 * C) :
    16 / 9 ≤ E :=
  k.trans ((mul_le_mul ss hX C0 (s00.trans ss)).trans hE)

/-! ### The range `n ≤ 1` -/

theorem small {n a t D s E : ℝ} (n0 : 0 < n) (n1 : n ≤ 1) (a0 : 0 < a) (t0 : 0 ≤ t) (D0 : 0 < D) (s0 : 0 < s)
    (h7 : s * ((1 + D) / D * (A1 n a t + D * A2 n t)) ≤ E)
    (h8 : ∀ L : ℝ, 0 < L → (D + n + (1 + n) * t) ≤ L * (1 + D) → D + (1 + a) * (1 - n) + 1 / L < n * t)
    (h9 : a * (1 + a) < n) (h12 : (1 - s) ^ 2 / s ≤ 1 / n + E / (1 + Real.sqrt n) ^ 2) : 16 / 9 ≤ E := by
  by_contra hE
  have hE := not_le.1 hE
  -- `s > .32 n`
  have r0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have r2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt n0.le
  have r1 : Real.sqrt n ≤ 1 := Real.sqrt_le_one.2 n1
  have sn : 32 / 100 * n < s := by
    refine s_gt (R := 13 / (9 * n)) s0 (by linarith) ?_ ?_
    · have h1 : E / (1 + Real.sqrt n) ^ 2 < 4 / (9 * n) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h2 : 4 * n ≤ (1 + Real.sqrt n) ^ 2 := by
          have := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt n by linarith) (show 2 * Real.sqrt n ≤ 1 + Real.sqrt n by linarith) 2
          linear_combination this - 4 * r2
        have h3 := mul_lt_mul_of_pos_right hE (show 0 < 9 * n by linarith)
        linarith
      have e : (13 : ℝ) / (9 * n) = 1 / n + 4 / (9 * n) := by
        have := n0.ne'
        field_simp; ring
      rw [e]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (68 / 100) ^ 2 ≤ (1 - 32 / 100 * n) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * n by linarith)
      linarith
  -- it is enough to bound `n E / s`
  have key : ¬ 50 / 9 ≤ (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) := by
    intro h
    have e : (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) = n * ((1 + D) / D * (A1 n a t + D * A2 n t)) := by ring
    rw [e] at h
    refine hE.not_ge (finish (s0 := 32 / 100 * n) (C := 50 / 9 / n) (by positivity) sn.le (by positivity) ?_ h7 ?_)
    · rw [div_le_iff₀ n0]; linarith
    · have e : 32 / 100 * n * (50 / 9 / n) = 16 / 9 := by
        have := n0.ne'
        field_simp; ring
      rw [e]
  apply key
  have t1 : 0 < 1 + t := by linarith
  have a58 : a < 5 / 8 := by
    by_contra h
    have h := not_lt.1 h
    have := mul_le_mul h (show (13 : ℝ) / 8 ≤ 1 + a by linarith) (by norm_num) a0.le
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (1 + t) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = t / (1 + t) := ⟨_, rfl⟩
  have uv : u = 1 - v := by rw [hu, hv]; field_simp; ring
  have u0 : 0 < u := by rw [hu]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have nA1 : n ^ 2 + t + n * v / 2 ≤ n * A1 n a t := by
    have a1 : 0 < 1 + a := by linarith
    have h1 : t ≤ n * (1 / (1 + a) * t / a) := by
      have e : n * (1 / (1 + a) * t / a) = t * (n / (a * (1 + a))) := by field_simp
      rw [e]
      refine le_mul_of_one_le_right t0 ?_
      rw [one_le_div (mul_pos a0 a1)]; exact h9.le
    have h2 : n + 1 / 2 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ a1]
      have h3 : n / 2 ≤ n / (n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        have := mul_le_mul_of_nonneg_left (show n + 1 ≤ 2 by linarith) n0.le
        linarith
      have h4 : a * n ≤ 5 / 8 * n := mul_le_mul_of_nonneg_right a58.le n0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n0.le v0)
    have e : n * A1 n a t = n ^ 2 * u + n * v * (1 / (1 + a) * (n + 1 + n / (n + 1))) + n * (1 / (1 + a) * t / a) := by
      unfold A1; rw [hu, hv]; ring
    rw [e, uv]; linarith
  have nA2 : n * A2 n t = n * u + n / (n + 1) := by unfold A2; rw [hu]; ring
  have nA10 : 0 ≤ n * A1 n a t := le_trans (by positivity) nA1
  have nA20 : 0 ≤ n * A2 n t := by rw [nA2]; positivity
  rcases le_total t 2 with t2 | t2
  · -- `t ≤ 2`
    have L := h8 5 (by norm_num) (by
      have h1 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 1 + n by linarith)
      linarith)
    have u13 : 1 / 3 ≤ u := by rw [hu, div_le_div_iff₀ (by norm_num) t1]; linarith
    have tlow : (D + 6 / 5 - n) / n ≤ t := by
      rw [div_le_iff₀ n0]
      have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (show 0 ≤ 1 - n by linarith)
      linarith
    have cst : (113 : ℝ) / 100 ≤ n ^ 2 + (6 / 5 - n) / n := by
      have e : n ^ 2 + (6 / 5 - n) / n = (n ^ 3 + 6 / 5 - n) / n := by
        have := n0.ne'
        field_simp; ring
      rw [e, le_div_iff₀ n0]
      have := mul_nonneg (sq_nonneg (n - 8426 / 10000)) (show 0 ≤ n + 16852 / 10000 by linarith)
      linarith
    have coef : (183 : ℝ) / 100 ≤ 1 / n + n / 3 + n / (n + 1) := by
      have e : 1 / n + n / 3 + n / (n + 1) = (3 * (n + 1) + n ^ 2 * (n + 1) + 3 * n ^ 2) / (3 * n * (n + 1)) := by
        have := n0.ne'
        have : n + 1 ≠ 0 := by linarith
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have h1 := mul_nonneg (sub_nonneg.2 n1) (show 0 ≤ 3 + 51 / 100 * n - n ^ 2 by
        have := pow_le_one₀ n0.le n1 (n := 2)
        linarith)
      linarith [sq_nonneg n]
    have h1 : 113 / 100 + D * (1 / n) ≤ n * A1 n a t := by
      have e : (D + 6 / 5 - n) / n = D * (1 / n) + (6 / 5 - n) / n := by ring
      have := mul_nonneg n0.le v0
      linarith
    have h2 : n / 3 + n / (n + 1) ≤ n * A2 n t := by
      rw [nA2]
      have := mul_le_mul_of_nonneg_left u13 n0.le
      linarith
    have h3 : (1 + D) / D * (113 / 100 + D * (183 / 100)) ≤ (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) D0.le)
      have h4 := mul_le_mul_of_nonneg_left h2 D0.le
      have h5 := mul_le_mul_of_nonneg_left coef D0.le
      linarith
    exact means (q := 13 / 10) D0 (by norm_num) (by norm_num) h3 (by norm_num) (by norm_num)
  · have v23 : 2 / 3 ≤ v := by rw [hv, div_le_div_iff₀ (by norm_num) t1]; linarith
    rcases le_total n (3 / 4) with n34 | n34
    · have L := h8 ((D + n + (1 + n) * t) / (1 + D) + 1) (by positivity) (by
        rw [add_mul ((D + n + (1 + n) * t) / (1 + D)), div_mul_cancel₀ _ (by linarith : (1 + D) ≠ 0)]; linarith)
      have Lp : 0 < 1 / ((D + n + (1 + n) * t) / (1 + D) + 1) := by positivity
      have tlow : (D + 1 - n) / n ≤ t := by
        rw [div_le_iff₀ n0]
        have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (show 0 ≤ 1 - n by linarith)
        linarith
      have cst : (113 : ℝ) / 100 ≤ n ^ 2 + (1 - n) / n + n / 3 := by
        have e : n ^ 2 + (1 - n) / n + n / 3 = (3 * n ^ 3 + 3 - 3 * n + n ^ 2) / (3 * n) := by
          have := n0.ne'
          field_simp; ring
        rw [e, le_div_iff₀ (by positivity)]
        have := mul_nonneg (sub_nonneg.2 n34) (show 0 ≤ 1 + n - n ^ 2 by
          have := pow_le_one₀ n0.le n1 (n := 2)
          linarith)
        have := mul_nonneg (sq_nonneg (n - 3 / 4)) n0.le
        nlinarith
      have coef : (176 : ℝ) / 100 ≤ 1 / n + n / (n + 1) := by
        have e : 1 / n + n / (n + 1) = (n + 1 + n ^ 2) / (n * (n + 1)) := by
          have := n0.ne'
          have : n + 1 ≠ 0 := by linarith
          field_simp
        rw [e, le_div_iff₀ (by positivity)]
        have := mul_nonneg (sub_nonneg.2 n34) (show 0 ≤ 1 + 1 / 5 * n by linarith)
        nlinarith
      have h1 : 113 / 100 + D * (1 / n) ≤ n * A1 n a t := by
        have e : (D + 1 - n) / n = D * (1 / n) + (1 - n) / n := by ring
        have := mul_le_mul_of_nonneg_left v23 n0.le
        linarith
      have h2 : n / (n + 1) ≤ n * A2 n t := by
        rw [nA2]
        have := mul_nonneg n0.le u0.le
        linarith
      have h3 : (1 + D) / D * (113 / 100 + D * (176 / 100)) ≤ (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) D0.le)
        have h4 := mul_le_mul_of_nonneg_left h2 D0.le
        have h5 := mul_le_mul_of_nonneg_left coef D0.le
        linarith
      exact means (q := 14 / 10) D0 (by norm_num) (by norm_num) h3 (by norm_num) (by norm_num)
    · have h1 : 9 / 16 + t + 1 / 4 ≤ n * A1 n a t := by
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) n34 2
        have h3 := mul_le_mul n34 v23 (by norm_num) n0.le
        linarith
      have h2 : 3 / 7 ≤ n / (n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have self : (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) ≤ (1 + D) / D * (n * A1 n a t + D * (n * A2 n t)) := le_rfl
      rcases le_total t 3 with t3 | t3
      · have u14 : 1 / 4 ≤ u := by rw [hu, div_le_div_iff₀ (by norm_num) t1]; linarith
        have h3 : 3 / 16 + 3 / 7 ≤ n * A2 n t := by
          rw [nA2]
          have := mul_le_mul n34 u14 (by norm_num) n0.le
          linarith
        have h4 : (45 : ℝ) / 16 ≤ n * A1 n a t := by linarith
        exact means (q := 12 / 10) D0 (by norm_num) (by norm_num) (lower D0 h4 h3 self) (by norm_num) (by norm_num)
      · have h3 : 3 / 7 ≤ n * A2 n t := by
          rw [nA2]
          have := mul_nonneg n0.le u0.le
          linarith
        have h4 : (61 : ℝ) / 16 ≤ n * A1 n a t := by linarith
        exact means (q := 7 / 10) D0 (by norm_num) (by norm_num) (lower D0 h4 h3 self) (by norm_num) (by norm_num)

/-! ### The ranges `n ≥ 1` -/

/-- `C = (n + 1 + n/(n+1)) / (1 + a) ≥ c` from `a (1 + a) < n`. -/
theorem C_ge {n a c : ℝ} (a0 : 0 < a) (c0 : 0 < c) (h9 : a * (1 + a) < n)
    (cQ : c ≤ n + 1 + n / (n + 1)) (key : c ^ 2 * n ≤ (n + 1 + n / (n + 1)) * (n + 1 + n / (n + 1) - c)) :
    c ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
  have n0 : 0 < n := (mul_pos a0 (by linarith)).trans h9
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n + 1 + n / (n + 1) := ⟨_, rfl⟩
  rw [← hQ] at key cQ ⊢
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
  by_contra h
  have h := not_le.1 h
  -- `a ≥ Q/c - 1`
  have h1 : (Q - c) * Q ≤ (c * a) * (c * (1 + a)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (mul_nonneg c0.le a0.le)
  have h2 := mul_lt_mul_of_pos_left h9 (pow_pos c0 2)
  linarith

theorem key_poly {n c : ℝ} (n00 : 0 < n) (h : (c ^ 2 * n) * (n + 1) ^ 2 ≤ ((n + 1) ^ 2 + n) * ((n + 1) ^ 2 + n - c * (n + 1))) :
    c ^ 2 * n ≤ (n + 1 + n / (n + 1)) * (n + 1 + n / (n + 1) - c) := by
  have h1 : 0 < (n + 1) ^ 2 := by positivity
  have ne : n + 1 ≠ 0 := by linarith
  have e : (n + 1 + n / (n + 1)) * (n + 1 + n / (n + 1) - c)
      = ((n + 1) ^ 2 + n) * ((n + 1) ^ 2 + n - c * (n + 1)) / (n + 1) ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ h1]; exact h

theorem Cv {n a c : ℝ} (n1 : 1 ≤ n) (a0 : 0 < a) (c0 : 0 < c) (c3 : c ≤ 2) (h9 : a * (1 + a) < n)
    (h : (c ^ 2 * n) * (n + 1) ^ 2 ≤ ((n + 1) ^ 2 + n) * ((n + 1) ^ 2 + n - c * (n + 1))) :
    c ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
  have n0 : 0 < n := by linarith
  refine C_ge a0 c0 h9 ?_ (key_poly n0 h)
  have : 0 ≤ n / (n + 1) := div_nonneg n0.le (by linarith)
  linarith

/-- `A1 ≥ n u + c v + t/n`. -/
theorem A1_ge {n a t c : ℝ} (a0 : 0 < a) (t0 : 0 ≤ t) (h9 : a * (1 + a) < n)
    (hC : c ≤ 1 / (1 + a) * (n + 1 + n / (n + 1))) : n * (1 - t / (1 + t)) + c * (t / (1 + t)) + t / n ≤ A1 n a t := by
  have t1 : 0 < 1 + t := by linarith
  have a1 : 0 < 1 + a := by linarith
  have u : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  have h1 : t / n ≤ 1 / (1 + a) * t / a := by
    have e : 1 / (1 + a) * t / a = t / (a * (1 + a)) := by field_simp
    rw [e]; exact div_le_div_of_nonneg_left t0 (mul_pos a0 a1) h9.le
  have h2 := mul_le_mul_of_nonneg_left hC (div_nonneg t0 t1.le)
  rw [u]; unfold A1; linarith

/-- With `w² = v`: `n u + t/n ≥ 2 w`. -/
theorem two_w {n t w : ℝ} (n0 : 0 < n) (t0 : 0 ≤ t) (w2 : w ^ 2 = t / (1 + t)) :
    2 * w ≤ n * (1 - t / (1 + t)) + t / n := by
  have t1 : 0 < 1 + t := by linarith
  have u : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [u]
  have s0 : 0 ≤ n * (1 / (1 + t)) + t / n := by positivity
  refine le_of_sq_le_sq ?_ s0
  have e : n * (1 / (1 + t)) * (t / n) = t / (1 + t) := by
    have := n0.ne'
    field_simp
  have := sq_nonneg (n * (1 / (1 + t)) - t / n)
  linear_combination this - 4 * e + 4 * w2

set_option maxHeartbeats 1000000 in
theorem large {n a t D s E : ℝ} (n1 : 1 ≤ n) (a0 : 0 < a) (t0 : 0 ≤ t) (D0 : 0 < D) (s0 : 0 < s)
    (h7 : s * ((1 + D) / D * (A1 n a t + D * A2 n t)) ≤ E)
    (h8 : ∀ L : ℝ, 0 < L → (D + n + (1 + n) * t) ≤ L * (1 + D) → D + (1 + a) * (1 - n) + 1 / L < n * t)
    (h9 : a * (1 + a) < n) (h12 : (1 - s) ^ 2 / s ≤ 1 / n + E / (1 + Real.sqrt n) ^ 2) : 16 / 9 ≤ E := by
  by_contra hE
  have hE := not_le.1 hE
  have n0 : 0 < n := by linarith
  have t1 : 0 < 1 + t := by linarith
  -- the lower bounds of `s`
  have sb : ∀ n0' r s0' : ℝ, 0 < n0' → n0' ≤ n → 0 ≤ r → r ^ 2 ≤ n0' → 0 < s0' → s0' < 1 →
      1 / n0' + 16 / 9 / (1 + r) ^ 2 ≤ (1 - s0') ^ 2 / s0' → s0' < s := by
    intro n0' r s0' p0 le r0 r2 q0 q1 hR
    refine s_gt s0 q1 (lt_of_le_of_lt h12 ?_) hR
    have rn : r ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (r2.trans le)
    have h1 : 1 / n ≤ 1 / n0' := one_div_le_one_div_of_le p0 le
    have h2 : E / (1 + Real.sqrt n) ^ 2 < 16 / 9 / (1 + r) ^ 2 := by
      have h3 : (1 + r) ^ 2 ≤ (1 + Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      refine lt_of_lt_of_le (div_lt_div_of_pos_right hE (by positivity)) ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + D) / D * (A1 n a t + D * A2 n t) := ⟨_, rfl⟩
  rw [← hX] at h7
  have self : (1 + D) / D * (A1 n a t + D * A2 n t) ≤ X := hX.ge
  have fin : ∀ s0' C : ℝ, 0 ≤ s0' → s0' < s → 0 ≤ C → C ≤ X → 16 / 9 ≤ s0' * C → False :=
    fun s0' C p q r u k => hE.not_ge (finish p q.le r u h7 k)
  obtain ⟨v, hv⟩ : ∃ v, v = t / (1 + t) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv, div_le_one t1]; linarith
  have A2e : A2 n t = 1 - v + 1 / (n + 1) := by unfold A2; rw [hv]; field_simp; ring
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt v := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  have w2 : w ^ 2 = v := by rw [hw]; exact Real.sq_sqrt v0
  have w1 : w ≤ 1 := by rw [hw]; exact Real.sqrt_le_one.2 v1
  have A1v : ∀ c : ℝ, c ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) → n * (1 - v) + c * v + t / n ≤ A1 n a t :=
    fun c hC => by rw [hv]; exact A1_ge a0 t0 h9 hC
  have A1w : ∀ c : ℝ, c ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) → 2 * w + c * w ^ 2 ≤ A1 n a t := by
    intro c hC
    have h1 := A1v c hC
    have h2 := two_w n0 t0 (w2.trans hv)
    rw [← hv] at h2
    rw [w2]; linarith
  have tn : 0 ≤ t / n := div_nonneg t0 n0.le
  rcases le_total n (6 / 5) with n65 | n65
  · -- `1 ≤ n ≤ 6/5`
    have sl : 32 / 100 < s := sb 1 1 _ one_pos n1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have C : (154 : ℝ) / 100 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      refine Cv n1 a0 (by norm_num) (by norm_num) h9 ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by ring⟩
      have m0 : 0 ≤ m := by linarith
      nlinarith [pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4]
    have i6 : 5 / 11 ≤ 1 / (n + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    refine fin _ (50 / 9) (by norm_num) sl (by norm_num) ?_ (by norm_num)
    rcases le_total (8 / 10) t with t8 | t8
    · have v49 : 4 / 9 ≤ v := by rw [hv, div_le_div_iff₀ (by norm_num) t1]; linarith
      have wl : 2 / 3 ≤ w := by
        rw [hw]; exact Real.le_sqrt_of_sq_le (by linarith)
      have h1 := A1w _ C
      have h2 : 16 / 11 - w ^ 2 ≤ A2 n t := by rw [A2e, w2]; linarith
      have B0 : 0 ≤ 16 / 11 - w ^ 2 := by have := pow_le_one₀ w0 w1 (n := 2); linarith
      refine means' D0 (by positivity) B0 (lower D0 h1 h2 self) ?_
      have := mul_nonneg (sub_nonneg.2 wl) (sub_nonneg.2 w1)
      nlinarith [mul_nonneg this w0, mul_nonneg this (mul_nonneg w0 w0), this]
    · have a705 : a < 705 / 1000 := by
        by_contra h
        have h := not_lt.1 h
        have := mul_le_mul h (show (1705 : ℝ) / 1000 ≤ 1 + a by linarith) (by norm_num) a0.le
        linarith
      have L := h8 (296 / 100) (by norm_num) (by
        have h1 := mul_le_mul (show 1 + n ≤ 22 / 10 by linarith) t8 t0 (by norm_num)
        linarith)
      have Dt : D ≤ 12 / 10 * t + 5 / 1000 := by
        have h1 := mul_le_mul_of_nonneg_right (show 1 + a ≤ 1705 / 1000 by linarith) (show 0 ≤ n - 1 by linarith)
        have h2 := mul_le_mul_of_nonneg_right n65 t0
        have e : (1 : ℝ) / (296 / 100) = 100 / 296 := by norm_num
        linarith
      have h1 : 1 + 102 / 100 * t ≤ A1 n a t := by
        have h2 := A1v _ C
        have h3 : 1 - v ≤ n * (1 - v) := le_mul_of_one_le_left (by linarith) n1
        have h4 : 10 / 18 * t ≤ v := by
          rw [hv, le_div_iff₀ t1]
          have := mul_le_mul_of_nonneg_left t8 t0
          linarith
        have h5 : 5 / 6 * t ≤ t / n := by
          rw [le_div_iff₀ n0]
          have := mul_le_mul_of_nonneg_left n65 t0
          linarith
        linarith
      have h2 : 101 / 100 ≤ A2 n t := by
        have : 5 / 9 ≤ 1 - v := by
          have : v ≤ 4 / 9 := by rw [hv, div_le_div_iff₀ t1 (by norm_num)]; linarith
          linarith
        rw [A2e]; linarith
      have h3 : (1 + D) / D * (995 / 1000 + D * (186 / 100)) ≤ X := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) D0.le)) (lower D0 h1 h2 self)
        linarith
      exact means (q := 136 / 100) D0 (by norm_num) (by norm_num) h3 (by norm_num) (by norm_num)
  rcases le_total n (3 / 2) with n32 | n32
  · -- `6/5 ≤ n ≤ 3/2`
    have sl : 345 / 1000 < s :=
      sb (6 / 5) (1095 / 1000) _ (by norm_num) n65 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have C : (16 : ℝ) / 10 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      refine Cv n1 a0 (by norm_num) (by norm_num) h9 ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = 6 / 5 + m := ⟨n - 6 / 5, by ring⟩
      have m0 : 0 ≤ m := by linarith
      nlinarith [pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4]
    refine fin _ (516 / 100) (by norm_num) sl (by norm_num) ?_ (by norm_num)
    have h1 : (6 / 5 + (16 / 10 + 2 / 3) * t + 2 / 3 * t ^ 2) / (1 + t) ≤ A1 n a t := by
      refine le_trans ?_ (A1v _ C)
      have e : n * (1 - v) + 16 / 10 * v + t / n = (n + 16 / 10 * t + t * (1 + t) / n) / (1 + t) := by
        have := n0.ne'
        rw [hv]; field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ t1.le
      have h2 : 2 / 3 * (t * (1 + t)) ≤ t * (1 + t) / n := by
        rw [le_div_iff₀ n0]
        have := mul_le_mul_of_nonneg_left n32 (mul_nonneg t0 t1.le)
        linarith
      linarith
    have h2 : (7 / 5 + 2 / 5 * t) / (1 + t) ≤ A2 n t := by
      have e : A2 n t = (1 + (1 + t) * (1 / (n + 1))) / (1 + t) := by unfold A2; field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ t1.le
      have : 2 / 5 ≤ 1 / (n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_left this t1.le
      linarith
    refine means (q := (128 / 100 + 125 / 100 * t) / (1 + t)) D0 (by positivity) (by positivity) (lower D0 h1 h2 self) ?_ ?_
    · rw [div_pow, div_mul_div_comm, ← sq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [pow_nonneg t0 2, pow_nonneg t0 3]
    · rw [show (2 : ℝ) * ((128 / 100 + 125 / 100 * t) / (1 + t)) = (256 / 100 + 250 / 100 * t) / (1 + t) by ring,
        ← add_div, ← add_div, le_div_iff₀ t1]
      nlinarith [pow_nonneg t0 2]
  rcases le_total n 2 with n2 | n2
  · -- `3/2 ≤ n ≤ 2`
    have sl : 365 / 1000 < s :=
      sb (3 / 2) (122 / 100) _ (by norm_num) n32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have C : (168 : ℝ) / 100 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      refine Cv n1 a0 (by norm_num) (by norm_num) h9 ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = 3 / 2 + m := ⟨n - 3 / 2, by ring⟩
      have m0 : 0 ≤ m := by linarith
      nlinarith [pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4]
    have i : 1 / 3 ≤ 1 / (n + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    refine fin _ (49 / 10) (by norm_num) sl (by norm_num) ?_ (by norm_num)
    rcases le_total v (1 / 3) with v3 | v3
    · have h1 : 3 / 2 ≤ A1 n a t := by
        have h2 := A1v _ C
        have h3 := mul_le_mul_of_nonneg_right n32 (sub_nonneg.2 v1)
        linarith
      have h2 : 1 ≤ A2 n t := by rw [A2e]; linarith
      exact means (q := 12 / 10) D0 (by norm_num) (by norm_num) (lower D0 h1 h2 self) (by norm_num) (by norm_num)
    · have wl : 57 / 100 ≤ w := by
        rw [hw]; exact Real.le_sqrt_of_sq_le (by linarith)
      have h1 := A1w _ C
      have h2 : 4 / 3 - w ^ 2 ≤ A2 n t := by rw [A2e, w2]; linarith
      have B0 : 0 ≤ 4 / 3 - w ^ 2 := by have := pow_le_one₀ w0 w1 (n := 2); linarith
      refine means' D0 (by positivity) B0 (lower D0 h1 h2 self) ?_
      have := mul_nonneg (sub_nonneg.2 wl) (sub_nonneg.2 w1)
      nlinarith [mul_nonneg this w0, mul_nonneg this (mul_nonneg w0 w0), this]
  rcases le_total n 4 with n4 | n4
  · -- `2 ≤ n ≤ 4`
    have sl : 39 / 100 < s :=
      sb 2 (141 / 100) _ (by norm_num) n2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have C : (18 : ℝ) / 10 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      refine Cv n1 a0 (by norm_num) (by norm_num) h9 ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by ring⟩
      have m0 : 0 ≤ m := by linarith
      nlinarith [pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4]
    have i : 1 / 5 ≤ 1 / (n + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    refine fin _ (46 / 10) (by norm_num) sl (by norm_num) ?_ (by norm_num)
    rcases le_total v (1 / 2) with v2 | v2
    · have h1 : 18 / 10 ≤ A1 n a t := by
        have h2 := A1v _ C
        have h3 := mul_le_mul_of_nonneg_right n2 (sub_nonneg.2 v1)
        linarith
      have h2 : 7 / 10 ≤ A2 n t := by rw [A2e]; linarith
      exact means (q := 11 / 10) D0 (by norm_num) (by norm_num) (lower D0 h1 h2 self) (by norm_num) (by norm_num)
    · have wl : 7 / 10 ≤ w := by
        rw [hw]; exact Real.le_sqrt_of_sq_le (by linarith)
      have h1 := A1w _ C
      have h2 : 6 / 5 - w ^ 2 ≤ A2 n t := by rw [A2e, w2]; linarith
      have B0 : 0 ≤ 6 / 5 - w ^ 2 := by have := pow_le_one₀ w0 w1 (n := 2); linarith
      refine means' D0 (by positivity) B0 (lower D0 h1 h2 self) ?_
      have := mul_nonneg (sub_nonneg.2 wl) (sub_nonneg.2 w1)
      nlinarith [mul_nonneg this w0, mul_nonneg this (mul_nonneg w0 w0), this]
  · -- `4 ≤ n`
    have sl : 1 / 2 < s :=
      sb 4 2 _ (by norm_num) n4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have C : (9 : ℝ) / 4 ≤ 1 / (1 + a) * (n + 1 + n / (n + 1)) := by
      have n0 : 0 < n := by linarith
      refine C_ge a0 (by norm_num) h9 ?_ (key_poly n0 ?_)
      · have : 0 ≤ n / (n + 1) := div_nonneg n0.le (by linarith)
        linarith
      obtain ⟨m, rfl⟩ : ∃ m, n = 4 + m := ⟨n - 4, by ring⟩
      have m0 : 0 ≤ m := by linarith
      nlinarith [pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4]
    have i : 0 ≤ 1 / (n + 1) := div_nonneg zero_le_one (by linarith)
    refine fin _ 4 (by norm_num) sl (by norm_num) ?_ (by norm_num)
    rcases le_total v (1 / 2) with v2 | v2
    · have h1 : 9 / 4 ≤ A1 n a t := by
        have h2 := A1v _ C
        have h3 := mul_le_mul_of_nonneg_right n4 (sub_nonneg.2 v1)
        linarith
      have h2 : 1 / 2 ≤ A2 n t := by rw [A2e]; linarith
      exact means (q := 7 / 10) D0 (by norm_num) (by norm_num) (lower D0 h1 h2 self) (by norm_num) (by norm_num)
    · have wl : 7 / 10 ≤ w := by
        rw [hw]; exact Real.le_sqrt_of_sq_le (by linarith)
      have h1 := A1w _ C
      have h2 : 1 - w ^ 2 ≤ A2 n t := by rw [A2e, w2]; linarith
      have B0 : 0 ≤ 1 - w ^ 2 := by have := pow_le_one₀ w0 w1 (n := 2); linarith
      rcases le_total w (95 / 100) with wu | wu
      · refine means' D0 (by positivity) B0 (lower D0 h1 h2 self) ?_
        have := mul_nonneg (sub_nonneg.2 wl) (sub_nonneg.2 wu)
        nlinarith [mul_nonneg this w0, mul_nonneg this (mul_nonneg w0 w0), this]
      · refine means (q := 0) D0 (by positivity) B0 (lower D0 h1 h2 self) ?_ ?_
        · rw [zero_pow two_ne_zero]; exact mul_nonneg (by positivity) B0
        · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 95 / 100) wu 2
          linarith

/-- **The five facts give `E ≥ 16/9`.** -/
theorem sixteen_ninths {n a t D s E : ℝ} (n0 : 0 < n) (a0 : 0 < a) (t0 : 0 ≤ t) (D0 : 0 < D) (s0 : 0 < s)
    (h7 : s * ((1 + D) / D * (A1 n a t + D * A2 n t)) ≤ E)
    (h8 : ∀ L : ℝ, 0 < L → (D + n + (1 + n) * t) ≤ L * (1 + D) → D + (1 + a) * (1 - n) + 1 / L < n * t)
    (h9 : a * (1 + a) < n) (h12 : (1 - s) ^ 2 / s ≤ 1 / n + E / (1 + Real.sqrt n) ^ 2) : 16 / 9 ≤ E := by
  rcases le_total n 1 with n1 | n1
  · exact small n0 n1 a0 t0 D0 s0 h7 h8 h9 h12
  · exact large n1 a0 t0 D0 s0 h7 h8 h9 h12

end Start

/-! ### The five facts for the letters -/

namespace Letters

variable (v : Letters)

/-- The enlarged `t` of the proof: `(1 + a) l Y / (g f) = l T / f`. -/
noncomputable def τ : ℝ := v.l * v.T / v.f

namespace Base

variable {v} (B : v.Base)
include B

/-- The wall at `y = 0` in the normalized letters. -/
theorem aβ (L : v.J * v.f ≤ v.La) : v.l + v.e * v.f ≤ v.a * v.β := by
  have s0 := B.s0
  have J0 := B.J0
  have H0 := B.H0
  have h1 : v.f * v.s ≤ v.H * (v.n - v.a) := by
    have h2 : v.f ≤ v.La / v.J := by rw [le_div_iff₀ J0]; linarith
    rw [B.La_eq, le_div_iff₀ s0] at h2; exact h2
  have h2 : v.f * v.s * (1 + v.e) ≤ v.n - v.a := by
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + v.e by have := B.e_pos; linarith)
    have e : v.H * (v.n - v.a) * (1 + v.e) = v.n - v.a := by linear_combination (v.n - v.a) * B.H_e
    linarith
  have e : v.a * v.β * v.s = v.z * v.n - v.a := by rw [B.lam_s]; ring
  refine le_of_mul_le_mul_right ?_ s0
  rw [e]
  have hf := B.f_eq
  have e2 : (v.l + v.e * v.f) * v.s = v.f * v.s * (1 + v.e) - v.n * v.s := by linear_combination (-v.s) * hf
  have e3 : v.z * v.n - v.a = v.n - v.a - v.n * v.s := by unfold Letters.z; ring
  linarith

theorem τ_pos : 0 < v.τ := div_pos (mul_pos B.l_pos B.T_pos) B.f0

theorem t0_lt_τ (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) : v.t0 < v.τ := by
  unfold Letters.τ
  rw [lt_div_iff₀ B.f0]
  have := B.T_gt JK bs1
  linarith

/-- `lΛ = j f` and `Λ = Δ + (1 + j) f`, with `j = τ / (1 + a)`. -/
theorem Λ_eq : v.l * v.Λ = v.τ / (1 + v.a) * v.f ∧ v.Λ = v.Δ + (1 + v.τ / (1 + v.a)) * v.f := by
  have a1 := B.a1_pos.ne'
  have U0 := B.U_pos.ne'
  have f0 := B.f0.ne'
  have ΛT : v.Λ = v.T / (1 + v.a) := by
    unfold Letters.Λ Letters.Y; rw [g_eq]; field_simp
  have h1 : v.l * v.Λ = v.τ / (1 + v.a) * v.f := by
    rw [ΛT]; unfold Letters.τ; field_simp
  refine ⟨h1, ?_⟩
  have gΛ : v.g * v.Λ = v.Y := by
    have := B.g_pos.ne'
    unfold Letters.Λ; field_simp
  have e : v.Λ = v.g * v.Λ + v.l * v.Λ := by unfold Letters.l; ring
  rw [h1, gΛ] at e
  unfold Letters.Δ; linarith

theorem n_lt_f : v.n < v.f := by
  have := B.l_pos; rw [B.f_eq]; linarith

/-- The first lower bound of `E`. -/
theorem seven (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (L : v.J * v.f ≤ v.La) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) :
    v.s * ((1 + v.Δ) / v.Δ * (Start.A1 v.n v.a v.τ + v.Δ * Start.A2 v.n v.τ)) ≤ v.E := by
  have D0 := B.Δ_pos S H4
  have n0 := B.n_pos
  have a0 := B.a_pos
  have a1 := B.a1_pos
  have N0 := B.N_pos
  have g0 := B.g_pos
  have l0 := B.l_pos
  have τ0 := B.τ_pos
  have Λ0 := B.Λ_pos
  have f0 := B.f0
  have s0 := B.s0
  have nf := B.n_lt_f
  have fY := B.f_lt_Y S H4
  obtain ⟨lΛ, Λe⟩ := B.Λ_eq
  obtain ⟨j, hj⟩ : ∃ j, j = v.τ / (1 + v.a) := ⟨_, rfl⟩
  rw [← hj] at lΛ Λe
  have j0 : 0 < j := by rw [hj]; positivity
  have t1 : 0 < 1 + v.τ := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (1 + v.τ) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = u * j := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qj : q ≤ j := by
    rw [hq]; refine mul_le_of_le_one_left j0.le ?_
    rw [hu, div_le_one t1]; linarith
  -- `β ≥ l/a + u f`
  have ua : u * v.a ≤ v.e := by
    have h1 := B.t0_lt_τ JK bs1
    have h2 := B.t0_e
    have h3 := mul_le_mul_of_nonneg_left (show 1 + v.t0 ≤ 1 + v.τ by linarith) B.e_pos.le
    rw [h2] at h3
    rw [hu, div_mul_eq_mul_div, one_mul, div_le_iff₀ t1]; exact h3
  have hβ : v.l / v.a + u * v.f ≤ v.β := by
    have h1 := B.aβ L
    have h2 := mul_le_mul_of_nonneg_right ua f0.le
    have e : v.l / v.a + u * v.f = (v.l + u * v.a * v.f) / v.a := by
      have := a0.ne'
      field_simp
    rw [e, div_le_iff₀ a0]; linarith
  have h1 : j / v.a + u * ((1 + j) * v.n + v.Δ + j + (1 + j) * v.l) ≤ v.Λ * v.β / v.n := by
    have h2 := mul_le_mul_of_nonneg_left hβ (div_nonneg Λ0.le n0.le)
    have e : v.Λ / v.n * (v.l / v.a + u * v.f) = v.l * v.Λ / (v.a * v.n) + u * (v.f * v.Λ / v.n) := by
      have := a0.ne'
      have := n0.ne'
      field_simp
    have e2 : v.Λ / v.n * v.β = v.Λ * v.β / v.n := by ring
    rw [e, e2, lΛ] at h2
    have h3 : j / v.a ≤ j * v.f / (v.a * v.n) := by
      rw [div_le_div_iff₀ a0 (mul_pos a0 n0)]
      have := mul_le_mul_of_nonneg_left nf.le (mul_nonneg j0.le a0.le)
      linarith
    have h4 : (1 + j) * v.n + v.Δ + j + (1 + j) * v.l ≤ v.f * v.Λ / v.n := by
      have e3 : v.f * v.Λ / v.n = v.Λ + j * v.f / v.n := by
        rw [show v.f * v.Λ = v.n * v.Λ + v.l * v.Λ by rw [B.f_eq]; ring, lΛ]
        have := n0.ne'
        field_simp
      have h5 : j ≤ j * v.f / v.n := by
        rw [le_div_iff₀ n0]; exact mul_le_mul_of_nonneg_left nf.le j0.le
      have e4 : v.Λ = v.Δ + (1 + j) * v.n + (1 + j) * v.l := by rw [Λe, B.f_eq]; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 u0.le
    linarith
  have h2 : v.Δ * (1 + v.l / v.g) / (v.n + 1) ≤ v.Λ * v.Δ / (v.n * v.N) := by
    have e : 1 + v.l / v.g = 1 / v.g := by
      have := g0.ne'
      unfold Letters.l; field_simp; ring
    have nU : v.n * v.U ≤ v.Y := by
      have U1 : v.U ≤ 1 := by
        have := mul_le_mul B.i1.le B.H1.le B.H0.le zero_le_one
        unfold Letters.U; linarith
      have := mul_le_of_le_one_right n0.le U1
      linarith
    have h3 : 1 / (v.g * (v.n + 1)) ≤ v.Λ / (v.n * v.N) := by
      have e2 : v.Λ / (v.n * v.N) = v.Y / (v.g * (v.n * v.N)) := by unfold Letters.Λ; rw [div_div]
      rw [e2, div_le_div_iff₀ (mul_pos g0 (by linarith)) (mul_pos g0 (mul_pos n0 N0))]
      have h4 : v.n * v.N ≤ v.Y * (v.n + 1) := by unfold Letters.N; linarith
      have := mul_le_mul_of_nonneg_left h4 g0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 D0.le
    have e3 : v.Δ * (1 / v.g) / (v.n + 1) = v.Δ * (1 / (v.g * (v.n + 1))) := by
      have := g0.ne'
      field_simp
    have e4 : v.Δ * (v.Λ / (v.n * v.N)) = v.Λ * v.Δ / (v.n * v.N) := by ring
    rw [e, e3, ← e4]; exact h4
  have h3 : q * v.n / (v.n + 1) ≤ u * (1 + j) * v.l + v.Δ * (v.l / v.g) / (v.n + 1) := by
    have Dn : 0 < v.Δ + v.n := by linarith
    have k1 : q * v.n / (v.Δ + v.n) ≤ u * (1 + j) * v.l := by
      have e : u * (1 + j) * v.l = q * ((1 + j) * v.f) / v.Λ := by
        have := Λ0.ne'
        have l' : v.l = j * v.f / v.Λ := by rw [← lΛ]; field_simp
        rw [l', hq]; ring
      rw [e, div_le_div_iff₀ Dn Λ0]
      have h4 : v.n ≤ (1 + j) * v.f := by
        have := mul_nonneg j0.le f0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg q0.le D0.le)
      rw [Λe]; linarith
    have k2 : q * v.n / (v.Δ + v.n) ≤ v.l / v.g := by
      have e : v.l / v.g = j * v.f / v.Y := by
        have gΛ : v.Λ = v.Y / v.g := rfl
        have Y0 := B.Y_pos.ne'
        have g0' := g0.ne'
        rw [← lΛ, gΛ]; field_simp
      have Ye : v.Y = v.Δ + v.f := by unfold Letters.Δ; ring
      rw [e, div_le_div_iff₀ Dn B.Y_pos, Ye]
      have h4 : v.n * (v.Δ + v.f) ≤ v.f * (v.Δ + v.n) := by
        have := mul_le_mul_of_nonneg_right nf.le D0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 q0.le
      have h6 := mul_le_mul_of_nonneg_right qj (mul_nonneg f0.le Dn.le)
      linarith
    have h4 : v.Δ * (q * v.n / (v.Δ + v.n)) / (v.n + 1) ≤ v.Δ * (v.l / v.g) / (v.n + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k2 D0.le) (by linarith)
    have h5 : q * v.n / (v.n + 1) ≤ q * v.n / (v.Δ + v.n) + v.Δ * (q * v.n / (v.Δ + v.n)) / (v.n + 1) := by
      have e : q * v.n / (v.Δ + v.n) + v.Δ * (q * v.n / (v.Δ + v.n)) / (v.n + 1)
          = q * v.n / (v.n + 1) * ((v.n + 1 + v.Δ) / (v.Δ + v.n)) := by
        have := Dn.ne'
        have : v.n + 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      refine le_mul_of_one_le_right (div_nonneg (mul_nonneg q0.le n0.le) (by linarith)) ?_
      rw [one_le_div Dn]; linarith
    linarith
  have sum : Start.A1 v.n v.a v.τ + v.Δ * Start.A2 v.n v.τ ≤ v.Λ * (v.β + v.Δ / v.N) / v.n := by
    have e : v.Λ * (v.β + v.Δ / v.N) / v.n = v.Λ * v.β / v.n + v.Λ * v.Δ / (v.n * v.N) := by
      have := n0.ne'
      have := N0.ne'
      field_simp
    have uj : u * j = q := hq.symm
    have un : v.n * u + q * v.n = u * (1 + j) * v.n := by rw [hq]; ring
    have A1e : Start.A1 v.n v.a v.τ = v.n * u + q * v.n + q + q * v.n / (v.n + 1) + j / v.a := by
      have e1 : v.τ / (1 + v.τ) * (1 / (1 + v.a)) = q := by rw [hq, hu, hj]; ring
      have e2 : 1 / (1 + v.a) * v.τ / v.a = j / v.a := by rw [hj]; ring
      unfold Start.A1
      rw [e1, e2, ← hu]; ring
    have A2e : v.Δ * Start.A2 v.n v.τ = v.Δ * u + v.Δ / (v.n + 1) := by
      unfold Start.A2; rw [← hu]; ring
    have e5 : v.Δ * (1 + v.l / v.g) / (v.n + 1) = v.Δ / (v.n + 1) + v.Δ * (v.l / v.g) / (v.n + 1) := by ring
    rw [e, A1e, A2e]
    linarith
  have h4 := mul_le_mul_of_nonneg_left sum (show 0 ≤ v.s * ((1 + v.Δ) / v.Δ) by positivity)
  have e : v.s * ((1 + v.Δ) / v.Δ) * (v.Λ * (v.β + v.Δ / v.N) / v.n) = v.E := by
    rw [B.E_eq_norm D0]
    have := g0.ne'
    have := n0.ne'
    have := D0.ne'
    have := N0.ne'
    unfold Letters.Λ Letters.W; field_simp
  rw [e, mul_assoc] at h4
  exact h4

theorem eight (S : v.x ≤ v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m) (E2 : 0 < v.E2) (JK : v.J + v.k < 1)
    (bs1 : v.b * v.s1 < v.m) (H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h)) (L : ℝ) (L0 : 0 < L)
    (hL : v.Δ + v.n + (1 + v.n) * v.τ ≤ L * (1 + v.Δ)) : v.Δ + (1 + v.a) * (1 - v.n) + 1 / L < v.n * v.τ := by
  have D0 := B.Δ_pos S H4
  have Y0 := B.Y_pos
  have g0 := B.g_pos
  have Λ0 := B.Λ_pos
  have f0 := B.f0
  have a0 := B.a_pos
  have n0 := B.n_pos
  have τ0 := B.τ_pos
  have l0 := B.l_pos
  have fY := B.f_lt_Y S H4
  obtain ⟨lΛ, Λe⟩ := B.Λ_eq
  have nf := B.n_lt_f
  -- `Λ ≤ Δ + n + (1 + n) τ`
  have Λle : v.Λ ≤ L * (1 + v.Δ) := by
    obtain ⟨j, hj⟩ : ∃ j, j = v.τ / (1 + v.a) := ⟨_, rfl⟩
    rw [← hj] at lΛ Λe
    have j0 : 0 < j := by have := B.a1_pos; rw [hj]; positivity
    have jτ : j ≤ v.τ := by rw [hj]; exact div_le_self τ0.le (by linarith)
    have h1 : (1 + j) * v.l ≤ j := by
      refine le_of_mul_le_mul_right ?_ f0
      have h2 : (1 + j) * v.f ≤ v.Λ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 l0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right jτ (show 0 ≤ 1 + v.n by linarith)
    have e : v.Λ = v.Δ + (1 + j) * v.n + (1 + j) * v.l := by rw [Λe, B.f_eq]; ring
    linarith
  have h1 := B.WW_lt S H3 H4 E2 JK bs1 H7
  have t := B.t0_lt_τ JK bs1
  have ds : 0 < v.n - v.a * v.U := by rw [← B.ds_eq]; exact mul_pos B.d0 B.s0
  have h2 : v.W * (v.W + v.n) < (1 + v.a + v.τ) * v.Y * (v.n - v.a * v.U) :=
    h1.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Y0.le) ds.le)
  have Wn : v.W + v.n = v.Y * (1 + 1 / v.Λ) := by
    rw [← B.N_aU]
    have := Y0.ne'
    have := g0.ne'
    unfold Letters.N Letters.Λ; rw [g_eq]; rw [g_eq] at g0
    have := g0.ne'
    field_simp; ring
  have h3 : v.W + v.W / v.Λ < (1 + v.a + v.τ) * (v.n - v.a * v.U) := by
    refine lt_of_mul_lt_mul_left (a := v.Y) ?_ Y0.le
    have e : v.Y * (v.W + v.W / v.Λ) = v.W * (v.W + v.n) := by rw [Wn]; ring
    rw [e]; linarith
  have h4 : 1 / L ≤ v.W / v.Λ := by
    rw [div_le_div_iff₀ L0 Λ0]; unfold Letters.W; linarith
  -- `a (p g τ - l) ≥ 0`
  have h5 : v.l * (1 + v.a) ≤ v.τ * v.g - 0 := by
    have e : v.τ * v.g = v.l * (1 + v.a) * (v.Y / v.f) := by
      unfold Letters.τ Letters.Y; rw [g_eq]; ring
    rw [sub_zero, e]
    refine le_mul_of_one_le_right (mul_nonneg l0.le B.a1_pos.le) ?_
    rw [one_le_div f0]; exact fY.le
  have h6 : v.a * v.l ≤ v.a * (v.τ * v.U) := by
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    refine le_of_mul_le_mul_right ?_ B.a1_pos
    have e : v.τ * v.U * (1 + v.a) = v.τ * v.g := by rw [g_eq]; ring
    linarith
  have e : (1 + v.a + v.τ) * (v.n - v.a * v.U) = (1 + v.a) * v.n + v.n * v.τ - v.a * v.g - v.a * (v.τ * v.U) := by
    rw [g_eq]; ring
  have eg : v.a * v.g = v.a - v.a * v.l := by unfold Letters.l; ring
  have eW : v.W = 1 + v.Δ := rfl
  linarith

theorem nine (H2 : v.c * v.z < v.J * v.H) (L : v.J * v.f ≤ v.La) : v.a < v.z * v.n ∧ v.a * (1 + v.a) < v.n := by
  have a0 := B.a_pos
  have h1 : 0 < v.a * v.β := lt_of_lt_of_le (add_pos B.l_pos (mul_pos B.e_pos B.f0)) (B.aβ L)
  have h2 : v.a < v.z * v.n := by
    rw [B.lam_s]
    have := mul_pos B.s0 h1
    linarith
  refine ⟨h2, ?_⟩
  have h3 := B.a_z H2
  have h4 : v.z * (1 + v.a) ≤ 1 := by unfold Letters.z at h3 ⊢; linarith
  have h5 := mul_lt_mul_of_pos_right h2 B.a1_pos
  have h6 := mul_le_mul_of_nonneg_right h4 B.n_pos.le
  linarith

theorem twelve (S : v.x ≤ v.H) (H2 : v.c * v.z < v.J * v.H) (H4 : v.f < v.i * v.m) (L : v.J * v.f ≤ v.La) :
    (1 - v.s) ^ 2 / v.s ≤ 1 / v.n + v.E / (1 + Real.sqrt v.n) ^ 2 := by
  have D0 := B.Δ_pos S H4
  have s0 := B.s0
  have n0 := B.n_pos
  have g0 := B.g_pos
  have a0 := B.a_pos
  have N0 := B.N_pos
  have Y0 := B.Y_pos
  have nf := B.n_lt_f
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt v.n := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r2 : r ^ 2 = v.n := by rw [hr]; exact Real.sq_sqrt n0.le
  rw [← hr]
  have β0 : 0 < v.β := by
    have h1 : 0 < v.a * v.β := lt_of_lt_of_le (add_pos B.l_pos (mul_pos B.e_pos B.f0)) (B.aβ L)
    exact pos_of_mul_pos_right h1 a0.le
  have h1 : (1 + r) ^ 2 ≤ v.Y * v.W / v.Δ := by
    have Ye : v.Y = v.Δ + v.f := by unfold Letters.Δ; ring
    have l' : 0 ≤ v.f - r ^ 2 := by rw [r2]; linarith
    rw [le_div_iff₀ D0, Ye]
    unfold Letters.W
    have := mul_nonneg l' (show 0 ≤ 1 + v.Δ by linarith)
    have := sq_nonneg (v.Δ - r)
    linarith
  have h2 : v.s * v.β / v.n * (1 + r) ^ 2 ≤ v.E := by
    rw [B.E_eq_norm D0]
    have h3 : v.s * v.β / v.n ≤ v.s / (v.g * v.n) * (v.β + v.Δ / v.N) := by
      have h4 : v.s / v.n ≤ v.s / (v.g * v.n) :=
        div_le_div_of_nonneg_left s0.le (mul_pos g0 n0) (mul_le_of_le_one_left n0.le B.g_lt_one.le)
      have h5 : v.β ≤ v.β + v.Δ / v.N := le_add_of_nonneg_right (div_nonneg D0.le N0.le)
      have e : v.s * v.β / v.n = v.s / v.n * v.β := by ring
      rw [e]
      exact mul_le_mul h4 h5 β0.le (div_nonneg s0.le (mul_nonneg g0.le n0.le))
    refine mul_le_mul h3 h1 (sq_nonneg _) (le_trans ?_ h3)
    exact div_nonneg (mul_nonneg s0.le β0.le) n0.le
  have h3 : (1 - v.s) ^ 2 * v.n / v.s - 1 ≤ v.s * v.β := by
    have h4 := B.a_z H2
    have h5 : (1 - v.s) ^ 2 * v.n / v.s ≤ v.z * v.n / v.a := by
      rw [div_le_div_iff₀ s0 a0]
      have h6 := mul_le_mul_of_nonneg_left h4.le (mul_nonneg B.z0.le n0.le)
      have e : (1 - v.s) = v.z := rfl
      rw [e]; linarith
    have e : v.z * v.n / v.a = 1 + v.s * v.β := by
      rw [B.lam_s]; field_simp
    linarith
  have h4 : ((1 - v.s) ^ 2 * v.n / v.s - 1) / v.n * (1 + r) ^ 2 ≤ v.E :=
    le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 n0.le) (sq_nonneg _)) h2
  have h5 : ((1 - v.s) ^ 2 * v.n / v.s - 1) / v.n ≤ v.E / (1 + r) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact h4
  have e : ((1 - v.s) ^ 2 * v.n / v.s - 1) / v.n = (1 - v.s) ^ 2 / v.s - 1 / v.n := by
    have := n0.ne'
    have := s0.ne'
    field_simp
  linarith

/-- **`E ≥ 16/9`** in the last case with `La ≥ J f`. -/
theorem start_bound (S : v.x ≤ v.H) (H2 : v.c * v.z < v.J * v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m)
    (L : v.J * v.f ≤ v.La) (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m)
    (H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h)) : 16 / 9 ≤ v.E := by
  have E2 := (B.pos_of_start L).1
  exact Start.sixteen_ninths B.n_pos B.a_pos B.τ_pos.le (B.Δ_pos S H4) B.s0 (B.seven S H4 L JK bs1)
    (B.eight S H3 H4 E2 JK bs1 H7) (B.nine H2 L).2 (B.twelve S H2 H4 L)

end Base

end Letters

end MinimalityExtra.PentagonalBipyramid.ProductBound
