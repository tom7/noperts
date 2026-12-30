module

public import MinimalityExtra.PentagonalBipyramid.FourLetterCover

/-!
# A four-letter inequality: the whole range

The ranges `n ≥ 3/2`, `n ≤ 1/4` and `t ≥ 4` are done by hand; the rest is the box cover.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.FourLetters

variable {n a l t B D : ℝ}

/-- The two brackets, from a lower bound of `√f`. -/
theorem bracket_ge (r : ℝ) (D0 : 0 < D) (h : r ^ 2 ≤ n + l) : (1 + r) ^ 2 ≤ (1 + D) * (1 + (n + l) / D) := by
  rw [bracket_eq D0]
  have h1 : 2 * r - D ≤ (n + l) / D := by
    rw [le_div_iff₀ D0]
    have := sq_nonneg (D - r)
    linarith
  linarith

/-- `value` from bounds of its parts. -/
theorem value_bound {H R X Y : ℝ} (H0 : 0 ≤ H) (R0 : 0 ≤ R) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hH : H ≤ (1 + t) / (1 + t + a))
    (hR : R ≤ 1 - a / n) (hX : X ≤ B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)))
    (hY : Y ≤ 1 / ((1 - l) * (n + l + (1 - l) / (1 + a)))) (h : 16 / 9 ≤ H * R * (X + Y)) : 16 / 9 ≤ value n a l t B D := by
  unfold value
  exact h.trans (mul_le_mul (mul_le_mul hH hR R0 (H0.trans hH)) (add_le_add hX hY) (add_nonneg X0 Y0)
    (mul_nonneg (H0.trans hH) (R0.trans hR)))

theorem Adm.a_le (A : Adm n a l t B D) : a + a ^ 2 * (1 + B) ≤ n := by
  have := A.Bc
  linarith

theorem case_big_n (A : Adm n a l t B D) (hn : 3 / 2 ≤ n) : 16 / 9 ≤ value n a l t B D := by
  have a00 := A.a0
  have t00 := A.t0
  have l00 := A.l0
  have l11 := A.l1
  have n00 : 0 < n := by linarith
  have D0 := A.D0
  have B1 : 25 / 27 * n ≤ B := by
    rcases le_or_gt 0 (delta n l t) with d | d
    · have := A.Bp d
      linarith
    · have h1 := A.Bn d
      have t1 : t < 1 := by
        by_contra c
        have c' := not_lt.1 c
        have w : 0 ≤ (n + 1) * t - 1 := by
          have := mul_le_mul_of_nonneg_left c' (show 0 ≤ n + 1 by linarith)
          linarith
        have : 0 ≤ delta n l t := by
          unfold delta
          exact add_nonneg (mul_nonneg (div_nonneg t00 (by linarith)) w) (div_nonneg (mul_nonneg t00 l00) n00.le)
        linarith
      have t1' : 0 < 1 - t := by linarith
      have h2 : -(1 / (4 * n + 3)) ≤ delta n l t / (1 - t) := by
        have h3 : t / (1 + t) * ((n + 1) * t - 1) ≤ delta n l t := by
          unfold delta
          have := div_nonneg (mul_nonneg t00 l00) n00.le
          linarith
        refine le_trans ?_ (div_le_div_of_nonneg_right h3 t1'.le)
        have q : (4 * n + 3) * t * (1 - (n + 1) * t) ≤ 1 - t ^ 2 := by
          have h4 := sq_nonneg (2 * (4 * n ^ 2 + 7 * n + 2) * t - (4 * n + 3))
          have p : 0 < 4 * n ^ 2 + 7 * n + 2 := by positivity
          refine le_of_sub_nonneg ?_
          have e : 4 * (4 * n ^ 2 + 7 * n + 2) * (1 - t ^ 2 - (4 * n + 3) * t * (1 - (n + 1) * t))
              = (2 * (4 * n ^ 2 + 7 * n + 2) * t - (4 * n + 3)) ^ 2 + (4 * n - 1) := by ring
          refine nonneg_of_mul_nonneg_right (a := 4 * (4 * n ^ 2 + 7 * n + 2)) ?_ (by linarith)
          rw [e]; linarith
        have e : t / (1 + t) * ((n + 1) * t - 1) / (1 - t) = t * ((n + 1) * t - 1) / (1 - t ^ 2) := by
          have : 1 + t ≠ 0 := by positivity
          have := t1'.ne'
          have : (1 : ℝ) - t ^ 2 = (1 + t) * (1 - t) := by ring
          rw [this]; field_simp
        have t2 : 0 < 1 - t ^ 2 := by
          have := mul_pos t1' (show 0 < 1 + t by linarith)
          linarith
        rw [e, ← neg_div, div_le_div_iff₀ (by positivity) t2]
        linarith
      have h5 : 1 / (4 * n + 3) ≤ 2 / 27 * n := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul hn (show 9 ≤ 4 * n + 3 by linarith) (by norm_num) n00.le
        linarith
      linarith
  have aa : a * (1 + 95 / 100 * n) ≤ n := by
    by_contra c
    have c' := not_le.1 c
    have p : 0 < 1 + 95 / 100 * n := by positivity
    have h1 : n / (1 + 95 / 100 * n) < a := (div_lt_iff₀ p).2 c'
    obtain ⟨y, hy⟩ : ∃ y, y = n / (1 + 95 / 100 * n) := ⟨_, rfl⟩
    rw [← hy] at h1
    have y0 : 0 < y := by rw [hy]; positivity
    have yn : y * (1 + 95 / 100 * n) = n := by rw [hy]; exact div_mul_cancel₀ _ p.ne'
    have h2 : 95 / 100 * (1 + 95 / 100 * n) ≤ 1 + B := by linarith
    have h3 : n ≤ y + y ^ 2 * (1 + B) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
      have e : y ^ 2 * (95 / 100 * (1 + 95 / 100 * n)) = 95 / 100 * y * n := by
        linear_combination 95 / 100 * y * yn
      have e2 : y + 95 / 100 * y * n = n := by linear_combination yn
      linarith
    have h4 : y ^ 2 * (1 + B) ≤ a ^ 2 * (1 + B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y0.le h1.le 2) (by have := A.B0; linarith)
    have := A.a_le
    linarith
  have p : 0 < 1 + 195 / 100 * n := by positivity
  have HR : 36 / 100 ≤ (1 + t) / (1 + t + a) * (1 - a / n) := by
    have H1 : 1 / (1 + a) ≤ (1 + t) / (1 + t + a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_nonneg a00 t00
      linarith
    have R1 : a / n ≤ 1 / (1 + 95 / 100 * n) := by
      rw [div_le_div_iff₀ n00 (by positivity)]; linarith
    have R2 : 0 ≤ 1 - 1 / (1 + 95 / 100 * n) := by
      have : 1 / (1 + 95 / 100 * n) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have H2 : (1 + 95 / 100 * n) / (1 + 195 / 100 * n) ≤ 1 / (1 + a) := by
      rw [div_le_div_iff₀ p (by linarith)]; linarith
    have e : (1 + 95 / 100 * n) / (1 + 195 / 100 * n) * (1 - 1 / (1 + 95 / 100 * n)) = 95 / 100 * n / (1 + 195 / 100 * n) := by
      have : (1 : ℝ) + 95 / 100 * n ≠ 0 := by positivity
      have := p.ne'
      field_simp
      ring
    have h36 : 36 / 100 ≤ 95 / 100 * n / (1 + 195 / 100 * n) := by
      rw [le_div_iff₀ p]; linarith
    refine h36.trans ?_
    rw [← e]
    exact mul_le_mul (H2.trans H1) (by linarith) R2 (div_nonneg (by linarith) (by linarith))
  have r : (12247 / 10000 : ℝ) ^ 2 ≤ n := by
    have : (12247 / 10000 : ℝ) ^ 2 ≤ 3 / 2 := by norm_num
    linarith
  obtain ⟨s, s0, s2⟩ : ∃ s : ℝ, 12247 / 10000 ≤ s ∧ s ^ 2 = n := by
    refine ⟨Real.sqrt n, ?_, Real.sq_sqrt n00.le⟩
    exact Real.le_sqrt_of_sq_le r
  have s00 : 0 ≤ s := le_trans (by norm_num) s0
  have gf : 0 < (1 - l) * (n + l) := mul_pos (by linarith) (by linarith)
  have gfn : (1 - l) * (n + l) ≤ n := by
    have := mul_nonneg l00 (show 0 ≤ n - 1 by linarith)
    have := sq_nonneg l
    linarith
  have X : 25 / 27 * (1 + s) ^ 2 ≤ B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)) := by
    rw [le_div_iff₀ gf]
    have h1 := bracket_ge (n := n) (l := l) s D0 (by linarith)
    have h2 := mul_le_mul B1 h1 (sq_nonneg _) A.B0
    have h3 := mul_le_mul_of_nonneg_left gfn (show 0 ≤ 25 / 27 * (1 + s) ^ 2 by positivity)
    linarith
  have Y : 1 / (n + 1) ≤ 1 / ((1 - l) * (n + l + (1 - l) / (1 + a))) := by
    have e : (1 - l) / (1 + a) ≤ 1 - l := div_le_self (by linarith) (by linarith)
    have e0 : 0 ≤ (1 - l) / (1 + a) := div_nonneg (by linarith) (by linarith)
    refine one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) ?_
    have := mul_le_mul (show 1 - l ≤ 1 by linarith) (show n + l + (1 - l) / (1 + a) ≤ n + 1 by linarith)
      (by linarith) zero_le_one
    linarith
  refine value_bound (H := (1 + t) / (1 + t + a)) (R := 1 - a / n) (X := 25 / 27 * (1 + s) ^ 2) (Y := 1 / (n + 1))
    (div_nonneg (by linarith) (by linarith)) ?_ (by positivity) (by positivity) le_rfl le_rfl X Y ?_
  · have : a / n ≤ 1 := by
      rw [div_le_one n00]
      have := mul_nonneg a00 n00.le
      linarith
    linarith
  have br : 4963 / 1000 ≤ 25 / 27 * (1 + s) ^ 2 + 1 / (n + 1) := by
    have h1 : 1 + n + 2 * (12247 / 10000) ≤ (1 + s) ^ 2 := by
      have e : (1 + s) ^ 2 = 1 + n + 2 * s := by rw [← s2]; ring
      linarith
    have h2 : 4963 / 1000 - 25 / 27 * (1 + n + 2 * (12247 / 10000)) ≤ 1 / (n + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_nonneg (show 0 ≤ n - 3 / 2 by linarith) (show 0 ≤ n by linarith)
      linarith
    linarith
  have := mul_le_mul HR br (by norm_num) (le_trans (by norm_num) HR)
  linarith

theorem case_small_n (A : Adm n a l t B D) (hn : n ≤ 1 / 4) (h1 : 1 < n * (1 + a + t)) : 16 / 9 ≤ value n a l t B D := by
  have a00 := A.a0
  have t00 := A.t0
  have l00 := A.l0
  have l11 := A.l1
  have n00 : 0 < n := lt_of_le_of_lt a00 A.an
  have D0 := A.D0
  have an := A.an
  have nt : 1 - n - n ^ 2 ≤ n * t := by
    have := mul_le_mul_of_nonneg_right an.le n00.le
    linarith
  have t11 : 11 / 4 ≤ t := by
    refine le_of_mul_le_mul_left ?_ n00
    have h2 := mul_le_mul hn hn n00.le (by norm_num)
    linarith
  have v : 11 / 15 ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have d : 65 / 100 * t ≤ delta n l t := by
    have h2 : 0 ≤ t * l / n := div_nonneg (mul_nonneg t00 l00) n00.le
    -- `(n + 2) t / (1 + t) - 1 ≥ .65`
    have h3 : 65 / 100 * (1 + t) ≤ (n + 1) * t - 1 := by
      have h4 := mul_nonneg (show 0 ≤ 1 / 4 - n by linarith) (show 0 ≤ t by linarith)
      have h8 : 165 / 100 * n ≤ (n + 35 / 100) * (n * t) := by
        have h6 := mul_le_mul_of_nonneg_left nt (show 0 ≤ n + 35 / 100 by linarith)
        have q1 := mul_nonneg (show 0 ≤ 1 / 4 - n by linarith) n00.le
        have q2 := mul_nonneg q1 n00.le
        linarith
      have h9 : 165 / 100 ≤ (n + 35 / 100) * t := by
        refine le_of_mul_le_mul_left ?_ n00
        linarith
      linarith
    have h4 : t * (65 / 100) ≤ t / (1 + t) * ((n + 1) * t - 1) := by
      have e : t / (1 + t) * ((n + 1) * t - 1) = t * (((n + 1) * t - 1) / (1 + t)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith)).2 h3) t00
    unfold delta; linarith
  have B1 : n + 65 / 100 * t ≤ B := by
    have := A.Bp (le_trans (by positivity) d)
    linarith
  have nB : 44 / 100 ≤ n * B := by
    have h2 := mul_le_mul_of_nonneg_left B1 n00.le
    have h3 := mul_nonneg (show 0 ≤ 1 / 4 - n by linarith) n00.le
    have h4 := sq_nonneg n
    linarith
  have B2 : 176 / 100 ≤ B := by
    refine le_of_mul_le_mul_left ?_ n00
    linarith
  have aa : a ≤ 76 / 100 * n := by
    by_contra c
    have c' := not_le.1 c
    have h2 : (76 / 100 * n) ^ 2 * (1 + B) ≤ a ^ 2 * (1 + B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c'.le 2) (by have := A.B0; linarith)
    have h3 := mul_le_mul_of_nonneg_left nB (show 0 ≤ (76 / 100 : ℝ) ^ 2 * n by positivity)
    have h4 := A.a_le
    have h5 := sq_nonneg n
    linarith
  have gf : 0 < (1 - l) * (n + l) := mul_pos (by linarith) (by linarith)
  have gf2 : (1 - l) * (n + l) ≤ 25 / 64 := by
    have h2 := sq_nonneg (1 - n - 2 * l)
    have h3 := pow_le_pow_left₀ (show 0 ≤ 1 + n by linarith) (show 1 + n ≤ 5 / 4 by linarith) 2
    linarith
  have X : 176 / 100 * (26 / 10) ^ 2 ≤ B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)) := by
    rw [le_div_iff₀ gf]
    have f0 : 0 ≤ n + l := by linarith
    have r2 := Real.sq_sqrt f0
    have r0 := Real.sqrt_nonneg (n + l)
    have h1 := bracket_ge (n := n) (l := l) _ D0 r2.le
    have h6 : (26 / 10) ^ 2 * ((1 - l) * (n + l)) ≤ (1 + Real.sqrt (n + l)) ^ 2 := by
      have g0 : 0 ≤ 1 - l := by linarith
      have q0 := Real.sqrt_nonneg (1 - l)
      have q2 := Real.sq_sqrt g0
      have q1 : Real.sqrt (1 - l) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have qr : Real.sqrt (1 - l) * Real.sqrt (n + l) ≤ 5 / 8 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
        rw [mul_pow, q2, r2]; linarith
      have qr' : Real.sqrt (1 - l) * Real.sqrt (n + l) ≤ Real.sqrt (n + l) := mul_le_of_le_one_left r0 q1
      have e : (26 / 10) ^ 2 * ((1 - l) * (n + l)) = (26 / 10 * (Real.sqrt (1 - l) * Real.sqrt (n + l))) ^ 2 := by
        rw [mul_pow, mul_pow, q2, r2]
      rw [e]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg q0 r0)) (by linarith) 2
    have h2 := mul_le_mul B2 (h6.trans h1) (mul_nonneg (by norm_num) gf.le) A.B0
    linarith
  have H1 : 8 / 10 ≤ (1 + t) / (1 + t + a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have R1 : 24 / 100 ≤ 1 - a / n := by
    have : a / n ≤ 76 / 100 := (div_le_iff₀ n00).2 aa
    linarith
  have Y0 : 0 ≤ 1 / ((1 - l) * (n + l + (1 - l) / (1 + a))) :=
    one_div_nonneg.2 (mul_nonneg (by linarith) (add_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))))
  refine value_bound (H := 8 / 10) (R := 24 / 100) (X := 176 / 100 * (26 / 10) ^ 2) (Y := 0) (by norm_num) (by norm_num)
    (by norm_num) le_rfl H1 R1 X Y0 (by norm_num)

theorem case_big_t (A : Adm n a l t B D) (hn : 1 / 4 ≤ n) (hn' : n ≤ 3 / 2) (ht : 4 ≤ t) : 16 / 9 ≤ value n a l t B D := by
  have a00 := A.a0
  have t00 := A.t0
  have l00 := A.l0
  have l11 := A.l1
  have n00 : 0 < n := by linarith
  have D0 := A.D0
  have v : 8 / 10 ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have d : 32 / 10 ≤ delta n l t := by
    have h2 : 0 ≤ t * l / n := div_nonneg (mul_nonneg t00 l00) n00.le
    have h3 : 4 ≤ (n + 1) * t - 1 := by
      have := mul_le_mul (show 5 / 4 ≤ n + 1 by linarith) ht (by norm_num) (by linarith)
      linarith
    have h4 := mul_le_mul v h3 (by norm_num) (le_trans (by norm_num) v)
    unfold delta; linarith
  have B1 : n + 32 / 10 ≤ B := by
    have := A.Bp (le_trans (by norm_num) d)
    linarith
  have a1 : a ≤ 1 := by
    by_contra c
    have c' := not_le.1 c
    have h2 := pow_le_pow_left₀ zero_le_one c'.le 2
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + B by have := A.B0; linarith) (sq_nonneg a)
    have := A.a_le
    linarith
  have aa : a ≤ 625 / 1000 * n := by
    by_contra c
    have c' := not_le.1 c
    have h2 : (625 / 1000 * n) ^ 2 * (1 + B) ≤ a ^ 2 * (1 + B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c'.le 2) (by have := A.B0; linarith)
    have h3 := mul_le_mul_of_nonneg_left (show n + 42 / 10 ≤ 1 + B by linarith) (sq_nonneg (625 / 1000 * n))
    have h4 := A.a_le
    have h6 : 96 / 100 ≤ n * (n + 42 / 10) := by
      have := mul_le_mul hn (show 89 / 20 ≤ n + 42 / 10 by linarith) (by norm_num) n00.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (625 / 1000 : ℝ) ^ 2 * n by positivity)
    linarith
  have gf : 0 < (1 - l) * (n + l) := mul_pos (by linarith) (by linarith)
  have gf2 : (1 - l) * (n + l) ≤ 25 / 16 := by
    have h2 := sq_nonneg (1 - n - 2 * l)
    have h3 := pow_le_pow_left₀ (show 0 ≤ 1 + n by linarith) (show 1 + n ≤ 5 / 2 by linarith) 2
    linarith
  have X : 345 / 100 * (18 / 10) ^ 2 ≤ B * ((1 + D) * (1 + (n + l) / D)) / ((1 - l) * (n + l)) := by
    rw [le_div_iff₀ gf]
    have f0 : 0 ≤ n + l := by linarith
    have r2 := Real.sq_sqrt f0
    have r0 := Real.sqrt_nonneg (n + l)
    have h1 := bracket_ge (n := n) (l := l) _ D0 r2.le
    have h6 : (18 / 10) ^ 2 * ((1 - l) * (n + l)) ≤ (1 + Real.sqrt (n + l)) ^ 2 := by
      have g0 : 0 ≤ 1 - l := by linarith
      have q0 := Real.sqrt_nonneg (1 - l)
      have q2 := Real.sq_sqrt g0
      have q1 : Real.sqrt (1 - l) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have qr : Real.sqrt (1 - l) * Real.sqrt (n + l) ≤ 5 / 4 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
        rw [mul_pow, q2, r2]; linarith
      have qr' : Real.sqrt (1 - l) * Real.sqrt (n + l) ≤ Real.sqrt (n + l) := mul_le_of_le_one_left r0 q1
      have e : (18 / 10) ^ 2 * ((1 - l) * (n + l)) = (18 / 10 * (Real.sqrt (1 - l) * Real.sqrt (n + l))) ^ 2 := by
        rw [mul_pow, mul_pow, q2, r2]
      rw [e]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg q0 r0)) (by linarith) 2
    have h2 := mul_le_mul (show 345 / 100 ≤ B by linarith) (h6.trans h1) (mul_nonneg (by norm_num) gf.le) A.B0
    linarith
  have H1 : 5 / 6 ≤ (1 + t) / (1 + t + a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have R1 : 375 / 1000 ≤ 1 - a / n := by
    have : a / n ≤ 625 / 1000 := (div_le_iff₀ n00).2 aa
    linarith
  have Y0 : 0 ≤ 1 / ((1 - l) * (n + l + (1 - l) / (1 + a))) :=
    one_div_nonneg.2 (mul_nonneg (by linarith) (add_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))))
  refine value_bound (H := 5 / 6) (R := 375 / 1000) (X := 345 / 100 * (18 / 10) ^ 2) (Y := 0) (by norm_num) (by norm_num)
    (by norm_num) le_rfl H1 R1 X Y0 (by norm_num)

/-- **The four-letter inequality.** -/
theorem value_ge (A : Adm n a l t B D) (h1 : 1 < n * (1 + a + t)) : 16 / 9 ≤ value n a l t B D := by
  have a00 := A.a0
  have n00 : 0 < n := lt_of_le_of_lt a00 A.an
  rcases le_total (3 / 2) n with hn | hn
  · exact case_big_n A hn
  rcases le_total n (1 / 4) with hn' | hn'
  · exact case_small_n A hn' h1
  rcases le_total 4 t with ht | ht
  · exact case_big_t A hn' hn ht
  have a1 : a ≤ 1 := by
    by_contra c
    have c' := not_le.1 c
    have h2 := pow_le_pow_left₀ zero_le_one c'.le 2
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + B by have := A.B0; linarith) (sq_nonneg a)
    have := A.a_le
    linarith
  exact cover n a l t B D A hn' hn a00 a1 A.l0 A.l1.le A.t0 ht

end MinimalityExtra.PentagonalBipyramid.FourLetters
