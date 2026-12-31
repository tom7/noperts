module

public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne

/-!
# Numbers for the narrow vertex

Real inequalities for pentagonal bipyramids in which the faces `045` and `046` are not hidden in the view from `3` to `2`
(`Nums.AltB`), and two facts about the heights that all files on this case use: `apexHeight_pos` and `s0_lt_one_of_faces`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-- The height `H` of the apex face is positive if `c + k < 1`. -/
theorem apexHeight_pos {J c k H s0 : ℝ} (J0 : 0 < J) (c0 : 0 < c) (s1 : s0 < 1) (e1 : J * H + c * s0 + k = 1) (ck : c + k < 1) : 0 < H := by
  have : 0 < J * H := by nlinarith [mul_pos c0 (sub_pos.2 s1)]
  exact pos_of_mul_pos_right this J0.le

/-- The face `016` says that `s0 < 1`. -/
theorem s0_lt_one_of_faces (R : N.Ring x U V) (L : N.Label) : N.s0 < 1 := by
  obtain ⟨g0, e, -⟩ := vals016 R L
  have h := face_lt R.b0 4 6
  rw [e] at h
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) g0.le

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces

/-- Above the slant view: `b s0 - m` is at least `H b`. -/
theorem excess {b m J c k H s0 : ℝ} (k0 : 0 < k) (H0 : 0 < H) (m0 : 0 < m) (Jc : 1 ≤ J + c) (F : ℝ) (hF : F * k = 1 - J - c)
    (h : H + m - b * s0 ≤ H * (1 - b + m * F)) : H * b ≤ b * s0 - m ∧ H * (b * k + m * (J + c - 1)) ≤ k * (b * s0 - m) := by
  have e : H * (1 - b + m * F) * k = H * ((1 - b) * k + m * (1 - J - c)) := by linear_combination H * m * hF
  have h2 : H * (b * k + m * (J + c - 1)) ≤ k * (b * s0 - m) := by
    have := mul_le_mul_of_nonneg_right h k0.le
    rw [e] at this
    linarith
  refine ⟨?_, h2⟩
  have : H * b * k ≤ (b * s0 - m) * k := by
    nlinarith [mul_nonneg (mul_nonneg H0.le m0.le) (sub_nonneg.2 Jc)]
  exact le_of_mul_le_mul_right this k0

/-- The vertex `1` is beyond the diagonal. -/
theorem e_pos {b i d f H s0 : ℝ} (i0 : 0 < i) (d0 : 0 < d) (di : d < i * b) (b1 : b ≤ 1) (s1 : s0 < 1) (Hs : H < s0)
    (e2 : i * H - d * s0 + f = 1) : 0 < i + f - 1 - d := by
  have h1 : d < i := lt_of_lt_of_le di (by nlinarith)
  have : d * (1 - s0) < i * (1 - H) := mul_lt_mul'' h1 (by linarith) d0.le (by linarith)
  nlinarith

/-- With `a > 1` the value `v` is negative. -/
theorem v_neg {a b m i d f H s0 : ℝ} (a1 : 1 < a) (b0 : 0 < b) (b1 : b ≤ 1) (m0 : 0 < m) (i0 : 0 < i) (d0 : 0 < d) (s00 : 0 < s0) (s01 : s0 < 1)
    (Hb : H * b ≤ b * s0 - m) (e2 : i * H - d * s0 + f = 1) : 1 - f < i * (a - m) := by
  by_contra h
  have h1 : a - m < H := by
    have : i * (a - m) < i * H := by nlinarith [mul_pos d0 s00]
    exact lt_of_mul_lt_mul_left this i0.le
  have h2 : (1 - m) * b < H * b := mul_lt_mul_of_pos_right (by linarith) b0
  nlinarith [mul_nonneg m0.le (sub_nonneg.2 b1), mul_pos b0 (sub_pos.2 s01)]

/-- The test of the short edge: `d (m - y) < b y (1 - i)`. -/
theorem short_test {a b m i d f y R : ℝ} (b0 : 0 < b) (d0 : 0 < d) (f0 : 0 < f) (i1 : i < 1) (mb : m ≤ b) (m0 : 0 < m) (e : 0 < i + f - 1 - d)
    (hR : (1 - i) * R = f - d * (y / b)) (le : R ≤ a - m + y) (u : f * (a - 1) ≤ (1 - i) * m) :
    d * (m - y) < b * y * (1 - i) := by
  have j0 : 0 < 1 - i := by linarith
  have h1 : f - d * (y / b) ≤ (1 - i) * (a - m + y) := hR ▸ mul_le_mul_of_nonneg_left le j0.le
  have h2 : b * f - d * y ≤ b * ((1 - i) * (a - m + y)) := by
    have := mul_le_mul_of_nonneg_left h1 b0.le
    have e' : b * (f - d * (y / b)) = b * f - d * y := by field_simp
    linarith
  have h3 : d * (f + (1 - i) * m) < f * (f - (1 - i) * (a - m)) := by
    have h4 : (f - (1 - i)) * (f + (1 - i) * m) ≤ f * (f - (1 - i) * (a - m)) := by
      nlinarith [mul_le_mul_of_nonneg_left u j0.le]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (add_pos f0 (mul_pos j0 m0))) h4
  have h5 : d * m * f ≤ b * (d * (f + (1 - i) * m)) := by
    nlinarith [mul_nonneg (mul_nonneg d0.le f0.le) (sub_nonneg.2 mb), mul_pos (mul_pos d0 j0) (mul_pos m0 b0)]
  have h6 : d * m * f < b * f * (f - (1 - i) * (a - m)) := by
    have := mul_lt_mul_of_pos_left h3 b0
    nlinarith
  have h7 : d * m < b * (f - (1 - i) * (a - m)) := by
    refine lt_of_mul_lt_mul_right ?_ f0.le
    linarith
  linarith

/-- The strict bound for the short edge, `b (1 - J) (R - 1) < c (a - 1 - m + y)`. -/
theorem short_bound {a b m J c y R : ℝ} (b1 : b ≤ 1) (J1 : J < 1) (Jc : 1 ≤ J + c) (R1 : 1 < R) (le : R ≤ a - m + y)
    (strict : b < 1 ∨ 1 < J + c ∨ R < a - m + y) : b * (1 - J) * (R - 1) < c * (a - 1 - (m - y)) := by
  have c0 : 0 < c := by linarith
  have R0 : 0 < R - 1 := by linarith
  have h1 : b * (1 - J) ≤ c := by nlinarith
  have h2 : R - 1 ≤ a - 1 - (m - y) := by linarith
  rcases strict with h | h | h
  · have : b * (1 - J) < c := by nlinarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right this R0) (mul_le_mul_of_nonneg_left h2 c0.le)
  · have : b * (1 - J) < c := by nlinarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right this R0) (mul_le_mul_of_nonneg_left h2 c0.le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 R0.le) (mul_lt_mul_of_pos_left (by linarith) c0)

/-- `b J + c ≤ 1`. -/
theorem label_bound {b m J c k : ℝ} (J0 : 0 < J) (k0 : 0 < k) (Jc : 1 ≤ J + c)
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 0 ≤ 1 - c - k + J * (m - b)) : b * J + c ≤ 1 := by
  rcases le_or_gt (J * m) k with h | h
  · linarith
  · have h1 : k * (J + c - 1) ≤ J * m * (J + c - 1) := mul_le_mul_of_nonneg_right h.le (by linarith)
    have h2 : J * (m * (J + c - 1)) ≤ J * ((1 - b) * k) := mul_le_mul_of_nonneg_left (by linarith) J0.le
    have h3 : k * (J + c - 1) ≤ k * (J * (1 - b)) := by linarith
    have := le_of_mul_le_mul_left h3 k0
    linarith

/-- `J m < k`, from the slant view. -/
theorem Jm_lt {b m J c k H s0 : ℝ} (b0 : 0 < b) (J0 : 0 < J) (k0 : 0 < k) (H0 : 0 < H) (m0 : 0 < m) (Jc : 1 ≤ J + c) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (M : b * J + c ≤ 1) (Hb : H * b ≤ b * s0 - m) (h : H * (b * k + m * (J + c - 1)) ≤ k * (b * s0 - m)) :
    J * m < k ∧ (c + k < 1 → m * (1 - c) < b * k) := by
  have P : 0 < k + H * (J + c - 1) := add_pos_of_pos_of_nonneg k0 (mul_nonneg H0.le (by linarith))
  have mP : m * (k + H * (J + c - 1)) ≤ k * b * (s0 - H) := by linarith
  have sH : 0 ≤ s0 - H := by
    have : H * b ≤ s0 * b := by nlinarith
    linarith [le_of_mul_le_mul_right this b0]
  have q : k + H * (J + c - 1) = (1 - H) - c * (s0 - H) := by linear_combination e1
  constructor
  · have h1 : J * b * (s0 - H) < k + H * (J + c - 1) := by
      have : (b * J + c) * (s0 - H) ≤ 1 * (s0 - H) := mul_le_mul_of_nonneg_right M sH
      linarith
    have h2 : J * m * (k + H * (J + c - 1)) < k * (k + H * (J + c - 1)) := by
      have := mul_le_mul_of_nonneg_left mP J0.le
      have := mul_lt_mul_of_pos_left h1 k0
      linarith
    exact lt_of_mul_lt_mul_right h2 P.le
  · intro ck
    have c1 : 0 < 1 - c := by linarith
    have h1 : (1 - c) * (s0 - H) < k + H * (J + c - 1) := by linarith
    have h2 : m * (1 - c) * (k + H * (J + c - 1)) < b * k * (k + H * (J + c - 1)) := by
      have := mul_le_mul_of_nonneg_left mP c1.le
      have := mul_lt_mul_of_pos_left h1 (mul_pos k0 b0)
      linarith
    exact lt_of_mul_lt_mul_right h2 P.le

/-- With `c + k = 1`: `H` is below `1 / i - b`. -/
theorem top_height {b i J c k H s0 : ℝ} (b0 : 0 < b) (i0 : 0 < i) (iJ : i < J) (c0 : 0 < c) (s00 : 0 < s0) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (ck : c + k = 1) (bJ : b * J ≤ k) : i * H < 1 - i * b := by
  have J0 : 0 < J := i0.trans iJ
  have h1 : J * H = c * (1 - s0) := by linear_combination e1 - ck
  have h2 : J * H < 1 - b * J := by
    have : c * (1 - s0) < c * 1 := mul_lt_mul_of_pos_left (by linarith) c0
    linarith
  have h3 : J * (H + b) < 1 := by linarith
  have H0 : 0 < H := pos_of_mul_pos_right (h1 ▸ mul_pos c0 (sub_pos.2 s01)) J0.le
  have h4 : i * (H + b) < 1 := lt_trans (mul_lt_mul_of_pos_right iJ (add_pos H0 b0)) h3
  linarith

/-- With `c + k = 1`: the value `v` is negative. -/
theorem v_neg_top {a b d i f H s0 : ℝ} (i0 : 0 < i) (i1 : i < 1) (b0 : 0 ≤ b) (d0 : 0 < d) (f0 : 0 < f) (s00 : 0 < s0) (H1 : H < 1) (e2 : i * H - d * s0 + f = 1)
    (top : i * H < 1 - i * b) (h : 1 ≤ i * a ∨ (1 - i) * b < f * (a - 1)) : 1 - f < i * (a - b) := by
  by_contra hn
  have h1 : i * (a - b) < i * H := by linarith [mul_pos d0 s00, not_lt.1 hn]
  have h2 : a - b < H := lt_of_mul_lt_mul_left h1 i0.le
  have big : 1 ≤ i * a → False := fun ia => by linarith
  rcases h with u | u
  · exact big u
  · refine big (le_of_not_gt fun ia => ?_)
    have a1 : 0 < a - 1 := pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (sub_pos.2 i1).le b0) u) f0.le
    have h5 : f ≤ 1 - i * (a - b) := by linarith [not_lt.1 hn]
    have h6 : 0 < (a - 1 - b) * (1 - i * a) := by
      have := mul_le_mul_of_nonneg_right h5 a1.le
      nlinarith
    have h7 : 0 < a - 1 - b := pos_of_mul_pos_left h6 (by linarith)
    linarith

/-- Three faces seen: the inequality `i' ≤ J'` of the pentagon shadow. -/
theorem shadow_le {a b i d f J k : ℝ} (b1 : b < 1) (a1 : 1 < a) (d0 : 0 < d) (i0 : 0 < i) (k0 : 0 < k) (di : d < i * b)
    (fib : i * b < f) (ia : i * a < 1) (e : 0 < i + f - 1 - d) (v : 1 - f < i * (a - b)) (Fv : k * (i * b - d) ≤ (J - k) * (i * (a - b) + f - 1)) :
    k * (a - 1 + a * (i + f - 1 - d)) ≤ J * (a * f - b) := by
  have x0 : 0 < a - b := by linarith
  have di' : 0 < i - d := by
    have : i * b < i * 1 := mul_lt_mul_of_pos_left b1 i0
    linarith
  have G : 0 < i * (a - b) + (f - 1) := by linarith
  have afb : 0 < a * f - b := by
    by_contra h
    have h1 : (a - b) * f ≤ b * (1 - f) := by linarith
    have f0 : 0 < f := lt_trans (mul_pos i0 (lt_of_le_of_lt (le_of_lt (show (0:ℝ) < d from d0)) (show d < b by nlinarith))) fib
    have g0 : 0 < 1 - f := by
      have : 0 < b * (1 - f) := lt_of_lt_of_le (mul_pos x0 f0) h1
      exact pos_of_mul_pos_right this (by nlinarith)
    have h2 : i * (a - b) * f ≤ i * b * (1 - f) := by
      have := mul_le_mul_of_nonneg_left h1 i0.le
      linarith
    have h3 : i * b * (1 - f) < f * (1 - f) := mul_lt_mul_of_pos_right fib g0
    have h4 : i * (a - b) < 1 - f := by
      refine lt_of_mul_lt_mul_right (a := f) ?_ f0.le
      linarith
    linarith
  have key : (a * (i - d) - (1 - b)) * (i * (a - b) + f - 1) ≤ (i * b - d) * (a * f - b) := by
    have id : (i * b - d) * (a * f - b) - (a * (i - d) - (1 - b)) * (i * (a - b) + (f - 1))
        = (1 - i * a) * ((i - d) * (a - b) + (1 - b) * (f - 1)) := by ring
    have h1 : 0 < (i - d) * (a - b) + (1 - b) * (f - 1) := by
      have h2 : -(1 - b) * (i - d) < (1 - b) * (f - 1) := by
        have := mul_lt_mul_of_pos_left (show -(i - d) < f - 1 by linarith) (sub_pos.2 b1)
        linarith
      nlinarith [mul_pos di' (sub_pos.2 a1)]
    nlinarith [mul_pos (sub_pos.2 ia) h1]
  have h5 : k * (a * (i - d) - (1 - b)) * (i * (a - b) + f - 1) ≤ (J - k) * (a * f - b) * (i * (a - b) + f - 1) := by
    have h6 := mul_le_mul_of_nonneg_left key k0.le
    have h7 := mul_le_mul_of_nonneg_right Fv afb.le
    nlinarith
  have := le_of_mul_le_mul_right h5 (show 0 < i * (a - b) + f - 1 by linarith)
  linarith

/-- The inequality `J' < 1` of the pentagon shadow. -/
theorem shadow_lt {b i d f J k s0 H : ℝ} (b1 : b < 1) (i0 : 0 < i) (d0 : 0 < d) (k0 : 0 < k) (kJ : k < J) (di : d < i * b) (bJ : b * J ≤ k)
    (s01 : s0 < 1) (H0 : 0 < H) (e2 : i * H - d * s0 + f = 1) :
    (f - 1) * J < (i + f - 1 - d) * k := by
  have di' : 0 < i - d := by
    have : i * b < i * 1 := mul_lt_mul_of_pos_left b1 i0
    linarith
  suffices (f - 1) * (J - k) < (i - d) * k by linarith
  rcases le_or_gt f 1 with h | h
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 kJ).le
    linarith [mul_pos di' k0]
  · have g : f - 1 < d * s0 := by linarith [mul_pos i0 H0]
    have dJ : d * J < i * k := by
      have h1 := mul_lt_mul_of_pos_right di (k0.trans kJ)
      have h2 := mul_le_mul_of_nonneg_left bJ i0.le
      linarith
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right g (sub_pos.2 kJ)) ?_
    have h3 : d * (k + s0 * (J - k)) ≤ i * k := by
      have : d * (k + s0 * (J - k)) ≤ d * J := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right s01.le (sub_pos.2 kJ).le]) d0.le
      linarith
    linarith

example : ∃ a b i d f J k : ℝ, b < 1 ∧ 1 < a ∧ 0 < d ∧ 0 < i ∧ 0 < k ∧ k < J ∧ d < i * b ∧ i * b < f ∧ i * a < 1 ∧ 0 < i + f - 1 - d ∧
    1 - f < i * (a - b) ∧ k * (i * b - d) ≤ (J - k) * (i * (a - b) + f - 1) :=
  ⟨6/5, 4/5, 4/5, 1/2, 9/10, 9/10, 1/2, by norm_num⟩

end MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
