module

public import MathlibSubset
public import MinimalityExtra.ParallelTrianglesCoverCheck

/-!
# The checker for the inequalities of two parallel triangles is correct

`Bad o z r m n y d` is a list of inequalities for six real numbers, in the unit `o`. (The names `m`, `n` are for `μ`, `ν`.) `go_sound`: if the test `go` of `ParallelTrianglesCoverCheck.lean` passes for a cube, then no point
`z, r, m, n` of the cube satisfies `Bad`.

Why it works: an upper bound for `d / (m + n)` comes from `hC`, and also from `d1`. This function decreases in all four variables (`ratio`), so its largest value on a box is at one corner. With an upper bound for `d`, the
inequality `hE` gives a lower bound for `y`. Either it is larger than the upper bound `y1`, or it is large enough to contradict `hP`. The numbers `v` and `u` for `hP` are such that `v - u` is a multiple of `m + n`, and we can
divide by `m + n`. So there is no difficulty near `m + n = 0`.
-/

@[expose] public section

namespace MinimalityExtra.ParallelTriangles.Cover

/-! ## Monotone functions -/

/-- Twice the numerator of the bound for `d / D`. -/
def num (o z r m n : ℝ) : ℝ := 2 * o - (4 * r + 4 * z + 3 * n + m)

/-- Twice the denominator of the bound for `d / D`. -/
def den (o z r m n : ℝ) : ℝ := (o + z + m - 2 * r) * (2 * o - (3 * r + 3 * z + 2 * n)) - (2 * z + m + n) * (m + n)

theorem den_pos {z r m n : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (h : r + n + z ≤ 1 / 2) (hm' : m ≤ 1 / 4) (hr' : r ≤ 1 / 4) : 0 < den 1 z r m n := by
  have h1 : (1 + z + m - 2 * r) * (1 / 2 + n) ≤ (1 + z + m - 2 * r) * (2 * 1 - (3 * r + 3 * z + 2 * n)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold den
  nlinarith [mul_nonneg hz hm, mul_nonneg hz hn, mul_nonneg hm hn, mul_nonneg hz hr, mul_nonneg hr hn, mul_nonneg hr hm, mul_nonneg hz (sub_nonneg.2 h), mul_nonneg hn (sub_nonneg.2 h),
    mul_nonneg hm (sub_nonneg.2 h), mul_nonneg hm (sub_nonneg.2 hm'), mul_nonneg hn (sub_nonneg.2 hm'), mul_nonneg hz (sub_nonneg.2 hm')]

theorem step_r {z r m n h : ℝ} (hz : 23 / 100 ≤ z) (hr : 1 / 10 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 ≤ h) (hs : r + h + n + z ≤ 1 / 2) (hm' : m ≤ 1 / 4)
    (h0 : 0 ≤ num 1 z (r + h) m n) : num 1 z (r + h) m n * den 1 z r m n ≤ num 1 z r m n * den 1 z (r + h) m n := by
  have h1 : 0 ≤ num 1 z r m n := by unfold num at *; linarith
  have key : 0 ≤ 4 * den 1 z r m n - num 1 z r m n * (2 * (2 - (3 * r + 3 * z + 2 * n)) + 3 * (1 + z + m - 2 * r)) := by
    unfold den num at *
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hz) hm, mul_nonneg (sub_nonneg.2 hz) hn, mul_nonneg (sub_nonneg.2 hr) hm, mul_nonneg (sub_nonneg.2 hr) hn, mul_nonneg hm hn,
      mul_nonneg hm (sub_nonneg.2 hm'), sq_nonneg (z - 23 / 100), sq_nonneg (r - 1 / 10), sq_nonneg n]
  have := mul_nonneg hh key
  have := mul_nonneg h1 (sq_nonneg h)
  unfold den num at *
  linarith

theorem step_m {z r m n h : ℝ} (hz : 23 / 100 ≤ z) (hr : 1 / 10 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 ≤ h) (hs : r + n + z ≤ 1 / 2) (hm' : m + h ≤ 1 / 4) (hr' : r ≤ 1 / 4)
    (h0 : 0 ≤ num 1 z r (m + h) n) : num 1 z r (m + h) n * den 1 z r m n ≤ num 1 z r m n * den 1 z r (m + h) n := by
  have h1 : 0 ≤ num 1 z r m n := by unfold num at *; linarith
  have key : 0 ≤ den 1 z r m n + num 1 z r m n * ((2 - (3 * r + 3 * z + 2 * n)) - 2 * z - 2 * (m + n) - h) := by
    have h2 := den_pos (z := z) (r := r) (m := m) (n := n) (by linarith) (by linarith) hm hn hs (by linarith) hr'
    unfold den num at *
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hz) hm, mul_nonneg (sub_nonneg.2 hz) hn, mul_nonneg (sub_nonneg.2 hr) hm, mul_nonneg (sub_nonneg.2 hr) hn, mul_nonneg hm hn,
      mul_nonneg h1 (sub_nonneg.2 hm'), mul_nonneg h1 (sub_nonneg.2 hs), mul_nonneg h1 hn, sq_nonneg n, mul_nonneg hm (sub_nonneg.2 hm')]
  have := mul_nonneg hh key
  unfold den num at *
  linarith

theorem step_z {z r m n h : ℝ} (hz : 23 / 100 ≤ z) (hr : 1 / 10 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 ≤ h) (hs : r + n + (z + h) ≤ 1 / 2) (hm' : m ≤ 1 / 4)
    (h0 : 0 ≤ num 1 (z + h) r m n) : num 1 (z + h) r m n * den 1 z r m n ≤ num 1 z r m n * den 1 (z + h) r m n := by
  have h1 : 0 ≤ num 1 z r m n := by unfold num at *; linarith
  have key : 0 ≤ 4 * den 1 z r m n + num 1 z r m n * ((2 - (3 * r + 3 * z + 2 * n)) - 3 * (1 + z + m - 2 * r) - 3 * h - 2 * (m + n)) := by
    unfold den num at *
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hz) hm, mul_nonneg (sub_nonneg.2 hz) hn, mul_nonneg (sub_nonneg.2 hr) hm, mul_nonneg (sub_nonneg.2 hr) hn, mul_nonneg hm hn,
      mul_nonneg h1 (sub_nonneg.2 hs), mul_nonneg h1 (sub_nonneg.2 hm'), mul_nonneg h1 hn, sq_nonneg n, mul_nonneg hm (sub_nonneg.2 hm'), mul_nonneg h1 hh]
  have := mul_nonneg hh key
  unfold den num at *
  linarith

theorem step_n {z r m n h : ℝ} (hz : 23 / 100 ≤ z) (hr : 1 / 10 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 ≤ h) (hs : r + (n + h) + z ≤ 1 / 2) (hm' : m ≤ 1 / 4)
    (h0 : 0 ≤ num 1 z r m (n + h)) : num 1 z r m (n + h) * den 1 z r m n ≤ num 1 z r m n * den 1 z r m (n + h) := by
  have h1 : 0 ≤ num 1 z r m n := by unfold num at *; linarith
  have key : 0 ≤ 3 * den 1 z r m n - num 1 z r m n * (2 * (1 + z + m - 2 * r) + 2 * z + 2 * (m + n) + h) := by
    unfold den num at *
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hz) hm, mul_nonneg (sub_nonneg.2 hz) hn, mul_nonneg (sub_nonneg.2 hr) hm, mul_nonneg (sub_nonneg.2 hr) hn, mul_nonneg hm hn,
      mul_nonneg h1 (sub_nonneg.2 hs), mul_nonneg h1 (sub_nonneg.2 hm'), mul_nonneg h1 hn, sq_nonneg n, mul_nonneg hm (sub_nonneg.2 hm'), mul_nonneg h1 hh]
  have := mul_nonneg hh key
  unfold den num at *
  linarith

theorem ratio_trans {n₁ n₂ n₃ d₁ d₂ d₃ : ℝ} (h2 : 0 < d₂) (h1 : 0 ≤ d₁) (h3 : 0 ≤ d₃) (a : n₂ * d₁ ≤ n₁ * d₂) (b : n₃ * d₂ ≤ n₂ * d₃) : n₃ * d₁ ≤ n₁ * d₃ := by
  refine le_of_mul_le_mul_right ?_ h2
  linarith [mul_le_mul_of_nonneg_right a h3, mul_le_mul_of_nonneg_right b h1]

theorem ratio_one {z r m n z' r' m' n' : ℝ} (hz : 23 / 100 ≤ z) (hr : 1 / 10 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (z1 : z ≤ z') (r1 : r ≤ r') (m1 : m ≤ m') (n1 : n ≤ n')
    (hs : r' + n' + z' ≤ 1 / 2) (hm' : m' ≤ 1 / 4) (hr' : r' ≤ 1 / 4) (h0 : 0 ≤ num 1 z' r' m' n') : num 1 z' r' m' n' * den 1 z r m n ≤ num 1 z r m n * den 1 z' r' m' n' := by
  have a1 := step_r (z := z) (r := r) (m := m) (n := n) (h := r' - r) hz hr hm hn (by linarith) (by linarith) (by linarith) (by unfold num at *; linarith)
  have a2 := step_m (z := z) (r := r') (m := m) (n := n) (h := m' - m) hz (by linarith) hm hn (by linarith) (by linarith) (by linarith) (by linarith) (by unfold num at *; linarith)
  have a3 := step_z (z := z) (r := r') (m := m') (n := n) (h := z' - z) hz (by linarith) (by linarith) hn (by linarith) (by linarith) (by linarith) (by unfold num at *; linarith)
  have a4 := step_n (z := z') (r := r') (m := m') (n := n) (h := n' - n) (by linarith) (by linarith) (by linarith) hn (by linarith) (by linarith) (by linarith) (by unfold num at *; linarith)
  simp only [add_sub_cancel] at a1 a2 a3 a4
  have q0 := den_pos (z := z) (r := r) (m := m) (n := n) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have q1 := den_pos (z := z) (r := r') (m := m) (n := n) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have q2 := den_pos (z := z) (r := r') (m := m') (n := n) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have q3 := den_pos (z := z') (r := r') (m := m') (n := n) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have q4 := den_pos (z := z') (r := r') (m := m') (n := n') (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ratio_trans q3 q0.le q4.le (ratio_trans q2 q0.le q3.le (ratio_trans q1 q0.le q2.le a1 a2) a3) a4

theorem num_scale {o : ℝ} (ho : 0 < o) (z r m n : ℝ) : num 1 (z / o) (r / o) (m / o) (n / o) = num o z r m n / o := by unfold num; field_simp

theorem den_scale {o : ℝ} (ho : 0 < o) (z r m n : ℝ) : den 1 (z / o) (r / o) (m / o) (n / o) = den o z r m n / o ^ 2 := by unfold den; field_simp

/-- The bound for `d / D` decreases in all four variables. -/
theorem ratio {o z r m n z' r' m' n' : ℝ} (ho : 0 < o) (hz : 23 / 100 * o ≤ z) (hr : 1 / 10 * o ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (z1 : z ≤ z') (r1 : r ≤ r') (m1 : m ≤ m') (n1 : n ≤ n')
    (hs : r' + n' + z' ≤ 1 / 2 * o) (hm' : m' ≤ 1 / 4 * o) (hr' : r' ≤ 1 / 4 * o) (h0 : 0 ≤ num o z' r' m' n') :
    num o z' r' m' n' * den o z r m n ≤ num o z r m n * den o z' r' m' n' := by
  have a := ratio_one (z := z / o) (r := r / o) (m := m / o) (n := n / o) (z' := z' / o) (r' := r' / o) (m' := m' / o) (n' := n' / o) ((le_div_iff₀ ho).2 hz) ((le_div_iff₀ ho).2 hr) (by positivity) (by positivity)
    (by gcongr) (by gcongr) (by gcongr) (by gcongr) (by rw [← add_div, ← add_div]; exact (div_le_iff₀ ho).2 hs) ((div_le_iff₀ ho).2 hm') ((div_le_iff₀ ho).2 hr') (by rw [num_scale ho]; positivity)
  rw [num_scale ho, num_scale ho, den_scale ho, den_scale ho, div_mul_div_comm, div_mul_div_comm] at a
  exact (div_le_div_iff_of_pos_right (by positivity)).1 a

theorem den_pos' {o z r m n : ℝ} (ho : 0 < o) (hz : 0 ≤ z) (hr : 0 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hs : r + n + z ≤ 1 / 2 * o) (hm' : m ≤ 1 / 4 * o) (hr' : r ≤ 1 / 4 * o) : 0 < den o z r m n := by
  have b := den_pos (z := z / o) (r := r / o) (m := m / o) (n := n / o) (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [← add_div, ← add_div]; exact (div_le_iff₀ ho).2 hs) ((div_le_iff₀ ho).2 hm') ((div_le_iff₀ ho).2 hr')
  rw [den_scale ho] at b
  exact (div_pos_iff_of_pos_right (by positivity)).1 b

/-- `2 (a A - s z - c r)`. -/
def low (o z r m n : ℝ) : ℝ := 2 * ((o + m - r) * (z + m + n)) - 2 * ((r + n) * z + (o - r) * r)

theorem low_mono {o z r m n z' r' m' n' : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 ≤ r') (z1 : z ≤ z') (r1 : r' ≤ r) (m1 : m ≤ m') (n1 : n ≤ n')
    (hs : r' + n' + z' ≤ 1 / 2 * o) (hr' : 2 * r ≤ o) : low o z r m n ≤ low o z' r' m' n' := by
  have a1 : low o z r' m n ≤ low o z' r' m n := by
    have := mul_nonneg (sub_nonneg.2 z1) (show 0 ≤ (o + m - r') - (r' + n) by linarith)
    unfold low; linarith
  have a2 : low o z' r' m n ≤ low o z' r' m' n := by
    have := mul_nonneg (sub_nonneg.2 m1) (show 0 ≤ (o + m - r') + (z' + m' + n) by linarith)
    unfold low; linarith
  have a3 : low o z' r' m' n ≤ low o z' r' m' n' := by
    have := mul_nonneg (sub_nonneg.2 n1) (show 0 ≤ (o + m' - r') - z' by linarith)
    unfold low; linarith
  have a4 : low o z r m n ≤ low o z r' m n := by
    have := mul_nonneg (sub_nonneg.2 r1) (show 0 ≤ (z + m + n) + z + (o - r - r') by linarith)
    unfold low; linarith
  linarith

theorem gap_mono {o z r m n z' r' m' n' : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 ≤ r') (z1 : z ≤ z') (r1 : r' ≤ r) (m1 : m ≤ m') (n1 : n ≤ n')
    (hs : r' + n' + z' ≤ 1 / 2 * o) :
    low o z r m n - (z - r) * (o + z + m - 2 * r) ≤ low o z' r' m' n' - (z' - r') * (o + z' + m' - 2 * r') := by
  have a1 := mul_nonneg (sub_nonneg.2 z1) (show 0 ≤ o - r' + m - 2 * n - z - z' by linarith)
  have a2 := mul_nonneg (sub_nonneg.2 m1) (show 0 ≤ 2 * (o - r') + 2 * m + 2 * m' + z' + 2 * n + r' by linarith)
  have a3 := mul_nonneg (sub_nonneg.2 n1) (show 0 ≤ (o + m' - r') - z' by linarith)
  have a4 := mul_nonneg (sub_nonneg.2 r1) (show 0 ≤ o + z + m + 2 * n by linarith)
  unfold low; linarith

/-! ## The test is correct -/

@[simp] theorem fN_eq (n : ℕ) (k : ℕ → Bool) : fN n k = k n := by cases n <;> rfl

/-- What is known if neither the chord nor the two views are sufficient. The unit is `o`. -/
structure Bad (o z r m n y d : ℝ) : Prop where
  m0 : 0 ≤ m
  n0 : 0 ≤ n
  D0 : 0 < m + n
  mr : m ≤ r
  rz : r ≤ z
  sum : r + n + z ≤ 1 / 2 * o
  y0 : 0 ≤ y
  y1 : 2 * y ≤ z - r
  d0 : 0 < d
  d1 : d * (o + z + m - r) < (m + n) * o
  hE : (o + m - r) * (z + m + n) * (o - d) ≤ (o + d) * ((r + n) * z + (o - r) * r + y * (o + z + m - 2 * r))
  hC : 0 < 2 * r * (o + z + m - 2 * r) - (m + n) * (r + o + z + 2 * m + n) → d * den o z r m n ≤ (m + n) * o * num o z r m n
  hP : ∀ u v, 0 ≤ u → u < v → v < o → v * (o - r + z + m + n - y) ≤ (r + n) * o → (z + m + n) * v - (m + n) * o ≤ z * u →
    (v - u) * (o * (v + u) + y * o / (o + z + m - 2 * r) * (2 * o - (v + u))) ≤ 2 * d * (o ^ 2 - u ^ 2)

variable {o z r m n y d : ℝ}

/-- The inequality for the largest coefficient. -/
theorem Bad.gap (h : Bad o z r m n y d) : (low o z r m n - 2 * y * (o + z + m - 2 * r)) * (o + d) ≤ 4 * ((o + m - r) * (z + m + n)) * d := by
  have := h.hE
  unfold low; linarith

/-- The two views with a bound `v` and `u`. -/
theorem Bad.turn (h : Bad o z r m n y d) (ho : 0 < o) (hz : 0 < z) {e v u t zh dh : ℝ} (he : d * o ≤ (m + n) * e) (he0 : 0 ≤ e) (hd : d ≤ dh) (hzh : z ≤ zh) (hv : 0 ≤ v) (hv1 : v < o)
    (hv2 : v * (o - r + z + m + n - y) ≤ (r + n) * o) (hu : 0 ≤ u) (hu1 : u = 0 ∨ u ≤ v - (m + n) * (o - v) / z) (ht1 : t ≤ y * o / (o + z + m - 2 * r))
    (h1 : 2 * e * zh * (o ^ 2 - u ^ 2) < (o - v) * (o * (v + u) + t * (2 * o - (v + u))) * o) (h2 : 0 < u ∨ 2 * dh * o ^ 2 < v * (o * (v + u) + t * (2 * o - (v + u)))) : False := by
  obtain ⟨hm, hn, hD, hmr, hrz, hs, hy, hy1, hd0, -, -, -, hP⟩ := h
  have hR : 0 < o + z + m - 2 * r := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = y * o / (o + z + m - 2 * r) := ⟨_, rfl⟩
  have hTo : T ≤ o := by rw [hT, div_le_iff₀ hR, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) ho.le
  rw [← hT] at ht1 hP
  have mono : ∀ w, u ≤ w → w ≤ v → o * (v + u) + t * (2 * o - (v + u)) ≤ o * (v + w) + T * (2 * o - (v + w)) := fun w w1 w2 => by
    linarith [mul_nonneg (sub_nonneg.2 ht1) (show 0 ≤ 2 * o - (v + u) by linarith), mul_nonneg (sub_nonneg.2 hTo) (sub_nonneg.2 w1)]
  obtain ⟨x, hx⟩ : ∃ x, x = (m + n) * (o - v) / z := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact div_pos (mul_pos hD (by linarith)) hz
  have hxz : x * z = (m + n) * (o - v) := by rw [hx]; field_simp
  rw [← hx] at hu1
  rcases le_or_gt 0 (v - x) with c | c
  · have k := hP (v - x) v c (by linarith) hv1 hv2 (by linarith)
    have huv : u ≤ v - x := by rcases hu1 with rfl | hu1 <;> linarith
    have k1 := mono (v - x) huv (by linarith)
    have k2 : u ^ 2 ≤ (v - x) ^ 2 := by gcongr
    have k3 : (v - x) ^ 2 ≤ o ^ 2 := by gcongr; linarith
    rw [sub_sub_cancel] at k
    obtain ⟨G, hG⟩ : ∃ G, G = o * (v + u) + t * (2 * o - (v + u)) := ⟨_, rfl⟩
    rw [← hG] at h1 k1
    have k4 : x * G ≤ 2 * d * (o ^ 2 - u ^ 2) := by
      have := mul_le_mul_of_nonneg_left k1 hx0.le
      have := mul_nonneg hd0.le (sub_nonneg.2 k2)
      linarith
    have k5 : (m + n) * ((o - v) * G * o) ≤ (m + n) * (2 * e * zh * (o ^ 2 - u ^ 2)) := by
      have a1 := mul_le_mul_of_nonneg_left k4 (mul_pos ho hz).le
      have a2 := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 * z * (o ^ 2 - u ^ 2) from mul_nonneg (by linarith) (by linarith))
      have a3 := mul_nonneg (sub_nonneg.2 hzh) (show 0 ≤ (m + n) * (2 * e * (o ^ 2 - u ^ 2)) from mul_nonneg hD.le (mul_nonneg (by linarith) (by linarith)))
      have a4 : o * z * (x * G) = (m + n) * ((o - v) * G * o) := by linear_combination o * G * hxz
      linarith
    exact absurd (lt_of_le_of_lt k5 (mul_lt_mul_of_pos_left h1 hD)) (lt_irrefl _)
  · have hu0 : u = 0 := by rcases hu1 with h | h; exacts [h, by linarith]
    subst hu0
    have h2 := h2.resolve_left (lt_irrefl _)
    have hv0 : 0 < v := by
      rcases hv.eq_or_lt with rfl | h
      · have := mul_nonneg (hd0.le.trans hd) (sq_nonneg o)
        linarith
      · exact h
    have k := hP 0 v le_rfl hv0 hv1 hv2 (by linarith [mul_pos (neg_pos.2 c) hz])
    have k1 := mul_le_mul_of_nonneg_left (mono 0 le_rfl hv) hv
    have := mul_le_mul_of_nonneg_right hd (sq_nonneg o)
    linarith

/-! Rounding -/

theorem div_nat (a b : ℕ) : Nat.div a b = a / b := rfl

theorem le_cast_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith

theorem lt_cast_div (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) < b * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ a hb

theorem cast_div_mul_le (a b : ℕ) : ((a / b : ℕ) : ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b

theorem turnTest_sound {zl zh rl nl Dh RH AH e dh yl : ℕ} (ht : turnTest zl zh rl nl Dh RH AH e dh yl = true) (h : Bad 409600 z r m n y d) (zl0 : 0 < zl) (z1 : zl ≤ z) (z2 : z ≤ zh) (r1 : rl ≤ r) (n1 : nl ≤ n)
    (hD : m + n ≤ Dh) (hR : 409600 + z + m - 2 * r ≤ RH) (hA : z + m + n ≤ AH) (he : d * 409600 ≤ (m + n) * e) (hd : d ≤ dh) (hy : yl ≤ y) : False := by
  simp only [turnTest, fN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, div_nat, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at ht
  obtain ⟨t, hT⟩ : ∃ t, t = yl * 409600 / RH := ⟨_, rfl⟩
  obtain ⟨v, hV⟩ : ∃ v, v = (rl + nl) * 409600 / (409600 + AH - (rl + yl)) := ⟨_, rfl⟩
  rw [← hT, ← hV] at ht
  obtain ⟨hv, ht⟩ := ht
  obtain ⟨u, hU⟩ : ∃ u, u = v - (Dh * (409600 - v) / zl + 1) := ⟨_, rfl⟩
  rw [← hU] at ht
  obtain ⟨t1, t2⟩ := ht
  have b := h
  obtain ⟨hm, hn, hD0, hmr, hrz, hs, hy0, hy1, hd0, -⟩ := b
  have huv : u ≤ v := by rw [hU]; exact Nat.sub_le _ _
  have zl0' : (0 : ℝ) < zl := by exact_mod_cast zl0
  have hv' : (v : ℝ) < 409600 := by exact_mod_cast hv
  have hR0 : 0 < 409600 + z + m - 2 * r := by linarith
  refine h.turn (e := e) (v := v) (u := u) (t := t) (zh := zh) (dh := dh) (by norm_num) (by linarith) he (by positivity) hd z2 (by positivity) hv' ?_ (by positivity) ?_ ?_ ?_ ?_
  · have k := cast_div_mul_le ((rl + nl) * 409600) (409600 + AH - (rl + yl))
    rw [← hV] at k
    have k1 := le_cast_sub (409600 + AH) (rl + yl)
    push_cast at k k1
    have k2 := mul_le_mul_of_nonneg_left (show 409600 - r + z + m + n - y ≤ ((409600 + AH - (rl + yl) : ℕ) : ℝ) by linarith) (show (0 : ℝ) ≤ v by positivity)
    linarith
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · left; exact_mod_cast h0
    · right
      have k : u + (Dh * (409600 - v) / zl + 1) = v := by omega
      have k' : (u : ℝ) + (((Dh * (409600 - v) / zl : ℕ) : ℝ) + 1) = v := by exact_mod_cast k
      have k1 := lt_cast_div (Dh * (409600 - v)) zl0
      rw [Nat.cast_mul, Nat.cast_sub hv.le] at k1
      push_cast at k1
      have k2 : (m + n) * (409600 - v) / z ≤ ((Dh * (409600 - v) / zl : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (by linarith)]
        have a1 := mul_le_mul_of_nonneg_right hD (sub_nonneg.2 hv'.le)
        have a2 := mul_le_mul_of_nonneg_right z1 (show 0 ≤ ((Dh * (409600 - v) / zl : ℕ) : ℝ) + 1 by positivity)
        linarith
      linarith
  · rw [le_div_iff₀ hR0]
    have k := cast_div_mul_le (yl * 409600) RH
    rw [← hT] at k
    push_cast at k
    have k2 := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ t by positivity)
    linarith
  · have k0 : u * u ≤ 167772160000 := (Nat.mul_le_mul (huv.trans hv.le) (huv.trans hv.le)).trans (by norm_num)
    have k : ((2 * e * zh * (167772160000 - u * u) : ℕ) : ℝ) < (((409600 - v) * (409600 * (v + u) + t * (819200 - (v + u))) * 409600 : ℕ) : ℝ) := by exact_mod_cast t1
    push_cast [Nat.cast_sub k0, Nat.cast_sub hv.le, Nat.cast_sub (show v + u ≤ 819200 by omega)] at k
    norm_num at k ⊢
    linarith
  · rcases t2 with t2 | t2
    · left; exact_mod_cast t2
    · right
      have k : ((2 * dh * 167772160000 : ℕ) : ℝ) < ((v * (409600 * (v + u) + t * (819200 - (v + u))) : ℕ) : ℝ) := by exact_mod_cast t2
      push_cast [Nat.cast_sub (show v + u ≤ 819200 by omega)] at k
      norm_num at k ⊢
      linarith

/-- `x ↦ x / (o + x)` is monotone. -/
theorem frac_mono {a A l d D : ℝ} (ho : 0 ≤ o) (hd : 0 ≤ d) (hdD : d ≤ D) (haA : a ≤ A) (hl : 0 ≤ l) (h : A * D ≤ l * (o + D)) : a * d ≤ l * (o + d) := by
  rcases le_total A l with c | c
  · linarith [mul_le_mul_of_nonneg_right (haA.trans c) hd, mul_nonneg hl ho]
  · linarith [mul_le_mul_of_nonneg_left hdD (sub_nonneg.2 c), mul_le_mul_of_nonneg_right haA hd]

theorem chordTest_sound {zl zh rl rh ml mh nl nh RL P M AA : ℕ} (ht : chordTest zl zh rl rh ml mh nl nh (mh + nh) RL P M AA = true) (h : Bad 409600 z r m n y d) (zl0 : 94208 ≤ zl)
    (z1 : zl ≤ z) (z2 : z ≤ zh) (r1 : rl ≤ r) (r2 : r ≤ rh) (m1 : ml ≤ m) (m2 : m ≤ mh) (n1 : nl ≤ n) (n2 : n ≤ nh)
    (hPM : (P : ℝ) - M ≤ low 409600 z r m n - (z - r) * (409600 + z + m - 2 * r)) (hlow : (P : ℝ) + zl * RL - (M + rh * RL) ≤ low 409600 z r m n)
    (hAA : (409600 + m - r) * (z + m + n) ≤ AA) : False := by
  simp only [chordTest, fN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, div_nat, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ht
  obtain ⟨⟨t0, r0⟩, t1, ht⟩ := ht
  have hm := h.m0
  have hn := h.n0
  have hD0 := h.D0
  have hmr := h.mr
  have hrz := h.rz
  have hs := h.sum
  have hd0 := h.d0
  have zl0' : (94208 : ℝ) ≤ zl := by exact_mod_cast zl0
  have r0' : (40960 : ℝ) ≤ rl := by exact_mod_cast r0
  have ml0 : (0 : ℝ) ≤ ml := by positivity
  have nl0 : (0 : ℝ) ≤ nl := by positivity
  have s1 : rl + nl + zl ≤ 204800 := by
    have : (rl : ℝ) + nl + zl ≤ 204800 := by linarith
    exact_mod_cast this
  -- the lower end of the chord
  have cb : 0 < 2 * r * (409600 + z + m - 2 * r) - (m + n) * (r + 409600 + z + 2 * m + n) := by
    have k : (((mh + nh) * (rh + 409600 + zh + 2 * mh + nh) : ℕ) : ℝ) < ((2 * rl * (409600 + zl + ml - 2 * rl) : ℕ) : ℝ) := by exact_mod_cast t0
    push_cast [Nat.cast_sub (show 2 * rl ≤ 409600 + zl + ml by omega)] at k
    have k1 : (m + n) * (r + 409600 + z + 2 * m + n) ≤ (mh + nh) * (rh + 409600 + zh + 2 * mh + nh) := by
      gcongr
      linarith
    have k2 := mul_nonneg (sub_nonneg.2 r1) (show 0 ≤ 409600 + zl + ml - 2 * (r + rl) by linarith)
    have k3 := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ (z - zl) + (m - ml) by linarith)
    linarith
  have hC := h.hC cb
  have dp := den_pos' (o := 409600) (z := z) (r := r) (m := m) (n := n) (by norm_num) (by linarith) (by linarith) hm hn hs (by linarith) (by linarith)
  have dc := den_pos' (o := 409600) (z := zl) (r := rl) (m := ml) (n := nl) (by norm_num) (by linarith) (by linarith) ml0 nl0 (by linarith) (by linarith) (by linarith)
  have np : 0 ≤ num 409600 z r m n := by
    by_contra! hneg
    linarith [mul_pos hd0 dp, mul_pos (mul_pos hD0 (show (0 : ℝ) < 409600 by norm_num)) (neg_pos.2 hneg)]
  have hrat := ratio (o := 409600) (by norm_num) (by linarith) (by linarith) ml0 nl0 z1 r1 m1 n1 hs (by linarith) (by linarith) np
  -- the bound for `d / D`
  obtain ⟨q, hq⟩ : ∃ q, q = (409600 + zl + ml - 2 * rl) * (819200 - (3 * rl + 3 * zl + 2 * nl)) - (2 * zl + ml + nl) * (ml + nl) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (819200 - (4 * rl + 4 * zl + 3 * nl + ml)) * 167772160000 / q + 1 := ⟨_, rfl⟩
  rw [← hq, ← he] at ht
  have hq' : (q : ℝ) = den 409600 zl rl ml nl := by
    rw [hq, Nat.cast_sub t1.le]
    push_cast [Nat.cast_sub (show 2 * rl ≤ 409600 + zl + ml by omega), Nat.cast_sub (show 3 * rl + 3 * zl + 2 * nl ≤ 819200 by omega)]
    unfold den; ring
  have q0 : 0 < q := by have : (0 : ℝ) < q := by rw [hq']; exact dc
                        exact_mod_cast this
  have e1 : num 409600 zl rl ml nl * 167772160000 ≤ den 409600 zl rl ml nl * e := by
    have k := lt_cast_div ((819200 - (4 * rl + 4 * zl + 3 * nl + ml)) * 167772160000) q0
    have k1 := le_cast_sub 819200 (4 * rl + 4 * zl + 3 * nl + ml)
    rw [he, ← hq']
    push_cast at k k1 ⊢
    unfold num
    linarith
  have e2 : d * 409600 ≤ (m + n) * e := by
    refine le_of_mul_le_mul_right ?_ (mul_pos dp dc)
    have a1 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 409600 * den 409600 zl rl ml nl by linarith)
    have a2 := mul_le_mul_of_nonneg_left hrat (show 0 ≤ (m + n) * 167772160000 by linarith)
    have a3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hD0.le dp.le)
    linarith
  have hDh : m + n ≤ ((mh + nh : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨dh, hdh⟩ : ∃ dh, dh = (mh + nh) * e / 409600 + 1 := ⟨_, rfl⟩
  rw [← hdh] at ht
  have d1 : d ≤ dh := by
    have k := lt_cast_div ((mh + nh) * e) (show 0 < 409600 by norm_num)
    have k1 := mul_le_mul_of_nonneg_right hDh (show (0 : ℝ) ≤ e by positivity)
    rw [hdh]
    push_cast at k k1 ⊢
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = 2 * AA * dh / (409600 + dh) + 1 := ⟨_, rfl⟩
  rw [← hl] at ht
  have l1 : 2 * ((409600 + m - r) * (z + m + n)) * d ≤ l * (409600 + d) := by
    refine frac_mono (A := 2 * AA) (D := dh) (by norm_num) hd0.le d1 (by linarith) (by positivity) ?_
    have k := lt_cast_div (2 * AA * dh) (show 0 < 409600 + dh by omega)
    rw [hl]
    push_cast at k ⊢
    linarith
  have l2 : low 409600 z r m n - 2 * y * (409600 + z + m - 2 * r) ≤ 2 * l := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 409600 + d by linarith)
    linarith [h.gap]
  have hR0 : 0 < 409600 + z + m - 2 * r := by linarith
  rcases ht with ht | ht
  · have k : (M : ℝ) + 2 * l < P := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_right h.y1 hR0.le]
  · have hR : 409600 + z + m - 2 * r ≤ ((409600 + zh + mh - 2 * rl : ℕ) : ℝ) := by
      have := le_cast_sub (409600 + zh + mh) (2 * rl)
      push_cast at this
      linarith
    refine turnTest_sound ht h (by omega) z1 z2 r1 n1 hDh hR (by push_cast; linarith) e2 d1 ?_
    obtain ⟨RH, hRH⟩ : ∃ RH, RH = 409600 + zh + mh - 2 * rl := ⟨_, rfl⟩
    rw [← hRH] at hR ⊢
    obtain ⟨x, hx⟩ : ∃ x, x = P + zl * RL - (M + rh * RL + 2 * l) := ⟨_, rfl⟩
    rw [← hx]
    rcases Nat.eq_zero_or_pos x with x0 | x0
    · rw [x0]; simpa using h.y0
    · have k : x + (M + rh * RL + 2 * l) = P + zl * RL := by omega
      have k' : (x : ℝ) + (M + rh * RL + 2 * l) = P + zl * RL := by exact_mod_cast k
      have k1 := cast_div_mul_le (x / 2) RH
      have k2 := cast_div_mul_le x 2
      push_cast at k2
      refine le_of_mul_le_mul_right ?_ (hR0.trans_le hR)
      linarith [mul_le_mul_of_nonneg_left hR h.y0]

theorem test_sound {zl zh rl rh ml mh nl nh : ℕ} (ht : test zl zh rl rh ml mh nl nh = true) (h : Bad 409600 z r m n y d) (zl0 : 94208 ≤ zl)
    (z1 : zl ≤ z) (z2 : z ≤ zh) (r1 : rl ≤ r) (r2 : r ≤ rh) (m1 : ml ≤ m) (m2 : m ≤ mh) (n1 : nl ≤ n) (n2 : n ≤ nh) : False := by
  simp only [test, fN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ht
  have hm := h.m0
  have hn := h.n0
  have hD0 := h.D0
  have hmr := h.mr
  have hrz := h.rz
  have hs := h.sum
  have hd0 := h.d0
  have zl0' : (94208 : ℝ) ≤ zl := by exact_mod_cast zl0
  have rl0 : (0 : ℝ) ≤ rl := by positivity
  have ml0 : (0 : ℝ) ≤ ml := by positivity
  have nl0 : (0 : ℝ) ≤ nl := by positivity
  have hR0 : 0 < 409600 + z + m - 2 * r := by linarith
  rcases ht with ht | ht | ht | ⟨hrh, ht⟩
  · have : (zh : ℝ) < rl := by exact_mod_cast ht
    linarith
  · have : (rh : ℝ) < ml := by exact_mod_cast ht
    linarith
  · have : (409600 : ℝ) < 2 * (rl + nl + zl) := by exact_mod_cast ht
    linarith
  · have hrh' : 2 * (rh : ℝ) ≤ 409600 := by exact_mod_cast hrh
    obtain ⟨RL, hRL⟩ : ∃ RL, RL = 409600 + zl + ml - 2 * rh := ⟨_, rfl⟩
    rw [← hRL] at ht
    obtain ⟨P, hP⟩ : ∃ P, P = 2 * ((409600 + ml - rh) * (zl + ml + nl)) + rh * RL := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = 2 * ((rh + nl) * zl + (409600 - rh) * rh) + zl * RL := ⟨_, rfl⟩
    obtain ⟨AA, hAA⟩ : ∃ AA, AA = (409600 + mh - rl) * (zh + (mh + nh)) := ⟨_, rfl⟩
    rw [← hP, ← hM, ← hAA] at ht
    have hRL' : (RL : ℝ) = 409600 + zl + ml - 2 * rh := by rw [hRL]; push_cast [Nat.cast_sub (show 2 * rh ≤ 409600 + zl + ml by omega)]; ring
    have hP' : (P : ℝ) = 2 * ((409600 + ml - rh) * (zl + ml + nl)) + rh * RL := by rw [hP]; push_cast [Nat.cast_sub (show rh ≤ 409600 + ml by omega)]; ring
    have hM' : (M : ℝ) = 2 * ((rh + nl) * zl + (409600 - rh) * rh) + zl * RL := by rw [hM]; push_cast [Nat.cast_sub (show rh ≤ 409600 by omega)]; ring
    have hAA' : (409600 + m - r) * (z + m + n) ≤ AA := by
      have k := le_cast_sub (409600 + mh) rl
      push_cast at k
      rw [hAA]
      push_cast
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have g1 := low_mono (o := 409600) (z := zl) (r := rh) (m := ml) (n := nl) (z' := z) (r' := r) (m' := m) (n' := n) (by linarith) ml0 nl0 (by linarith) z1 r2 m1 n1 hs hrh'
    have g2 := gap_mono (o := 409600) (z := zl) (r := rh) (m := ml) (n := nl) (z' := z) (r' := r) (m' := m) (n' := n) (by linarith) ml0 nl0 (by linarith) z1 r2 m1 n1 hs
    have hPM : (P : ℝ) - M ≤ low 409600 z r m n - (z - r) * (409600 + z + m - 2 * r) := by
      refine le_trans (le_of_eq ?_) g2
      rw [hP', hM', hRL']; unfold low; ring
    have hlow : (P : ℝ) + zl * RL - (M + rh * RL) ≤ low 409600 z r m n := by
      refine le_trans (le_of_eq ?_) g1
      rw [hP', hM']; unfold low; ring
    rcases ht with ht | ht
    · have k : ((M * (409600 + zl + ml - rh + (mh + nh)) + 4 * AA * (mh + nh) : ℕ) : ℝ) < ((P * (409600 + zl + ml - rh + (mh + nh)) : ℕ) : ℝ) := by exact_mod_cast ht
      push_cast [Nat.cast_sub (show rh ≤ 409600 + zl + ml by omega)] at k
      obtain ⟨g, hg⟩ : ∃ g : ℝ, g = P - M := ⟨_, rfl⟩
      rw [← hg] at hPM
      have a1 : g * (409600 + d) ≤ 4 * AA * d := by
        have b1 := mul_le_mul_of_nonneg_right (hPM.trans (show _ ≤ low 409600 z r m n - 2 * y * (409600 + z + m - 2 * r) by linarith [mul_le_mul_of_nonneg_right h.y1 hR0.le])) (show 0 ≤ 409600 + d by linarith)
        linarith [h.gap, mul_le_mul_of_nonneg_right hAA' hd0.le]
      have k' : 4 * AA * ((mh : ℝ) + nh) < g * (409600 + zl + ml - rh + (mh + nh)) := by rw [hg]; linarith
      have hAA0 : (0 : ℝ) ≤ AA := by positivity
      have s0 : (0 : ℝ) < 409600 + zl + ml - rh := by linarith
      have g0 : 0 < g := by
        by_contra! hneg
        linarith [mul_nonneg hAA0 (show (0 : ℝ) ≤ mh + nh by positivity), mul_nonneg (neg_nonneg.2 hneg) (show (0 : ℝ) ≤ 409600 + zl + ml - rh + (mh + nh) by positivity)]
      have a2 : 0 ≤ 4 * AA - g := by
        by_contra! hneg
        linarith [mul_nonneg (neg_nonneg.2 hneg.le) hd0.le]
      have a3 := mul_le_mul_of_nonneg_left h.d1.le a2
      have a4 := mul_le_mul_of_nonneg_right (show g * 409600 ≤ (4 * AA - g) * d by linarith) (show 0 ≤ 409600 + z + m - r by linarith)
      have a5 := mul_le_mul_of_nonneg_left (show 409600 + (zl : ℝ) + ml - rh ≤ 409600 + z + m - r by linarith) g0.le
      have a6 := mul_le_mul_of_nonneg_left (show m + n ≤ (mh : ℝ) + nh by linarith) a2
      linarith
    · exact chordTest_sound ht h zl0 z1 z2 r1 r2 m1 m2 n1 n2 hPM hlow hAA'

theorem go_sound (h : Bad 409600 z r m n y d) (k : ℕ) : ∀ {zl rl ml nl : ℕ}, go k zl rl ml nl = true → 94208 ≤ zl → (zl : ℝ) ≤ z → z ≤ zl + 2 ^ k → (rl : ℝ) ≤ r → r ≤ rl + 2 ^ k →
    (ml : ℝ) ≤ m → m ≤ ml + 2 ^ k → (nl : ℝ) ≤ n → n ≤ nl + 2 ^ k → False := by
  induction k with
  | zero => intro _ _ _ _ hg; simp [go] at hg
  | succ k ih =>
    intro zl rl ml nl hg z0 z1 z2 r1 r2 m1 m2 n1 n2
    have p : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [p] at z2 r2 m2 n2
    simp only [go, fN_eq, Nat.add_eq, Nat.mul_eq, Bool.or_eq_true, Bool.and_eq_true] at hg
    rcases hg with hg | hg
    · exact test_sound hg h z0 z1 (by push_cast; exact z2) r1 (by push_cast; exact r2) m1 (by push_cast; exact m2) n1 (by push_cast; exact n2)
    have key₄ : ∀ zl rl ml : ℕ, 94208 ≤ zl → (zl : ℝ) ≤ z → z ≤ zl + 2 ^ k → (rl : ℝ) ≤ r → r ≤ rl + 2 ^ k → (ml : ℝ) ≤ m → m ≤ ml + 2 ^ k →
        go k zl rl ml nl = true ∧ go k zl rl ml (nl + 2 ^ k) = true → False := fun zl rl ml z0 z1 z2 r1 r2 m1 m2 hg => by
      rcases le_total n (nl + 2 ^ k) with c | c
      · exact ih hg.1 z0 z1 z2 r1 r2 m1 m2 n1 c
      · exact ih hg.2 z0 z1 z2 r1 r2 m1 m2 (by push_cast; exact c) (by push_cast; linarith)
    have key₃ : ∀ zl rl ml : ℕ, 94208 ≤ zl → (zl : ℝ) ≤ z → z ≤ zl + 2 ^ k → (rl : ℝ) ≤ r → r ≤ rl + 2 ^ k → (ml : ℝ) ≤ m → m ≤ ml + 2 ^ k →
        test zl (zl + 2 ^ k) rl (rl + 2 ^ k) ml (ml + 2 ^ k) nl (nl + 2 * 2 ^ k) = true ∨ (go k zl rl ml nl = true ∧ go k zl rl ml (nl + 2 ^ k) = true) → False :=
      fun zl rl ml z0 z1 z2 r1 r2 m1 m2 hg => by
      rcases hg with hg | hg
      · exact test_sound hg h z0 z1 (by push_cast; linarith) r1 (by push_cast; linarith) m1 (by push_cast; linarith) n1 (by push_cast; linarith)
      · exact key₄ zl rl ml z0 z1 z2 r1 r2 m1 m2 hg
    have key₂ : ∀ zl rl : ℕ, 94208 ≤ zl → (zl : ℝ) ≤ z → z ≤ zl + 2 ^ k → (rl : ℝ) ≤ r → r ≤ rl + 2 ^ k →
        test zl (zl + 2 ^ k) rl (rl + 2 ^ k) ml (ml + 2 * 2 ^ k) nl (nl + 2 * 2 ^ k) = true ∨
          ((test zl (zl + 2 ^ k) rl (rl + 2 ^ k) ml (ml + 2 ^ k) nl (nl + 2 * 2 ^ k) = true ∨ (go k zl rl ml nl = true ∧ go k zl rl ml (nl + 2 ^ k) = true)) ∧
           (test zl (zl + 2 ^ k) rl (rl + 2 ^ k) (ml + 2 ^ k) (ml + 2 ^ k + 2 ^ k) nl (nl + 2 * 2 ^ k) = true ∨
              (go k zl rl (ml + 2 ^ k) nl = true ∧ go k zl rl (ml + 2 ^ k) (nl + 2 ^ k) = true))) → False :=
      fun zl rl z0 z1 z2 r1 r2 hg => by
      rcases hg with hg | hg
      · exact test_sound hg h z0 z1 (by push_cast; linarith) r1 (by push_cast; linarith) m1 (by push_cast; linarith) n1 (by push_cast; linarith)
      rcases le_total m (ml + 2 ^ k) with c | c
      · exact key₃ zl rl ml z0 z1 z2 r1 r2 m1 c hg.1
      · exact key₃ zl rl (ml + 2 ^ k) z0 z1 z2 r1 r2 (by push_cast; exact c) (by push_cast; linarith) hg.2
    rcases le_total z (zl + 2 ^ k) with c | c
    · rcases hg.1 with hg | hg
      · exact test_sound hg h z0 z1 (by push_cast; linarith) r1 (by push_cast; linarith) m1 (by push_cast; linarith) n1 (by push_cast; linarith)
      rcases le_total r (rl + 2 ^ k) with c' | c'
      · exact key₂ zl rl z0 z1 c r1 c' hg.1
      · exact key₂ zl (rl + 2 ^ k) z0 z1 c (by push_cast; exact c') (by push_cast; linarith) hg.2
    · have z0 : 94208 ≤ zl + 2 ^ k := z0.trans (Nat.le_add_right _ _)
      have z1 : ((zl + 2 ^ k : ℕ) : ℝ) ≤ z := by push_cast; exact c
      have z2 : z ≤ ((zl + 2 ^ k : ℕ) : ℝ) + 2 ^ k := by push_cast; linarith
      rcases hg.2 with hg | hg
      · exact test_sound hg h z0 z1 (by push_cast at z2 ⊢; exact z2) r1 (by push_cast; linarith) m1 (by push_cast; linarith) n1 (by push_cast; linarith)
      rcases le_total r (rl + 2 ^ k) with c' | c'
      · exact key₂ _ rl z0 z1 z2 r1 c' hg.1
      · exact key₂ _ (rl + 2 ^ k) z0 z1 z2 (by push_cast; exact c') (by push_cast; linarith) hg.2

theorem Bad.scale (h : Bad 1 z r m n y d) (ho : 0 < o) : Bad o (o * z) (o * r) (o * m) (o * n) (o * y) (o * d) := by
  obtain ⟨hm, hn, hD, hmr, hrz, hs, hy, hy1, hd0, hd1, hE, hC, hP⟩ := h
  have ho2 : 0 < o ^ 2 := by positivity
  have ho3 : 0 < o ^ 3 := by positivity
  refine ⟨by positivity, by positivity, by rw [← mul_add]; positivity, by gcongr, by gcongr, by linarith [mul_le_mul_of_nonneg_left hs ho.le], by positivity, by linarith [mul_le_mul_of_nonneg_left hy1 ho.le],
    by positivity, by linarith [mul_lt_mul_of_pos_left hd1 ho2], by linarith [mul_le_mul_of_nonneg_left hE ho3.le], fun c => ?_, fun u v hu huv hv h1 h2 => ?_⟩
  · have c' := hC (pos_of_mul_pos_right (a := o ^ 2) (by linarith) ho2.le)
    have := mul_le_mul_of_nonneg_left c' ho3.le
    unfold den num at *
    linarith
  · obtain ⟨u, rfl⟩ : ∃ u', u = o * u' := ⟨u / o, by field_simp⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = o * v' := ⟨v / o, by field_simp⟩
    have hR : 0 < 1 + z + m - 2 * r := by linarith
    have k := hP u v (nonneg_of_mul_nonneg_right hu ho) (lt_of_mul_lt_mul_left huv ho.le) (lt_of_mul_lt_mul_left (by linarith) ho.le) (le_of_mul_le_mul_left (by linarith) ho2) (le_of_mul_le_mul_left (by linarith) ho2)
    have e : o * y * o / (o + o * z + o * m - 2 * (o * r)) = o * (y * 1 / (1 + z + m - 2 * r)) := by
      rw [show o + o * z + o * m - 2 * (o * r) = o * (1 + z + m - 2 * r) by ring]; field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_left k ho3.le]

end MinimalityExtra.ParallelTriangles.Cover
