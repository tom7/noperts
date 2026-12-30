module

public import MinimalityExtra.PentagonalBipyramid.SmallYWall

/-!
# The wall case of `y ≤ 1`: down to four letters

`WallPoint` says that (6), (12), (18) and (c1) hold at one point `(t, r)`. Here `r` and `y` are eliminated: the point can be moved to
`r = 0`, `y = x n + (1 + x) t ≤ 1` (`BranchI`), or to `y = 1`, `1 + r = x n + (1 + x) t` (`BranchII`); see `canonical`. For `A ≥ beta`,
where `A = a x / (beta - x)`, the slide goes along the wall at fixed `y`; for `A < beta` it raises `y` at fixed `t`. Then `y` goes down.
(12) alone does not allow this last step for `y > n beta`; with (c1) it does (`P12_down`).

There is no such point for `D ≤ 1/50` (`smallD`). The rest is a cover by boxes, in `SmallYWallCover`.
-/

@[expose] public section

noncomputable section

namespace MinimalityExtra.PentagonalBipyramid.SmallY

namespace WallEnd

/-! ## Row (12) in a form that is polynomial apart from `min` and `max` -/

/-- (12) times `L`; here `w = y (1 + r)` and `z = y r`, so `y = w - z`. -/
def G12 (n D x B w z : ℝ) : ℝ :=
  (B * x * D - (n + B) * (n - x) - n * z) * (min (n + D + w) (w * (1 + n) / n) - z)
    + x * (1 + (n + D)) * n * (D - z) - ((1 + x) * B + (n - x) + z) * (D * w + n * z)
    + x * (1 + (n + D)) / (1 + x)
      * (max 0 (B * min (n + D + w) (w * (1 + n) / n) - n * (1 - w) - (n + B) * z) * (D - z))

/-- (12) at `r = 0`, divided by `D`. -/
def P12 (n D g x B Y : ℝ) : ℝ :=
  (B * x - (n + B) * g) * min (n + D + Y) (Y * (1 + n) / n) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y
    + x * (1 + (n + D)) / (1 + x) * max 0 (B * min (n + D + Y) (Y * (1 + n) / n) - n * (1 - Y))

theorem G12_zero {n D g x B Y : ℝ} (hx : x = n - D * g) : G12 n D x B Y 0 = D * P12 n D g x B Y := by
  unfold G12 P12
  simp only [mul_zero, sub_zero, add_zero]
  have : n - x = D * g := by linarith
  rw [this]; ring

/-- (12) in the first definition gives `G12 ≥ 0`. -/
theorem G12_of_row {n y D x r B : ℝ} (n0 : 0 < n) (y0 : 0 < y) (D0 : 0 ≤ D) (r0 : 0 ≤ r)
    (h : Row12 n y D (n + B) x r) : 0 ≤ G12 n D x B (y * (1 + r)) (y * r) := by
  have L0 := L_pos n0 y0 D0 r0
  obtain ⟨M, hM⟩ : ∃ M, M = min (n + D + y * (1 + r)) (y * (1 + r) * (1 + n) / n) := ⟨_, rfl⟩
  have eL : L n y D r = M - y * r := by
    rw [hM, ← min_sub_sub_right]; unfold L
    congr 1
    · ring
    · field_simp; ring
  unfold Row12 P at h
  rw [eL] at h L0
  have h1 := mul_nonneg (sub_nonneg.2 h) L0.le
  have e : ((n + B) * D - n * y * r + (n + B - n) * x * D
        + (E n y D (n + B) x r + x * (1 + (n + D)) * max 0 ((n + B - n) * (M - y * r) - n * (1 - y)) * ((D - y * r) / (1 + x)))
          / (M - y * r) - (n + B) * (n + D - x)) * (M - y * r)
      = ((n + B) * D - n * y * r + (n + B - n) * x * D - (n + B) * (n + D - x)) * (M - y * r)
        + (E n y D (n + B) x r + x * (1 + (n + D)) * max 0 ((n + B - n) * (M - y * r) - n * (1 - y)) * ((D - y * r) / (1 + x))) := by
    have := div_mul_cancel₀ (E n y D (n + B) x r + x * (1 + (n + D)) * max 0 ((n + B - n) * (M - y * r) - n * (1 - y))
      * ((D - y * r) / (1 + x))) L0.ne'
    linear_combination this
  rw [e] at h1
  unfold G12
  rw [← hM]
  have em : (n + B - n) * (M - y * r) - n * (1 - y) = B * M - n * (1 - y * (1 + r)) - (n + B) * (y * r) := by ring
  rw [em] at h1
  refine h1.trans_eq ?_
  unfold E J F
  ring

/-- `G12` decreases with `z` at fixed `w`. -/
theorem G12_mono {n D x B w z z' : ℝ} (n0 : 0 < n) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (B0 : 0 ≤ B) (w0 : 0 ≤ w)
    (zz : z' ≤ z) (zD : z ≤ D) (h : 0 ≤ G12 n D x B w z) : 0 ≤ G12 n D x B w z' := by
  refine h.trans ?_
  unfold G12
  obtain ⟨M, hM⟩ : ∃ M, M = min (n + D + w) (w * (1 + n) / n) := ⟨_, rfl⟩
  rw [← hM]
  have M0 : 0 ≤ M := by rw [hM]; exact le_min (by linarith) (div_nonneg (mul_nonneg w0 (by linarith)) n0.le)
  have k0 : 0 ≤ x * (1 + (n + D)) / (1 + x) := div_nonneg (mul_nonneg x0 (by linarith)) (by linarith)
  have h1 : max 0 (B * M - n * (1 - w) - (n + B) * z) * (D - z) ≤ max 0 (B * M - n * (1 - w) - (n + B) * z') * (D - z') := by
    refine mul_le_mul (max_le_max le_rfl ?_) (by linarith) (by linarith) (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left zz (show 0 ≤ n + B by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 k0
  have h3 : 0 ≤ (z - z') * (B * x * (1 + (n + D)) + n * M + x * (1 + (n + D)) * n + D * w) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-! ## The rows with few letters -/

/-- The four rows, with `x = n - D g`. The point is off the wall (`r = 0`) or on it (`y (1 + r) = x n + (1 + x) t`). -/
structure Four (n D g x B t y r : ℝ) : Prop where
  n0 : 0 < n
  D0 : 0 < D
  g0 : 0 < g
  x0 : 0 < x
  hx : x = n - D * g
  B0 : 0 < B
  t0 : 0 < t
  y0 : 0 < y
  y1 : y ≤ 1
  r0 : 0 ≤ r
  bt : (n + D) * t < n
  zD : y * r ≤ D
  wall : (r = 0 ∧ x * n + (1 + x) * t ≤ y) ∨ y * (1 + r) = x * n + (1 + x) * t
  six : ((1 + x) * B + D * g + y * r) * (y * (D + (n + D) * r))
    ≤ (x + y) * ((n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * (y * r))
  twelve : 0 ≤ G12 n D x B (y * (1 + r)) (y * r)
  twelve0 : 0 ≤ G12 n D x B y 0
  eighteen : ((1 + x) * B + D * g + y * r) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n
  c1 : 0 < (1 + r - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
      - (1 + (n + D)) * x / (D + D * g) * ((1 + r + n) * t + (1 + r - t) * (D + (n + D) * r))

/-- The bridge: `WallPoint` gives the four rows. -/
theorem four_of_wallPoint {n y D g B tau t : ℝ} (R : Rows n y D g B tau) (h : WallPoint n y D g B tau t) :
    Four n D g (n - D * g) B t y (rw1 n y (n - D * g) t) := by
  have ex : n - g * D = n - D * g := by ring
  have n0 := R.n0
  have y0 := R.y0
  have D0 := R.D0
  have x0 := R.x0
  have g0 := R.g0
  have B0 := R.B0
  have t0 : 0 < t := (mul_pos R.tau0 D0).trans_le h.low
  have h1 := h.yr
  have h2 := h.six
  have h3 := h.twelve
  have h4 := h.eighteen
  have h5 := h.c1
  dsimp only at h2 h4 h5
  rw [ex] at h1 h2 h3 h4 h5 x0
  obtain ⟨x, hx⟩ : ∃ x, x = n - D * g := ⟨_, rfl⟩
  rw [← hx] at h1 h2 h3 h4 h5 x0 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = rw1 n y x t := ⟨_, rfl⟩
  rw [← hr] at h1 h2 h3 h4 h5 ⊢
  have r0 : 0 ≤ r := by rw [hr]; exact le_max_left _ _
  have X0 : 0 < x + y := by linarith
  have eJ : J n y (n + B) x r = (1 + x) * B + D * g + y * r := by unfold J; rw [hx]; ring
  rw [eJ] at h2 h4
  have cn : n ≤ n + B := by linarith
  have J0 : 0 ≤ J n y (n + B) x 0 := by
    have := mul_pos D0 g0
    have : 0 < (1 + x) * B := mul_pos (by linarith) B0
    unfold J; rw [mul_zero, hx]; rw [hx] at this; linarith
  refine ⟨n0, D0, g0, x0, hx, B0, t0, y0, R.y1, r0, h.bt, h1, ?_, ?_, G12_of_row n0 y0 D0.le r0 h3, ?_, h4, ?_⟩
  · rcases le_total ((x * n + (1 + x) * t - y) / y) 0 with hc | hc
    · left
      have : r = 0 := by rw [hr]; exact max_eq_left hc
      refine ⟨this, ?_⟩
      have := (div_le_iff₀ y0).1 hc
      linarith
    · right
      have : r = (x * n + (1 + x) * t - y) / y := by rw [hr]; exact max_eq_right hc
      rw [this]; field_simp; ring
  · have h6 : ((1 + x) * B + D * g + y * r) * y * F n D r / (x + y)
        ≤ (n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * (y * r) := by linarith
    rw [div_le_iff₀ X0] at h6
    unfold F at h6
    linarith
  · have q := (rows_mono n0 y0 D0.le cn x0.le le_rfl r0 h1 J0).1 h3
    have := G12_of_row n0 y0 D0.le le_rfl q
    rwa [add_zero, mul_one, mul_zero] at this
  · have : g * D = D * g := by ring
    rw [this] at h5
    exact h5

/-! ## First bounds -/

namespace Four

variable {n D g x B t y r : ℝ}

theorem W_le (h : Four n D g x B t y r) : x * n + (1 + x) * t ≤ y * (1 + r) := by
  rcases h.wall with ⟨h1, h2⟩ | h1
  · rw [h1]; linarith
  · exact h1.ge

theorem xn_lt_w (h : Four n D g x B t y r) : x * n < y * (1 + r) := by
  have := mul_pos (show 0 < 1 + x by linarith [h.x0]) h.t0
  linarith [h.W_le]

theorem J0 (h : Four n D g x B t y r) : 0 < (1 + x) * B + D * g := by
  have := mul_pos h.D0 h.g0
  have := mul_pos (show 0 < 1 + x by linarith [h.x0]) h.B0
  linarith

/-- (18) bounds `J` at `r = 0`. -/
theorem J_lt (h : Four n D g x B t y r) : (1 + x) * B + D * g < 1 + (n + D) := by
  have xn0 : 0 < x * n := mul_pos h.x0 h.n0
  have J0 := h.J0
  have T0 := mul_pos (show 0 < 1 + x by linarith [h.x0]) h.t0
  have z0 := mul_nonneg h.y0.le h.r0
  have h1 : ((1 + x) * B + D * g) * (x * n) < (1 + (n + D)) * (x * n) := by
    have h2 := mul_pos J0 T0
    have h3 := mul_nonneg z0 (show 0 ≤ x * n + (1 + x) * t by linarith)
    linarith [h.eighteen]
  exact lt_of_mul_lt_mul_right h1 xn0.le

theorem c_lt (h : Four n D g x B t y r) : n + B < 1 + (n + D) := by
  have T0 : 0 < 1 + x := by linarith [h.x0]
  have h1 := h.J_lt
  have h2 := mul_pos h.x0 h.D0
  have e : (1 + x) * (n + B) = (1 + x) * B + D * g + x * (1 + n) := by rw [h.hx]; ring
  refine lt_of_mul_lt_mul_left (a := 1 + x) ?_ T0.le
  linarith

/-- (6) bounds `t` from below. -/
theorem low (h : Four n D g x B t y r) :
    ((1 + x) * B + D * g) * D + (1 + n) * (n + B) * (y * r) ≤ (1 + n) * (n + B) * t := by
  obtain ⟨z, hz⟩ : ∃ z, z = y * r := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + D * g := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; exact mul_nonneg h.y0.le h.r0
  have J0 : 0 < J := hJ ▸ h.J0
  have n0 := h.n0
  have D0 := h.D0
  have x0 := h.x0
  have y0 := h.y0
  have xw : x * n ≤ y + z := by have := h.xn_lt_w; linarith
  have h1 := h.six
  have c1 := h.c_lt
  rw [← hz, ← hJ] at h1
  rw [← hz, ← hJ]
  obtain ⟨K, hK⟩ : ∃ K, K = (n + B) * t - (1 + (n + D)) * z := ⟨_, rfl⟩
  have e1 : (J + z) * (y * (D + (n + D) * r)) = (J + z) * (D * (y + z) + n * z) := by rw [hz]; ring
  rw [e1] at h1
  have w0 : 0 < y + z := by linarith
  have h2 : J * D * (y + z) ≤ (x + y) * (n * K) := by
    have h3 : 0 ≤ J * (n * z) := by positivity
    have h4 : 0 ≤ z * (D * (y + z) + n * z) := by positivity
    have h5 : 0 ≤ (x + y) * (D * t ^ 2) := by positivity
    rw [hK]; linarith
  have K0 : 0 ≤ n * K := by
    have h3 : 0 ≤ J * D * (y + z) := by positivity
    exact nonneg_of_mul_nonneg_right (h3.trans h2) (by linarith)
  have K1 : 0 ≤ K := nonneg_of_mul_nonneg_right K0 n0
  have h3 : n * (x + y) ≤ (1 + n) * (y + z) := by
    have := mul_nonneg n0.le z0
    linarith
  have h4 : J * D * (y + z) ≤ (1 + n) * K * (y + z) := by
    have := mul_le_mul_of_nonneg_right h3 K1
    linarith
  have h5 := le_of_mul_le_mul_right h4 w0
  have h6 : (1 + n) * ((n + B) * z) ≤ (1 + n) * ((1 + (n + D)) * z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1.le z0) (by linarith)
  rw [hK] at h5
  linarith

/-- (103), with the denominators cleared. -/
theorem low_y (h : Four n D g x B t y r) :
    (1 + n) * (n + B) * (x * n) + (1 + x) * (((1 + x) * B + D * g) * D) ≤ (1 + n) * (n + B) * y := by
  have T0 : 0 < 1 + x := by linarith [h.x0]
  have z0 : 0 ≤ y * r := mul_nonneg h.y0.le h.r0
  have k0 : 0 ≤ (1 + n) * (n + B) := mul_nonneg (by linarith [h.n0]) (by linarith [h.n0, h.B0])
  have h1 := mul_le_mul_of_nonneg_left h.low T0.le
  have h2 := mul_le_mul_of_nonneg_left h.W_le k0
  have h3 := mul_nonneg (mul_nonneg h.x0.le k0) z0
  linarith

theorem xn_lt_y (h : Four n D g x B t y r) : x * n < y := by
  have k0 : 0 < (1 + n) * (n + B) := mul_pos (by linarith [h.n0]) (by linarith [h.n0, h.B0])
  have h1 : 0 < (1 + x) * (((1 + x) * B + D * g) * D) := mul_pos (by linarith [h.x0]) (mul_pos h.J0 h.D0)
  have h2 := h.low_y
  exact lt_of_mul_lt_mul_left (by linarith) k0.le

theorem xn_lt_one (h : Four n D g x B t y r) : x * n < 1 := h.xn_lt_y.trans_le h.y1

theorem B_lt_one (h : Four n D g x B t y r) : B < 1 := by
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + D * g := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = n + B := ⟨_, rfl⟩
  have n0 := h.n0
  have D0 := h.D0
  have x0 := h.x0
  have T0 : 0 < 1 + x := by linarith
  have J1 : 1 + n ≤ J := by
    have := mul_nonneg T0.le (sub_nonneg.2 hc)
    linarith [h.hx]
  have J2 : c ≤ J := by
    have := mul_nonneg x0.le (sub_nonneg.2 hc)
    linarith [h.hx]
  have c0 : 0 < c := by linarith
  have J0 : 0 < J := by linarith
  have h1 := h.low
  have h2 := h.eighteen
  have z0 : 0 ≤ y * r := mul_nonneg h.y0.le h.r0
  rw [← hJ, ← hc'] at h1
  rw [← hJ] at h2
  have k0 : 0 < (1 + n) * c := mul_pos (by linarith) c0
  have h3 : J * D ≤ (1 + n) * c * t := by have := mul_nonneg k0.le z0; linarith
  have xn0 : 0 < x * n := mul_pos x0 n0
  have h4 : J * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n := by
    have := mul_nonneg z0 (show 0 ≤ x * n + (1 + x) * t by have := mul_pos T0 h.t0; linarith)
    linarith
  have h5 : (1 + n) * c * (J * (x * n)) + (1 + x) * (J * (J * D)) ≤ (1 + n) * c * ((1 + (n + D)) * x * n) := by
    have h6 := mul_le_mul_of_nonneg_left h4 k0.le
    have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg T0.le J0.le)
    linarith
  have h6 : (1 + n) * c * ((1 + n) * (x * n)) ≤ (1 + n) * c * (J * (x * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right J1 xn0.le) k0.le
  have h7 : (1 + x) * ((1 + n) * c * D) ≤ (1 + x) * (J * (J * D)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul J1 J2 c0.le J0.le) D0.le
    refine mul_le_mul_of_nonneg_left ?_ T0.le
    linarith
  have h8 : (1 + n) * c * D * (1 + x) ≤ (1 + n) * c * D * (x * n) := by linarith
  have := le_of_mul_le_mul_left h8 (mul_pos k0 D0)
  linarith [h.xn_lt_one]

end Four

/-! ## (12) at `r = 0`: moving `y` down -/

/-- With `n beta ≤ 1` and `beta t < n`, the condition (c1) at `r = 0` gives `A D ≤ c n`. -/
theorem cn_of_c1 {n D g x B t : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (B0 : 0 < B) (t0 : 0 < t)
    (bt : (n + D) * t < n) (nb : n * (n + D) ≤ 1)
    (h : 0 < (1 - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
      - (1 + (n + D)) * x / (D + D * g) * ((1 + n) * t + (1 - t) * D)) :
    (1 + (n + D)) * x ≤ (n + B) * n * (1 + g) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + (n + D)) * x / (D + D * g) := ⟨_, rfl⟩
  have Dg : 0 < D + D * g := by have := mul_pos D0 g0; linarith
  have eA : A * (D + D * g) = (1 + (n + D)) * x := by rw [hA]; exact div_mul_cancel₀ _ Dg.ne'
  have A0 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) x0) Dg
  rw [← hA] at h
  have b0 : 0 < n + D := by linarith
  have t1 : t < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc b0.le
    linarith
  suffices hs : A * D ≤ (n + B) * n by
    have := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1 + g by linarith)
    linarith
  by_contra hc
  rw [not_le] at hc
  have u0 : 0 < 1 - t := by linarith
  have h1 : (1 - t) * (n + B + D + t + A) < (n + D - A) * (n + t) := by
    have h2 := mul_pos u0 (sub_pos.2 hc)
    refine lt_of_mul_lt_mul_left (a := t) ?_ t0.le
    linarith
  have h3 : A * (1 + n) < (n + D) * (n - 1) + 2 * n := by
    have h4 := mul_pos u0 (show 0 < B + t by linarith)
    linarith
  have h5 : n ^ 2 * (1 + n) < D * ((n + D) * (n - 1) + 2 * n) := by
    have h6 := mul_lt_mul_of_pos_left h3 D0
    have h7 : n ^ 2 * (1 + n) ≤ A * D * (1 + n) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := mul_pos B0 n0
      linarith
    linarith
  -- `n² (1 + n) - D (beta (n - 1) + 2 n)` times `n²`
  obtain ⟨q, hq⟩ : ∃ q, q = n * (n + D) := ⟨_, rfl⟩
  have q1 : q ≤ 1 := hq ▸ nb
  have q0 : 0 < q := by rw [hq]; exact mul_pos n0 b0
  have n1 : n < 1 := by
    by_contra hn
    rw [not_lt] at hn
    have := mul_le_mul hn hn (by norm_num) n0.le
    have := mul_pos n0 D0
    linarith
  have h6 : (1 - n) * q ^ 2 - n ^ 2 * (3 - n) * q + n ^ 4 * (3 + n) < 0 := by
    have := mul_pos (pow_pos n0 2) (sub_pos.2 h5)
    rw [hq]; linarith
  rcases le_or_gt n (3 / 5) with hn | hn
  · have h7 : 0 ≤ (2 * (1 - n) * q - n ^ 2 * (3 - n)) ^ 2 := sq_nonneg _
    have h8 : 0 ≤ n ^ 4 * ((3 - 5 * n) * (1 + n)) :=
      mul_nonneg (pow_nonneg n0.le 4) (mul_nonneg (by linarith) (by linarith))
    have h9 := mul_pos (show 0 < 4 * (1 - n) by linarith) (neg_pos.2 h6)
    linarith
  · have h7 : 0 ≤ (n ^ 2 + n - 1) ^ 2 * (1 + n) := mul_nonneg (sq_nonneg _) (by linarith)
    have h8 : 0 ≤ (1 - q) * (n ^ 2 * (3 - n) - (1 - n) * (1 + q)) := by
      refine mul_nonneg (by linarith) ?_
      have h9 : (1 - n) * (1 + q) ≤ (1 - n) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h10 : 9 / 25 ≤ n ^ 2 := by nlinarith only [hn]
      have h11 := mul_le_mul h10 (show 2 ≤ 3 - n by linarith) (by norm_num) (by positivity)
      linarith only [h9, h11, hn, h10, mul_nonneg (show 0 ≤ n ^ 2 - 9 / 25 by linarith) (show 0 ≤ 1 - n by linarith)]
    linarith

/-- A polynomial which is nonnegative for `x ≤ n`, `n beta ≤ 1`. -/
theorem polyQ {n D x : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (xn : x ≤ n) (nb : n * (n + D) ≤ 1) :
    (1 + (n + D)) * n * x * (n * (n + D) + D + x * D + n) ≤ (n + D) * (1 + D) * (1 + x) * (1 + x - x * D) := by
  have b0 : 0 < n + D := by linarith
  have nn : n * n ≤ 1 := by have := mul_pos n0 D0; linarith
  have xnn : x * n ≤ 1 := by have := mul_le_mul_of_nonneg_right xn n0.le; linarith
  -- at `x = n`
  have f1 : n * (n + D + n * (n + D) + n * D) ≤ (n + D) * (1 + D) * (1 + n - n * D) := by
    have h1 := mul_nonneg D0.le (mul_nonneg b0.le (sub_nonneg.2 nb))
    have h2 : 0 ≤ D * ((n + D) * (1 + n - n * D) - n ^ 2) := by
      refine mul_nonneg D0.le ?_
      have h3 := mul_nonneg D0.le (sub_nonneg.2 nb)
      have := mul_pos n0 D0
      linarith
    have h3 := mul_nonneg b0.le (sub_nonneg.2 nb)
    linarith
  have f2 : n * (n + n * (n + D)) * (n + D + n * (n + D) + n * D) ≤ (n + D) * (1 + D) * (1 + n) * (1 + n - n * D) := by
    have h1 := mul_le_mul_of_nonneg_right f1 (show 0 ≤ 1 + n by linarith)
    have h2 : (n + n * (n + D)) * (n * (n + D + n * (n + D) + n * D))
        ≤ (1 + n) * (n * (n + D + n * (n + D) + n * D)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have f3 : 0 ≤ (n + D) * (1 + D) * ((n - x) * (1 - x * n * (1 - D))) := by
    refine mul_nonneg (by positivity) (mul_nonneg (by linarith) ?_)
    have := mul_pos (mul_pos x0 n0) D0
    linarith
  have f4 : 0 ≤ n * x * (n + n * (n + D)) * (D * (n - x)) :=
    mul_nonneg (by positivity) (mul_nonneg D0.le (by linarith))
  have f5 := mul_le_mul_of_nonneg_left f2 x0.le
  refine le_of_mul_le_mul_left ?_ n0
  linarith

/-- The slope of the second branch of (12) on `y ≥ n beta`, if that branch is negative at `y = n beta`. -/
theorem slope_nonpos {n D g x B : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (xn : x ≤ n)
    (nb : n * (n + D) ≤ 1) (hc : (1 + (n + D)) * x ≤ (n + B) * n * (1 + g))
    (neg : (1 + x) * (x * n - (n + B) * g * (n + D)) + x * (B * (1 + n) * (n + D) - n * (1 - n * (n + D))) < 0) :
    (1 + x) * x + (n + B) * (x * (1 + (n + D))) ≤ (n + B) * (1 + g) * (1 + x) := by
  have b0 : 0 < n + D := by linarith
  have T0 : 0 < 1 + x := by linarith
  have xb : x * (n + D) ≤ 1 := (mul_le_mul_of_nonneg_right xn b0.le).trans nb
  have S0 : 0 < 1 + x - x * D := by have := mul_pos x0 n0; linarith
  rcases le_or_gt (n * (1 + (n + D)) * (n + B)) ((1 + D) * (1 + x)) with h1 | h1
  · have h2 := mul_le_mul_of_nonneg_left h1 x0.le
    have h3 := mul_le_mul_of_nonneg_left hc T0.le
    refine le_of_mul_le_mul_left (a := n) ?_ n0
    linarith
  · have q := polyQ n0 D0 x0 xn nb
    have h2 : (n + D) * (1 + x - x * D) * ((1 + D) * (1 + x)) ≤ (n + D) * (1 + x - x * D) * (n * (1 + (n + D)) * (n + B)) :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h3 : x * (n * (n + D) + D + x * D + n) ≤ (n + D) * (n + B) * (1 + x - x * D) := by
      refine le_of_mul_le_mul_left (a := (1 + (n + D)) * n) ?_ (mul_pos (by linarith) n0)
      linarith
    refine le_of_mul_le_mul_left (a := n + D) ?_ b0
    linarith

theorem max_iff {u k v : ℝ} (k0 : 0 ≤ k) : 0 ≤ u + k * max 0 v ↔ 0 ≤ u ∨ 0 ≤ u + k * v := by
  rcases le_total v 0 with h | h
  · rw [max_eq_left h, mul_zero, add_zero]
    refine ⟨Or.inl, fun q => q.elim id fun q => ?_⟩
    have := mul_nonpos_of_nonneg_of_nonpos k0 h
    linarith
  · rw [max_eq_right h]
    refine ⟨Or.inr, fun q => q.elim (fun q => ?_) id⟩
    have := mul_nonneg k0 h
    linarith

/-- (12) at `r = 0` for `Y ≤ n beta`: one of two inequalities, affine in `Y` and in `B`. -/
theorem P12_first {n D g x B Y : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (hx : x = n - D * g) (Yb : Y ≤ n * (n + D)) :
    0 ≤ P12 n D g x B Y ↔ 0 ≤ x * n ^ 2 - (n + B) * g * Y ∨
      0 ≤ (1 + x) * (x * n ^ 2 - (n + B) * g * Y) + x * (B * (1 + n) * Y - n ^ 2 * (1 - Y)) := by
  have T0 : 0 < 1 + x := by linarith
  have a0 : 0 < 1 + (n + D) := by linarith
  have eM : min (n + D + Y) (Y * (1 + n) / n) = Y * (1 + n) / n := by
    refine min_eq_right ?_
    rw [div_le_iff₀ n0]; linarith
  unfold P12
  rw [eM, max_iff (div_nonneg (mul_nonneg x0.le a0.le) T0.le)]
  have e0 : (B * x - (n + B) * g) * (Y * (1 + n) / n) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y
      = (1 + (n + D)) / n * (x * n ^ 2 - (n + B) * g * Y) := by
    field_simp; rw [hx]; ring
  have e1 : (B * x - (n + B) * g) * (Y * (1 + n) / n) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y
        + x * (1 + (n + D)) / (1 + x) * (B * (Y * (1 + n) / n) - n * (1 - Y))
      = (1 + (n + D)) / (n * (1 + x))
        * ((1 + x) * (x * n ^ 2 - (n + B) * g * Y) + x * (B * (1 + n) * Y - n ^ 2 * (1 - Y))) := by
    rw [e0]; field_simp
  rw [e1, e0, mul_nonneg_iff_of_pos_left (div_pos a0 n0), mul_nonneg_iff_of_pos_left (div_pos a0 (mul_pos n0 T0))]

/-- (12) at `r = 0` for `Y ≥ n beta`. -/
theorem P12_second {n D g x B Y : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (Yb : n * (n + D) ≤ Y) :
    0 ≤ P12 n D g x B Y ↔
      0 ≤ (B * x - (n + B) * g) * (n + D + Y) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y ∨
      0 ≤ (1 + x) * ((B * x - (n + B) * g) * (n + D + Y) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y)
        + x * (1 + (n + D)) * (B * (n + D + Y) - n * (1 - Y)) := by
  have T0 : 0 < 1 + x := by linarith
  have a0 : 0 < 1 + (n + D) := by linarith
  have eM : min (n + D + Y) (Y * (1 + n) / n) = n + D + Y := by
    refine min_eq_left ?_
    rw [le_div_iff₀ n0]; linarith
  unfold P12
  rw [eM, max_iff (div_nonneg (mul_nonneg x0.le a0.le) T0.le)]
  have e1 : (B * x - (n + B) * g) * (n + D + Y) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y
        + x * (1 + (n + D)) / (1 + x) * (B * (n + D + Y) - n * (1 - Y))
      = 1 / (1 + x) * ((1 + x) * ((B * x - (n + B) * g) * (n + D + Y) + x * (1 + (n + D)) * n - ((1 + x) * B + D * g) * Y)
        + x * (1 + (n + D)) * (B * (n + D + Y) - n * (1 - Y))) := by
    field_simp
  rw [e1, mul_nonneg_iff_of_pos_left (one_div_pos.2 T0)]

theorem P12_down_first {n D g x B Y Y' : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (hx : x = n - D * g)
    (Yb : Y ≤ n * (n + D)) (Y0 : 0 < Y') (YY : Y' ≤ Y) (h : 0 ≤ P12 n D g x B Y) : 0 ≤ P12 n D g x B Y' := by
  have Yp : 0 < Y := by linarith
  rw [P12_first n0 D0 x0 hx Yb] at h
  rw [P12_first n0 D0 x0 hx (YY.trans Yb)]
  refine h.imp (fun h => ?_) (fun h => ?_)
  · have h1 := mul_nonneg h Y0.le
    have h2 : 0 ≤ (Y - Y') * (x * n ^ 2) := mul_nonneg (by linarith) (by positivity)
    exact nonneg_of_mul_nonneg_right (a := Y) (by linarith) Yp
  · have h1 := mul_nonneg h Y0.le
    have h2 : 0 ≤ (Y - Y') * (x ^ 2 * n ^ 2) := mul_nonneg (by linarith) (by positivity)
    exact nonneg_of_mul_nonneg_right (a := Y) (by linarith) Yp

/-- **(12) at `r = 0` may be moved to a smaller `y`.** For `y > n beta` this needs the inequality `cc`, a consequence of (c1). -/
theorem P12_down {n D g x B Y Y' : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (hx : x = n - D * g) (B0 : 0 < B)
    (cc : n * (n + D) ≤ 1 → (1 + (n + D)) * x ≤ (n + B) * n * (1 + g)) (Y1 : Y ≤ 1) (Y0 : 0 < Y') (YY : Y' ≤ Y)
    (h : 0 ≤ P12 n D g x B Y) : 0 ≤ P12 n D g x B Y' := by
  rcases le_or_gt Y (n * (n + D)) with hY | hY
  · exact P12_down_first n0 D0 x0 hx hY Y0 YY h
  have nb : n * (n + D) ≤ 1 := by linarith
  have q0 : 0 < n * (n + D) := mul_pos n0 (by linarith)
  have xn : x ≤ n := by have := mul_pos D0 g0; linarith
  have key : ∀ Z, n * (n + D) ≤ Z → Z ≤ Y → 0 ≤ P12 n D g x B Z := by
    intro Z hZ ZY
    rw [P12_second n0 D0 x0 hY.le] at h
    rw [P12_second n0 D0 x0 hZ]
    refine h.imp (fun h => ?_) (fun h => ?_)
    · have : 0 ≤ (Y - Z) * ((n + B) * g + B + D * g) := mul_nonneg (by linarith) (by positivity)
      linarith
    · by_contra hc
      rw [not_le] at hc
      rcases le_or_gt ((1 + x) * x + (n + B) * (x * (1 + (n + D)))) ((n + B) * (1 + g) * (1 + x)) with s | s
      · have h1 := mul_nonneg (sub_nonneg.2 ZY) (sub_nonneg.2 s)
        rw [hx] at h1 h hc
        linarith
      · have h1 := mul_nonneg (sub_nonneg.2 hZ) (sub_nonneg.2 s.le)
        have h2 : (1 + (n + D)) * ((1 + x) * (x * n - (n + B) * g * (n + D))
            + x * (B * (1 + n) * (n + D) - n * (1 - n * (n + D)))) < 0 := by
          rw [hx] at h1 hc ⊢
          linarith
        have h3 := slope_nonpos n0 D0 x0 xn nb (cc nb) (neg_of_mul_neg_right h2 (by linarith))
        linarith
  rcases le_total (n * (n + D)) Y' with h1 | h1
  · exact key Y' h1 YY
  · exact P12_down_first n0 D0 x0 hx le_rfl Y0 h1 (key _ le_rfl hY.le)

/-- The simple alternative which (12) at `y = x n` gives. -/
theorem alt_of_P12 {n D g x B : ℝ} (n0 : 0 < n) (D0 : 0 < D) (x0 : 0 < x) (hx : x = n - D * g) (xn : x ≤ n)
    (c0 : 0 < n + B) (h : 0 ≤ P12 n D g x B (x * n)) : (n + B) * g ≤ n ∨ (1 + x) * g ≤ x * (1 + n) := by
  have q : 0 < x * n := mul_pos x0 n0
  rw [P12_first n0 D0 x0 hx (by have := mul_le_mul_of_nonneg_right xn n0.le; have := mul_pos n0 D0; linarith)] at h
  rcases h with h | h
  · left
    have : 0 ≤ (x * n) * (n - (n + B) * g) := by linarith
    linarith [nonneg_of_mul_nonneg_right this q]
  · right
    have h1 : 0 ≤ (x * n) * ((n + B) * (x * (1 + n) - (1 + x) * g)) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 q
    linarith [nonneg_of_mul_nonneg_right h2 c0]

/-! ## The canonical points -/

/-- The value of (c1). -/
def C1 (n D g x B t r : ℝ) : ℝ :=
  (1 + r - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
    - (1 + (n + D)) * x / (D + D * g) * ((1 + r + n) * t + (1 + r - t) * (D + (n + D) * r))

/-- What both kinds of points have in common. -/
structure Base (n D g x B t : ℝ) : Prop where
  n0 : 0 < n
  D0 : 0 < D
  g0 : 0 < g
  x0 : 0 < x
  hx : x = n - D * g
  B0 : 0 < B
  B1 : B < 1
  t0 : 0 < t
  xn1 : x * n < 1
  ca : n + B < 1 + (n + D)
  bt : (n + D) * t < n
  alt : (n + B) * g ≤ n ∨ (1 + x) * g ≤ x * (1 + n)
  eighteen : ((1 + x) * B + D * g) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n

/-- The first kind: `r = 0` and `y = x n + (1 + x) t ≤ 1`. -/
structure BranchI (n D g x B t : ℝ) : Prop extends Base n D g x B t where
  W1 : x * n + (1 + x) * t ≤ 1
  six : ((1 + x) * B + D * g) * ((x * n + (1 + x) * t) * D) ≤ (x + (x * n + (1 + x) * t)) * ((n + B) * n * t - D * t ^ 2)
  twelve : 0 ≤ P12 n D g x B (x * n + (1 + x) * t)
  c1 : 0 < C1 n D g x B t 0

/-- The second kind: `y = 1` and `1 + r = x n + (1 + x) t ≥ 1`, with `A < beta`. -/
structure BranchII (n D g x B t : ℝ) : Prop extends Base n D g x B t where
  W1 : 1 ≤ x * n + (1 + x) * t
  zD : x * n + (1 + x) * t - 1 ≤ D
  Ab : (1 + (n + D)) * x < (n + D) * (D + D * g)
  six : ((1 + x) * B + D * g + (x * n + (1 + x) * t - 1)) * (D + (n + D) * (x * n + (1 + x) * t - 1))
    ≤ (x + 1) * ((n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * (x * n + (1 + x) * t - 1))
  twelve : 0 ≤ G12 n D x B (x * n + (1 + x) * t) (x * n + (1 + x) * t - 1)
  eighteenW : ((1 + x) * B + D * g + (x * n + (1 + x) * t - 1)) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n
  c1 : 0 < C1 n D g x B t (x * n + (1 + x) * t - 1)

/-- (c1) at a smaller `r`, for `A ≤ beta`. -/
theorem C1_lower {n D g x B t r s : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (t0 : 0 < t)
    (Ab : (1 + (n + D)) * x < (n + D) * (D + D * g)) (st : t < 1 + s) (sr : s ≤ r)
    (h : 0 < C1 n D g x B t r) : 0 < C1 n D g x B t s := by
  unfold C1 at h ⊢
  have Dg : 0 < D + D * g := by have := mul_pos D0 g0; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + (n + D)) * x / (D + D * g) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) x0) Dg
  have Ab' : A < n + D := by rw [hA, div_lt_iff₀ Dg]; exact Ab
  rw [← hA] at h ⊢
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun r => (n + B) * n - A * (D + (n + D) * r) - t * (n + B + D + t + A) := ⟨_, rfl⟩
  have e : ∀ r, (1 + r - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
      - A * ((1 + r + n) * t + (1 + r - t) * (D + (n + D) * r)) = (1 + r - t) * X r + (n + D - A) * (t * (n + t)) := fun r => by
    rw [hX]; ring
  rw [e] at h ⊢
  have E0 : 0 < (n + D - A) * (t * (n + t)) := mul_pos (by linarith) (mul_pos t0 (by linarith))
  have XX : X r ≤ X s := by
    rw [hX]
    have := mul_le_mul_of_nonneg_left sr (mul_nonneg A0.le (show 0 ≤ n + D by linarith))
    dsimp only; linarith
  have us : 0 < 1 + s - t := by linarith
  rcases le_total 0 (X s) with h1 | h1
  · have := mul_nonneg us.le h1
    linarith
  · have h2 := mul_le_mul_of_nonpos_right (show 1 + s - t ≤ 1 + r - t by linarith) h1
    have h3 := mul_le_mul_of_nonneg_left XX (show 0 ≤ 1 + r - t by linarith)
    linarith

/-- (c1) on the wall slides to `r = 0`, for `A ≥ beta`; `y` is fixed and `t` becomes `s`. -/
theorem C1_slide {n D g x B t y r s : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (B0 : 0 < B) (s0 : 0 < s) (st : s ≤ t)
    (y0 : 0 < y) (r0 : 0 ≤ r) (Ab : (n + D) * (D + D * g) ≤ (1 + (n + D)) * x) (s1 : s < 1) (tr : t < 1 + r)
    (hy : y = x * n + (1 + x) * s) (hw : y * (1 + r) = x * n + (1 + x) * t)
    (h : 0 < C1 n D g x B t r) : 0 < C1 n D g x B s 0 := by
  unfold C1 at h ⊢
  have Dg : 0 < D + D * g := by have := mul_pos D0 g0; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + (n + D)) * x / (D + D * g) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) x0) Dg
  have Ab' : n + D ≤ A := by rw [hA, le_div_iff₀ Dg]; exact Ab
  rw [← hA] at h ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = (n + B) * n - A * (D + (n + D) * r) - t * (n + B + D + t + A) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = (n + B) * n - A * D - s * (n + B + D + s + A) := ⟨_, rfl⟩
  have e : (1 + r - t) * ((n + B) * n - t * D - (n + B + t) * t) + t * (n + t) * (n + D)
      - A * ((1 + r + n) * t + (1 + r - t) * (D + (n + D) * r)) = (1 + r - t) * X - (A - (n + D)) * (t * (n + t)) := by
    rw [hX]; ring
  have e' : (1 + 0 - s) * ((n + B) * n - s * D - (n + B + s) * s) + s * (n + s) * (n + D)
      - A * ((1 + 0 + n) * s + (1 + 0 - s) * (D + (n + D) * 0)) = (1 - s) * X' - (A - (n + D)) * (s * (n + s)) := by
    rw [hX']; ring
  rw [e] at h
  rw [e']
  have t0 : 0 < t := by linarith
  have u0 : 0 < 1 + r - t := by linarith
  have XX : X ≤ X' := by
    rw [hX, hX']
    have h1 : 0 ≤ A * ((n + D) * r) := mul_nonneg A0.le (mul_nonneg (by linarith) r0)
    have h2 := mul_le_mul st (show n + B + D + s + A ≤ n + B + D + t + A by linarith) (by linarith) t0.le
    linarith
  have ts : s * (1 + r) ≤ t := by
    refine le_of_mul_le_mul_left (a := y) ?_ y0
    have h1 : s * (y * (1 + r)) = s * (x * n + (1 + x) * t) := by rw [hw]
    have h2 := mul_nonneg (mul_pos x0 n0).le (sub_nonneg.2 st)
    have h3 : y * t = (x * n + (1 + x) * s) * t := by rw [hy]
    linarith
  have h1 : (A - (n + D)) * (s * (n + s)) * (1 + r - t) ≤ (1 - s) * ((A - (n + D)) * (t * (n + t))) := by
    have h2 : s * (1 + r - t) * (n + s) ≤ (1 - s) * t * (n + t) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (mul_nonneg (by linarith) t0.le)
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ A - (n + D) by linarith)
    linarith
  have h2 := mul_pos (show 0 < 1 - s by linarith) h
  have h3 := mul_le_mul_of_nonneg_left XX (mul_nonneg (show 0 ≤ 1 - s by linarith) u0.le)
  refine pos_of_mul_pos_left (b := 1 + r - t) ?_ u0.le
  linarith

/-- The condition `cc` of `P12_down`. -/
theorem cc_of_C1 {n D g x B t : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (B0 : 0 < B) (t0 : 0 < t)
    (bt : (n + D) * t < n) (h : 0 < C1 n D g x B t 0) (nb : n * (n + D) ≤ 1) :
    (1 + (n + D)) * x ≤ (n + B) * n * (1 + g) := by
  refine cn_of_c1 n0 D0 g0 x0 B0 t0 bt nb ?_
  unfold C1 at h
  rw [mul_zero, add_zero, add_zero] at h
  exact h

/-- From a point off the wall: `y` goes down to `x n + (1 + x) t`. -/
theorem branchI_of_off {n D g x B t y : ℝ} (n0 : 0 < n) (D0 : 0 < D) (g0 : 0 < g) (x0 : 0 < x) (hx : x = n - D * g) (B0 : 0 < B)
    (B1 : B < 1) (t0 : 0 < t) (xn1 : x * n < 1) (ca : n + B < 1 + (n + D)) (bt : (n + D) * t < n) (y1 : y ≤ 1)
    (W : x * n + (1 + x) * t ≤ y)
    (six : ((1 + x) * B + D * g) * (y * D) ≤ (x + y) * ((n + B) * n * t - D * t ^ 2)) (twelve : 0 ≤ P12 n D g x B y)
    (eighteen : ((1 + x) * B + D * g) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n) (c1 : 0 < C1 n D g x B t 0) :
    BranchI n D g x B t := by
  have cc := cc_of_C1 n0 D0 g0 x0 B0 t0 bt c1
  have xn0 := mul_pos x0 n0
  have T0 := mul_pos (show 0 < 1 + x by linarith) t0
  have J0 : 0 < (1 + x) * B + D * g := by
    have := mul_pos D0 g0
    have := mul_pos (show 0 < 1 + x by linarith) B0
    linarith
  have h1 := P12_down n0 D0 g0 x0 hx B0 cc y1 (show 0 < x * n + (1 + x) * t by linarith) W twelve
  have h2 := P12_down n0 D0 g0 x0 hx B0 cc y1 xn0 (by linarith) twelve
  have alt := alt_of_P12 n0 D0 x0 hx (by have := mul_pos D0 g0; linarith) (by linarith) h2
  refine ⟨⟨n0, D0, g0, x0, hx, B0, B1, t0, xn1, ca, bt, alt, eighteen⟩, W.trans y1, ?_, h1, c1⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x * n + (1 + x) * t := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (n + B) * n * t - D * t ^ 2 := ⟨_, rfl⟩
  rw [← hw] at W ⊢
  rw [← hK] at six ⊢
  have w0 : 0 < w := by rw [hw]; linarith
  have y0 : 0 < y := by linarith
  have K0 : 0 ≤ K := nonneg_of_mul_nonneg_right ((mul_pos J0 (mul_pos y0 D0)).le.trans six) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left six w0.le
  have h4 := mul_nonneg (mul_nonneg x0.le (sub_nonneg.2 W)) K0
  refine le_of_mul_le_mul_left (a := y) ?_ y0
  linarith

/-- **The canonical points.** The four rows have a solution only if they have one of the first or of the second kind, with the same
`n D g B`. -/
theorem canonical {n D g x B t y r : ℝ} (h : Four n D g x B t y r) :
    ∃ s, BranchI n D g x B s ∨ BranchII n D g x B s := by
  have hB1 := h.B_lt_one
  have hxn := h.xn_lt_one
  have hca := h.c_lt
  have hxy := h.xn_lt_y
  have hW := h.W_le
  have hlow := h.low
  have hxw := h.xn_lt_w
  have J0 := h.J0
  obtain ⟨n0, D0, g0, x0, hx, B0, t0, y0, y1, r0, bt, zD, wall, six, twelve, twelve0, eighteen, c1⟩ := h
  have c1 : 0 < C1 n D g x B t r := c1
  have T0 : 0 < 1 + x := by linarith
  have b0 : 0 < n + D := by linarith
  have p0 : 0 ≤ P12 n D g x B y := by
    rw [G12_zero hx] at twelve0
    exact nonneg_of_mul_nonneg_right twelve0 D0
  have z0 : 0 ≤ y * r := mul_nonneg y0.le r0
  have w0 : 0 < x * n + (1 + x) * t := by have := mul_pos x0 n0; have := mul_pos T0 t0; linarith
  have t1 : t < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc b0.le
    linarith
  have e18 : ((1 + x) * B + D * g) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n := by
    have := mul_nonneg z0 w0.le
    linarith
  rcases wall with ⟨hr, W⟩ | W
  · subst hr
    refine ⟨t, Or.inl (branchI_of_off n0 D0 g0 x0 hx B0 hB1 t0 hxn hca bt y1 W ?_ p0 e18 c1)⟩
    linarith
  rcases le_or_gt ((n + D) * (D + D * g)) ((1 + (n + D)) * x) with Ab | Ab
  · -- `A ≥ beta`: down to `r = 0` at fixed `y`
    obtain ⟨s, hs⟩ : ∃ s, s = (y - x * n) / (1 + x) := ⟨_, rfl⟩
    have e : (1 + x) * s = y - x * n := by rw [hs]; field_simp
    have s0 : 0 < s := by rw [hs]; exact div_pos (by linarith) T0
    have e2 : (1 + x) * (t - s) = y * r := by linarith
    have st : s ≤ t := by
      have : 0 ≤ (1 + x) * (t - s) := e2 ▸ z0
      linarith [nonneg_of_mul_nonneg_right this T0]
    have hy : y = x * n + (1 + x) * s := by linarith
    have c1' := C1_slide n0 D0 g0 x0 B0 s0 st y0 r0 Ab (by linarith) (by linarith) hy W c1
    refine ⟨s, Or.inl (branchI_of_off n0 D0 g0 x0 hx B0 hB1 s0 hxn hca ?_ y1 hy.ge ?_ p0 ?_ c1')⟩
    · have := mul_le_mul_of_nonneg_left st b0.le
      linarith
    · have h1 : ((1 + x) * B + D * g) * (y * D) ≤ ((1 + x) * B + D * g + y * r) * (y * (D + (n + D) * r)) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left ?_ y0.le) (mul_nonneg y0.le D0.le) (by linarith)
        have := mul_nonneg b0.le r0
        linarith
      refine (h1.trans six).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have h2 : (n + B) * (t - s) ≤ (1 + (n + D)) * (y * r) := by
        rw [← e2]
        have h3 := mul_le_mul_of_nonneg_right hca.le (sub_nonneg.2 st)
        have h4 : 0 ≤ (1 + (n + D)) * (x * (t - s)) := mul_nonneg (by linarith) (mul_nonneg x0.le (by linarith))
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 n0.le
      have h4 : D * s ^ 2 ≤ D * t ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le st 2) D0.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left st T0.le) J0.le
      linarith
  · -- `A < beta`: `y` up to `min W 1`
    have c0 : 0 < C1 n D g x B t 0 := C1_lower n0 D0 g0 x0 t0 Ab (by linarith) r0 c1
    have cc := cc_of_C1 n0 D0 g0 x0 B0 t0 bt c0
    have alt := alt_of_P12 n0 D0 x0 hx (by have := mul_pos D0 g0; linarith) (by linarith)
      (P12_down n0 D0 g0 x0 hx B0 cc y1 (mul_pos x0 n0) hxy.le p0)
    obtain ⟨w, hw⟩ : ∃ w, w = x * n + (1 + x) * t := ⟨_, rfl⟩
    rw [← hw] at W w0
    obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + D * g := ⟨_, rfl⟩
    rw [← hJ] at six J0
    obtain ⟨z, hz⟩ : ∃ z, z = y * r := ⟨_, rfl⟩
    have ey : y = w - z := by linarith
    have six1 : (J + z) * (D * w + n * z) ≤ (x + (w - z)) * ((n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * z) := by
      rw [← ey, hz, ← W]
      linarith
    have six' : ∀ q, 0 ≤ q → q ≤ z → (J + q) * (D * w + n * q)
        ≤ (x + (w - q)) * ((n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * q) := by
      intro q q0 qz
      have z0 : 0 ≤ z := q0.trans qz
      have h1 : (J + q) * (D * w + n * q) ≤ (J + z) * (D * w + n * z) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        have := mul_le_mul_of_nonneg_left qz n0.le
        linarith
      have h2 : 0 ≤ (n + B) * n * t - D * t ^ 2 - (1 + (n + D)) * n * z :=
        nonneg_of_mul_nonneg_right ((show 0 ≤ (J + z) * (D * w + n * z) by positivity).trans six1) (by linarith)
      refine (h1.trans six1).trans (mul_le_mul (by linarith) ?_ h2 (by linarith))
      have := mul_le_mul_of_nonneg_left qz (show 0 ≤ (1 + (n + D)) * n by positivity)
      linarith
    rw [W, ← hz] at twelve
    rw [← hz] at zD z0
    rcases le_total w 1 with w1 | w1
    · -- the first kind
      have h12 := G12_mono n0 D0.le x0.le B0.le w0.le z0 zD twelve
      rw [G12_zero hx] at h12
      refine ⟨t, Or.inl (branchI_of_off n0 D0 g0 x0 hx B0 hB1 t0 hxn hca bt w1 hw.ge ?_ (nonneg_of_mul_nonneg_right h12 D0)
        e18 c0)⟩
      have := six' 0 le_rfl z0
      rw [← hJ]
      linarith
    · have zz : w - 1 ≤ z := by linarith
      have h12 := G12_mono n0 D0.le x0.le B0.le w0.le zz zD twelve
      have h6 := six' (w - 1) (by linarith) zz
      have rr : w - 1 ≤ r := by
        have := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r by linarith)
        linarith
      have h1 := C1_lower n0 D0 g0 x0 t0 Ab (show t < 1 + (w - 1) by linarith) rr c1
      refine ⟨t, Or.inr ⟨⟨n0, D0, g0, x0, hx, B0, hB1, t0, hxn, hca, bt, alt, e18⟩, ?_, ?_, Ab, ?_, ?_, ?_, ?_⟩⟩
      · rw [← hw]; exact w1
      · rw [← hw]; linarith
      · rw [← hw, ← hJ]; linarith
      · rw [← hw]; exact h12
      · rw [← hw, ← hJ]
        rw [← hw, ← hJ, ← hz] at eighteen
        have := mul_le_mul_of_nonneg_right (show J + (w - 1) ≤ J + z by linarith) w0.le
        linarith
      · rw [← hw]; exact h1

/-! ## No solution for `D ≤ 1/50` -/

theorem Base.g1 {n D g x B t : ℝ} (h : Base n D g x B t) : g < 1 := by
  have n0 := h.n0
  have B0 := h.B0
  have x0 := h.x0
  rcases h.alt with h1 | h1
  · by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ n + B by linarith)
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + x by linarith)
    linarith [h.xn1]

/-- The numbers of the small case: `u = J / c`, `v = 1 / (1 + n)`. -/
structure Small (n D g x B u v : ℝ) : Prop where
  n1 : 1 / 10 < n
  D0 : 0 < D
  D1 : D ≤ 1 / 50
  g0 : 0 < g
  g1 : g < 1
  hx : x = n - D * g
  B0 : 0 < B
  B1 : B < 1
  hu : (n + B) * u = (1 + x) * B + D * g
  hv : v * (1 + n) = 1
  top : n ^ 2 - 1 ≤ D * (n * g - (1 + x) * u * v)
  alt : (n + B) * g ≤ n ∨ (1 + x) * g ≤ x * (1 + n)

namespace Small

variable {n D g x B u v : ℝ}

theorem h1 (h : Small n D g x B u v) : 0 < D * g ∧ D * g ≤ 1 / 50 ∧ D * g ≤ D := by
  have := mul_pos h.D0 h.g0
  have := mul_le_mul_of_nonneg_left h.g1.le h.D0.le
  refine ⟨by linarith, by linarith [h.D1], by linarith⟩

theorem x0 (h : Small n D g x B u v) : 2 / 25 < x := by linarith [h.h1.2.1, h.hx, h.n1]

theorem v0 (h : Small n D g x B u v) : 0 < v :=
  pos_of_mul_pos_left (h.hv ▸ one_pos) (by linarith [h.n1])

theorem u0 (h : Small n D g x B u v) : 0 < u := by
  have h1 := mul_pos (show 0 < 1 + x by linarith [h.x0]) h.B0
  have h2 : 0 < (n + B) * u := by rw [h.hu]; linarith [h.h1.1]
  exact pos_of_mul_pos_right h2 (by linarith [h.n1, h.B0])

/-- `c (1 - u) = x k`. -/
theorem uk (h : Small n D g x B u v) : (n + B) * (1 - u) = x * (1 - B) := by linarith [h.hu, h.hx]

theorem u1 (h : Small n D g x B u v) : u < 1 := by
  have h1 : 0 < (n + B) * (1 - u) := by
    rw [h.uk]; exact mul_pos (by linarith [h.x0]) (by linarith [h.B1])
  linarith [pos_of_mul_pos_right h1 (by linarith [h.n1, h.B0])]

/-- `c (u - B) = k (B + h)`. -/
theorem uB (h : Small n D g x B u v) : (n + B) * (u - B) = (1 - B) * (B + D * g) := by linear_combination h.hu + B * h.hx

theorem uB0 (h : Small n D g x B u v) : B ≤ u := by
  have h1 : 0 ≤ (n + B) * (u - B) := by
    rw [h.uB]; exact mul_nonneg (by linarith [h.B1]) (by linarith [h.h1.1, h.B0])
  linarith [nonneg_of_mul_nonneg_right h1 (by linarith [h.n1, h.B0])]

/-- (113) without the term with `u`. -/
theorem top' (h : Small n D g x B u v) : n ^ 2 - 1 ≤ D * (n * g) := by
  have := mul_pos h.D0 (mul_pos (mul_pos (show 0 < 1 + x by linarith [h.x0]) h.u0) h.v0)
  linarith [h.top]

theorem n2 (h : Small n D g x B u v) : n ≤ 1011 / 1000 := by
  by_contra hc
  rw [not_le] at hc
  have h1 := h.top'
  have h2 := mul_le_mul_of_nonneg_right h.h1.2.1 (show 0 ≤ n by linarith)
  have h3 := mul_pos (sub_pos.2 hc) (show 0 < n by linarith)
  linarith

theorem vn (h : Small n D g x B u v) : v * n ≤ 503 / 1000 := by
  have := mul_le_mul_of_nonneg_left h.n2 h.v0.le
  linarith [h.hv]

theorem v1 (h : Small n D g x B u v) : 497 / 1000 ≤ v := by linarith [h.vn, h.hv]

/-- `n - 1 ≤ 0.503 D g`. -/
theorem n_sub (h : Small n D g x B u v) : n - 1 ≤ 503 / 1000 * (D * g) := by
  have h1 := mul_le_mul_of_nonneg_left h.top' h.v0.le
  have h2 := mul_le_mul_of_nonneg_right h.vn h.h1.1.le
  have e : v * (n ^ 2 - 1) = (v * (1 + n)) * (n - 1) := by ring
  rw [e, h.hv] at h1
  linarith

/-- (114). -/
theorem Z (h : Small n D g x B u v) : B - 11 / 1000 * g ≤ B + (n + D) * (1 - n) := by
  rcases le_or_gt n 1 with h1 | h1
  · have := mul_nonneg (show 0 ≤ n + D by linarith [h.n1, h.D0]) (sub_nonneg.2 h1)
    linarith [h.g0]
  · have h2 := mul_le_mul (show n + D ≤ 1031 / 1000 by linarith [h.n2, h.D1]) h.n_sub (by linarith) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h.D1 h.g0.le
    linarith [h.g0]

/-- The first line of (112), first alternative. -/
theorem first1 (h : Small n D g x B u v) (a1 : (n + B) * g ≤ n) :
    n * (1 - n) + n ^ 2 * B + n * (1 + n) * (D * g) * ((1 - B) / (n + B))
      ≤ n * (1 + n) * (1 + u) - n * (n + B) * (1 + g) := by
  have n0 : 0 < n := by linarith [h.n1]
  have c0 : 0 < n + B := by linarith [h.B0]
  have e1 := h.uB
  have e2 : (n + B) * ((1 - B) / (n + B)) = 1 - B := mul_div_cancel₀ _ c0.ne'
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - B) / (n + B) := ⟨_, rfl⟩
  rw [← hm] at e2 ⊢
  have eu : u = B + m * (B + D * g) := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination e1 - (B + D * g) * e2
  have h2 := mul_le_mul_of_nonneg_left a1 n0.le
  have m0 : 0 ≤ m := by rw [hm]; exact div_nonneg (by linarith [h.B1]) c0.le
  have h3 : 0 ≤ n * B * ((1 + n) * m) := mul_nonneg (mul_nonneg n0.le h.B0.le) (mul_nonneg (by linarith) m0)
  rw [eu]
  linarith

/-- The first line of (112), second alternative. -/
theorem first2 (h : Small n D g x B u v) (a2 : (1 + x) * g ≤ x * (1 + n)) :
    n * (1 + n) * (1 - n) + n * (1 + n) * ((1 - B) / (n + B)) * (B + D * g) + n * (n + B) * (D * g) * v
      ≤ n * (1 + n) * (1 + u) - n * (n + B) * (1 + g) := by
  have n0 : 0 < n := by linarith [h.n1]
  have c0 : 0 < n + B := by linarith [h.B0]
  have e1 := h.uB
  have e2 : (n + B) * ((1 - B) / (n + B)) = 1 - B := mul_div_cancel₀ _ c0.ne'
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - B) / (n + B) := ⟨_, rfl⟩
  rw [← hm] at e2 ⊢
  have eu : u = B + m * (B + D * g) := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination e1 - (B + D * g) * e2
  have T0 : 0 < 1 + x := by linarith [h.x0]
  have h2 : D * g * v ≤ n - g := by
    have h3 : D * g ≤ (n - g) * (1 + x) := by linarith [h.hx]
    have h5 : 0 ≤ n - g := nonneg_of_mul_nonneg_left (h.h1.1.le.trans h3) T0
    have h4 := mul_le_mul_of_nonneg_left (show 1 + x ≤ 1 + n by linarith [h.hx, h.h1.1]) h5
    have h6 := mul_le_mul_of_nonneg_right (h3.trans h4) h.v0.le
    have e : (n - g) * (1 + n) * v = (n - g) * (v * (1 + n)) := by ring
    rw [e, h.hv] at h6
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n0.le c0.le)
  rw [eu]
  linarith

/-- The value (112). -/
def S (n D g x B u v : ℝ) : ℝ :=
  n * (1 + n) * (1 + u) - n * (n + B) * (1 + g)
    + D * ((x - (1 + n) * g) * (1 + u) + (1 + g) * u * (B + (n + D) * (1 - n)) * v
      + 49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2)

theorem last0 (h : Small n D g x B u v) : 0 ≤ 49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2 := by
  have : 0 ≤ (1 + (n + D)) * x := mul_nonneg (by linarith [h.n1, h.D0]) (by linarith [h.x0])
  positivity

/-- 2a: `n ≤ 0.9`. -/
theorem posA (h : Small n D g x B u v) (n9 : n ≤ 9 / 10) : 0 < S n D g x B u v := by
  have n0 : 0 < n := by linarith [h.n1]
  have c0 : 0 < n + B := by linarith [h.B0]
  have m0 : 0 ≤ (1 - B) / (n + B) := div_nonneg (by linarith [h.B1]) c0.le
  have h0 := h.h1.1
  have F : n * (1 - n) ≤ n * (1 + n) * (1 + u) - n * (n + B) * (1 + g) := by
    rcases h.alt with a | a
    · have h2 : 0 ≤ n ^ 2 * B + n * (1 + n) * (D * g) * ((1 - B) / (n + B)) :=
        add_nonneg (mul_nonneg (by positivity) h.B0.le) (mul_nonneg (by positivity) m0)
      linarith [h.first1 a]
    · have h2 : 0 ≤ n * (1 + n) * ((1 - B) / (n + B)) * (B + D * g) :=
        mul_nonneg (mul_nonneg (by positivity) m0) (by linarith [h.B0])
      have h3 : 0 ≤ n * (n + B) * (D * g) * v := mul_nonneg (by positivity) h.v0.le
      have h4 : 0 ≤ n * n * (1 - n) := mul_nonneg (by positivity) (by linarith)
      linarith [h.first2 a]
  have h2 : 9 / 100 ≤ n * (1 - n) := by
    have := mul_nonneg (show 0 ≤ n - 1 / 10 by linarith [h.n1]) (sub_nonneg.2 n9)
    linarith
  have h3 : -(38 / 10) ≤ (x - (1 + n) * g) * (1 + u) := by
    have h4 : (1 + n) * g * (1 + u) ≤ 19 / 10 * 1 * 2 :=
      mul_le_mul (mul_le_mul (by linarith) h.g1.le h.g0.le (by norm_num)) (by linarith [h.u1]) (by linarith [h.u0]) (by norm_num)
    have := mul_pos (show 0 < x by linarith [h.x0]) (show 0 < 1 + u by linarith [h.u0])
    linarith
  have h5 : 0 ≤ (1 + g) * u * (B + (n + D) * (1 - n)) * v := by
    have h6 : 0 ≤ (n + D) * (1 - n) := mul_nonneg (by linarith [h.D0]) (by linarith)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [h.g0]) h.u0.le) (by linarith [h.B0])) h.v0.le
  have h7 := mul_le_mul_of_nonneg_left (show -(38 / 10) ≤ (x - (1 + n) * g) * (1 + u)
      + (1 + g) * u * (B + (n + D) * (1 - n)) * v + 49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2 by linarith [h.last0]) h.D0.le
  unfold S
  linarith [h.D1]

theorem v2 (h : Small n D g x B u v) (n9 : 9 / 10 < n) : v ≤ 527 / 1000 := by
  have := mul_le_mul_of_nonneg_left n9.le h.v0.le
  linarith [h.hv]

/-- 2b. -/
theorem posB (h : Small n D g x B u v) (n9 : 9 / 10 < n) (a1 : (n + B) * g ≤ n) : 0 < S n D g x B u v := by
  have n0 : 0 < n := by linarith
  have c0 : 0 < n + B := by linarith [h.B0]
  have F := h.first1 a1
  have e2 : (n + B) * ((1 - B) / (n + B)) = 1 - B := mul_div_cancel₀ _ c0.ne'
  have m0 : 0 ≤ (1 - B) / (n + B) := div_nonneg (by linarith [h.B1]) c0.le
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - B) / (n + B) := ⟨_, rfl⟩
  rw [← hm] at e2 F m0
  have eu : u = B + m * (B + D * g) := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination h.uB - (B + D * g) * e2
  have em : 1 - u = x * m := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination h.uk - x * e2
  have m1 : m ≤ 10 / 9 * (1 - B) := by
    have := mul_le_mul_of_nonneg_right (show 9 / 10 ≤ n + B by linarith [h.B0]) m0
    linarith
  have u2 : u ≤ 224 / 100 * B + 23 / 1000 := by
    have h2 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ B + D * g by linarith [h.B0, h.h1.1])
    have h3 := mul_nonneg h.B0.le h.h1.1.le
    have h4 := mul_pos h.B0 h.B0
    linarith [h.h1.2.1, h.B0]
  -- the bracket
  have z1 : -(12 / 1000) ≤ (1 + g) * u * (B + (n + D) * (1 - n)) * v := by
    have w0 : 0 ≤ (1 + g) * u * v := mul_nonneg (mul_nonneg (by linarith [h.g0]) h.u0.le) h.v0.le
    have w1 : (1 + g) * u * v ≤ 2 * 1 * (527 / 1000) :=
      mul_le_mul (mul_le_mul (by linarith [h.g1]) h.u1.le h.u0.le (by norm_num)) (h.v2 n9) h.v0.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h.Z w0
    have h3 := mul_nonneg w0 h.B0.le
    have h4 := mul_le_mul w1 h.g1.le h.g0.le (by norm_num)
    linarith
  have z2 : 77 / 100 - 902 / 100 * B
      ≤ n * (1 + n) * g * m + (x - (1 + n) * g) * (1 + u) - 12 / 1000 := by
    have e3 : n * (1 + n) * g * m + (x - (1 + n) * g) * (1 + u)
        = x * (1 + u) - (1 + n) * g * (2 * u - D * g * m) := by
      have : n = x + D * g := by linarith [h.hx]
      have h5 : n * m = 1 - u + D * g * m := by rw [em]; nth_rewrite 1 [this]; ring
      linear_combination ((1 + n) * g) * h5
    rw [e3]
    have h5 : (1 + n) * g * (2 * u - D * g * m) ≤ 2011 / 1000 * (2 * u) := by
      have h6 : 0 ≤ (1 + n) * g * (D * g * m) := mul_nonneg (mul_nonneg (by linarith) h.g0.le) (mul_nonneg h.h1.1.le m0)
      have h7 : (1 + n) * g * (2 * u) ≤ 2011 / 1000 * 1 * (2 * u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [h.n2]) h.g1.le h.g0.le (by norm_num)) (by linarith [h.u0])
      linarith
    have h8 := mul_pos (show 0 < x by linarith [h.x0]) h.u0
    linarith [h.hx, h.h1.2.1, h.B0]
  have z3 : n * (n - 1) ≤ 54 / 100 * D := by
    rcases le_or_gt n 1 with h1 | h1
    · have := mul_nonneg n0.le (sub_nonneg.2 h1)
      linarith [h.D0]
    · have := mul_le_mul h.n2 h.n_sub (by linarith) (by norm_num)
      linarith [h.h1.2.2, h.D0]
  have z4 : 81 / 100 * B ≤ n ^ 2 * B := by
    refine mul_le_mul_of_nonneg_right ?_ h.B0.le
    nlinarith only [n9]
  have z5 := mul_le_mul_of_nonneg_left (show 77 / 100 - 902 / 100 * B ≤ n * (1 + n) * g * m + (x - (1 + n) * g) * (1 + u)
      + (1 + g) * u * (B + (n + D) * (1 - n)) * v + 49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2 by
        linarith [h.last0]) h.D0.le
  have z6 := mul_le_mul_of_nonneg_right h.D1 h.B0.le
  unfold S
  linarith [h.D0, h.B0]

/-- 2c. -/
theorem posC (h : Small n D g x B u v) (n9 : 9 / 10 < n) (a2 : (1 + x) * g ≤ x * (1 + n)) : 0 < S n D g x B u v := by
  have n0 : 0 < n := by linarith
  have c0 : 0 < n + B := by linarith [h.B0]
  have F := h.first2 a2
  have e2 : (n + B) * ((1 - B) / (n + B)) = 1 - B := mul_div_cancel₀ _ c0.ne'
  have m0 : 0 ≤ (1 - B) / (n + B) := div_nonneg (by linarith [h.B1]) c0.le
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - B) / (n + B) := ⟨_, rfl⟩
  rw [← hm] at e2 F m0
  obtain ⟨d, hd⟩ : ∃ d, d = D * g := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ h.h1.1
  have d1 : d ≤ 1 / 50 := hd ▸ h.h1.2.1
  have hx := h.hx
  rw [← hd] at F hx
  have eu : u = B + m * (B + d) := by
    refine mul_left_cancel₀ c0.ne' ?_
    rw [hd]
    linear_combination h.uB - (B + D * g) * e2
  have em : 1 - u = x * m := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination h.uk - x * e2
  have m1 : m ≤ 10 / 9 * (1 - B) := by
    have := mul_le_mul_of_nonneg_right (show 9 / 10 ≤ n + B by linarith [h.B0]) m0
    linarith
  have m2 : 1 - B ≤ (1 + n) * m := by
    have := mul_nonneg m0 (show 0 ≤ 1 - B by linarith [h.B1])
    linarith
  have u0 := h.u0
  have u1 := h.u1
  have B0 := h.B0
  have B1 := h.B1
  have g0 := h.g0
  have g1 := h.g1
  have v0 := h.v0
  have hv := h.hv
  have k0 : 0 ≤ (1 - B) * B := mul_nonneg (by linarith) B0.le
  -- the seven terms
  have t1 : d * (-(103 / 100) + 99 / 100 * u) ≤ n * (1 + n) * (1 - n) := by
    rcases le_or_gt n 1 with h1 | h1
    · have h2 : 0 ≤ n * (1 + n) * (1 - n) := mul_nonneg (by positivity) (by linarith)
      have := mul_nonneg d0.le (show 0 ≤ 103 / 100 - 99 / 100 * u by linarith)
      linarith
    · have h2 := mul_le_mul_of_nonneg_left h.top n0.le
      have h3 : 99 / 100 ≤ n * ((1 + x) * v) := by
        have h4 : 99 / 100 ≤ (1 + x) * v := by
          have h5 := mul_le_mul_of_nonneg_left d1 v0.le
          have h6 : v ≤ 1 / 2 := by
            have := mul_le_mul_of_nonneg_left h1.le v0.le
            linarith
          have : (1 + x) * v = v * (1 + n) - v * d := by rw [hx]; ring
          rw [this, hv]; linarith
        have := mul_le_mul_of_nonneg_right h1.le (show 0 ≤ (1 + x) * v by linarith)
        linarith
      have h4 : 99 / 100 * (u * d) ≤ n * ((1 + x) * v) * (u * D) := by
        refine mul_le_mul h3 (mul_le_mul_of_nonneg_left ?_ u0.le) (by positivity) (by linarith)
        rw [hd]; exact h.h1.2.2
      have h5 : n ^ 2 * d ≤ 103 / 100 * d := by
        refine mul_le_mul_of_nonneg_right ?_ d0.le
        have := mul_le_mul h.n2 h.n2 n0.le (by norm_num)
        linarith
      rw [hd] at h4 h5 ⊢
      linarith
  have t2 : 45 * ((1 - B) * B) * d ≤ n * (1 + n) * m * B := by
    have h2 : 9 / 10 * ((1 - B) * B) ≤ n * (((1 + n) * m) * B) :=
      mul_le_mul n9.le (mul_le_mul_of_nonneg_right m2 B0.le) k0 n0.le
    have h3 := mul_le_mul_of_nonneg_left d1 k0
    linarith
  have t3 : 19 / 10 * (1 - u) ≤ n * (1 + n) * m := by
    rw [em]
    have h2 : x * m ≤ n * m := mul_le_mul_of_nonneg_right (by linarith) m0
    have h3 := mul_le_mul (show 19 / 10 ≤ 1 + n by linarith) h2 (mul_nonneg (by linarith [h.x0]) m0) (by linarith)
    linarith
  have t4 : 47 / 100 * (9 / 10 + B) ≤ n * (n + B) * v := by
    have h2 : 47 / 100 ≤ n * v := by linarith [h.v2 n9]
    have h3 := mul_le_mul h2 (show 9 / 10 + B ≤ n + B by linarith) (by linarith) (by linarith)
    linarith
  have t5 : -(103 / 100) * (1 + u) * g ≤ (x - (1 + n) * g) * (1 + u) := by
    have h2 : g * ((1 + x) * v) ≤ x := by
      have h3 := mul_le_mul_of_nonneg_right a2 v0.le
      have : x * (1 + n) * v = x * (v * (1 + n)) := by ring
      rw [this, hv] at h3
      linarith
    have h4 : -(103 / 100) * g ≤ x - (1 + n) * g := by
      have h5 : (1 + x) * v = 1 - v * d := by rw [hx]; linear_combination hv
      rw [h5] at h2
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul (h.v2 n9) d1 d0.le (by norm_num)) g0.le
      have h7 := mul_le_mul_of_nonneg_left h.n2 g0.le
      linarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + u by linarith)
    linarith
  have t6 : (99 / 100 * (B * u) - 14 / 1000) * g ≤ (1 + g) * u * (B + (n + D) * (1 - n)) * v := by
    have w0 : 0 ≤ (1 + g) * u * v := by positivity
    have h2 := mul_le_mul_of_nonneg_left h.Z w0
    have w1 : (1 + g) * u * v ≤ 2 * 1 * (527 / 1000) :=
      mul_le_mul (mul_le_mul (by linarith) u1.le u0.le (by norm_num)) (h.v2 n9) v0.le (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right w1 g0.le
    have h4 : 2 * g * (u * B) * (497 / 1000) ≤ (1 + g) * (u * B) * v :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h.v1 (by norm_num) (by positivity)
    have : 0 ≤ g * (u * B) := by positivity
    linarith
  have t7 : 2 / 5 * u ^ 2 * g ≤ 49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2 := by
    have x8 : 88 / 100 ≤ x := by linarith
    have h2 : 88 / 100 * 1 ≤ x * ((1 + (n + D)) * v) := by
      refine mul_le_mul x8 ?_ (by norm_num) (by linarith)
      have := mul_pos h.D0 v0
      linarith
    have h3 := mul_le_mul h2 h.v1 (by norm_num) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
    have h5 := mul_le_mul_of_nonneg_left g1.le (sq_nonneg u)
    have h6 := sq_nonneg u
    linarith
  -- (116)
  have sum : d * (24 / 100 - 194 / 100 * u + 47 / 100 * B + 99 / 100 * (B * u) + 2 / 5 * u ^ 2 + 45 * ((1 - B) * B))
      ≤ S n D g x B u v := by
    have s3 := mul_le_mul_of_nonneg_right t3 d0.le
    have s4 := mul_le_mul_of_nonneg_right t4 d0.le
    have s5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t5 t6) t7) h.D0.le
    have e5 : D * (-(103 / 100) * (1 + u) * g + (99 / 100 * (B * u) - 14 / 1000) * g + 2 / 5 * u ^ 2 * g)
        = d * (-(103 / 100) * (1 + u) + (99 / 100 * (B * u) - 14 / 1000) + 2 / 5 * u ^ 2) := by rw [hd]; ring
    rw [e5] at s5
    unfold S
    linarith
  refine (mul_pos d0 ?_).trans_le sum
  have del : u - B ≤ 112 / 100 * ((1 - B) * B) + 23 / 1000 := by
    have h2 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ B + d by linarith)
    have h3 := mul_nonneg B0.le d0.le
    linarith
  have uB := h.uB0
  have p1 : (47 / 100 + 99 / 100 * u) * (u - B) ≤ 146 / 100 * (112 / 100 * ((1 - B) * B) + 23 / 1000) :=
    mul_le_mul (by linarith) del (by linarith) (by norm_num)
  have p2 : u * (1 - u) ≤ 212 / 100 * ((1 - B) * B) + 23 / 1000 := by
    have h2 : u * (1 - u) ≤ u * (1 - B) := mul_le_mul_of_nonneg_left (by linarith) u0.le
    have h3 := mul_le_mul_of_nonneg_right del (show 0 ≤ 1 - B by linarith)
    have h4 := mul_nonneg k0 B0.le
    linarith
  linarith

theorem pos (h : Small n D g x B u v) : 0 < S n D g x B u v := by
  rcases le_or_gt n (9 / 10) with h1 | h1
  · exact h.posA h1
  · exact h.alt.elim (h.posB h1) (h.posC h1)

end Small

/-- (6) bounds `t` from below, for a point of the first kind. -/
theorem BranchI.low {n D g x B t : ℝ} (h : BranchI n D g x B t) :
    ((1 + x) * B + D * g) * D ≤ (1 + n) * (n + B) * t := by
  have n0 := h.n0
  have x0 := h.x0
  have D0 := h.D0
  have J0 : 0 < (1 + x) * B + D * g := by
    have := mul_pos D0 h.g0
    have := mul_pos (show 0 < 1 + x by linarith) h.B0
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = x * n + (1 + x) * t := ⟨_, rfl⟩
  have Tt := mul_pos (show 0 < 1 + x by linarith) h.t0
  have xn0 := mul_pos x0 n0
  have w0 : 0 < w := by linarith
  have h1 := h.six
  rw [← hw] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 n0.le
  have h3 : n * (x + w) ≤ (1 + n) * w := by linarith
  have c0 : 0 ≤ (n + B) * n * t := mul_nonneg (mul_nonneg (by linarith [h.B0]) n0.le) h.t0.le
  have h4 := mul_le_mul_of_nonneg_right h3 c0
  have h5 : 0 ≤ n * ((x + w) * (D * t ^ 2)) := by positivity
  refine le_of_mul_le_mul_left (a := n * w) ?_ (mul_pos n0 w0)
  linarith

/-- (c1) at `r = 0` makes the value (112) negative. -/
theorem S_neg {n D g x B t : ℝ} (h : BranchI n D g x B t) (n1 : 1 / 10 < n) (D1 : D ≤ 1 / 50) :
    ∃ u v, Small n D g x B u v ∧ Small.S n D g x B u v < 0 := by
  have n0 := h.n0
  have x0 := h.x0
  have D0 := h.D0
  have g0 := h.g0
  have B0 := h.B0
  have t0 := h.t0
  have g1 := h.toBase.g1
  have H0 : 0 < 1 + n := by linarith
  have c0 : 0 < n + B := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = ((1 + x) * B + D * g) / (n + B) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / (1 + n) := ⟨_, rfl⟩
  have eu : (n + B) * u = (1 + x) * B + D * g := by rw [hu]; exact mul_div_cancel₀ _ c0.ne'
  have ev : v * (1 + n) = 1 := by rw [hv]; exact one_div_mul_cancel H0.ne'
  have v0 : 0 < v := by rw [hv]; exact one_div_pos.2 H0
  -- `t ≥ t0 = D u v`
  have low : D * u * v ≤ t := by
    have h1 := h.low
    rw [← eu] at h1
    have h2 : D * u ≤ (1 + n) * t := le_of_mul_le_mul_left (by linarith) c0
    have h3 := mul_le_mul_of_nonneg_left h2 v0.le
    have e : v * ((1 + n) * t) = v * (1 + n) * t := by ring
    rw [e, ev] at h3
    linarith
  have sm : Small n D g x B u v := by
    refine ⟨n1, D0, D1, g0, g1, h.hx, B0, h.B1, eu, ev, ?_, h.alt⟩
    have h1 := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + x by linarith)
    have h2 := h.W1
    rw [h.hx] at h1 h2 ⊢
    linarith
  refine ⟨u, v, sm, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = D * u * v := ⟨_, rfl⟩
  rw [← hs] at low
  have s0 : 0 < s := by rw [hs]; exact mul_pos (mul_pos D0 sm.u0) v0
  have c1 := h.c1
  unfold C1 at c1
  have Dg : 0 < D + D * g := by have := mul_pos D0 g0; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + (n + D)) * x / (D + D * g) := ⟨_, rfl⟩
  have eA : A * (D + D * g) = (1 + (n + D)) * x := by rw [hA]; exact div_mul_cancel₀ _ Dg.ne'
  have A2 : 2 * (1 + (n + D)) ≤ A := by
    rw [hA, le_div_iff₀ Dg]
    have h1 : D + D * g ≤ 1 / 25 := by linarith [sm.h1.2.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (1 + (n + D)) by linarith)
    have h3 := mul_le_mul_of_nonneg_left sm.x0.le (show 0 ≤ 1 + (n + D) by linarith)
    linarith
  rw [← hA] at c1
  have n2 := sm.n2
  have t1 : t < 1 := by
    have := mul_pos (show 0 < x by linarith) t0
    have := mul_pos x0 n0
    linarith [h.W1]
  -- the cost at `t`
  have h1 : A * D + A * (1 + n) * t + t * (B + (n + D) * (1 - n)) + (1 + A - (n + D)) * t ^ 2 < (n + B) * n := by
    refine lt_of_mul_lt_mul_left (a := 1 - t) ?_ (by linarith)
    have h2 : 0 ≤ (A - (n + D)) * (t * (t * (n + t))) :=
      mul_nonneg (by linarith) (mul_nonneg t0.le (mul_nonneg t0.le (by linarith)))
    linarith
  -- and at `s`
  have co : 0 ≤ A * (1 + n) + (B + (n + D) * (1 - n)) := by
    have h2 := mul_le_mul_of_nonneg_right A2 H0.le
    have h3 := mul_nonneg D0.le n0.le
    linarith [mul_pos n0 n0]
  have h2 : A * D + A * (1 + n) * s + s * (B + (n + D) * (1 - n)) + 49 / 50 * A * s ^ 2 < (n + B) * n := by
    refine lt_of_le_of_lt ?_ h1
    have h3 := mul_nonneg co (sub_nonneg.2 low)
    have h4 : 49 / 50 * A * s ^ 2 ≤ (1 + A - (n + D)) * t ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ s0.le low 2) (by positivity) (by linarith)
    linarith
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < 1 + g by linarith)
  have e1 : (A * D + A * (1 + n) * s + s * (B + (n + D) * (1 - n)) + 49 / 50 * A * s ^ 2) * (1 + g)
      = (A * (D + D * g)) * (1 + u * (v * (1 + n)) + 49 / 50 * D * u ^ 2 * v ^ 2)
        + D * ((1 + g) * u * (B + (n + D) * (1 - n)) * v) := by rw [hs]; ring
  rw [e1, eA, ev] at h3
  unfold Small.S
  have e2 : (1 + (n + D)) * x = n * (1 + n) + D * (x - (1 + n) * g) := by rw [h.hx]; ring
  have e3 : (1 + (n + D)) * x * (1 + u * 1 + 49 / 50 * D * u ^ 2 * v ^ 2)
      = (n * (1 + n) + D * (x - (1 + n) * g)) * (1 + u) + D * (49 / 50 * ((1 + (n + D)) * x) * u ^ 2 * v ^ 2) := by
    rw [← e2]; ring
  rw [e3] at h3
  linarith

/-- **No point of either kind has `D ≤ 1/50` and `n > 1/10`.** -/
theorem smallD {n D g x B t : ℝ} (h : BranchI n D g x B t ∨ BranchII n D g x B t) (n1 : 1 / 10 < n) : 1 / 50 < D := by
  by_contra hD
  rw [not_lt] at hD
  rcases h with h | h
  · obtain ⟨u, v, sm, neg⟩ := S_neg h n1 hD
    linarith [sm.pos]
  · have g1 := h.toBase.g1
    have D0 := h.D0
    have h1 := h.Ab
    have h2 := mul_lt_mul_of_pos_left g1 D0
    have b0 : 0 < n + D := by linarith
    have h3 := mul_le_mul_of_nonneg_left (show D + D * g ≤ 1 / 25 by linarith) b0.le
    have h4 := mul_le_mul_of_nonneg_left (show 2 / 25 ≤ x by linarith [h.hx]) (show 0 ≤ 1 + (n + D) by linarith)
    linarith

/-! ## Instances of the hypotheses -/

/-- The hypotheses of `slope_nonpos`, and with them those of `polyQ`. -/
example : (1 / 2 : ℝ) * (1 / 2 + 1) ≤ 1 ∧ (1 / 10 : ℝ) = 1 / 2 - 1 * (2 / 5) ∧
    (1 + (1 / 2 + 1)) * (1 / 10 : ℝ) ≤ (1 / 2 + 1 / 10) * (1 / 2) * (1 + 2 / 5) ∧
    (1 + 1 / 10) * (1 / 10 * (1 / 2) - (1 / 2 + 1 / 10) * (2 / 5) * (1 / 2 + 1))
      + 1 / 10 * (1 / 10 * (1 + 1 / 2) * (1 / 2 + 1) - 1 / 2 * (1 - 1 / 2 * (1 / 2 + 1))) < (0 : ℝ) := by
  norm_num

/-- The hypotheses of `cn_of_c1` and of `C1_lower` (with `r = s = 0`). -/
example : (1 / 2 + 1) * (1 / 5 : ℝ) < 1 / 2 ∧ (1 + (1 / 2 + 1)) * (1 / 10 : ℝ) < (1 / 2 + 1) * (1 + 1 * (2 / 5)) ∧
    0 < C1 (1 / 2) 1 (2 / 5) (1 / 10) (1 / 2) (1 / 5) 0 := by
  norm_num [C1]

/-- The hypotheses of `C1_slide` (with `r = 0`, `s = t`). -/
example : (1 / 2 + 1 / 10) * (1 / 10 + 1 / 10 * (1 / 2) : ℝ) ≤ (1 + (1 / 2 + 1 / 10)) * (9 / 20) ∧
    0 < C1 (1 / 2) (1 / 10) (1 / 2) (9 / 20) (9 / 10) (1 / 100) 0 := by
  norm_num [C1]

/-- The hypotheses of `P12_down` (with `Y = Y'`). -/
example : (1 + (1 / 2 + 1 / 10)) * (9 / 20 : ℝ) ≤ (1 / 2 + 9 / 10) * (1 / 2) * (1 + 1 / 2) ∧
    0 ≤ P12 (1 / 2) (1 / 10) (1 / 2) (9 / 20) (9 / 10) (1 / 10) := by
  refine ⟨by norm_num, (P12_first (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (Or.inl (by norm_num))⟩

example : Small (1 / 2) (1 / 100) (1 / 2) (99 / 200) (1 / 2) (301 / 400) (2 / 3) := by
  constructor <;> norm_num

end WallEnd

end MinimalityExtra.PentagonalBipyramid.SmallY
