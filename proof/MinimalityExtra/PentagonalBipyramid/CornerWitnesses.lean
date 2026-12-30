module

public import MinimalityExtra.PentagonalBipyramid.Corner

@[expose] public section

/-!
# The corner case: two explicit witnesses

`Nums.Squeezed` and `Nums.Beyond` ask for existential letters. Here both get an explicit point, on the boundary of the set of admissible
letters, and the strict point is found by continuity. So each region is described by explicit inequalities in the shape.
-/

open Finset MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open scoped RealInnerProductSpace Topology

namespace MinimalityExtra.PentagonalBipyramid

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

/-- The limit point of `Nums.Squeezed`: `y = s1 / R`, `t = (c + k - 1) / J / (1 - m / b)`, `Z = m / b * t`. Two inequalities:
`0 < A = H - (s0 - s1) R / s1`, and the main row. -/
def Nums.SqueezeWindow (N : Nums) : Prop :=
  0 < N.H - (N.s0 - N.s1) * ((N.f - N.d * N.s1) / (1 - N.i)) / N.s1 ∧
    (N.H - (N.s0 - N.s1) * ((N.f - N.d * N.s1) / (1 - N.i)) / N.s1) *
        ((N.f - N.d * N.s1) / (1 - N.i) * N.s0 / N.s1 + N.s0 * ((N.c + N.k - 1) / N.J / (1 - N.m / N.b)) - N.m / N.b * ((N.c + N.k - 1) / N.J / (1 - N.m / N.b))) <
      (1 + N.d - N.f) / N.i * (N.H - (N.s0 - N.s1) * ((N.f - N.d * N.s1) / (1 - N.i)) / N.s1 + N.s1 * ((N.c + N.k - 1) / N.J / (1 - N.m / N.b)) -
        N.m / N.b * ((N.c + N.k - 1) / N.J / (1 - N.m / N.b)))

/-- The main row of `Nums.Beyond` at the point where the far wall of the face `126` meets the wall `(1 - c - k) X + J Z = J`. -/
def Nums.FarRow (N : Nums) : Prop :=
  let M := (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d)
  let q := (N.c + N.k - 1) / N.J
  let X := (N.b + N.a - N.m - M) / (N.b * (-M - q))
  ((1 + N.m) / N.b - N.s1) * ((N.a - 1 - N.m) / N.b + (1 - N.J - N.k) / N.c) < (X + (1 + q * X) - (1 + N.m) / N.b) * (N.s1 - (1 - N.J - N.k) / N.c)

theorem eventually_lt_right {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h : f 0 < g 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), f e < g e :=
  (hf.eventually_lt hg h).filter_mono nhdsWithin_le_nhds

/-- `a - 1 > m - b s1 > 0`. -/
theorem Nums.Label.a_big {N : Nums} (L : N.Label) (A4 : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m)) : N.m - N.b * N.s1 < N.a - 1 := by
  refine lt_of_mul_lt_mul_left (a := N.c) ?_ L.c0.le
  linarith [mul_pos L.b0 (sub_pos.2 L.R1)]

/-- `m < b`: for `b ≤ m` the hypotheses give `d (J + c + k - 1) < c (1 - i)`, and then `1 < H`. -/
theorem Nums.Label.m_lt_b {N : Nums} (L : N.Label) (A4 : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m)) (K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1))
    (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (ck : 1 ≤ N.c + N.k) (H0 : 0 < N.H) : N.m < N.b := by
  by_contra! mb
  have s01 := L.s0_lt_one H0 ck
  have cd : N.d * (N.J + N.c + N.k - 1) < N.c * (1 - N.i) := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ L.b0.le
    linarith [mul_lt_mul_of_pos_left A4 L.d0, mul_lt_mul_of_pos_left (sub_pos.1 K) L.c0, mul_le_mul_of_nonneg_left mb (mul_pos L.c0 L.d0).le]
  have h : 0 < N.J * (1 - N.H) := by
    linarith [L.R1, L.e1, mul_lt_mul_of_pos_left L.s01 L.c0]
  have e : N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - N.c * (1 - N.i)) = N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) := by
    linear_combination -N.J * L.e2 - (1 - N.i) * L.e1
  have neg : N.J * N.d - N.c * (1 - N.i) < 0 := by
    linarith [mul_nonneg L.d0.le (sub_nonneg.2 ck)]
  linarith [mul_neg_of_pos_of_neg (sub_pos.2 s01) neg]

/-- `u < s1 / R`. -/
theorem u_lt_limit {N : Nums} (L : N.Label) {G R : ℝ} (A4 : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m))
    (hG : G * (N.b * N.f - N.d * N.m) = N.K) (hR : (1 - N.i) * R = N.f - N.d * N.s1) (R1 : 1 < R) : (N.m * G + 1 - N.a) / N.b < N.s1 / R := by
  have big := L.a_big A4
  have mb := L.mb
  have l := sub_pos.2 L.L0
  rw [div_lt_div_iff₀ L.b0 (by linarith)]
  refine lt_of_mul_lt_mul_right (a := N.b * N.f - N.d * N.m) ?_ l.le
  have h1 : N.m - N.b * N.s1 < (N.a - 1) * R := by
    refine big.trans_le ?_
    exact le_mul_of_one_le_right (by linarith) R1.le
  have h2 := mul_pos (mul_pos L.b0 L.f0) (sub_pos.2 h1)
  unfold Nums.K at hG
  linear_combination h2 + (N.m * R) * hG + (N.m * N.b) * hR

/-- `v < M s1 / R`. -/
theorem v_lt_limit {N : Nums} (L : N.Label) {M R : ℝ} (M0 : M ≤ 0) (am : N.m < N.a) (bs : N.b * N.s1 < 1) (R1 : 1 < R) :
    (M + N.m - N.a) / N.b < M * (N.s1 / R) := by
  have R0 : 0 < R := by linarith
  have e : M * (N.s1 / R) * N.b = M * (N.b * N.s1) / R := by ring
  rw [div_lt_iff₀ L.b0, e, lt_div_iff₀ R0]
  have h1 := mul_nonneg (neg_nonneg.2 M0) (show 0 ≤ R - N.b * N.s1 by linarith)
  have h2 := mul_pos (sub_pos.2 am) R0
  linarith

/-- The row `y + s0 - H y < 1` for every `y ≤ s1`. -/
theorem row_height {N : Nums} (L : N.Label) {y : ℝ} (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (bs : N.b * N.s1 < 1) (s01 : N.s0 < 1)
    (y0 : 0 ≤ y) (ys : y ≤ N.s1) : y + (N.s0 - N.H * y) < 1 := by
  have s0' := sub_pos.2 s01
  have h : 1 - N.H ≤ (1 - N.s0) * N.d := by
    refine le_of_mul_le_mul_left ?_ L.J0
    have e : N.J * (1 - N.H) - (1 - N.s0) * (N.J * N.d - N.c * (1 - N.i)) = N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) := by
      linear_combination -N.J * L.e2 - (1 - N.i) * L.e1
    linarith [mul_nonneg s0'.le (mul_nonneg L.c0.le (sub_pos.2 L.i1).le)]
  have yd : y * N.d < 1 := by
    have h1 : N.d * N.s1 < N.i * N.b * N.s1 := mul_lt_mul_of_pos_right L.di L.s10
    have h2 : N.i * (N.b * N.s1) < N.i * 1 := mul_lt_mul_of_pos_left bs L.i0
    linarith [mul_le_mul_of_nonneg_right ys L.d0.le, L.i1]
  have h1 := mul_le_mul_of_nonneg_left h y0
  have h2 := mul_lt_mul_of_pos_left yd s0'
  linarith

/-- **The first witness.** -/
theorem squeezed_of_witness {N : Nums} (L : N.Label) (F : N.LowFCorner) (up : N.b * N.s0 < N.m) (W : N.SqueezeWindow) : N.Squeezed := by
  obtain ⟨⟨_, _, _, A4⟩, K, _, fd, _, _, _, _, bs, H0, ⟨ck, _, _⟩, P⟩ := F
  obtain ⟨A0, main⟩ := W
  have mb := L.m_lt_b A4 K fd ck.le H0
  have b0 := L.b0
  have c0 := L.c0
  have J0 := L.J0
  have j0 := sub_pos.2 L.i1
  have ck0 := sub_pos.2 ck
  have l := sub_pos.2 L.L0
  have di := sub_pos.2 L.di
  obtain ⟨R, hR⟩ : ∃ R, R = (N.f - N.d * N.s1) / (1 - N.i) := ⟨_, rfl⟩
  rw [← hR] at A0 main
  have eR : (1 - N.i) * R = N.f - N.d * N.s1 := by rw [hR]; exact mul_div_cancel₀ _ j0.ne'
  have eR' := L.R_eq eR
  have R1 : 1 < R := by
    refine lt_of_mul_lt_mul_left (a := 1 - N.J) ?_ (sub_pos.2 L.J1).le
    linarith [L.R1]
  have R0 : 0 < R := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.K := ⟨_, div_mul_cancel₀ _ l.ne'⟩
  obtain ⟨M, hM⟩ : ∃ M, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ di.ne'⟩
  have M0 : M ≤ 0 := nonpos_of_mul_nonpos_left (hM ▸ P) di
  have big := L.a_big A4
  have am : N.m < N.a := by linarith [L.mb, mul_le_mul_of_nonneg_left mb.le L.s10.le, mul_lt_mul_of_pos_right bs L.s10, L.s11]
  have s01 : N.s0 < 1 := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    linarith
  have mb1 : N.m / N.b < 1 := (div_lt_one b0).2 mb
  have m1 : 0 < 1 - N.m / N.b := sub_pos.2 mb1
  obtain ⟨t0, ht0⟩ : ∃ t, t = (N.c + N.k - 1) / N.J / (1 - N.m / N.b) := ⟨_, rfl⟩
  rw [← ht0] at main
  have t00 : 0 < t0 := by rw [ht0]; exact div_pos (div_pos ck0 J0) m1
  have et : t0 * (N.J * (N.b - N.m)) = N.b * (N.c + N.k - 1) := by
    have : N.b - N.m ≠ 0 := (sub_pos.2 mb).ne'
    have := J0.ne'
    have := b0.ne'
    rw [ht0]; field_simp
  have c1 : (N.a - 1) * (N.c + N.k - 1) < N.J * (N.b - N.m) := by
    refine lt_of_mul_lt_mul_left (a := N.d) ?_ L.d0.le
    linarith [mul_pos ck0 K, mul_le_mul_of_nonneg_left fd b0.le, mul_pos J0 l]
  have c2 : (N.m - N.b * N.s0) * (N.c + N.k - 1) < N.H * (N.J * (N.b - N.m)) := by
    have := mul_pos (sub_pos.2 s01) (show 0 < N.b * (1 - N.k) - N.c * N.m by
      have : N.c * (N.a - 1) < N.b * N.J := by
        have cd := J_cd L fd
        refine lt_of_mul_lt_mul_right (a := N.d) ?_ L.d0.le
        linarith [mul_lt_mul_of_pos_left (sub_pos.1 K) c0, mul_lt_mul_of_pos_left cd b0]
      linarith)
    linarith [congrArg ((N.b - N.m) * ·) L.e1]
  have rowZ : 0 < N.H + N.s0 * t0 - N.m / N.b * t0 := by
    have e : (N.H + N.s0 * t0 - N.m / N.b * t0) * (N.J * (N.b - N.m)) = N.H * (N.J * (N.b - N.m)) - (N.m - N.b * N.s0) * (N.c + N.k - 1) := by
      have : N.m / N.b * N.b = N.m := div_mul_cancel₀ _ b0.ne'
      linear_combination (N.s0 - N.m / N.b) * et - (N.c + N.k - 1) * this
    exact pos_of_mul_pos_left (e ▸ sub_pos.2 c2) (mul_pos J0 (sub_pos.2 mb)).le
  have rowG : 0 < 1 + (N.m * G + 1 - N.a) / N.b * t0 - G * (N.m / N.b * t0) := by
    have e : (1 + (N.m * G + 1 - N.a) / N.b * t0 - G * (N.m / N.b * t0)) * (N.J * (N.b - N.m)) = N.J * (N.b - N.m) - (N.a - 1) * (N.c + N.k - 1) := by
      have := b0.ne'
      field_simp
      linear_combination (1 - N.a) * et
    exact pos_of_mul_pos_left (e ▸ sub_pos.2 c1) (mul_pos J0 (sub_pos.2 mb)).le
  have rowM : M + (M + N.m - N.a) / N.b * t0 - N.m / N.b * t0 < 0 := by
    have e : M + (M + N.m - N.a) / N.b * t0 - N.m / N.b * t0 = M - (N.a - M) * t0 / N.b := by ring
    rw [e]
    have : 0 < (N.a - M) * t0 / N.b := div_pos (mul_pos (by linarith [L.a0]) t00) b0
    linarith
  have u := u_lt_limit L A4 hG eR R1
  have v := v_lt_limit L M0 am bs R1
  have y00 : 0 < N.s1 / R := div_pos L.s10 R0
  have y0s : N.s1 / R < N.s1 := div_lt_self L.s10 R1
  have ys : N.s1 / R * R = N.s1 := div_mul_cancel₀ _ R0.ne'
  have yb : N.s1 / R * N.b < 1 := by linarith [mul_lt_mul_of_pos_right y0s b0]
  have yH := row_height L fd bs s01 y00.le y0s.le
  have eA : N.H - (N.s0 - N.s1) / (N.s1 / R) = N.H - (N.s0 - N.s1) * R / N.s1 := by rw [div_div_eq_mul_div]
  have eR2 : R + (N.s0 - N.s1) / (N.s1 / R) = R * N.s0 / N.s1 := by
    have := L.s10.ne'
    have := R0.ne'
    field_simp; ring
  obtain ⟨C, hC⟩ : ∃ C, C = 2 / (1 - N.m / N.b) := ⟨_, rfl⟩
  have eC : (1 - N.m / N.b) * C = 2 := by rw [hC]; exact mul_div_cancel₀ _ m1.ne'
  have eβ : (1 - N.m / N.b) * t0 = (N.c + N.k - 1) / N.J := by rw [ht0]; exact mul_div_cancel₀ _ m1.ne'
  have eβ' : (1 - N.c - N.k) / N.J = -((N.c + N.k - 1) / N.J) := by ring
  obtain ⟨n, hn⟩ : ∃ n, n * N.i = 1 + N.d - N.f := ⟨_, div_mul_cancel₀ _ L.i0.ne'⟩
  have en : n = (1 + N.d - N.f) / N.i := by rw [← hn, mul_div_cancel_right₀ _ L.i0.ne']
  rw [← en] at main
  -- the curve `y = s1 / R - e`, `t = t0 + C e`, `Z = m / b t + e`
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun e => N.s1 / R - e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun e => t0 + C * e := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun e => N.m / N.b * t e + e := ⟨_, rfl⟩
  have y_0 : y 0 = N.s1 / R := by simp [hy]
  have t_0 : t 0 = t0 := by simp [ht]
  have Z_0 : Z 0 = N.m / N.b * t0 := by simp [hZ, t_0]
  have cy : ContinuousAt y 0 := by rw [hy]; fun_prop
  have ct : ContinuousAt t 0 := by rw [ht]; fun_prop
  have cZ : ContinuousAt Z 0 := by rw [hZ]; fun_prop
  have cA : ContinuousAt (fun e => N.H - (N.s0 - N.s1) / y e) 0 := continuousAt_const.sub (continuousAt_const.div cy (by rw [y_0]; exact y00.ne'))
  have cAR : ContinuousAt (fun e => R + (N.s0 - N.s1) / y e) 0 := continuousAt_const.add (continuousAt_const.div cy (by rw [y_0]; exact y00.ne'))
  have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < y e := eventually_lt_right continuousAt_const cy (by rw [y_0]; exact y00)
  have e2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), y e * N.b < 1 := eventually_lt_right (by fun_prop) continuousAt_const (by rw [y_0]; exact yb)
  have e3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), (N.m * G + 1 - N.a) / N.b - y e < G * (N.s1 - R * y e) :=
    eventually_lt_right (by fun_prop) (by fun_prop) (by rw [y_0, mul_comm R, ys, sub_self, mul_zero]; linarith)
  have e4 : ∀ᶠ e in 𝓝[>] (0 : ℝ), (M + N.m - N.a) / N.b - M * y e < N.s1 - R * y e :=
    eventually_lt_right (by fun_prop) (by fun_prop) (by rw [y_0, mul_comm R, ys, sub_self]; linarith)
  have e5 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < N.H - (N.s0 - N.s1) / y e := eventually_lt_right continuousAt_const cA (by rw [y_0, eA]; exact A0)
  have e6 : ∀ᶠ e in 𝓝[>] (0 : ℝ), y e + (N.s0 - N.H * y e) < 1 := eventually_lt_right (by fun_prop) continuousAt_const (by rw [y_0]; exact yH)
  have e7 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < Z e := eventually_lt_right continuousAt_const cZ (by rw [Z_0]; exact mul_pos (div_pos L.m0 b0) t00)
  have e8 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < N.H + N.s0 * t e - Z e := eventually_lt_right continuousAt_const (by fun_prop) (by rw [t_0, Z_0]; exact rowZ)
  have e9 : ∀ᶠ e in 𝓝[>] (0 : ℝ), -N.b < t e := eventually_lt_right continuousAt_const ct (by rw [t_0]; linarith)
  have e10 : ∀ᶠ e in 𝓝[>] (0 : ℝ), (N.H - (N.s0 - N.s1) / y e) * (R + (N.s0 - N.s1) / y e + N.s0 * t e - Z e) <
      n * (N.H - (N.s0 - N.s1) / y e + N.s1 * t e - Z e) :=
    eventually_lt_right (cA.mul ((cAR.add (by fun_prop)).sub cZ)) (continuousAt_const.mul ((cA.add (by fun_prop)).sub cZ)) (by rw [y_0, t_0, Z_0, eA, eR2]; exact main)
  have e11 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < 1 + (N.m * G + 1 - N.a) / N.b * t e - G * Z e :=
    eventually_lt_right continuousAt_const (by fun_prop) (by rw [t_0, Z_0]; exact rowG)
  have e12 : ∀ᶠ e in 𝓝[>] (0 : ℝ), M + (M + N.m - N.a) / N.b * t e - Z e < 0 :=
    eventually_lt_right (by fun_prop) continuousAt_const (by rw [t_0, Z_0]; exact rowM)
  have e0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩ :=
    (e0.and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and (e10.and (e11.and e12)))))))))))).exists
  have yR : y e * R < N.s1 := by
    have : y e * R = N.s1 - e * R := by simp only [hy]; rw [sub_mul, ys]
    linarith [mul_pos h0 R0]
  have tu : N.m / N.b * t e < Z e := by simp only [hZ]; linarith
  have tZ : Z e < (1 - N.c - N.k) / N.J + t e := by
    have : Z e - t e = -((N.c + N.k - 1) / N.J) - e := by
      simp only [hZ, ht]; linear_combination (-1 : ℝ) * eβ - e * eC
    rw [eβ']; linarith
  exact ⟨R, G, M, n, y e, t e, Z e, eR, hG, hM, up, h1, yR, h2, h3, h4, h5, h6, tu, h7, h8, h9, h10, Or.inl ⟨hn, h11, h12, tZ⟩⟩

/-- One shape lies in both regions of the witnesses (and in the class). -/
example : ∃ N : Nums, N.Label ∧ N.LowFCorner ∧ N.CornerLeft ∧ N.SqueezeWindow ∧ N.FarRow :=
  ⟨⟨77/32, 43/16, 67/32, 1/2, 15/16, 29/32, 11/16, 31/32, 1/16, 993/1156, 207/578, 129/398⟩, by constructor <;> norm_num, by norm_num [Nums.LowFCorner],
    by norm_num [Nums.CornerLeft], by norm_num [Nums.SqueezeWindow], by norm_num [Nums.FarRow]⟩

end MinimalityExtra.PentagonalBipyramid
