module

public import MinimalityExtra.PentagonalBipyramid.ProductInequality

/-!
# Normalized letters for the eight letter inequalities

The letters `a p U g l n e T Y Δ W N Λ lam β t₀`, all identities between them, the expressions of `E` and of `c0 = La / (J f)`
in them, the lower bound of `T` from `b s1 < m`, the lower bound of `x / H`, the fact `1 + m ≤ b`, and the inequality
`W (W + n) < (1 + a + t₀) Y (n - a U)`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.ProductBound

namespace Letters

variable (v : Letters)

noncomputable def a : ℝ := v.c * v.s / (v.J * v.H)
noncomputable def p : ℝ := 1 / (1 + v.a)
def U : ℝ := v.i * v.H
noncomputable def g : ℝ := v.U / v.p
noncomputable def l : ℝ := 1 - v.g
noncomputable def n : ℝ := v.M * v.s / v.J
noncomputable def e : ℝ := v.h / v.H
noncomputable def T : ℝ := v.m / v.x
noncomputable def Y : ℝ := v.U * v.T
noncomputable def Δ : ℝ := v.Y - v.f
noncomputable def W : ℝ := 1 + v.Δ
noncomputable def N : ℝ := v.Y + v.U
noncomputable def Λ : ℝ := v.Y / v.g
noncomputable def lam : ℝ := v.z * v.n / v.a
noncomputable def β : ℝ := (v.lam - 1) / v.s
/-- `v₀ / u₀` with `u₀ = e / a`. -/
noncomputable def t0 : ℝ := (v.a - v.e) / v.e

namespace Base

variable {v} (B : v.Base)
include B

theorem a_pos : 0 < v.a := div_pos (mul_pos B.c0 B.s0) (mul_pos B.J0 B.H0)
theorem a1_pos : 0 < 1 + v.a := by have := B.a_pos; linarith
theorem p_pos : 0 < v.p := div_pos one_pos B.a1_pos
theorem U_pos : 0 < v.U := mul_pos B.i0 B.H0
theorem g_pos : 0 < v.g := div_pos B.U_pos B.p_pos
theorem n_pos : 0 < v.n := div_pos (mul_pos B.M0 B.s0) B.J0
theorem e_pos : 0 < v.e := div_pos B.h0 B.H0
theorem T_pos : 0 < v.T := div_pos B.m0 B.x0
theorem Y_pos : 0 < v.Y := mul_pos B.U_pos B.T_pos
theorem N_pos : 0 < v.N := add_pos B.Y_pos B.U_pos
theorem Λ_pos : 0 < v.Λ := div_pos B.Y_pos B.g_pos

/-! ### Identities -/

/-- `1 - k = J H (1 + a)`. -/
theorem K_eq : 1 - v.k = v.J * v.H * (1 + v.a) := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  unfold Letters.a Letters.k; field_simp; ring

omit B in
theorem g_eq : v.g = v.U * (1 + v.a) := by
  unfold Letters.g Letters.p; rw [div_div_eq_mul_div, div_one]

theorem g_eq' : v.g = v.i * (1 - v.k) / v.J := by
  have J0 := B.J0.ne'
  rw [g_eq, B.K_eq]; unfold Letters.U; field_simp

theorem U_eq : v.U = v.p * v.g := by
  have := B.p_pos.ne'
  unfold Letters.g; field_simp

theorem aU : v.a * v.U = v.i * v.c * v.s / v.J := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  unfold Letters.a Letters.U; field_simp

theorem f_eq : v.f = v.n + v.l := by
  have J0 := B.J0.ne'
  have e : v.g = v.U + v.a * v.U := by rw [g_eq]; ring
  unfold Letters.l
  rw [e, B.aU]
  unfold Letters.n Letters.M Letters.U Letters.f; field_simp; ring

theorem ds_eq : v.d * v.s = v.n - v.a * v.U := by
  have J0 := B.J0.ne'
  rw [B.aU]; unfold Letters.n Letters.M; field_simp; ring

omit B in
theorem N_eq : v.N = v.W + v.d * v.s := by
  unfold Letters.N Letters.W Letters.Δ Letters.U Letters.f; ring

theorem N_aU : v.N + v.a * v.U = v.W + v.n := by
  rw [N_eq, B.ds_eq]; ring

omit B in
theorem N_eq_T : v.N = v.U * (v.T + 1) := by
  unfold Letters.N Letters.Y; ring

theorem La_eq : v.La / v.J = v.H * (v.n - v.a) / v.s := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  have s0 := B.s0.ne'
  unfold Letters.n Letters.a Letters.La; field_simp

theorem E2_eq : v.E2 / (v.J * v.H) = v.z * (v.n - v.a) / v.s - v.e * (1 + v.n) := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  have s0 := B.s0.ne'
  unfold Letters.n Letters.a Letters.e Letters.E2 Letters.La; field_simp; ring

theorem lam_eq : v.lam = v.H * v.z * v.M / v.c := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  have s0 := B.s0.ne'
  have c0 := B.c0.ne'
  unfold Letters.lam Letters.n Letters.a; field_simp

theorem β_eq : v.β = (v.H * v.z * v.M - v.c) / (v.c * v.s) := by
  have c0 := B.c0.ne'
  have s0 := B.s0.ne'
  unfold Letters.β; rw [B.lam_eq]; field_simp

theorem lam_s : v.z * v.n = v.a * (1 + v.s * v.β) := by
  have s0 := B.s0.ne'
  have a0 := B.a_pos.ne'
  unfold Letters.β Letters.lam; field_simp; ring

theorem h_eq : v.h = v.e * v.H := by
  have H0 := B.H0.ne'
  unfold Letters.e; field_simp

theorem H_e : v.H * (1 + v.e) = 1 := by
  have h := B.h_eq
  unfold Letters.h at h; linear_combination -h

/-- `u = e / a` gives `(1 + a) u H = u + h v`, in the form without `u`. -/
theorem t0_e : v.e * (1 + v.t0) = v.a := by
  have e0 := B.e_pos.ne'
  unfold Letters.t0; field_simp; ring

theorem h_t0 : v.h * (1 + v.a + v.t0) = v.a := by
  have h1 := B.t0_e
  have h2 := B.H_e
  rw [B.h_eq]; linear_combination v.H * h1 + v.a * h2

theorem ρ_eq : v.ρ = v.f / v.Y := by
  have i0 := B.i0.ne'
  have H0 := B.H0.ne'
  have m0 := B.m0.ne'
  have x0 := B.x0.ne'
  unfold Letters.ρ Letters.Y Letters.U Letters.T; field_simp

/-- The number `E` in the normalized letters. -/
theorem E_eq_norm (D0 : 0 < v.Δ) : v.E = v.s / (v.g * v.n) * (v.β + v.Δ / v.N) * (v.Y * v.W / v.Δ) := by
  have Y0 := B.Y_pos.ne'
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  have i0 := B.i0.ne'
  have M0 := B.M0.ne'
  have s0 := B.s0.ne'
  have x0 := B.x0.ne'
  have m0 := B.m0.ne'
  have D0' := D0.ne'
  have N0 := B.N_pos.ne'
  have a1 := B.a1_pos.ne'
  have mx : v.m + v.x ≠ 0 := (add_pos B.m0 B.x0).ne'
  have br1 : (1 - v.ρ) * v.m / (v.m + v.x) = v.Δ / v.N := by
    have q : v.m / (v.m + v.x) = v.Y / v.N := by
      rw [div_eq_div_iff mx N0]; rw [N_eq_T]; unfold Letters.Y Letters.T; field_simp
    rw [B.ρ_eq, mul_div_assoc, q]; unfold Letters.Δ; field_simp
  have br2 : v.f / v.ρ + 1 / (1 - v.ρ) = v.Y * v.W / v.Δ := by
    have f0 := B.f0.ne'
    have YD : v.Y - v.f ≠ 0 := D0'
    have q1 : 1 - v.f / v.Y = v.Δ / v.Y := by unfold Letters.Δ; field_simp
    rw [B.ρ_eq, q1]; unfold Letters.W; field_simp
    unfold Letters.Δ; ring
  have pre : v.J ^ 2 / ((1 - v.k) * v.i * v.M) = v.s / (v.g * v.n) := by
    rw [g_eq, B.K_eq]; unfold Letters.U Letters.n; field_simp
  unfold Letters.E
  rw [br1, br2, pre, B.β_eq]

theorem c0_eq : v.c0 = v.H * (v.n - v.a) / (v.s * v.f) := by
  have f0 := B.f0.ne'
  have J0 := B.J0.ne'
  have s0 := B.s0.ne'
  have h : v.c0 = v.La / v.J / v.f := by unfold Letters.c0; rw [div_div]
  rw [h, B.La_eq]; field_simp

/-! ### Ranges -/

/-- `p < H`, from `J + k < 1`. -/
theorem e_lt_a (JK : v.J + v.k < 1) : v.e < v.a := by
  have h1 : v.J < v.J * v.H * (1 + v.a) := by rw [← B.K_eq]; linarith
  have h2 : 1 < v.H * (1 + v.a) := lt_of_mul_lt_mul_left (a := v.J) (by linarith) B.J0.le
  have h3 := B.H_e
  have h4 := lt_of_mul_lt_mul_left (h3.trans_lt h2) B.H0.le
  linarith

/-- `a < s / z`, from `c z < J H`. -/
theorem a_z (H2 : v.c * v.z < v.J * v.H) : v.a * v.z < v.s := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  have e : v.a * v.z = v.s * (v.c * v.z) / (v.J * v.H) := by unfold Letters.a; field_simp
  rw [e, div_lt_iff₀ (mul_pos B.J0 B.H0)]
  exact mul_lt_mul_of_pos_left H2 B.s0

theorem g_lt_one : v.g < 1 := by
  rw [B.g_eq', div_lt_one B.J0]
  have := mul_le_mul_of_nonneg_left (show 1 - v.k ≤ 1 by have := B.k0; linarith) B.i0.le
  have := B.iJ
  linarith

theorem l_pos : 0 < v.l := sub_pos.2 B.g_lt_one

theorem f_lt_Y (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) : v.f < v.Y := by
  refine H4.trans_le ?_
  have x0 := B.x0.ne'
  have e : v.Y = v.i * v.m * v.H / v.x := by unfold Letters.Y Letters.U Letters.T; field_simp
  rw [e, le_div_iff₀ B.x0]
  exact mul_le_mul_of_nonneg_left S (mul_pos B.i0 B.m0).le

theorem Δ_pos (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) : 0 < v.Δ := sub_pos.2 (B.f_lt_Y S H4)

theorem W_gt (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) : 1 < v.W := by
  have := B.Δ_pos S H4; unfold Letters.W; linarith

theorem a_lt_n (E : 0 < v.E2) : v.a < v.n := by
  have h1 : 0 < v.z * (v.n - v.a) / v.s - v.e * (1 + v.n) := by
    rw [← B.E2_eq]; exact div_pos E (mul_pos B.J0 B.H0)
  have h2 : 0 < v.e * (1 + v.n) := mul_pos B.e_pos (by have := B.n_pos; linarith)
  have h3 : 0 < v.z * (v.n - v.a) / v.s := by linarith
  have h4 := (div_pos_iff_of_pos_right B.s0).1 h3
  exact sub_pos.1 (pos_of_mul_pos_right h4 B.z0.le)

theorem e_lt_zn (E : 0 < v.E2) (JK : v.J + v.k < 1) : v.a * v.z + v.e * v.s * (1 + v.n) < v.z * v.n ∧ v.e < v.z * v.n := by
  have h1 : 0 < v.z * (v.n - v.a) / v.s - v.e * (1 + v.n) := by
    rw [← B.E2_eq]; exact div_pos E (mul_pos B.J0 B.H0)
  have h2 : v.e * (1 + v.n) * v.s < v.z * (v.n - v.a) := (lt_div_iff₀ B.s0).1 (sub_pos.1 h1)
  have h3 : v.a * v.z + v.e * v.s * (1 + v.n) < v.z * v.n := by linarith
  refine ⟨h3, lt_of_le_of_lt ?_ h3⟩
  have h4 := mul_le_mul_of_nonneg_right (B.e_lt_a JK).le B.z0.le
  have h5 := mul_nonneg (mul_nonneg B.e_pos.le B.s0.le) B.n_pos.le
  have e : v.e = v.e * v.z + v.e * v.s := by unfold Letters.z; ring
  linarith

theorem t0_pos (JK : v.J + v.k < 1) : 0 < v.t0 := div_pos (sub_pos.2 (B.e_lt_a JK)) B.e_pos

/-! ### The bound of `T` from `b s1 < m` -/

theorem sF_eq : v.s * v.D = (v.J - v.i) * v.H * v.a + (1 - v.J) * v.n := by
  have J0 := B.J0.ne'
  have H0 := B.H0.ne'
  unfold Letters.D Letters.a Letters.n Letters.M; field_simp; ring

theorem T_gt (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) : v.t0 * v.f < v.T * v.l := by
  have x0 := B.x0
  have s0 := B.s0
  have J0 := B.J0
  have H0 := B.H0
  have l0 := B.l_pos
  have e0 := B.e_pos
  have n0 := B.n_pos
  have ea := B.e_lt_a JK
  have Ji : 0 < v.J - v.i := sub_pos.2 B.iJ
  have h1 : v.s < (v.T + 1) * (v.s - v.s1) := by
    have h2 := mul_lt_mul_of_pos_right bs1 s0
    have e : v.b * v.s1 * v.s = (v.m + v.x) * v.s1 := by rw [← B.bs]; ring
    rw [e] at h2
    have e2 : (v.T + 1) * (v.s - v.s1) - v.s = (v.m * v.s - (v.m + v.x) * v.s1) / v.x := by
      have x0' := x0.ne'
      unfold Letters.T; field_simp; ring
    have := div_pos (sub_pos.2 h2) x0
    rw [← e2] at this; linarith
  -- multiply by `D`
  have h3 : v.s * v.D < (v.T + 1) * ((v.J - v.i) * v.h) := by
    have h2 := mul_lt_mul_of_pos_right h1 B.D0
    have e : (v.T + 1) * (v.s - v.s1) * v.D = (v.T + 1) * (v.D * (v.s - v.s1)) := by ring
    rw [e, B.identity_D.1] at h2; exact h2
  have h4 : v.J * v.H * (v.a - v.e) < 1 - v.J := by
    have e : v.J * v.H * (v.a - v.e) = (1 - v.k) - v.J := by
      rw [B.K_eq]; linear_combination (-v.J) * B.H_e
    have := B.k0
    rw [e]; linarith
  have h5 : (v.J - v.i) / v.J ≤ v.l := by
    have e : v.l - (v.J - v.i) / v.J = v.i * v.k / v.J := by
      have J0' := J0.ne'
      unfold Letters.l; rw [B.g_eq']; field_simp; ring
    have := div_nonneg (mul_pos B.i0 B.k0).le J0.le
    linarith
  have h5' : v.J - v.i ≤ v.l * v.J := (div_le_iff₀ J0).1 h5
  -- `a + (a - e) n / l ≤ s D / (H (J - i))`
  have h6 : (v.J - v.i) * v.H * (v.a * v.l + (v.a - v.e) * v.n) ≤ v.l * (v.s * v.D) := by
    rw [B.sF_eq]
    have m1 := mul_le_mul_of_nonneg_left h5' (mul_pos (mul_pos H0 (sub_pos.2 ea)) n0).le
    have m2 := mul_le_mul_of_nonneg_left h4.le (mul_pos l0 n0).le
    linarith
  have h7 : (v.J - v.i) * v.H * (v.a * v.l + (v.a - v.e) * v.n) < (v.J - v.i) * v.H * (v.l * (v.e * (v.T + 1))) := by
    refine h6.trans_lt ?_
    have h8 := mul_lt_mul_of_pos_left h3 l0
    rw [B.h_eq] at h8
    linarith
  have h9 := lt_of_mul_lt_mul_left h7 (mul_pos Ji H0).le
  have h10 : (v.a - v.e) * v.f < v.e * (v.T * v.l) := by rw [B.f_eq]; linarith
  have e : v.e * (v.t0 * v.f) = (v.a - v.e) * v.f := by
    have e0' := e0.ne'
    unfold Letters.t0; field_simp
  exact lt_of_mul_lt_mul_left (e.trans_lt h10) e0.le

/-! ### The bound of `x / H` -/

/-- From `(H - x) w ≤ c m x`. -/
theorem x_H (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) : v.p * (v.W + v.n) / v.N ≤ v.x / v.H := by
  have J0 := B.J0
  have H0 := B.H0
  have s0 := B.s0
  have x0 := B.x0
  have T0 := B.T_pos
  have a1 := B.a1_pos
  have T1 : 0 < v.T + 1 := by linarith
  have mT : v.m = v.T * v.x := by
    have := x0.ne'
    unfold Letters.T; field_simp
  have cs : v.c * v.s = v.a * (v.J * v.H) := by
    have := J0.ne'
    have := H0.ne'
    unfold Letters.a; field_simp
  have w : v.w * v.s = v.x * (v.J * v.H) * (v.T + 1 + v.a) := by
    rw [B.identity_w]
    linear_combination v.J * v.H * B.bs + v.x * cs + v.J * v.H * mT
  have h1 : (v.H - v.x) * (v.T + 1 + v.a) ≤ v.a * v.T * v.x := by
    have h2 := mul_le_mul_of_nonneg_right H3 s0.le
    have e : v.S0 * v.w * v.s = (v.x * (v.J * v.H)) * ((v.H - v.x) * (v.T + 1 + v.a)) := by
      rw [mul_assoc, w]; unfold Letters.S0; ring
    have e' : v.c * v.m * v.x * v.s = (v.x * (v.J * v.H)) * (v.a * v.T * v.x) := by
      linear_combination v.m * v.x * cs + v.a * v.J * v.H * v.x * mT
    rw [e, e'] at h2
    exact le_of_mul_le_mul_left h2 (mul_pos x0 (mul_pos J0 H0))
  have e1 : v.p * (v.W + v.n) / v.N = (v.T + 1 + v.a) / ((1 + v.a) * (v.T + 1)) := by
    have U0 := B.U_pos.ne'
    have a1' := a1.ne'
    have T1' := T1.ne'
    rw [← B.N_aU, N_eq_T]; unfold Letters.p; field_simp
  rw [e1, div_le_div_iff₀ (mul_pos a1 T1) H0]
  linarith

theorem p_lt_x_H (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) : v.p < v.x / v.H := by
  refine lt_of_lt_of_le ?_ (B.x_H H3)
  rw [lt_div_iff₀ B.N_pos]
  refine mul_lt_mul_of_pos_left ?_ B.p_pos
  rw [← B.N_aU]
  have := mul_pos B.a_pos B.U_pos
  linarith

/-! ### `1 + m ≤ b` -/

theorem one_add_m_le_b (S : v.x ≤ v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m) (E : 0 < v.E2)
    (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) : 1 + v.m ≤ v.b := by
  by_contra hb
  have far : v.m * v.z + v.x < v.s := by
    have h := mul_lt_mul_of_pos_right (lt_of_not_ge hb) B.s0
    rw [B.bs] at h
    unfold Letters.z; linarith
  have a0 := B.a_pos
  have e0 := B.e_pos
  have z0 := B.z0
  have fY := B.f_lt_Y S H4
  have T1 : (v.t0 + 1 + v.a) * v.f < v.T := by
    have h1 := B.T_gt JK bs1
    have h2 := mul_lt_mul_of_pos_left fY B.a1_pos
    have e : v.T = v.T * v.l + (1 + v.a) * v.Y := by
      unfold Letters.l Letters.Y; rw [g_eq]; ring
    linarith
  have zf : v.e < v.z * v.f := by
    refine (B.e_lt_zn E JK).2.trans_le (mul_le_mul_of_nonneg_left ?_ z0.le)
    have := B.l_pos
    rw [B.f_eq]; linarith
  have zT : v.a * (1 + v.e) < v.z * v.T := by
    have h1 := mul_lt_mul_of_pos_left T1 z0
    have h2 := mul_lt_mul_of_pos_left zf (show 0 < v.t0 + 1 + v.a by have := B.t0_pos JK; linarith)
    have e : (v.t0 + 1 + v.a) * v.e = v.a * (1 + v.e) := by linear_combination B.t0_e
    linarith
  have h1 : v.p * (1 + v.a) = 1 := by
    have := B.a1_pos.ne'
    unfold Letters.p; field_simp
  have xp : v.H * v.p < v.x := by
    have := (lt_div_iff₀ B.H0).1 (B.p_lt_x_H H3)
    linarith
  have h2 : v.x * (1 + v.z * v.T) = v.m * v.z + v.x := by
    have := B.x0.ne'
    unfold Letters.T; field_simp; ring
  have h3 : v.H * v.p * (1 + v.a) < v.x * (1 + v.z * v.T) := by
    refine mul_lt_mul xp ?_ B.a1_pos B.x0.le
    have := mul_pos a0 e0
    linarith
  rw [mul_assoc, h1, mul_one, h2] at h3
  have sH := (B.pos_of_wall E).1
  linarith

/-- The second part of the failure of the test with two views on a line: `b i h < d (1 - x)`. -/
theorem far_right (S : v.x ≤ v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m) (E : 0 < v.E2)
    (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) (H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h)) :
    v.b * v.i * v.h < v.d * (1 - v.x) :=
  lt_of_not_ge fun h => H7 ⟨B.one_add_m_le_b S H3 H4 E JK bs1, h⟩

/-! ### The main inequality -/

theorem WW_lt (S : v.x ≤ v.H) (H3 : v.S0 * v.w ≤ v.c * v.m * v.x) (H4 : v.f < v.i * v.m) (E : 0 < v.E2)
    (JK : v.J + v.k < 1) (bs1 : v.b * v.s1 < v.m) (H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h)) :
    v.W * (v.W + v.n) < (1 + v.a + v.t0) * v.Y * (v.n - v.a * v.U) := by
  have far := B.far_right S H3 H4 E JK bs1 H7
  have x0 := B.x0
  have H0 := B.H0
  have s0 := B.s0
  have N0 := B.N_pos
  have W0 : 0 < v.W := zero_lt_one.trans (B.W_gt S H4)
  have Wn : 0 < v.W + v.n := add_pos W0 B.n_pos
  have h0 := B.h0
  have a0 := B.a_pos
  have ds0 : 0 < v.d * v.s := mul_pos B.d0 s0
  -- `h N < d s (H / x - H)`
  have h1 : v.h * v.N < v.d * v.s * (v.H / v.x - v.H) := by
    have e1 : v.h * v.N = v.b * v.i * v.h * v.s * (v.H / v.x) := by
      have x0' := x0.ne'
      have e : v.b * v.i * v.h * v.s = v.b * v.s * (v.i * v.h) := by ring
      rw [e, B.bs, N_eq_T]; unfold Letters.U Letters.T; field_simp
    have e2 : v.d * v.s * (v.H / v.x - v.H) = v.d * (1 - v.x) * v.s * (v.H / v.x) := by
      have x0' := x0.ne'
      field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right far s0) (div_pos H0 x0)
  -- `H / x - H ≤ h + a Y / (W + n)`
  have h2 : v.H / v.x - v.H ≤ v.h + v.a * v.Y / (v.W + v.n) := by
    have h3 := B.x_H H3
    rw [div_le_div_iff₀ N0 H0] at h3
    have h4 : v.H / v.x ≤ v.N / (v.p * (v.W + v.n)) := by
      rw [div_le_div_iff₀ x0 (mul_pos B.p_pos Wn)]; linarith
    have e : v.N / (v.p * (v.W + v.n)) = 1 + v.a * v.Y / (v.W + v.n) := by
      have a1 := B.a1_pos.ne'
      have Wn' := Wn.ne'
      have q : v.N / (v.p * (v.W + v.n)) = v.N * (1 + v.a) / (v.W + v.n) := by
        unfold Letters.p; field_simp
      have q2 : v.N * (1 + v.a) = v.W + v.n + v.a * v.Y := by
        rw [← B.N_aU]; unfold Letters.N; ring
      rw [q, q2, add_div, div_self Wn']
    rw [e] at h4
    unfold Letters.h; linarith
  have h3 := h1.trans_le (mul_le_mul_of_nonneg_left h2 ds0.le)
  have h4 : v.h * v.W * (v.W + v.n) < v.d * v.s * (v.a * v.Y) := by
    have e : v.d * v.s * (v.h + v.a * v.Y / (v.W + v.n)) = v.h * (v.d * v.s) + v.d * v.s * (v.a * v.Y) / (v.W + v.n) := by ring
    rw [e, N_eq] at h3
    have h5 : v.h * v.W < v.d * v.s * (v.a * v.Y) / (v.W + v.n) := by linarith
    exact (lt_div_iff₀ Wn).1 h5
  have h5 := B.h_t0
  have k : 0 < 1 + v.a + v.t0 := by have := B.t0_pos JK; linarith
  have h6 := mul_lt_mul_of_pos_right h4 k
  rw [B.ds_eq] at h6
  refine lt_of_mul_lt_mul_left (a := v.a) ?_ a0.le
  have e : v.h * v.W * (v.W + v.n) * (1 + v.a + v.t0) = v.a * (v.W * (v.W + v.n)) := by
    linear_combination v.W * (v.W + v.n) * h5
  rw [e] at h6
  linarith

end Base

end Letters

end MinimalityExtra.PentagonalBipyramid.ProductBound
