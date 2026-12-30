module

public import Mathlib.Tactic

/-!
# Eight letters and a product inequality

The numbers behind the last case of a bipyramid over a pentagon with `K ≤ 0`, `c + k < 1`, `H > 0`. The letters are `J i H s c d m x`, where `s` is the
number `s0` of a face and `x = b s - m`.

- `Base.identity_*`: the identities.
- `Base.pos_of_wall`, `Base.pos_of_start`: what follows from `E2 > 0`, and from `La ≥ J f`.
- `Base.claim_of_bound`: `(9/16) c0 E ≥ 1` implies the product inequality.
- `Base.product_mono`, `Base.sweep_of_claim`: the product inequality at `a = A` implies the sweep inequality at every `a ≥ A`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.ProductBound

structure Letters where
  (J i H s c d m x : ℝ)

namespace Letters

variable (v : Letters)

def h : ℝ := 1 - v.H
def z : ℝ := 1 - v.s
noncomputable def b : ℝ := (v.m + v.x) / v.s
def k : ℝ := 1 - v.J * v.H - v.c * v.s
def f : ℝ := 1 - v.i * v.H + v.d * v.s
def M : ℝ := v.J * v.d + v.i * v.c
def La : ℝ := v.H * v.M - v.c
def S0 : ℝ := v.H - v.x
noncomputable def w : ℝ := v.b * (1 - v.k) - v.c * v.m
noncomputable def q : ℝ := v.b * v.J * v.h + v.x * (v.M - v.c)
def P : ℝ := v.m * v.i * v.H - v.x * v.f
def r : ℝ := v.m * (1 - v.i)
def D : ℝ := v.c * (1 - v.i) + v.d * (1 - v.J)
noncomputable def s1 : ℝ := ((1 - v.J) * v.f - (1 - v.i) * v.k) / v.D
def E2 : ℝ := v.La * v.z - v.h * (v.M * v.s + v.J)
noncomputable def A : ℝ := v.H * (v.b - v.m) * (v.b * v.J + v.c) / (v.c * v.x) - v.b * v.J * v.H / v.c - v.x
noncomputable def ρ : ℝ := v.x * v.f / (v.m * v.i * v.H)
/-- The number `E`: no square roots, and no `A`, `b`, `P`. -/
noncomputable def E : ℝ := v.J ^ 2 / ((1 - v.k) * v.i * v.M) * ((v.H * v.z * v.M - v.c) / (v.c * v.s) + (1 - v.ρ) * v.m / (v.m + v.x))
  * (v.f / v.ρ + 1 / (1 - v.ρ))
noncomputable def c0 : ℝ := v.La / (v.J * v.f)

/-- The inequality `(*)`, with the three positive factors. -/
structure Claim (a : ℝ) : Prop where
  u : v.w < a * v.La
  t : v.r < (a - 1) * v.f
  q : 0 < (a - 1) * v.La + v.q
  star : (1 - v.k) * v.M * a ^ 2 * v.P * (v.m - v.P) ^ 2 ≤
    v.m * (a * v.La - v.w) * ((a - 1) * v.La + v.q) * ((a - 1) * v.f - v.r) * v.s * (v.P + v.x)

/-- The sweep inequality. -/
def Sweep (a : ℝ) : Prop :=
  (1 - v.k) * v.M * (a * v.H - v.S0) * (a * v.P - v.m * v.S0) * (v.m - v.P) ^ 2 ≤
    v.m * (a * v.La - v.w) * v.H * ((a - 1) * v.La + v.q) * ((a - 1) * v.f - v.r) * v.s * (v.P + v.x)

/-- The signs that all letters have. -/
structure Base : Prop where
  J0 : 0 < v.J
  i0 : 0 < v.i
  H0 : 0 < v.H
  s0 : 0 < v.s
  c0 : 0 < v.c
  d0 : 0 < v.d
  m0 : 0 < v.m
  x0 : 0 < v.x
  iJ : v.i < v.J
  J1 : v.J < 1
  H1 : v.H < 1
  s1' : v.s < 1
  k0 : 0 < v.k
  f0 : 0 < v.f

namespace Base

variable {v} (B : v.Base)
include B

theorem h0 : 0 < v.h := sub_pos.2 B.H1
theorem z0 : 0 < v.z := sub_pos.2 B.s1'
theorem i1 : v.i < 1 := B.iJ.trans B.J1
theorem b0 : 0 < v.b := div_pos (add_pos B.m0 B.x0) B.s0
theorem bs : v.b * v.s = v.m + v.x := div_mul_cancel₀ _ B.s0.ne'
theorem M0 : 0 < v.M := add_pos (mul_pos B.J0 B.d0) (mul_pos B.i0 B.c0)
theorem k1 : 0 < 1 - v.k := by
  have e : 1 - v.k = v.J * v.H + v.c * v.s := by unfold Letters.k; ring
  rw [e]; exact add_pos (mul_pos B.J0 B.H0) (mul_pos B.c0 B.s0)
theorem D0 : 0 < v.D := add_pos (mul_pos B.c0 (sub_pos.2 B.i1)) (mul_pos B.d0 (sub_pos.2 B.J1))

/-! ### Identities -/

theorem identity_D : v.D * (v.s - v.s1) = (v.J - v.i) * v.h ∧ v.J * v.D = (v.J - v.i) * v.c + (1 - v.J) * v.M := by
  have e : v.D * v.s1 = (1 - v.J) * v.f - (1 - v.i) * v.k := mul_div_cancel₀ _ B.D0.ne'
  refine ⟨?_, by unfold Letters.D Letters.M; ring⟩
  rw [mul_sub, e]; unfold Letters.D Letters.h Letters.f Letters.k; ring

theorem s1_lt : v.s1 < v.s := by
  have h := mul_pos (sub_pos.2 B.iJ) B.h0
  rw [← B.identity_D.1] at h
  exact sub_pos.1 (pos_of_mul_pos_right h B.D0.le)

omit B in
theorem identity_Jf : v.J * v.f = v.M * v.s + (v.J - v.i) + v.i * v.k := by
  unfold Letters.M Letters.f Letters.k; ring

omit B in
theorem identity_E2 : v.E2 = (v.H - v.s) * v.M - v.c * v.z - v.h * v.J ∧ v.La - v.J * v.f = v.E2 - (1 - v.k) * (1 - v.i) := by
  unfold Letters.E2 Letters.La Letters.M Letters.f Letters.k Letters.h Letters.z
  constructor <;> ring

omit B in
theorem identity_z : v.z * v.La - v.c * v.s = v.H * v.z * v.M - v.c := by
  unfold Letters.La Letters.z; ring

theorem identity_V : v.La = v.d * (1 - v.k) - v.c * v.f ∧ v.b * v.f - v.d * v.m = v.b * (1 - v.i * v.H) + v.d * v.x ∧
    v.S0 * v.w - v.c * v.m * v.x = v.b * v.J * v.H * v.S0 - v.c * v.x * (v.m - v.S0) ∧ v.E2 = (v.M - v.c) * v.z - v.h * (v.M + v.J) ∧
    v.s * (v.b * v.f - v.d * v.m) = v.m - v.P ∧ v.s * (v.i * v.H * v.b - v.d * v.x) = v.P + v.x := by
  have e := B.bs
  have w : v.w = v.b * v.J * v.H + v.c * v.x := by
    unfold Letters.w Letters.k; linear_combination v.c * e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Letters.La Letters.M Letters.k Letters.f; ring
  · unfold Letters.f; linear_combination v.d * e
  · rw [w]; unfold Letters.S0; ring
  · unfold Letters.E2 Letters.La Letters.z Letters.h; ring
  · unfold Letters.P Letters.f; linear_combination (1 - v.i * v.H + v.d * v.s) * e
  · unfold Letters.P Letters.f; linear_combination v.i * v.H * e

theorem identity_w : v.w = v.b * v.J * v.H + v.c * v.x := by
  unfold Letters.w Letters.k; linear_combination v.c * B.bs

theorem identity_A : v.c * v.x * v.A = v.H * (v.b - v.m) * (v.b * v.J + v.c) - v.x * v.b * v.J * v.H - v.c * v.x ^ 2 := by
  have c0 := B.c0.ne'
  have x0 := B.x0.ne'
  unfold Letters.A; field_simp

/-! ### Positivity -/

theorem w0 : 0 < v.w := by
  rw [B.identity_w]; exact add_pos (mul_pos (mul_pos B.b0 B.J0) B.H0) (mul_pos B.c0 B.x0)

/-- What `E2 > 0` gives. -/
theorem pos_of_wall (E : 0 < v.E2) : v.s < v.H ∧ 0 < v.La ∧ v.c < v.M ∧ 0 < v.q := by
  have h1 : v.s < v.H := by
    have h := add_pos (mul_pos B.c0 B.z0) (mul_pos B.h0 B.J0)
    rw [(identity_E2 (v := v)).1] at E
    exact sub_pos.1 (pos_of_mul_pos_left (b := v.M) (by linarith) B.M0.le)
  have h2 : 0 < v.La := by
    have h := mul_pos B.h0 (add_pos (mul_pos B.M0 B.s0) B.J0)
    unfold Letters.E2 at E
    exact pos_of_mul_pos_left (b := v.z) (by linarith) B.z0.le
  have h3 : v.c < v.M := by
    have := mul_lt_of_lt_one_left B.M0 B.H1
    unfold Letters.La at h2; linarith
  exact ⟨h1, h2, h3, add_pos (mul_pos (mul_pos B.b0 B.J0) B.h0) (mul_pos B.x0 (sub_pos.2 h3))⟩

theorem P0 (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) : 0 < v.P := by
  have h1 := mul_lt_mul_of_pos_left H4 B.x0
  have h2 := mul_le_mul_of_nonneg_left S (mul_pos B.i0 B.m0).le
  unfold Letters.P; linarith

theorem A0_lt (S : v.x ≤ v.H) : v.H * v.J * v.b ^ 2 * v.z < v.c * v.x * v.A := by
  have e : v.c * v.x * v.A = v.H * v.J * v.b ^ 2 * v.z + v.c * (v.H * (v.b - v.m) - v.x ^ 2) := by
    rw [B.identity_A]; unfold Letters.z; linear_combination v.H * v.J * v.b * B.bs
  have h1 : v.x < v.b - v.m := by
    have : v.m + v.x < v.b := by
      rw [← B.bs]; exact mul_lt_of_lt_one_right B.b0 B.s1'
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 B.H0
  have h3 := mul_le_mul_of_nonneg_right S B.x0.le
  have := mul_pos B.c0 (show 0 < v.H * (v.b - v.m) - v.x ^ 2 by rw [sq]; linarith)
  linarith

/-- What `La ≥ J f` gives: the inequality of the wall at `y = 0`. -/
theorem pos_of_start (L : v.J * v.f ≤ v.La) : 0 < v.E2 ∧ v.c * v.s < v.J * v.z * v.f ∧ v.c < v.H * v.z * v.M := by
  have E : 0 < v.E2 := by
    have h := mul_pos B.k1 (sub_pos.2 B.i1)
    have := (identity_E2 (v := v)).2
    linarith
  have sH := (B.pos_of_wall E).1
  have h1 : v.M * v.s < v.J * v.f := by
    rw [identity_Jf]
    linarith [B.iJ, mul_pos B.i0 B.k0]
  have h2 : v.c < (v.H - v.s) * v.M := by
    have e : (v.H - v.s) * v.M = v.c + (v.La - v.M * v.s) := by unfold Letters.La; ring
    linarith
  have h3 : v.c * v.s < v.J * v.z * v.f := by
    have h4 := mul_lt_mul_of_pos_right h2 B.s0
    have h5 : (v.H - v.s) * (v.M * v.s) ≤ v.z * (v.M * v.s) :=
      mul_le_mul_of_nonneg_right (by have := B.H1; unfold Letters.z; linarith) (mul_pos B.M0 B.s0).le
    have h6 := mul_lt_mul_of_pos_left h1 B.z0
    linarith
  refine ⟨E, h3, ?_⟩
  have h4 := mul_le_mul_of_nonneg_left L B.z0.le
  have := identity_z (v := v)
  linarith

/-! ### The failure of the test with two views on a line -/

/-! ### The reduction -/

theorem rho (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) : 0 < v.ρ ∧ v.ρ < 1 ∧ v.P = v.m * v.i * v.H * (1 - v.ρ) := by
  have P0 := B.P0 S H4
  have D : 0 < v.m * v.i * v.H := mul_pos (mul_pos B.m0 B.i0) B.H0
  have e : v.P = v.m * v.i * v.H * (1 - v.ρ) := by
    have h : v.m * v.i * v.H * v.ρ = v.x * v.f := mul_div_cancel₀ _ D.ne'
    unfold Letters.P; linear_combination h
  refine ⟨div_pos (mul_pos B.x0 B.f0) D, ?_, e⟩
  rw [e] at P0
  exact sub_pos.1 (pos_of_mul_pos_right P0 D.le)

/-- `A f > 4 m` and `A > 4`. -/
theorem A_big (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E : 0 < v.E2) (Jz : v.c * v.s < v.J * v.z * v.f) :
    4 * v.m * v.H < v.A * v.f * v.s ∧ 4 * v.m < v.A * v.f ∧ 4 < v.A := by
  have sH := (B.pos_of_wall E).1
  have c0 := B.c0
  have x0 := B.x0
  have s0 := B.s0
  have H0 := B.H0
  have b0 := B.b0
  have f0 := B.f0
  have m0 := B.m0
  have h1 : 4 * v.m * v.H < v.A * v.f * v.s := by
    have h2 := mul_lt_mul_of_pos_right (B.A0_lt S) (mul_pos f0 s0)
    have h3 := mul_lt_mul_of_pos_left Jz (mul_pos (mul_pos H0 (pow_pos b0 2)) s0)
    have h4 : 4 * v.m * v.x ≤ (v.b * v.s) ^ 2 := by
      rw [B.bs]; have := sq_nonneg (v.m - v.x); linear_combination this
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos H0 c0).le
    refine lt_of_mul_lt_mul_left (a := v.c * v.x) ?_ (mul_pos c0 x0).le
    linarith
  have h2 : 4 * v.m < v.A * v.f := by
    have h3 := mul_lt_mul_of_pos_left sH (mul_pos (by norm_num : (0 : ℝ) < 4) m0)
    exact lt_of_mul_lt_mul_right (h3.trans h1) s0.le
  refine ⟨h1, h2, lt_of_mul_lt_mul_right (a := v.f) ?_ f0.le⟩
  have := mul_lt_of_lt_one_left m0 B.i1
  linarith

/-- `v = 1 - 1/A > 3/4` and `t = 1 - (f + r)/(A f) > 3/4`. -/
theorem three_quarters (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E : 0 < v.E2) (Jz : v.c * v.s < v.J * v.z * v.f) :
    3 / 4 * v.A < v.A - 1 ∧ 3 / 4 * (v.A * v.f) < (v.A - 1) * v.f - v.r := by
  obtain ⟨-, h2, h3⟩ := B.A_big S H4 E Jz
  refine ⟨by linarith, ?_⟩
  unfold Letters.r; linarith

/-- The lower bound of `A La - w`. Here `H z M > c` is used. -/
theorem u_bound (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E : 0 < v.E2) (Hz : v.c < v.H * v.z * v.M) :
    0 < v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m ∧
      v.H * v.J * v.b * (v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m) < v.c * v.x * (v.A * v.La - v.w) := by
  obtain ⟨-, La0, -, -⟩ := B.pos_of_wall E
  obtain ⟨ρ0, ρ1, -⟩ := B.rho S H4
  have c0 := B.c0
  have x0 := B.x0
  have s0 := B.s0
  have H0 := B.H0
  have b0 := B.b0
  have m0 := B.m0
  have J0 := B.J0
  refine ⟨add_pos (mul_pos b0 (sub_pos.2 Hz)) (mul_pos (mul_pos (sub_pos.2 ρ1) c0) m0), ?_⟩
  have h1 := mul_lt_mul_of_pos_right (B.A0_lt S) La0
  have key : v.c ^ 2 * v.x ^ 2 < v.ρ * v.H * v.J * v.b * v.c * v.m := by
    have D : v.m * v.i * v.H * v.ρ = v.x * v.f := mul_div_cancel₀ _ (mul_pos (mul_pos m0 B.i0) H0).ne'
    have cs : v.c * v.s < v.f := by
      have k0 := B.k0
      have := mul_lt_mul_of_pos_right B.iJ H0
      have := mul_pos B.d0 s0
      unfold Letters.k at k0; unfold Letters.f; linarith
    have h2 : v.c * v.s * (v.x * v.i) < v.f * (v.J * (v.m + v.x)) := by
      have h3 := mul_lt_mul_of_pos_right cs (mul_pos x0 B.i0)
      have h4 : v.x * v.i ≤ v.J * (v.m + v.x) := by
        have h5 := mul_le_mul_of_nonneg_right B.iJ.le x0.le
        have h6 := mul_pos J0 m0
        linarith
      exact h3.trans_le (mul_le_mul_of_nonneg_left h4 B.f0.le)
    have h3 := mul_lt_mul_of_pos_left h2 (mul_pos c0 x0)
    refine lt_of_mul_lt_mul_left (a := v.i * v.s) ?_ (mul_pos B.i0 s0).le
    have e : v.i * v.s * (v.ρ * v.H * v.J * v.b * v.c * v.m) = v.c * v.x * (v.f * (v.J * (v.m + v.x))) := by
      rw [← B.bs]; linear_combination v.c * v.J * v.b * v.s * D
    rw [e]; linarith
  have e : v.H * v.J * v.b * (v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m)
      = v.H * v.J * v.b ^ 2 * v.z * v.La - v.H * v.J * v.b * v.c * v.x - v.ρ * v.H * v.J * v.b * v.c * v.m := by
    rw [← identity_z]; unfold Letters.z; linear_combination -v.H * v.J * v.b * v.c * B.bs
  have e' : v.c * v.x * (v.A * v.La - v.w)
      = v.c * v.x * v.A * v.La - v.H * v.J * v.b * v.c * v.x - v.c ^ 2 * v.x ^ 2 := by rw [B.identity_w]; ring
  rw [e, e']; linarith

/-- `E` without the fractions in `ρ`. -/
theorem E_eq (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) :
    v.E * ((1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P) =
      v.J ^ 2 * (v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m) * v.m * v.H * (v.P + v.x) := by
  obtain ⟨ρ0, ρ1, eP⟩ := B.rho S H4
  have P0 := B.P0 S H4
  have D : v.m * v.i * v.H * v.ρ = v.x * v.f := mul_div_cancel₀ _ (mul_pos (mul_pos B.m0 B.i0) B.H0).ne'
  have mx : 0 < v.m + v.x := add_pos B.m0 B.x0
  have e1 : (v.H * v.z * v.M - v.c) / (v.c * v.s) + (1 - v.ρ) * v.m / (v.m + v.x)
      = (v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m) / (v.c * (v.m + v.x)) := by
    have c0 := B.c0.ne'
    have s0 := B.s0.ne'
    have mx' := mx.ne'
    unfold Letters.b; field_simp
  have e2 : v.f / v.ρ + 1 / (1 - v.ρ) = v.m * v.i * v.H * (v.P + v.x) / (v.x * v.P) := by
    have h1 : v.f / v.ρ = v.m * v.i * v.H / v.x := by
      rw [div_eq_div_iff ρ0.ne' B.x0.ne']; linear_combination -D
    have h2 : (1 : ℝ) / (1 - v.ρ) = v.m * v.i * v.H / v.P := by
      rw [div_eq_div_iff (sub_pos.2 ρ1).ne' P0.ne']; linear_combination eP
    have x0 := B.x0.ne'
    rw [h1, h2]; field_simp
  have k1 := B.k1.ne'
  have i0 := B.i0.ne'
  have M0 := B.M0.ne'
  have c0 := B.c0.ne'
  have x0 := B.x0.ne'
  have P0' := P0.ne'
  have mx' := mx.ne'
  unfold Letters.E
  rw [e1, e2]; field_simp

/-- **The reduction.** `(9/16) c0 E ≥ 1` implies `(*)` at `a = A`, once `H z M > c` and `J z f > c s`. -/
theorem claim_of_bound (S : v.x ≤ v.H) (H4 : v.f < v.i * v.m) (E2 : 0 < v.E2) (Hz : v.c < v.H * v.z * v.M)
    (Jz : v.c * v.s < v.J * v.z * v.f) (bound : 1 ≤ 9 / 16 * v.c0 * v.E) : v.Claim v.A := by
  obtain ⟨-, La0, -, q0⟩ := B.pos_of_wall E2
  obtain ⟨-, A4f, A4⟩ := B.A_big S H4 E2 Jz
  obtain ⟨v34, t34⟩ := B.three_quarters S H4 E2 Jz
  obtain ⟨G0, ub⟩ := B.u_bound S H4 E2 Hz
  have P0 := B.P0 S H4
  have c0 := B.c0
  have x0 := B.x0
  have s0 := B.s0
  have H0 := B.H0
  have b0 := B.b0
  have m0 := B.m0
  have J0 := B.J0
  have f0 := B.f0
  have M0 := B.M0
  have k1 := B.k1
  have A0 : 0 < v.A := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = v.b * (v.H * v.z * v.M - v.c) + (1 - v.ρ) * v.c * v.m := ⟨_, rfl⟩
  rw [← hG] at G0 ub
  have U0 : 0 < v.H * v.J * v.b * G := mul_pos (mul_pos (mul_pos H0 J0) b0) G0
  have u0 : 0 < v.A * v.La - v.w := pos_of_mul_pos_right (U0.trans ub) (mul_pos c0 x0).le
  have r0 : 0 < v.r := mul_pos m0 (sub_pos.2 B.i1)
  have v0 : 3 / 4 * (v.A * v.La) < (v.A - 1) * v.La + v.q := by
    have := mul_lt_mul_of_pos_right v34 La0
    linarith
  have t0 : 0 < 3 / 4 * (v.A * v.f) := by positivity
  have v0' : 0 < 3 / 4 * (v.A * v.La) := by positivity
  refine ⟨by linarith, by linarith, v0'.trans v0, ?_⟩
  -- the bound `(9/16) c0 E ≥ 1` in polynomial form
  have key : (1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P * v.f ≤ 9 / 16 * v.La * v.J * G * v.m * v.H * (v.P + v.x) := by
    have D : 0 < (1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos k1 M0) c0) (add_pos m0 x0)) x0) P0
    have h := mul_le_mul_of_nonneg_right bound (mul_pos D f0).le
    have ec : v.c0 * (v.J * v.f) = v.La := div_mul_cancel₀ _ (mul_pos J0 f0).ne'
    have e : 9 / 16 * v.c0 * v.E * ((1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P * v.f)
        = 9 / 16 * (v.c0 * v.f) * (v.E * ((1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P)) := by ring
    rw [one_mul, e, B.E_eq S H4, ← hG] at h
    refine h.trans_eq ?_
    rw [← ec]; ring
  have mP : v.m - v.P ≤ v.s * (v.b * v.f) := by
    have h := B.identity_V.2.2.2.2.1
    have := mul_pos (mul_pos s0 B.d0) m0
    linarith
  have mP0 : 0 ≤ v.m - v.P := by
    rw [← B.identity_V.2.2.2.2.1, B.identity_V.2.1]
    have h : 0 < 1 - v.i * v.H := by
      have := mul_lt_of_lt_one_right B.i0 B.H1
      have := B.i1
      linarith
    exact (mul_pos s0 (add_pos (mul_pos b0 h) (mul_pos B.d0 x0))).le
  have sq : (v.m - v.P) ^ 2 ≤ (v.s * (v.b * v.f)) ^ 2 := pow_le_pow_left₀ mP0 mP 2
  have h1 : (1 - v.k) * v.M * v.A ^ 2 * v.P * (v.m - v.P) ^ 2 ≤ (1 - v.k) * v.M * v.A ^ 2 * v.P * (v.s * (v.b * v.f)) ^ 2 :=
    mul_le_mul_of_nonneg_left sq (mul_pos (mul_pos (mul_pos k1 M0) (pow_pos A0 2)) P0).le
  have h2 : (1 - v.k) * v.M * v.A ^ 2 * v.P * (v.s * (v.b * v.f)) ^ 2 ≤
      v.m * (v.H * v.J * v.b * G / (v.c * v.x)) * (3 / 4 * (v.A * v.La)) * (3 / 4 * (v.A * v.f)) * v.s * (v.P + v.x) := by
    have h := mul_le_mul_of_nonneg_left key (show 0 ≤ v.A ^ 2 * v.s * v.b * v.f / (v.c * v.x) by positivity)
    have c0' := c0.ne'
    have x0' := x0.ne'
    have e : v.A ^ 2 * v.s * v.b * v.f / (v.c * v.x) * ((1 - v.k) * v.M * v.c * (v.m + v.x) * v.x * v.P * v.f)
        = (1 - v.k) * v.M * v.A ^ 2 * v.P * (v.s * (v.b * v.f)) ^ 2 := by
      rw [← B.bs]; field_simp
    have e' : v.A ^ 2 * v.s * v.b * v.f / (v.c * v.x) * (9 / 16 * v.La * v.J * G * v.m * v.H * (v.P + v.x))
        = v.m * (v.H * v.J * v.b * G / (v.c * v.x)) * (3 / 4 * (v.A * v.La)) * (3 / 4 * (v.A * v.f)) * v.s * (v.P + v.x) := by
      field_simp; ring
    rw [e, e'] at h
    exact h
  have u1 : v.H * v.J * v.b * G / (v.c * v.x) ≤ v.A * v.La - v.w := by
    rw [div_le_iff₀ (mul_pos c0 x0)]
    linarith
  have U1 : 0 ≤ v.H * v.J * v.b * G / (v.c * v.x) := (div_pos U0 (mul_pos c0 x0)).le
  refine (h1.trans h2).trans ?_
  have Px : 0 ≤ v.P + v.x := (add_pos P0 x0).le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ s0.le) Px
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left u1 m0.le) v0.le v0'.le (mul_nonneg m0.le u0.le)) t34.le t0.le ?_
  exact mul_nonneg (mul_nonneg m0.le u0.le) (v0'.trans v0).le

omit B in
/-! ### The letter `a` -/

/-- The three factors of `(*)` stay positive for larger `a`, and `(*)` stays true. -/
theorem product_mono {A a : ℝ} (La0 : 0 < v.La) (A0 : 0 < A) (Aa : A ≤ a) (C : v.Claim A) (P0 : 0 < v.P) : v.Claim a := by
  have w0 := B.w0
  have f0 := B.f0
  have m0 := B.m0
  have r0 : 0 < v.r := mul_pos m0 (sub_pos.2 B.i1)
  have a0 : 0 < a := A0.trans_le Aa
  obtain ⟨t, ht⟩ : ∃ t, t * A = a := ⟨_, div_mul_cancel₀ _ A0.ne'⟩
  have t1 : 1 ≤ t := le_of_mul_le_mul_right (by rw [one_mul, ht]; exact Aa) A0
  have t0 : 0 ≤ t := zero_le_one.trans t1
  have u : t * (A * v.La - v.w) ≤ a * v.La - v.w := by
    have := mul_le_mul_of_nonneg_right t1 w0.le
    rw [← ht]; linarith
  have tt : t * ((A - 1) * v.f - v.r) ≤ (a - 1) * v.f - v.r := by
    have := mul_le_mul_of_nonneg_right t1 (add_pos f0 r0).le
    rw [← ht]; linarith
  have V : (A - 1) * v.La + v.q ≤ (a - 1) * v.La + v.q := by
    have := mul_le_mul_of_nonneg_right Aa La0.le
    linarith
  have u0 : 0 < A * v.La - v.w := sub_pos.2 C.u
  have t0' : 0 < (A - 1) * v.f - v.r := sub_pos.2 C.t
  have tp : 0 < t := zero_lt_one.trans_le t1
  refine ⟨?_, ?_, C.q.trans_le V, ?_⟩
  · have := (mul_pos tp u0).trans_le u; linarith
  · have := (mul_pos tp t0').trans_le tt; linarith
  have h := mul_le_mul_of_nonneg_left C.star (sq_nonneg t)
  have e : t ^ 2 * ((1 - v.k) * v.M * A ^ 2 * v.P * (v.m - v.P) ^ 2) = (1 - v.k) * v.M * a ^ 2 * v.P * (v.m - v.P) ^ 2 := by
    rw [← ht]; ring
  have e' : t ^ 2 * (v.m * (A * v.La - v.w) * ((A - 1) * v.La + v.q) * ((A - 1) * v.f - v.r) * v.s * (v.P + v.x))
      = v.m * (t * (A * v.La - v.w)) * ((A - 1) * v.La + v.q) * (t * ((A - 1) * v.f - v.r)) * v.s * (v.P + v.x) := by ring
  rw [e, e'] at h
  refine h.trans ?_
  have Px : 0 ≤ v.P + v.x := (add_pos P0 B.x0).le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B.s0.le) Px
  have p1 : 0 ≤ v.m * (t * (A * v.La - v.w)) := mul_nonneg m0.le (mul_nonneg t0 u0.le)
  have p2 : 0 ≤ v.m * (a * v.La - v.w) := mul_nonneg m0.le ((mul_nonneg t0 u0.le).trans u)
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left u m0.le) V C.q.le p2) tt (mul_nonneg t0 t0'.le)
    (mul_nonneg p2 (C.q.le.trans V))

/-- `(*)` at `a` gives the sweep inequality at `a`. -/
theorem sweep_of_claim {a : ℝ} (C : v.Claim a) (S : v.x ≤ v.H) (a1 : v.S0 ≤ a * v.H) (P0 : 0 < v.P) : v.Sweep a := by
  have H0 := B.H0
  have S' : 0 ≤ v.S0 := sub_nonneg.2 S
  have u0 : 0 < a * v.La - v.w := sub_pos.2 C.u
  have t0 : 0 < (a - 1) * v.f - v.r := sub_pos.2 C.t
  have q0 := C.q
  have Px : 0 ≤ v.P + v.x := (add_pos P0 B.x0).le
  have R : 0 ≤ v.m * (a * v.La - v.w) * v.H * ((a - 1) * v.La + v.q) * ((a - 1) * v.f - v.r) * v.s * (v.P + v.x) := by
    have := B.m0
    have := B.s0
    positivity
  unfold Letters.Sweep
  have aS : 0 ≤ a * v.H - v.S0 := sub_nonneg.2 a1
  have c1 : 0 ≤ (1 - v.k) * v.M := (mul_pos B.k1 B.M0).le
  rcases le_or_gt (a * v.P - v.m * v.S0) 0 with h | h
  · refine le_trans ?_ R
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c1 aS) h) (sq_nonneg _)
  have h1 : a * v.H - v.S0 ≤ a * v.H := by linarith
  have h2 : a * v.P - v.m * v.S0 ≤ a * v.P := by
    have := mul_nonneg B.m0.le S'
    linarith
  have h3 := mul_le_mul h1 h2 h.le (aS.trans h1)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 c1) (sq_nonneg (v.m - v.P))
  have h5 := mul_le_mul_of_nonneg_left C.star H0.le
  linarith

end Base

end Letters

end MinimalityExtra.PentagonalBipyramid.ProductBound
