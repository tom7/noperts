module

public import Mathlib

/-!
# The inequalities behind the cancellation of three views

No geometry. `Facts` holds the numbers of a bipyramid over a pentagon with a selected label. A view `x p - e + z g` lies in the cell of the first
pair of quadrilateral views if `InX x z`, and in the cell of the second pair if `InY x z`.
-/

@[expose] public section

open scoped Topology
open Filter

namespace MinimalityExtra.ThreeViewInequalities

/-- The numbers used. `G` belongs to the face `015`, `u`, `K` to `125`, `N`, `V` to `126`, `F` to `045`, `I` to `046`. -/
structure Facts (a b m i d f J c k H s0 s G u K N V F I : ℝ) : Prop where
  a1 : 1 < a
  b1 : 1 < b
  m0 : 0 < m
  i0 : 0 < i
  d0 : 0 < d
  c0 : 0 < c
  k0 : 0 < k
  iJ : i < J
  J1 : J < 1
  di : d < i * b
  L0 : d * m < b * f
  K0 : 0 < b * (1 - i) - d * (a - 1)
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  s10 : 0 < s
  s01 : s < s0
  s0' : s0 < 1
  H1 : H < 1
  mb : b * s < m
  v1 : 1 - f - i * (a - m) < (i * b - d) * s
  wrong : f * (a - 1) < m * (1 - i)
  fim : i * m ≤ f
  wide : m - b * s < a - 1
  bal : d + 1 < i + f
  Jc : 1 ≤ J + c
  G0 : 0 < G
  G1 : G < 1
  A0 : J + c * (s * G) + k * G = 1
  B0 : i - d * (s * G) + f * G = 1
  C1 : a = 1 - b * u + m * K
  B1 : i - d * u + f * K = 1
  C6 : N = a + b * V - m
  B6 : i * N - d * V + f = 1
  hF : k * F = 1 - J - c
  hI : J * I = 1 - c - k
  u0 : 0 < u
  KG : K < G
  uG : u < s * G
  /-- There is no outline around the vertex `4`. -/
  Zr : m ≤ b * s0 - H

/-- The cell of the outline `1 5 3 6`. -/
def InX (b s G u K N V x z : ℝ) : Prop := 0 < x ∧ 0 < z ∧ b * x < 1 ∧ x + G * z < s * G ∧ u < x + K * z ∧ V < N * x + z

/-- The cell of the outline `0 5 2 6`. -/
def InY (b m H s0 N V F I X Z : ℝ) : Prop := 1 < b * X ∧ m < b * Z ∧ s0 < H * X + Z ∧ V < N * X + Z ∧ X + F * Z < 1 ∧ I * X + Z < 1

variable {a b m i d f J c k H s0 s G u K N V F I : ℝ}

theorem pos_ev {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < g e :=
  (hg.continuousAt.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

theorem lt_ev {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (l : g 0 < h 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), g e < h e := by
  refine (pos_ev (hh.sub hg) (sub_pos.2 l)).mono fun e he => sub_pos.1 he

namespace Facts

variable (W : Facts a b m i d f J c k H s0 s G u K N V F I)
include W

theorem b0 : 0 < b := zero_lt_one.trans W.b1

theorem j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)

theorem Kpos : 0 < K := by
  have h : K * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination b * W.B1 + d * W.C1
  exact pos_of_mul_pos_left (h ▸ W.K0) (sub_pos.2 W.L0).le

theorem K1 : K < 1 := W.KG.trans W.G1

theorem s1 : s < 1 := W.s01.trans W.s0'

theorem Vs : V < s := by
  have h : (i * b - d) * V = 1 - f - i * (a - m) := by linear_combination W.B6 - i * W.C6
  exact lt_of_mul_lt_mul_left (h ▸ W.v1) (sub_pos.2 W.di).le

theorem N1 : N < 1 := by
  have h : (i * b - d) * N = b * (1 - f) + d * (m - a) := by linear_combination b * W.B6 - d * W.C6
  refine lt_of_mul_lt_mul_left (a := i * b - d) ?_ (sub_pos.2 W.di).le
  have h1 := mul_lt_mul_of_pos_left (show m - a + 1 < b * s by linarith [W.wide]) W.d0
  have h2 := mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right W.d0 W.s1) W.b0
  have h3 := mul_lt_mul_of_pos_left W.bal W.b0
  linarith

theorem KN : K * N < 1 := by
  have h1 := mul_lt_mul_of_pos_left W.N1 W.Kpos
  linarith [W.K1]

theorem uKs : u < K * s := by
  have h : d * (s * K - u) * G = (1 - i) * (G - K) := by linear_combination (-K) * W.B0 + G * W.B1
  have h1 : 0 < d * (s * K - u) * G := h ▸ mul_pos W.j0 (sub_pos.2 W.KG)
  have h2 := pos_of_mul_pos_right (pos_of_mul_pos_left h1 W.G0.le) W.d0.le
  linarith

theorem F0 : F ≤ 0 := by
  refine nonpos_of_mul_nonpos_right (a := k) ?_ W.k0
  rw [W.hF]; linarith [W.Jc]

theorem IH : I < H := by
  have J0 : 0 < J := W.i0.trans W.iJ
  have h : J * (H - I) = c * (1 - s0) := by linear_combination W.e1 - W.hI
  have h1 : 0 < J * (H - I) := h ▸ mul_pos W.c0 (sub_pos.2 W.s0')
  exact sub_pos.1 (pos_of_mul_pos_right h1 J0.le)

theorem ad : 0 < b - a * d := by
  linarith [W.K0, W.di]

theorem ai : a * i < 1 := by
  have f0 : 0 < f := lt_of_lt_of_le (mul_pos W.i0 W.m0) W.fim
  have h1 := mul_lt_mul_of_pos_left W.wrong W.i0
  have h2 := mul_le_mul_of_nonneg_left W.fim W.j0.le
  have h3 : f * (i * (a - 1)) < f * (1 - i) := by linarith
  have h4 := lt_of_mul_lt_mul_left h3 f0.le
  linarith

/-- `q` is less than `s`. -/
theorem qs : (m - a + 1) / b < s := by
  rw [div_lt_iff₀ W.b0]; linarith [W.wide]

/-- The point `(x0, z0)` where the two lower edges of the first cell meet. -/
theorem vertex : ∃ x0 z0 : ℝ, (b - a * d) * x0 = 1 - a * i ∧ (b - a * d) * z0 = m - a * f ∧ 0 < x0 ∧ b * x0 < 1 ∧ x0 + K * z0 = u ∧
    N * x0 + z0 = V ∧ x0 + G * z0 < s * G ∧ x0 + z0 < (m - a + 1) / b := by
  have D := W.ad
  obtain ⟨x0, hx⟩ : ∃ z, z = (1 - a * i) / (b - a * d) := ⟨_, rfl⟩
  obtain ⟨z0, hz⟩ : ∃ z, z = (m - a * f) / (b - a * d) := ⟨_, rfl⟩
  have X : (b - a * d) * x0 = 1 - a * i := by rw [hx, mul_div_cancel₀ _ D.ne']
  have Z : (b - a * d) * z0 = m - a * f := by rw [hz, mul_div_cancel₀ _ D.ne']
  refine ⟨x0, z0, X, Z, hx ▸ div_pos (sub_pos.2 W.ai) D, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_mul_lt_mul_left (a := b - a * d) ?_ D.le
    have e : (b - a * d) * (b * x0) = b * (1 - a * i) := by linear_combination b * X
    have h := mul_lt_mul_of_pos_left W.di (zero_lt_one.trans W.a1)
    linarith
  · refine mul_left_cancel₀ D.ne' ?_
    linear_combination X + K * Z - W.C1 - a * W.B1
  · refine mul_left_cancel₀ D.ne' ?_
    linear_combination N * X + Z + W.C6 - a * W.B6
  · refine lt_of_mul_lt_mul_left (a := b - a * d) ?_ D.le
    have e : (b - a * d) * (x0 + G * z0) = 1 - a * i + G * (m - a * f) := by linear_combination X + G * Z
    have e2 : (b - a * d) * (s * G) - (1 - a * i + G * (m - a * f)) = a - 1 - G * (m - b * s) := by linear_combination a * W.B0
    have h1 := mul_lt_of_lt_one_left (show 0 < m - b * s by linarith [W.mb]) W.G1
    linarith [W.wide]
  · refine lt_of_mul_lt_mul_left (a := b - a * d) ?_ D.le
    have e : (b - a * d) * (x0 + z0) = 1 - a * i + (m - a * f) := by linear_combination X + Z
    have hq : b * ((m - a + 1) / b) = m - a + 1 := mul_div_cancel₀ _ W.b0.ne'
    have e2 : (b - a * d) * ((m - a + 1) / b) - (1 - a * i + (m - a * f)) = a * (i + f - 1 - d * ((m - a + 1) / b)) := by linear_combination hq
    have h1 := mul_lt_mul_of_pos_left (W.qs.trans W.s1) W.d0
    have h2 : 0 < a * (i + f - 1 - d * ((m - a + 1) / b)) := mul_pos (zero_lt_one.trans W.a1) (by linarith [W.bal])
    linarith

/-- From a point of the closed first cell to the open cell. -/
theorem open_of_closed {x1 z1 q : ℝ} (x0 : 0 ≤ x1) (z0 : 0 ≤ z1) (bx : b * x1 < 1) (up : x1 + G * z1 < s * G) (l1 : u ≤ x1 + K * z1)
    (l2 : V ≤ N * x1 + z1) (sq : x1 + z1 < q) : ∃ x z, InX b s G u K N V x z ∧ x + z < q := by
  have K1 := sub_pos.2 W.K1
  have N1 := sub_pos.2 W.N1
  have KN := sub_pos.2 W.KN
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), b * (x1 + e * (1 - K)) < 1 ∧ x1 + e * (1 - K) + G * (z1 + e * (1 - N)) < s * G ∧
      x1 + e * (1 - K) + (z1 + e * (1 - N)) < q ∧ 0 < e := by
    refine (lt_ev (by fun_prop) continuous_const (by simpa using bx)).and ((lt_ev (by fun_prop) continuous_const (by simpa using up)).and
      ((lt_ev (by fun_prop) continuous_const (by simpa using sq)).and self_mem_nhdsWithin))
  obtain ⟨e, h1, h2, h3, e0⟩ := h.exists
  have p1 := mul_pos e0 K1
  have p2 := mul_pos e0 N1
  have p3 := mul_pos e0 KN
  refine ⟨_, _, ⟨by linarith, by linarith, h1, h2, ?_, ?_⟩, h3⟩
  · have : x1 + e * (1 - K) + K * (z1 + e * (1 - N)) = x1 + K * z1 + e * (1 - K * N) := by ring
    linarith
  · have : N * (x1 + e * (1 - K)) + (z1 + e * (1 - N)) = N * x1 + z1 + e * (1 - K * N) := by ring
    linarith

/-- The first cell has a point below `x + z = q`. -/
theorem low_point : ∃ x z, InX b s G u K N V x z ∧ x + z < (m - a + 1) / b := by
  obtain ⟨x0, z0, X, Z, x00, bx, U1, V1, U0, Sq⟩ := W.vertex
  have D := W.ad
  rcases le_total (a * f) m with h | h
  · have z00 : 0 ≤ z0 := nonneg_of_mul_nonneg_right (Z ▸ sub_nonneg.2 h) D
    exact W.open_of_closed x00.le z00 bx U0 U1.ge V1.ge Sq
  · have z00 : z0 ≤ 0 := nonpos_of_mul_nonpos_right (Z ▸ sub_nonpos.2 h) D
    have ux : u ≤ x0 := by
      have := mul_nonpos_of_nonneg_of_nonpos W.Kpos.le z00
      linarith
    have uq : u < (m - a + 1) / b := by
      rw [lt_div_iff₀ W.b0]
      have h1 := mul_lt_of_lt_one_right W.m0 W.K1
      linarith [W.C1]
    refine W.open_of_closed (x1 := u) (z1 := 0) W.u0.le le_rfl (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ux W.b0.le) bx)
      (by simpa using W.uG) (by simp) ?_ (by simpa using uq)
    have e : N * u - V = -z0 * (1 - K * N) := by linear_combination (-N) * U1 + V1
    have := mul_nonneg (neg_nonneg.2 z00) (sub_pos.2 W.KN).le
    linarith

/-- The strict views of the second cell next to `(1 / b, s0 - H / b)`. -/
theorem y_point : ∀ᶠ e in 𝓝[>] (0 : ℝ), InY b m H s0 N V F I (1 / b + e) (s0 - H / b + (|H| + 1) * e) := by
  have b0 := W.b0
  have e1 : b * (1 / b) = 1 := mul_one_div_cancel b0.ne'
  have e2 : b * (H / b) = H := mul_div_cancel₀ _ b0.ne'
  have ib : 1 / b < 1 := (div_lt_one b0).2 W.b1
  have Zr : m / b ≤ s0 - H / b := by
    rw [div_le_iff₀ b0]; linarith [W.Zr]
  have m0 : 0 < m / b := div_pos W.m0 b0
  have V1 : V < N * (1 / b) + (s0 - H / b) := by
    have e : N * (1 / b) - V = (a - m) / b := by
      rw [W.C6]; field_simp; ring
    have : 0 < (a - m) / b + m / b := by
      rw [← add_div, sub_add_cancel]; exact div_pos (zero_lt_one.trans W.a1) b0
    linarith
  have U4 : 1 / b + F * (s0 - H / b) < 1 := by
    have := mul_nonpos_of_nonpos_of_nonneg W.F0 (m0.le.trans Zr)
    linarith
  have V4 : I * (1 / b) + (s0 - H / b) < 1 := by
    have h := mul_lt_mul_of_pos_right W.IH (one_div_pos.2 b0)
    have : H * (1 / b) = H / b := mul_one_div _ _
    linarith [W.s0']
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), V < N * (1 / b + e) + (s0 - H / b + (|H| + 1) * e) ∧ 1 / b + e + F * (s0 - H / b + (|H| + 1) * e) < 1 ∧
      I * (1 / b + e) + (s0 - H / b + (|H| + 1) * e) < 1 ∧ 0 < e :=
    (lt_ev continuous_const (by fun_prop) (by simpa using V1)).and ((lt_ev (by fun_prop) continuous_const (by simpa using U4)).and
      ((lt_ev (by fun_prop) continuous_const (by simpa using V4)).and self_mem_nhdsWithin))
  refine h.mono fun e ⟨h1, h2, h3, (e0 : 0 < e)⟩ => ?_
  have M0 : 0 < |H| + 1 := by positivity
  have p := mul_pos M0 e0
  refine ⟨?_, ?_, ?_, h1, h2, h3⟩
  · rw [mul_add, e1]; linarith [mul_pos b0 e0]
  · have := (div_le_iff₀ b0).1 Zr
    rw [mul_comm] at this ⊢
    linarith [mul_pos p b0]
  · have h4 : H * (1 / b + e) = H / b + H * e := by ring
    have h5 := mul_le_mul_of_nonneg_right (neg_le_abs H) e0.le
    have h6 : (|H| + 1) * e = |H| * e + e := by ring
    linarith

/-- The first slack is positive, and `L = (i + f - 1) / d` is above the sum of the point of the second cell. -/
theorem hb : 1 / b < i / d := by
  rw [div_lt_div_iff₀ W.b0 W.d0]; linarith [W.di]

theorem L_eq : (i + f - 1) / d = s0 + (1 - H) * (i / d) := by
  have d0 := W.d0.ne'
  field_simp
  linear_combination W.e2

/-- The three slacks of `T - v` at the point `(1 / b, s0 - H / b)`. -/
theorem slacks : 1 / b < i / d ∧ s0 - H / b < f / d ∧ 1 / b + (s0 - H / b) < (i + f - 1) / d := by
  have h3 : 1 / b + (s0 - H / b) < (i + f - 1) / d := by
    have e : 1 / b + (s0 - H / b) = s0 + (1 - H) * (1 / b) := by ring
    rw [W.L_eq, e]
    linarith [mul_lt_mul_of_pos_left W.hb (sub_pos.2 W.H1)]
  refine ⟨W.hb, ?_, h3⟩
  have e : f / d = (i + f - 1) / d + (1 - i) / d := by ring
  have h1 : 0 < (1 - i) / d := div_pos W.j0 W.d0
  have h2 : 0 < 1 / b := one_div_pos.2 W.b0
  linarith

theorem InX_z {x z : ℝ} (h : InX b s G u K N V x z) : z < s ∧ b * z < m := by
  obtain ⟨x0, z0, -, up, -, -⟩ := h
  have h1 : G * z < G * s := by linarith
  have h2 := lt_of_mul_lt_mul_left h1 W.G0.le
  exact ⟨h2, (mul_lt_mul_of_pos_left h2 W.b0).trans W.mb⟩

theorem r_le : m / b ≤ s0 - H / b := by
  have b0 := W.b0
  have e2 : b * (H / b) = H := mul_div_cancel₀ _ b0.ne'
  rw [div_le_iff₀ b0]; linarith [W.Zr]

theorem sZ : s < s0 - H / b :=
  lt_of_lt_of_le ((lt_div_iff₀ W.b0).2 (by linarith [W.mb])) W.r_le

/-- **The numbers of the three views for `δ < 0`.** `v = e (x, z)`, `v' = (x, z)`, `T = (1 / b + e, s0 - H / b + (|H| + 1) e)`. -/
theorem plan_neg : ∃ x z, InX b s G u K N V x z ∧ x + z < (m - a + 1) / b ∧ ∃ X Z e : ℝ, 0 < e ∧ e < 1 ∧ InY b m H s0 N V F I X Z ∧
    x ≤ X ∧ z ≤ Z ∧ X - e * x < (1 - e) * (i / d) ∧ Z - e * z < (1 - e) * (f / d) ∧ (X - e * x) + (Z - e * z) < (1 - e) * ((i + f - 1) / d) := by
  obtain ⟨x, z, h, sq⟩ := W.low_point
  refine ⟨x, z, h, sq, ?_⟩
  obtain ⟨s1, s2, s3⟩ := W.slacks
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 1 ∧ InY b m H s0 N V F I (1 / b + e) (s0 - H / b + (|H| + 1) * e) ∧
      (1 / b + e) - e * x < (1 - e) * (i / d) ∧ (s0 - H / b + (|H| + 1) * e) - e * z < (1 - e) * (f / d) ∧
      ((1 / b + e) - e * x) + ((s0 - H / b + (|H| + 1) * e) - e * z) < (1 - e) * ((i + f - 1) / d) :=
    Filter.Eventually.and self_mem_nhdsWithin ((lt_ev continuous_id continuous_const (by simp)).and (W.y_point.and
      ((lt_ev (by fun_prop) (by fun_prop) (by simpa using s1)).and ((lt_ev (by fun_prop) (by fun_prop) (by simpa using s2)).and
        (lt_ev (by fun_prop) (by fun_prop) (by simpa using s3))))))
  obtain ⟨e, e0, e1, hY, t1, t2, t3⟩ := ev.exists
  have b0 := W.b0
  have xb : x < 1 / b := by
    rw [lt_div_iff₀ b0, mul_comm]; exact h.2.2.1
  have zr : z < m / b := by
    rw [lt_div_iff₀ b0, mul_comm]; exact (W.InX_z h).2
  have p : 0 < (|H| + 1) * e := mul_pos (by positivity) e0
  exact ⟨_, _, e, e0, e1, hY, by linarith, by linarith [W.r_le], t1, t2, t3⟩

/-- **The numbers of the three views for `δ > 0`.** `v = (1 - ρ) (x, z)`, `v' = (x', z')`, `T = (X, Z)`, where `z'` is fixed by `x' + z' = (1 - ρ) (x + z) + ρ (1 - J - k) / c`. -/
theorem plan_pos (am : a * f < m)
    (eight : d * (1 - J) * (b * (s0 - s) + 1 - H) * (b - a * d) < b * c * (1 - i) * (s * (b - a * d) - (1 - a * i + (m - a * f)))) :
    ∃ ρ x z x' z' X Z : ℝ, 0 < ρ ∧ ρ < 1 ∧ InX b s G u K N V x z ∧ InX b s G u K N V x' z' ∧ InY b m H s0 N V F I X Z ∧
      x' ≤ X ∧ z' ≤ Z ∧ X - (1 - ρ) * x < ρ * (i / d) ∧ Z - (1 - ρ) * z < ρ * (f / d) ∧ (X - (1 - ρ) * x) + (Z - (1 - ρ) * z) < ρ * ((i + f - 1) / d) ∧
      z' - (1 - ρ) * z = (1 - ρ) * x + ρ * ((1 - J - k) / c) - x' ∧ 0 < x' - (1 - ρ) * x ∧ c * (x' - (1 - ρ) * x) < ρ * (1 - J) := by
  obtain ⟨x0, z0, X0, Z0, x00, bx0, U1, V1, -, -⟩ := W.vertex
  have D := W.ad
  have b0 := W.b0
  have c0 := W.c0
  have j0 := W.j0
  have G0 := W.G0
  have J1 : 0 < 1 - J := sub_pos.2 W.J1
  have z00 : 0 < z0 := pos_of_mul_pos_right (Z0 ▸ sub_pos.2 am) D.le
  obtain ⟨g0, hg⟩ : ∃ t, t = (1 - J) / c := ⟨_, rfl⟩
  obtain ⟨T0, hT⟩ : ∃ t, t = (1 - J - k) / c := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ t, t = (i + f - 1) / d := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ t, t = s0 - s + (1 - H) * (1 / b) := ⟨_, rfl⟩
  have g00 : 0 < g0 := hg ▸ div_pos J1 c0
  have cg : c * g0 = 1 - J := by rw [hg]; exact mul_div_cancel₀ _ c0.ne'
  have cT : c * T0 = 1 - J - k := by rw [hT]; exact mul_div_cancel₀ _ c0.ne'
  obtain ⟨w, hw⟩ : ∃ t, t = s - T0 := ⟨_, rfl⟩
  have Gw : G * w = g0 * (1 - G) := by
    refine mul_left_cancel₀ c0.ne' ?_
    rw [hw]; linear_combination W.A0 - G * cT - (1 - G) * cg
  have w0 : 0 < w := pos_of_mul_pos_right (Gw ▸ mul_pos g00 (sub_pos.2 W.G1)) G0.le
  have hLs : L - s = s0 - s + (1 - H) * (i / d) := by rw [hL, W.L_eq]; ring
  have Ls : 0 < L - s := by
    rw [hLs]
    exact add_pos (sub_pos.2 W.s01) (mul_pos (sub_pos.2 W.H1) (div_pos W.i0 W.d0))
  have A0' : 0 < A := hA ▸ add_pos (sub_pos.2 W.s01) (mul_pos (sub_pos.2 W.H1) (one_div_pos.2 b0))
  have AL : A < L - s := by
    rw [hLs, hA]; linarith [mul_lt_mul_of_pos_left W.hb (sub_pos.2 W.H1)]
  have dL : d * (L - s) = f - d * s - (1 - i) := by
    have : d * L = i + f - 1 := by rw [hL]; exact mul_div_cancel₀ _ W.d0.ne'
    linear_combination this
  have GLs : d * (L - s) * G = (1 - i) * (1 - G) := by
    rw [dL]; linear_combination W.B0
  -- the scale
  have key : A * w < (s - (x0 + z0)) * (L - s) := by
    have e1 : w * (c * (1 - i)) = (1 - J) * (d * (L - s)) := by
      refine mul_left_cancel₀ G0.ne' ?_
      linear_combination c * (1 - i) * Gw - (1 - J) * GLs + (1 - i) * (1 - G) * cg
    have e2 : b * A = b * (s0 - s) + 1 - H := by
      rw [hA]; field_simp; ring
    have e3 : (b - a * d) * (s - (x0 + z0)) = s * (b - a * d) - (1 - a * i + (m - a * f)) := by linear_combination -X0 - Z0
    rw [← e2, ← e3] at eight
    have h : (b * (b - a * d) * (c * (1 - i))) * (A * w) < (b * (b - a * d) * (c * (1 - i))) * ((s - (x0 + z0)) * (L - s)) := by
      have l : (b * (b - a * d) * (c * (1 - i))) * (A * w) = (d * (1 - J) * (b * A) * (b - a * d)) * (L - s) := by
        linear_combination b * (b - a * d) * A * e1
      rw [l]
      have := mul_lt_mul_of_pos_right eight Ls
      linarith
    exact lt_of_mul_lt_mul_left h (mul_pos (mul_pos b0 D) (mul_pos c0 j0)).le
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, A / (L - s) < ρ ∧ ρ < min 1 ((s - (x0 + z0)) / w) := by
    refine exists_between (lt_min ((div_lt_one Ls).2 AL) ?_)
    rw [div_lt_div_iff₀ Ls w0]; exact key
  have ρ1 : ρ < 1 := r2.trans_le (min_le_left _ _)
  have ρ0 : 0 < ρ := (div_pos A0' Ls).trans r1
  have ρA : A < ρ * (L - s) := (div_lt_iff₀ Ls).1 r1
  have ρS : ρ * w < s - (x0 + z0) := (lt_div_iff₀ w0).1 (r2.trans_le (min_le_right _ _))
  -- the point of `v'`
  obtain ⟨M, hM⟩ : ∃ t, t = s - ρ * w := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ t, t = min x0 (ρ * g0) := ⟨_, rfl⟩
  have x10 : 0 < x1 := hx1 ▸ lt_min x00 (mul_pos ρ0 g00)
  have x1x : x1 ≤ x0 := hx1 ▸ min_le_left _ _
  have x1g : x1 ≤ ρ * g0 := hx1 ▸ min_le_right _ _
  have zz : z0 < M - x1 := by linarith
  have low : u < x1 + K * (M - x1) ∧ V < N * x1 + (M - x1) := by
    rcases le_total x0 (ρ * g0) with h | h
    · rw [min_eq_left h] at hx1
      subst hx1
      exact ⟨by linarith [mul_lt_mul_of_pos_left zz W.Kpos], by linarith⟩
    · rw [min_eq_right h] at hx1
      have e : G * (M - x1) = G * s - x1 := by
        rw [hM, hx1]; linear_combination (-ρ) * Gw
      have h1 : u < x1 + K * (M - x1) := by
        have h2 : G * (x1 + K * (M - x1) - u) = x1 * (G - K) + G * (K * s - u) := by linear_combination K * e
        have h3 : 0 < G * (x1 + K * (M - x1) - u) := h2 ▸ add_pos (mul_pos x10 (sub_pos.2 W.KG)) (mul_pos G0 (sub_pos.2 W.uKs))
        linarith [pos_of_mul_pos_right h3 G0.le]
      refine ⟨h1, ?_⟩
      have h2 : u - K * V = x0 * (1 - K * N) := by linear_combination (-1 : ℝ) * U1 + K * V1
      have h3 := mul_le_mul_of_nonneg_right x1x (sub_pos.2 W.KN).le
      have h4 : K * V < K * (N * x1 + (M - x1)) := by linarith
      exact lt_of_mul_lt_mul_left h4 W.Kpos.le
  have bx1 : b * x1 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left x1x b0.le) bx0
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun e => M - (1 - ρ) * (2 / G - 1) * e ^ 2 - x1 + e := ⟨_, rfl⟩
  have zc : Continuous z := by rw [hz]; fun_prop
  have z00' : z 0 = M - x1 := by rw [hz]; simp
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun e => s - 2 / G * e ^ 2 := ⟨_, rfl⟩
  have yc : Continuous y := by rw [hy]; fun_prop
  have y0 : y 0 = s := by rw [hy]; simp
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun e => s0 - H / b + (|H| + 1) * e := ⟨_, rfl⟩
  have Zc : Continuous Z := by rw [hZ]; fun_prop
  have Z00 : Z 0 = s0 - H / b := by rw [hZ]; simp
  have sZ := W.sZ
  have Ms : M < s := by rw [hM]; linarith [mul_pos ρ0 w0]
  have t1 : 1 / b < ρ * (i / d) := by
    have h : A / (L - s) * (i / d) - 1 / b = (s0 - s) * (i / d - 1 / b) / (L - s) := by
      rw [div_mul_eq_mul_div, div_sub' Ls.ne', hA, hLs]; ring
    have h1 : 0 < (s0 - s) * (i / d - 1 / b) / (L - s) := div_pos (mul_pos (sub_pos.2 W.s01) (sub_pos.2 W.hb)) Ls
    have h2 := mul_lt_mul_of_pos_right r1 (div_pos W.i0 W.d0)
    linarith
  have t3 : 1 / b + (s0 - H / b) - (1 - ρ) * s < ρ * L := by
    have e : 1 / b + (s0 - H / b) - (1 - ρ) * s = A + ρ * s := by rw [hA]; ring
    linarith
  have t2 : s0 - H / b - (1 - ρ) * s < ρ * (f / d) := by
    have e : ρ * (f / d) = ρ * L + ρ * ((1 - i) / d) := by rw [hL]; ring
    have h1 : 0 < ρ * ((1 - i) / d) := mul_pos ρ0 (div_pos j0 W.d0)
    have h2 : 0 < 1 / b := one_div_pos.2 b0
    linarith
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ InY b m H s0 N V F I (1 / b + e) (Z e) ∧ 0 < y e ∧ b * e ^ 2 < 1 ∧ u < e ^ 2 + K * y e ∧
      V < N * e ^ 2 + y e ∧ 0 < x1 - e ∧ 0 < z e ∧ u < (x1 - e) + K * z e ∧ V < N * (x1 - e) + z e ∧
      (1 / b + e) - (1 - ρ) * e ^ 2 < ρ * (i / d) ∧ Z e - (1 - ρ) * y e < ρ * (f / d) ∧
      ((1 / b + e) - (1 - ρ) * e ^ 2) + (Z e - (1 - ρ) * y e) < ρ * L ∧ z e < Z e ∧ 0 < x1 - e - (1 - ρ) * e ^ 2 := by
    have hY : ∀ᶠ e in 𝓝[>] (0 : ℝ), InY b m H s0 N V F I (1 / b + e) (Z e) := by rw [hZ]; exact W.y_point
    refine Filter.Eventually.and self_mem_nhdsWithin (hY.and ?_)
    refine (lt_ev continuous_const yc (by rw [y0]; exact W.s10)).and ((lt_ev (by fun_prop) continuous_const (by simp)).and ?_)
    refine (lt_ev continuous_const (by fun_prop) (by simp [y0, W.uKs])).and ((lt_ev continuous_const (by fun_prop) (by simp [y0, W.Vs])).and ?_)
    refine (lt_ev continuous_const (by fun_prop) (by simpa using x10)).and ?_
    refine (lt_ev continuous_const zc (by rw [z00']; exact z00.trans zz)).and ?_
    refine (lt_ev continuous_const (by fun_prop) (by simpa [z00'] using low.1)).and ?_
    refine (lt_ev continuous_const (by fun_prop) (by simpa [z00'] using low.2)).and ?_
    refine (lt_ev (by fun_prop) continuous_const (by simpa using t1)).and ?_
    refine (lt_ev (by fun_prop) continuous_const (by simpa [y0, Z00] using t2)).and ?_
    refine (lt_ev (by fun_prop) continuous_const (by simp only [y0, Z00]; norm_num; rw [one_div] at t3; linarith)).and ?_
    refine (lt_ev zc Zc (by rw [z00', Z00]; linarith)).and ?_
    exact lt_ev continuous_const (by fun_prop) (by simpa using x10)
  obtain ⟨e, e0, hY, y1, be, l1, l2, x2, z1, l3, l4, s1, s2, s3, zZ, xx⟩ := ev.exists
  have e2 : 0 < e ^ 2 := pow_pos e0 2
  have ze : z e = M - (1 - ρ) * (2 / G - 1) * e ^ 2 - x1 + e := by rw [hz]
  have ye : y e = s - 2 / G * e ^ 2 := by rw [hy]
  have Gy : G * y e = G * s - 2 * e ^ 2 := by rw [ye]; field_simp
  have Gz : G * z e = G * M - (1 - ρ) * (2 - G) * e ^ 2 - G * x1 + G * e := by
    rw [ze]; field_simp
  have h1 : InX b s G u K N V (e ^ 2) (y e) := ⟨e2, y1, be, by linarith, l1, l2⟩
  have h2 : InX b s G u K N V (x1 - e) (z e) := by
    refine ⟨x2, z1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) b0.le) bx1, ?_, l3, l4⟩
    have h3 : G * M = G * s - ρ * (g0 * (1 - G)) := by rw [hM]; linear_combination (-ρ) * Gw
    have h4 := mul_le_mul_of_nonneg_right x1g (sub_pos.2 W.G1).le
    have h5 := mul_pos e0 (sub_pos.2 W.G1)
    have h6 : 0 ≤ (1 - ρ) * (2 - G) * e ^ 2 := mul_nonneg (mul_nonneg (sub_pos.2 ρ1).le (by linarith [W.G1])) e2.le
    linarith
  refine ⟨ρ, _, _, _, _, _, _, ρ0, ρ1, h1, h2, hY, ?_, zZ.le, s1, s2, hL ▸ s3, ?_, ?_, ?_⟩
  · have : x1 < 1 / b := by rw [lt_div_iff₀ b0, mul_comm]; exact bx1
    linarith
  · have : z e = (1 - ρ) * (e ^ 2 + y e) + ρ * T0 - (x1 - e) := by
      rw [ze, ye, hM, hw]; ring
    rw [← hT]; linear_combination this
  · exact xx
  · have h3 : x1 - e - (1 - ρ) * e ^ 2 < ρ * g0 := by
      have := mul_nonneg (sub_pos.2 ρ1).le e2.le
      linarith
    have h4 := mul_lt_mul_of_pos_left h3 c0
    have h5 : c * (ρ * g0) = ρ * (1 - J) := by rw [← cg]; ring
    linarith

end Facts

end MinimalityExtra.ThreeViewInequalities
