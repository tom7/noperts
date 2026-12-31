module

public import MinimalityExtra.TricappedOneCloseFaceRows

/-!
# A family of combinations of the eight inequalities

The eight inequalities of `Minimality.OneClose.eightRows` are added with coefficients that depend on two free numbers `u` and `x`
(`Nums.identity`). The sum is a positive multiple of `m.m` with the sign that is impossible if `T W₀ < H I` or `0 < G₀`. These are
two conditions on the numbers of the caps alone.

In the letters below `a = d₁`, `b = b₃₁`, `c = d₃`, `n = b₃₂ - d₃`, `k = b₁₂ / b₃₂` and `z = b₁₃ b₃₁ / d₃ - d₁`.

* `Nums.Dom.false_of_gram`: the eight inequalities contradict each other if one of the two conditions is true.
* `Shape.dom`, `Rows.gram`: the numbers and the inequalities of the solid in these letters.
-/

@[expose] public section

open scoped RealInnerProductSpace
open MinimalityExtra

namespace Minimality.OneClose

noncomputable section

/-- The six numbers of a shape. -/
structure Nums where
  a : ℝ
  b : ℝ
  c : ℝ
  n : ℝ
  k : ℝ
  z : ℝ

namespace Nums

variable (s : Nums)

def t : ℝ := s.c / s.b
def d : ℝ := s.a - s.k * (s.c + s.n)
def e : ℝ := s.b + s.n
def E : ℝ := s.b / s.e
def N : ℝ := s.n / s.e
def F : ℝ := 1 + s.e
def D : ℝ := s.a + s.b
def P : ℝ := 1 + s.t * (s.a + s.z) - s.d
def I : ℝ := s.a + s.z * s.D * s.N / s.a
def B0 : ℝ := s.z * s.N * (1 - 1 / s.a)
def C0 : ℝ := s.z * s.E * (1 - s.n / s.a)
def l0 : ℝ := s.k - 1
def K : ℝ := s.b * s.l0 / (s.D + s.z)
def J0 : ℝ := s.z * s.E * (s.D - 1 + s.n / s.a) / (s.D + s.z)
def U : ℝ := s.a - s.n * s.k - 1
def T : ℝ := s.D * (s.P - s.F) / (s.F * s.z) - 1
def La : ℝ := s.D * (s.D + s.z) / s.z + s.b * s.T
def J (u : ℝ) : ℝ := s.J0 + s.K * u / s.b
def X (u : ℝ) : ℝ := 1 - s.I / s.E + s.B0 + s.F * u / s.b + s.J u
def H (u : ℝ) : ℝ := (s.U - s.P * s.K / s.F) * u / s.b - s.B0 - s.P / s.F * s.J0
def W0 : ℝ := s.X s.I - s.P
def G0 : ℝ := (s.U - s.P * s.K / s.F) * (s.P - 1 + s.I / s.E - s.B0) - (s.F + s.K) * s.B0 - (s.P + s.U) * s.J0
def V : ℝ := 1 - s.n * s.k / s.a
def j : ℝ := 1 + s.b * s.k / s.a

/-- The domain. -/
structure Dom : Prop where
  c1 : 1 ≤ s.c
  cb : s.c < s.b
  n0 : 0 ≤ s.n
  d0 : 0 ≤ s.d
  z0 : 0 < s.z
  zu : s.z * s.c ≤ s.a * (s.b - s.c)
  s0 : s.e < s.t * s.a - s.d

/-! ### The identity -/

/-- **The identity**, in the six products `mm, mg, my, gg, gy, yy` of `m`, `g = l - m - t (w - m)` and `y = t (w - m)`. -/
theorem identity (ha : s.a ≠ 0) (hb : s.b ≠ 0) (he : s.e ≠ 0) (hF : s.F ≠ 0) (hDz : s.D + s.z ≠ 0) (hz : s.z ≠ 0)
    (u x mm mg my gg gy yy : ℝ) :
    let mk := mm + s.a * mg + s.D * my
    let gk := mg + s.a * gg + s.D * gy
    let A2 := -mm - 2 * s.a * mg + (s.z - s.D) * my - s.a ^ 2 * gg + s.a * (s.z - s.D) * gy + s.z * s.D * yy
    let δ := s.X u - x
    A2 + x * mk + (s.I - u) / s.b * (s.e * mk + s.b * gk)
      + s.a * u / s.b * (-s.V * mm - mg - s.j * my + s.b * s.V * mg + s.b * gg + s.b * s.j * gy)
      - s.z * s.D * (my + s.N * mg + gy + s.N * gg + yy + s.N * gy)
      - s.b * (u * s.l0 - s.C0) * gy
      + (s.J u + s.D * δ / s.z) / s.F * (s.F * (-mm - s.a * mg + s.z * my) - s.P * (-mm + s.b * mg))
      + (s.La * δ - s.b * s.H u) * mg + (s.H u - s.T * δ) * mm = 0 := by
  intro mk gk A2 δ
  simp only [mk, gk, A2, δ, La, T, H, X, J, J0, K, C0, B0, I, V, j, E, N]
  field_simp
  simp only [U, l0, F, D, e]
  ring

/-! ### Signs -/

namespace Dom

variable {s} (h : s.Dom)
include h

theorem c_pos : 0 < s.c := by linarith only [h.c1]
theorem b_pos : 0 < s.b := h.c_pos.trans h.cb
theorem b_gt : 1 < s.b := h.c1.trans_lt h.cb
theorem t_pos : 0 < s.t := div_pos h.c_pos h.b_pos
theorem t_lt : s.t < 1 := (div_lt_one h.b_pos).2 h.cb
theorem tb : s.t * s.b = s.c := div_mul_cancel₀ _ h.b_pos.ne'
theorem e_pos : 0 < s.e := add_pos_of_pos_of_nonneg h.b_pos h.n0
theorem e_lt : s.e < s.t * s.a := by linarith only [h.s0, h.d0]

theorem a_pos : 0 < s.a := pos_of_mul_pos_right (h.e_pos.trans h.e_lt) h.t_pos.le

theorem e_lt_a : s.e < s.a := h.e_lt.trans (mul_lt_of_lt_one_left h.a_pos h.t_lt)
theorem n_lt_a : s.n < s.a := by
  have := h.e_lt_a; unfold Nums.e at this; linarith only [this, h.b_pos]

theorem E_pos : 0 < s.E := div_pos h.b_pos h.e_pos
theorem N_nonneg : 0 ≤ s.N := div_nonneg h.n0 h.e_pos.le
theorem EN : s.E + s.N = 1 := by
  rw [E, N, ← add_div]; exact div_self h.e_pos.ne'
theorem E_le : s.E ≤ 1 := by linarith only [h.EN, h.N_nonneg]
theorem F_pos : 0 < s.F := by unfold Nums.F; linarith only [h.e_pos]
theorem D_pos : 0 < s.D := add_pos h.a_pos h.b_pos
theorem D_gt : 1 < s.D := by unfold Nums.D; linarith only [h.a_pos, h.b_gt]
theorem Dz_pos : 0 < s.D + s.z := add_pos h.D_pos h.z0

theorem kc : s.b < s.k * s.c := by
  by_contra hc
  have hb := h.b_pos
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg h.c_pos h.n0
  have ta : s.b * s.e < s.c * s.a := by
    have := mul_lt_mul_of_pos_left h.e_lt hb
    have e : s.b * (s.t * s.a) = s.c * s.a := by rw [← h.tb]; ring
    linarith only [this, e]
  have s0 : s.b * s.e < s.c * s.a - s.b * s.d := by
    have := mul_lt_mul_of_pos_left h.s0 hb
    have e : s.b * (s.t * s.a - s.d) = s.c * s.a - s.b * s.d := by rw [← h.tb]; ring
    linarith only [this, e]
  unfold Nums.d at s0
  unfold Nums.e at s0 ta
  have m := mul_le_mul_of_nonneg_left (not_lt.1 hc) (mul_nonneg hb.le cn.le)
  have s1 := mul_lt_mul_of_pos_left s0 h.c_pos
  have : (s.c * s.a - s.b * s.n) * (s.b - s.c) < 0 := by linear_combination m + s1
  have pos : 0 < s.c * s.a - s.b * s.n := by nlinarith only [ta, mul_pos hb hb]
  exact absurd (mul_pos pos (sub_pos.2 h.cb)) this.not_gt

theorem k_gt : 1 < s.k := by
  have := h.cb.trans h.kc
  exact (lt_mul_iff_one_lt_left h.c_pos).1 this
theorem l0_pos : 0 < s.l0 := sub_pos.2 h.k_gt
theorem K_pos : 0 < s.K := div_pos (mul_pos h.b_pos h.l0_pos) h.Dz_pos

theorem J0_pos : 0 < s.J0 := by
  refine div_pos (mul_pos (mul_pos h.z0 h.E_pos) ?_) h.Dz_pos
  have := div_nonneg h.n0 h.a_pos.le
  linarith only [this, h.D_gt]

theorem J_pos {u : ℝ} (u0 : 0 ≤ u) : 0 < s.J u :=
  add_pos_of_pos_of_nonneg h.J0_pos (div_nonneg (mul_nonneg h.K_pos.le u0) h.b_pos.le)

theorem C0_pos : 0 < s.C0 :=
  mul_pos (mul_pos h.z0 h.E_pos) (sub_pos.2 ((div_lt_one h.a_pos).2 h.n_lt_a))

theorem U_gt : s.c * s.l0 ≤ s.U := by
  have e : s.U - s.c * s.l0 = s.d + (s.c - 1) := by simp only [U, l0, d]; ring
  linarith only [e, h.d0, h.c1]

theorem U_pos : 0 < s.U := (mul_pos h.c_pos h.l0_pos).trans_le h.U_gt

theorem U_lt : s.U < s.a := by
  have := mul_nonneg h.n0 (zero_le_one.trans h.k_gt.le)
  unfold Nums.U; linarith only [this]

theorem T_pos : 0 < s.T := by
  have s0 : 0 < s.t * s.a - s.d - s.e := by linarith only [h.s0]
  have e : s.D * (s.P - s.F) - s.F * s.z
      = s.D * (s.t * s.a - s.d - s.e) + s.z * (s.t * s.a - s.d - s.e + s.d + s.c - 1) := by
    simp only [D, P, F]; linear_combination s.z * h.tb
  have : 0 < s.D * (s.P - s.F) - s.F * s.z := by
    rw [e]
    exact add_pos (mul_pos h.D_pos s0) (mul_pos h.z0 (by linarith only [s0, h.d0, h.c1]))
  unfold Nums.T
  rw [sub_pos, one_lt_div (mul_pos h.F_pos h.z0)]
  linarith only [this]

theorem La_ge : s.D * (s.D + s.z) / s.z ≤ s.La :=
  le_add_of_nonneg_right (mul_nonneg h.b_pos.le h.T_pos.le)

theorem La_pos : 0 < s.La := (div_pos (mul_pos h.D_pos h.Dz_pos) h.z0).trans_le h.La_ge

theorem I_ge : s.a ≤ s.I :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg h.z0.le h.D_pos.le) h.N_nonneg) h.a_pos.le)

/-- `umin < a`, in the sharper form that is needed for `X umin < P`. -/
theorem umin_le : s.C0 / s.l0 ≤ s.a * s.E * (s.c + s.n) / (s.b + s.c + s.n) := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hc := h.c_pos
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg hc h.n0
  have q : 0 < s.b + s.c + s.n := by linarith only [hb, cn]
  have l : (s.b - s.c) * (s.b + s.c + s.n) ≤ s.l0 * (s.c * (s.c + s.n)) := by
    have s0 : s.b * s.e ≤ s.c * s.a - s.b * s.d := by
      have := mul_lt_mul_of_pos_left h.s0 hb
      have e : s.b * (s.t * s.a - s.d) = s.c * s.a - s.b * s.d := by rw [← h.tb]; ring
      linarith only [this, e]
    have ta : s.b * s.e ≤ s.c * s.a := by linarith only [s0, mul_nonneg hb.le h.d0]
    unfold Nums.d at s0
    unfold Nums.e at s0 ta
    have m1 := mul_le_mul_of_nonneg_left s0 hc.le
    have m2 := mul_le_mul_of_nonneg_left ta (sub_nonneg.2 h.cb.le)
    have : s.b * ((s.b - s.c) * (s.b + s.c + s.n)) ≤ s.b * (s.l0 * (s.c * (s.c + s.n))) := by
      unfold Nums.l0
      nlinarith only [m1, m2, mul_nonneg (mul_nonneg (sub_nonneg.2 h.cb.le) hc.le) (add_nonneg hb.le h.n0)]
    exact le_of_mul_le_mul_left this hb
  have C : s.C0 ≤ s.E * (s.b - s.c) / s.c * s.a := by
    have z : s.z ≤ s.a * (s.b - s.c) / s.c := (le_div_iff₀ hc).2 h.zu
    have m : 0 ≤ s.E * (1 - s.n / s.a) :=
      mul_nonneg h.E_pos.le (sub_nonneg.2 ((div_le_one ha).2 h.n_lt_a.le))
    have := mul_le_mul_of_nonneg_right z m
    have e : s.a * (s.b - s.c) / s.c * (s.E * (1 - s.n / s.a)) = s.E * (s.b - s.c) / s.c * (s.a - s.n) := by
      field_simp
    have e' : s.C0 = s.z * (s.E * (1 - s.n / s.a)) := by unfold Nums.C0; ring
    have le : s.E * (s.b - s.c) / s.c * (s.a - s.n) ≤ s.E * (s.b - s.c) / s.c * s.a :=
      mul_le_mul_of_nonneg_left (by linarith only [h.n0])
        (div_nonneg (mul_nonneg h.E_pos.le (sub_nonneg.2 h.cb.le)) hc.le)
    linarith only [this, e, e', le]
  rw [div_le_div_iff₀ h.l0_pos q]
  refine (mul_le_mul_of_nonneg_right C q.le).trans ?_
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ s.E * s.a / s.c from div_nonneg (mul_nonneg h.E_pos.le ha.le) hc.le)
  have e1 : s.E * s.a / s.c * ((s.b - s.c) * (s.b + s.c + s.n)) = s.E * (s.b - s.c) / s.c * s.a * (s.b + s.c + s.n) := by ring
  have e2 : s.E * s.a / s.c * (s.l0 * (s.c * (s.c + s.n))) = s.a * s.E * (s.c + s.n) * s.l0 := by
    field_simp
  linarith only [this, e1, e2]

theorem umin_lt : s.C0 / s.l0 < s.a := by
  refine h.umin_le.trans_lt ?_
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg h.c_pos h.n0
  rw [div_lt_iff₀ (by linarith only [h.b_pos, cn])]
  have := mul_le_mul_of_nonneg_right h.E_le (mul_nonneg h.a_pos.le cn.le)
  have := mul_pos h.a_pos h.b_pos
  nlinarith

theorem X_umin : s.X (s.C0 / s.l0) < s.P := by
  have ha := h.a_pos
  have hb := h.b_pos
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg h.c_pos h.n0
  have q : 0 < s.b + s.c + s.n := by linarith only [hb, cn]
  have eJ : s.J (s.C0 / s.l0) = s.z * s.E * s.D / (s.D + s.z) := by
    have l := h.l0_pos.ne'
    have dz := h.Dz_pos.ne'
    have b := hb.ne'
    have a := ha.ne'
    unfold Nums.J Nums.K Nums.J0 Nums.C0
    field_simp
    ring
  have I1 : s.a / s.E ≤ s.I / s.E - s.B0 := by
    have e : s.I / s.E - s.B0 - s.a / s.E = s.z * s.N * ((s.D * s.e - s.a * s.b) / (s.a * s.b) + 1 / s.a) := by
      have := ha.ne'; have := hb.ne'; have := h.e_pos.ne'
      unfold Nums.I Nums.B0 Nums.E
      field_simp
      ring
    have : s.a * s.b ≤ s.D * s.e := by
      unfold Nums.D Nums.e
      nlinarith only [mul_nonneg ha.le h.n0, mul_nonneg hb.le h.n0, mul_pos hb hb]
    have : 0 ≤ s.z * s.N * ((s.D * s.e - s.a * s.b) / (s.a * s.b) + 1 / s.a) :=
      mul_nonneg (mul_nonneg h.z0.le h.N_nonneg) (add_nonneg (div_nonneg (sub_nonneg.2 this) (mul_pos ha hb).le)
        (div_nonneg zero_le_one ha.le))
    linarith only [e, this]
  have aE : s.a / s.E = s.a + s.a * s.n / s.b := by
    have := hb.ne'
    unfold Nums.E Nums.e
    field_simp
  have F1 : s.F * (s.C0 / s.l0) / s.b ≤ s.a * (s.c + s.n) / s.b := by
    refine div_le_div_of_nonneg_right ?_ hb.le
    refine (mul_le_mul_of_nonneg_left h.umin_le h.F_pos.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ q]
    have FE : s.F * s.E ≤ s.b + s.c + s.n := by
      have e : s.F * s.E = s.b + s.E := by
        have := h.e_pos.ne'
        unfold Nums.F Nums.E
        field_simp
        ring
      linarith only [e, h.E_le, h.c1, h.n0]
    have := mul_le_mul_of_nonneg_left FE (mul_nonneg ha.le cn.le)
    nlinarith only [this]
  have J1 : s.z * s.E * s.D / (s.D + s.z) ≤ s.z * s.D / (s.D + s.z) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h.D_pos.le) h.Dz_pos.le
    exact mul_le_of_le_one_right h.z0.le h.E_le
  have J2 : s.z * s.D / (s.D + s.z) ≤ s.t * s.z + s.a * (1 - s.t) := by
    have zt : s.z * s.t ≤ s.a * (1 - s.t) := by
      refine le_of_mul_le_mul_right ?_ hb
      have e1 : s.z * s.t * s.b = s.z * s.c := by rw [← h.tb]; ring
      have e2 : s.a * (1 - s.t) * s.b = s.a * (s.b - s.c) := by rw [← h.tb]; ring
      linarith only [h.zu, e1, e2]
    have Dt : s.D * (1 - s.t) ≤ s.a := by
      have e : s.D * (1 - s.t) = s.a - s.t * s.a + s.b - s.c := by unfold Nums.D; linear_combination -h.tb
      have : s.b ≤ s.e := le_add_of_nonneg_right h.n0
      linarith only [e, this, h.e_lt, h.c_pos]
    have t1 := sub_pos.2 h.t_lt
    have x0 : 0 ≤ s.D * (1 - s.t) - s.t * s.z := by
      have := mul_le_mul_of_nonneg_right (show s.a ≤ s.D from le_add_of_nonneg_right hb.le) t1.le
      linarith only [this, zt]
    have th : s.z ≤ (1 - s.t) * (s.D + s.z) := by linarith only [x0]
    rw [div_le_iff₀ h.Dz_pos]
    have m1 := mul_le_mul_of_nonneg_right th x0
    have m2 := mul_le_mul_of_nonneg_right
      (show (1 - s.t) * (s.D * (1 - s.t) - s.t * s.z) ≤ s.a * (1 - s.t) by
        have := mul_le_mul_of_nonneg_left (show s.D * (1 - s.t) - s.t * s.z ≤ s.a by
          linarith only [Dt, mul_nonneg h.t_pos.le h.z0.le]) t1.le
        linarith only [this]) h.Dz_pos.le
    linarith only [m1, m2]
  have ac : s.a * (s.c + s.n) / s.b = s.t * s.a + s.a * s.n / s.b := by
    have := hb.ne'
    unfold Nums.t
    field_simp
  have P1 : 1 + s.t * s.z < s.P := by
    unfold Nums.P
    linarith only [h.s0, h.e_pos]
  unfold Nums.X
  rw [eJ]
  linarith only [I1, aE, F1, J1, J2, ac, P1]

theorem Xstar_I : s.b * s.H s.I < s.La * s.X s.I := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hz := h.z0
  have Ip : 0 < s.I := ha.trans_le h.I_ge
  have P0 : 0 < s.P := by
    unfold Nums.P
    have := mul_pos h.t_pos (add_pos ha hz)
    have : s.d < s.t * s.a := by linarith only [h.s0, h.e_pos]
    linarith only [this, mul_pos h.t_pos hz]
  have lhs : s.b * s.H s.I ≤ s.a * s.I := by
    have e : s.b * s.H s.I = s.U * s.I - (s.P * s.K / s.F * s.I + s.b * s.B0 + s.b * (s.P / s.F * s.J0)) := by
      have := hb.ne'
      unfold Nums.H
      field_simp
      ring
    have B : 0 ≤ s.B0 := by
      have : 1 ≤ s.a := by
        have := h.e_lt_a; unfold Nums.e at this; linarith only [this, h.b_gt, h.n0]
      exact mul_nonneg (mul_nonneg hz.le h.N_nonneg) (sub_nonneg.2 ((div_le_one ha).2 this))
    have : 0 ≤ s.P * s.K / s.F * s.I + s.b * s.B0 + s.b * (s.P / s.F * s.J0) :=
      add_nonneg (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg P0.le h.K_pos.le) h.F_pos.le) Ip.le)
        (mul_nonneg hb.le B)) (mul_nonneg hb.le (mul_nonneg (div_nonneg P0.le h.F_pos.le) h.J0_pos.le))
    have := mul_le_mul_of_nonneg_right h.U_lt.le Ip.le
    linarith
  have X1 : s.X s.I = 1 + (s.a + s.z * s.N * (1 + s.b)) / s.b + s.J s.I := by
    have := hb.ne'; have := ha.ne'; have := h.e_pos.ne'
    have en : s.n = s.e - s.b := by unfold Nums.e; ring
    unfold Nums.X Nums.F Nums.B0 Nums.E Nums.I Nums.N Nums.D
    rw [en]
    field_simp
    ring
  have key : s.a * s.I < s.D * (s.D + s.z) / s.z * s.X s.I := by
    set w := s.D * (s.D + s.z) / s.z with hw
    have w1 : s.D ≤ w := by
      rw [hw, le_div_iff₀ hz]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.D_pos.le) h.D_pos.le
    have w2 : s.D * s.N * (s.D + s.z) ≤ w * ((s.a + s.z * s.N * (1 + s.b)) / s.b) := by
      have m : s.z * s.N ≤ (s.a + s.z * s.N * (1 + s.b)) / s.b := by
        rw [le_div_iff₀ hb]
        linarith only [ha, mul_nonneg hz.le h.N_nonneg]
      have := mul_le_mul_of_nonneg_left m (div_nonneg (mul_nonneg h.D_pos.le h.Dz_pos.le) hz.le : 0 ≤ w)
      have e : w * (s.z * s.N) = s.D * s.N * (s.D + s.z) := by
        have := hz.ne'
        rw [hw]; field_simp
      linarith only [this, e]
    have w3 : s.D * s.E * (s.D - 1) < w * s.J s.I := by
      have e : w * s.J s.I = s.D * s.E * (s.D - 1 + s.n / s.a) + s.D * s.l0 * s.I / s.z := by
        have := hz.ne'; have := h.Dz_pos.ne'; have := hb.ne'
        rw [hw]
        unfold Nums.J Nums.J0 Nums.K
        field_simp
      have p1 : 0 < s.D * s.l0 * s.I / s.z := div_pos (mul_pos (mul_pos h.D_pos h.l0_pos) Ip) hz
      have p2 : 0 ≤ s.D * s.E * (s.n / s.a) := mul_nonneg (mul_nonneg h.D_pos.le h.E_pos.le) (div_nonneg h.n0 ha.le)
      linarith only [e, p1, p2]
    have sum : s.D + s.D * s.N * (s.D + s.z) + s.D * s.E * (s.D - 1) = s.D ^ 2 + s.D * s.N * s.z + s.D * s.N := by
      have en : s.E = 1 - s.N := by linarith only [h.EN]
      rw [en]; ring
    have aI : s.a * s.I = s.a ^ 2 + s.z * s.D * s.N := by
      have := ha.ne'
      unfold Nums.I
      field_simp
    have : s.a ^ 2 ≤ s.D ^ 2 := pow_le_pow_left₀ ha.le (le_add_of_nonneg_right hb.le) 2
    have := mul_nonneg h.D_pos.le h.N_nonneg
    rw [X1]
    linarith
  have X0 : 0 ≤ s.X s.I := by
    rw [X1]
    have := h.J_pos Ip.le
    have : 0 ≤ (s.a + s.z * s.N * (1 + s.b)) / s.b :=
      div_nonneg (add_nonneg ha.le (mul_nonneg (mul_nonneg hz.le h.N_nonneg) (by linarith only [hb]))) hb.le
    linarith
  exact lhs.trans_lt (key.trans_le (mul_le_mul_of_nonneg_right h.La_ge X0))

end Dom

end Nums

/-! ### `H I > 0` -/

/-- The inequality at the end `q = 1`, `p = 1`, with `b = r c`. -/
theorem endpoint_key {a c n r : ℝ} (c1 : 1 ≤ c) (r1 : 1 < r) (n0 : 0 ≤ n) (ea : r * (r * c + n) ≤ a) :
    c / r * ((r * c + n) * (a - r * (c + n)) + (r - 1) * (a + r * c) * (r * c * (c + n) + n))
      < (1 + (r * c + n)) * ((a * c - (c + n)) * (c + n) - (r - 1) * c * n ^ 2) := by
  have c0 : 0 < c := by linarith only [c1]
  have r0 : 0 < r := by linarith only [r1]
  have rc : c < r * c := lt_mul_of_one_lt_left c0 r1
  have cn : 0 < c + n := add_pos_of_pos_of_nonneg c0 n0
  have F0 : 0 < 1 + (r * c + n) := by linarith only [rc, c0, n0]
  rw [div_mul_eq_mul_div, div_lt_iff₀ r0]
  -- both sides are affine in `a`
  have slope : c * ((r * c + n) + (r - 1) * (r * c * (c + n) + n)) ≤ r * (1 + (r * c + n)) * (c * (c + n)) := by
    have k1 : r * c + n ≤ (1 + (r * c + n)) * (c + n) :=
      (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right F0.le (by linarith only [c1, n0]))
    have k2 : r * c * (c + n) + n ≤ (1 + (r * c + n)) * (c + n) := by
      nlinarith only [mul_nonneg n0 (add_nonneg c0.le n0), c0]
    have := mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 r1.le)
    have := mul_le_mul_of_nonneg_left (show (r * c + n) + (r - 1) * (r * c * (c + n) + n) ≤ r * (1 + (r * c + n)) * (c + n) by
      linarith only [k1, this]) c0.le
    linarith only [this]
  have at0 : c * ((r * c + n) * (r * (r * c + n) - r * (c + n)) + (r - 1) * (r * (r * c + n) + r * c) * (r * c * (c + n) + n))
      < r * (1 + (r * c + n)) * ((r * (r * c + n) * c - (c + n)) * (c + n) - (r - 1) * c * n ^ 2) := by
    have br : (r - 1) * c * ((r + 1) * c * (c + n) + c * n)
        ≤ (r * (r * c + n) * c - (c + n)) * (c + n) - (r - 1) * c * n ^ 2 := by
      have e : (r * (r * c + n) * c - (c + n)) * (c + n) - (r - 1) * c * n ^ 2
          - (r - 1) * c * ((r + 1) * c * (c + n) + c * n) = c * (c - 1) * (c + n) + (c - 1) * c * n + (c - 1) * n ^ 2 := by ring
      have p1 : 0 ≤ c * (c - 1) * (c + n) := mul_nonneg (mul_nonneg c0.le (sub_nonneg.2 c1)) cn.le
      have p2 : 0 ≤ (c - 1) * c * n := mul_nonneg (mul_nonneg (sub_nonneg.2 c1) c0.le) n0
      have p3 : 0 ≤ (c - 1) * n ^ 2 := mul_nonneg (sub_nonneg.2 c1) (sq_nonneg n)
      linarith only [e, p1, p2, p3]
    have last' : (r * c + n) * c + (r * c + n + c) * (r * c * (c + n) + n)
        < (1 + (r * c + n)) * ((r + 1) * c * (c + n) + c * n) := by
      have e : (1 + (r * c + n)) * ((r + 1) * c * (c + n) + c * n) - (r * c + n + c) * (r * c * (c + n) + n)
          = (c * n + c + r * c) * (c + n) + (c - 1) * (r * c + n) * n := by ring
      have p1 : (r * c + n) * c < (c * n + c + r * c) * (c + n) := by
        have e : (c * n + c + r * c) * (c + n) - (r * c + n) * c
            = c * n * (c + n) + c * c + (r - 1) * c * n + c * n := by ring
        have p3 := mul_nonneg (mul_nonneg c0.le n0) cn.le
        have p4 := mul_pos c0 c0
        have p5 := mul_nonneg (mul_nonneg (sub_nonneg.2 r1.le) c0.le) n0
        have p6 := mul_nonneg c0.le n0
        linarith only [e, p3, p4, p5, p6]
      have p2 : 0 ≤ (c - 1) * (r * c + n) * n :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 c1) (by linarith only [rc, c0, n0])) n0
      linarith only [e, p1, p2]
    have lhs : c * ((r * c + n) * (r * (r * c + n) - r * (c + n)) + (r - 1) * (r * (r * c + n) + r * c) * (r * c * (c + n) + n))
        = r * ((r - 1) * c * ((r * c + n) * c + (r * c + n + c) * (r * c * (c + n) + n))) := by ring
    rw [lhs, mul_assoc r (1 + (r * c + n))]
    refine mul_lt_mul_of_pos_left ?_ r0
    have m1 := mul_lt_mul_of_pos_left last' (mul_pos (sub_pos.2 r1) c0)
    have m2 := mul_le_mul_of_nonneg_left br F0.le
    linarith only [m1, m2]
  have := mul_le_mul_of_nonneg_left slope (sub_nonneg.2 ea)
  linarith only [this, at0]

/-- A quadratic that is positive at both ends, and whose linear coefficient is positive if it is convex. -/
theorem quad_pos {h0 h1 h2 z Z : ℝ} (z0 : 0 < z) (zZ : z ≤ Z) (p0 : 0 < h0) (pZ : 0 < h0 + h1 * Z + h2 * Z ^ 2)
    (cv : 0 < h2 → 0 ≤ h1) : 0 < h0 + h1 * z + h2 * z ^ 2 := by
  rcases le_or_gt h2 0 with c | c
  · have Z0 := z0.trans_le zZ
    have e : Z * (h0 + h1 * z + h2 * z ^ 2)
        = (Z - z) * h0 + z * (h0 + h1 * Z + h2 * Z ^ 2) + (-h2) * (z * Z * (Z - z)) := by ring
    have p1 := mul_nonneg (sub_nonneg.2 zZ) p0.le
    have p2 := mul_pos z0 pZ
    have p3 := mul_nonneg (neg_nonneg.2 c) (mul_nonneg (mul_nonneg z0.le Z0.le) (sub_nonneg.2 zZ))
    exact pos_of_mul_pos_right (show 0 < Z * (h0 + h1 * z + h2 * z ^ 2) by linarith only [e, p1, p2, p3]) Z0.le
  · have := mul_nonneg (cv c) z0.le
    have := mul_nonneg c.le (sq_nonneg z)
    linarith

namespace Nums.Dom

variable {s : Nums} (h : s.Dom)
include h

/-- `H I > 0` if `p = 1`. -/
theorem H_I_of_d (d : s.d = 0) : 0 < s.H s.I := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hc := h.c_pos
  have hz := h.z0
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg hc h.n0
  have ek : s.k = s.a / (s.c + s.n) := by
    rw [eq_div_iff cn.ne']; unfold Nums.d at d; linarith only [d]
  set aUb := s.a * s.U / s.b with haUb
  set L := s.N * (s.U - s.b * (1 - s.V)) / s.b with hL
  set W1 := s.D * (s.E + s.N / (s.c + s.n)) - 1 with hW1
  set P0 := 1 + s.t * s.a with hP0
  have eP : s.P = P0 + s.t * s.z := by rw [Nums.P, d]; ring
  have UI : s.U * s.I / s.b - s.B0 = aUb + s.z * L := by
    have := ha.ne'; have := hb.ne'; have := h.e_pos.ne'
    rw [haUb, hL]
    unfold Nums.I Nums.B0 Nums.N Nums.D Nums.V Nums.U
    field_simp
    ring
  have lE : s.l0 * s.I + s.z * s.E * (s.D - 1 + s.n / s.a) = s.a * s.l0 + s.z * W1 := by
    have := ha.ne'; have := h.e_pos.ne'; have := cn.ne'
    have en : s.n = s.e - s.b := by unfold Nums.e; ring
    rw [hW1]
    unfold Nums.l0 Nums.I Nums.E Nums.N Nums.D
    rw [ek]
    rw [en] at *
    field_simp
    ring
  have eJ : s.J s.I = (s.a * s.l0 + s.z * W1) / (s.D + s.z) := by
    have := h.Dz_pos.ne'; have := hb.ne'
    rw [← lE]
    unfold Nums.J Nums.J0 Nums.K
    field_simp
    ring
  have eH : s.H s.I = aUb + s.z * L - (P0 + s.t * s.z) * (s.a * s.l0 + s.z * W1) / (s.F * (s.D + s.z)) := by
    have e : s.H s.I = s.U * s.I / s.b - s.B0 - s.P / s.F * s.J s.I := by unfold Nums.H Nums.J; ring
    rw [e, UI, eJ, eP, div_mul_div_comm]
  have W10 : 0 < W1 := by
    have m : s.e * s.E = s.b := mul_div_cancel₀ _ h.e_pos.ne'
    have D : s.e < s.D := by unfold Nums.e Nums.D; linarith only [h.n_lt_a]
    have m1 := mul_lt_mul_of_pos_right D h.E_pos
    have m2 := mul_nonneg h.D_pos.le (div_nonneg h.N_nonneg cn.le)
    rw [hW1, mul_add]
    linarith only [m, m1, m2, h.b_gt]
  have UF : s.c * s.l0 < s.F * s.U / s.b := by
    rw [lt_div_iff₀ hb]
    have F : s.b < s.F := by
      unfold Nums.F Nums.e; linarith only [h.n0]
    have m1 := mul_lt_mul_of_pos_right F h.U_pos
    have m2 := mul_le_mul_of_nonneg_left h.U_gt hb.le
    linarith only [m1, m2]
  have P0D : P0 ≤ s.t * s.D := by
    have e : s.t * s.D = s.t * s.a + s.c := by unfold Nums.D; linear_combination h.tb
    linarith only [e, h.c1, hP0]
  have p0 : 0 < s.F * s.D * aUb - P0 * (s.a * s.l0) := by
    have m1 : P0 * s.l0 ≤ s.D * (s.c * s.l0) := by
      have := mul_le_mul_of_nonneg_right P0D h.l0_pos.le
      have := mul_le_mul_of_nonneg_right (h.t_lt.le.trans h.c1) (mul_nonneg h.D_pos.le h.l0_pos.le)
      linarith
    have m2 := mul_lt_mul_of_pos_left UF h.D_pos
    have m3 := mul_lt_mul_of_pos_left (m1.trans_lt m2) ha
    have e : s.a * (s.D * (s.F * s.U / s.b)) = s.F * s.D * aUb := by rw [haUb]; ring
    linarith only [m3, e]
  have cv : 0 < s.F * L - s.t * W1 → 0 ≤ s.F * (aUb + s.D * L) - P0 * W1 - s.t * (s.a * s.l0) := by
    intro c
    have m1 := mul_le_mul_of_nonneg_left (sub_pos.1 c).le h.D_pos.le
    have m2 := mul_le_mul_of_nonneg_right P0D W10.le
    have m3 : s.a * (s.t * s.l0) ≤ s.a * (s.F * s.U / s.b) := by
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      exact (mul_le_mul_of_nonneg_right (h.t_lt.le.trans h.c1) h.l0_pos.le).trans UF.le
    have e : s.a * (s.F * s.U / s.b) = s.F * aUb := by rw [haUb]; ring
    linarith only [m1, m2, m3, e]
  have zZ : s.z ≤ s.a * (s.b - s.c) / s.c := (le_div_iff₀ hc).2 h.zu
  have pZ : 0 < (s.F * s.D * aUb - P0 * (s.a * s.l0))
      + (s.F * (aUb + s.D * L) - P0 * W1 - s.t * (s.a * s.l0)) * (s.a * (s.b - s.c) / s.c)
      + (s.F * L - s.t * W1) * (s.a * (s.b - s.c) / s.c) ^ 2 := by
    set r := s.b / s.c with hr
    have r1 : 1 < r := (one_lt_div hc).2 h.cb
    have eb : s.b = r * s.c := by rw [hr, div_mul_cancel₀ _ hc.ne']
    have et : s.t = 1 / r := by unfold Nums.t; rw [hr, one_div_div]
    have eZ : s.a * (s.b - s.c) / s.c = s.a * (r - 1) := by rw [eb]; field_simp
    have ee : s.e = r * s.c + s.n := by unfold Nums.e; rw [← eb]
    have ea : r * (r * s.c + s.n) ≤ s.a := by
      have := mul_le_mul_of_nonneg_left h.e_lt.le (zero_lt_one.trans r1).le
      rw [et, ee] at this
      have e : r * (1 / r * s.a) = s.a := by field_simp
      linarith only [this, e]
    have key := endpoint_key h.c1 r1 h.n0 ea
    set RHS := s.c / r * ((r * s.c + s.n) * (s.a - r * (s.c + s.n))
      + (r - 1) * (s.a + r * s.c) * (r * s.c * (s.c + s.n) + s.n)) with hR
    set LL := (1 + (r * s.c + s.n)) * ((s.a * s.c - (s.c + s.n)) * (s.c + s.n) - (r - 1) * s.c * s.n ^ 2) with hLL
    have r0 : 0 < r := zero_lt_one.trans r1
    -- the two terms of `H`
    have A : aUb + s.a * (r - 1) * L
        = s.a * ((s.a * s.c - (s.c + s.n)) * (s.c + s.n) - (r - 1) * s.c * s.n ^ 2) / (s.c * s.e * (s.c + s.n)) := by
      have := ha.ne'; have := hc.ne'; have := r0.ne'; have := cn.ne'
      have e0 : r * s.c + s.n ≠ 0 := ee ▸ h.e_pos.ne'
      have e1 : s.c * r + s.n ≠ 0 := mul_comm r s.c ▸ e0
      rw [haUb, hL]
      unfold Nums.N Nums.V Nums.U
      rw [ee, ek, eb]
      field_simp
      ring
    set M := s.a * s.l0 + s.a * (r - 1) * W1 with hM
    have M0 : 0 < M :=
      add_pos (mul_pos ha h.l0_pos) (mul_pos (mul_pos ha (sub_pos.2 r1)) W10)
    have B : RHS = s.c / r * (s.e * (s.c + s.n) * M / s.a) := by
      have := ha.ne'; have := r0.ne'; have := cn.ne'
      have e0 : r * s.c + s.n ≠ 0 := ee ▸ h.e_pos.ne'
      have e1 : s.c * r + s.n ≠ 0 := mul_comm r s.c ▸ e0
      rw [hR, hM, hW1]
      unfold Nums.l0 Nums.E Nums.N Nums.D
      rw [ee, ek, eb]
      field_simp
      ring
    have Dz : s.D + s.a * (r - 1) = r * (s.a + s.c) := by unfold Nums.D; rw [eb]; ring
    have P1 : P0 + s.t * (s.a * (r - 1)) = 1 + s.a := by
      rw [hP0, et]; field_simp; ring
    have F1 : s.F = 1 + (r * s.c + s.n) := by unfold Nums.F; rw [ee]
    have RM : (1 + s.a) * M / (r * (s.a + s.c)) * (s.c * s.e * (s.c + s.n)) ≤ s.a * RHS := by
      have e : s.a * RHS = M * (s.c * s.e * (s.c + s.n)) / r := by
        rw [B]; have := ha.ne'; field_simp
      have q : (1 + s.a) / (s.a + s.c) ≤ 1 := (div_le_one (add_pos ha hc)).2 (by linarith only [h.c1])
      have p : 0 ≤ M * (s.c * s.e * (s.c + s.n)) / r :=
        div_nonneg (mul_nonneg M0.le (mul_nonneg (mul_nonneg hc.le h.e_pos.le) cn.le)) r0.le
      have := mul_le_mul_of_nonneg_right q p
      have e2 : (1 + s.a) * M / (r * (s.a + s.c)) * (s.c * s.e * (s.c + s.n))
          = (1 + s.a) / (s.a + s.c) * (M * (s.c * s.e * (s.c + s.n)) / r) := by
        have := (add_pos ha hc).ne'; have := r0.ne'; field_simp
      linarith only [e, this, e2]
    have H0 : 0 < s.a * LL / (s.F * (s.c * s.e * (s.c + s.n))) - (1 + s.a) * M / (s.F * (r * (s.a + s.c))) := by
      have q : 0 < s.c * s.e * (s.c + s.n) := mul_pos (mul_pos hc h.e_pos) cn
      have e : s.a * LL / (s.F * (s.c * s.e * (s.c + s.n))) - (1 + s.a) * M / (s.F * (r * (s.a + s.c)))
          = (s.a * LL - (1 + s.a) * M / (r * (s.a + s.c)) * (s.c * s.e * (s.c + s.n))) / (s.F * (s.c * s.e * (s.c + s.n))) := by
        have := h.F_pos.ne'; have := hc.ne'; have := h.e_pos.ne'; have := cn.ne'; have := r0.ne'
        have := (add_pos ha hc).ne'
        field_simp
      rw [e]
      refine div_pos ?_ (mul_pos h.F_pos q)
      have := mul_lt_mul_of_pos_left key ha
      linarith only [this, RM]
    have Q : (s.F * s.D * aUb - P0 * (s.a * s.l0))
        + (s.F * (aUb + s.D * L) - P0 * W1 - s.t * (s.a * s.l0)) * (s.a * (r - 1))
        + (s.F * L - s.t * W1) * (s.a * (r - 1)) ^ 2
        = s.F * (s.D + s.a * (r - 1)) * (aUb + s.a * (r - 1) * L)
          - (P0 + s.t * (s.a * (r - 1))) * (s.a * s.l0 + s.a * (r - 1) * W1) := by ring
    rw [eZ, Q, Dz, P1, ← hM, A]
    have e : s.F * (r * (s.a + s.c)) * (s.a * ((s.a * s.c - (s.c + s.n)) * (s.c + s.n) - (r - 1) * s.c * s.n ^ 2)
          / (s.c * s.e * (s.c + s.n))) - (1 + s.a) * M
        = s.F * (r * (s.a + s.c)) * (s.a * LL / (s.F * (s.c * s.e * (s.c + s.n))) - (1 + s.a) * M / (s.F * (r * (s.a + s.c)))) := by
      have := h.F_pos.ne'; have := hc.ne'; have := h.e_pos.ne'; have := cn.ne'; have := r0.ne'
      have := (add_pos ha hc).ne'
      rw [hLL, ← F1]
      field_simp
    rw [e]
    exact mul_pos (mul_pos h.F_pos (mul_pos r0 (add_pos ha hc))) H0
  have Q := quad_pos hz zZ p0 pZ cv
  have e : s.H s.I = ((s.F * s.D * aUb - P0 * (s.a * s.l0)) + (s.F * (aUb + s.D * L) - P0 * W1 - s.t * (s.a * s.l0)) * s.z
      + (s.F * L - s.t * W1) * s.z ^ 2) / (s.F * (s.D + s.z)) := by
    have := h.F_pos.ne'; have := h.Dz_pos.ne'
    rw [eH]
    field_simp
    ring
  rw [e]
  exact div_pos Q (mul_pos h.F_pos h.Dz_pos)

/-- **`H I > 0` on the whole domain**: `H I` decreases with `k`. -/
theorem H_I_pos : 0 < s.H s.I := by
  have cn : 0 < s.c + s.n := add_pos_of_pos_of_nonneg h.c_pos h.n0
  set s' : Nums := { s with k := s.a / (s.c + s.n) } with hs
  have d' : s'.d = 0 := by
    change s.a - s.a / (s.c + s.n) * (s.c + s.n) = 0
    rw [div_mul_cancel₀ _ cn.ne', sub_self]
  have kk : s.k ≤ s'.k := by
    change s.k ≤ s.a / (s.c + s.n)
    rw [le_div_iff₀ cn]
    have := h.d0; unfold Nums.d at this; linarith only [this]
  have h' : s'.Dom := ⟨h.c1, h.cb, h.n0, d'.ge, h.z0, h.zu, by
    have := h.e_lt
    rw [d', sub_zero]; exact this⟩
  have p := h'.H_I_of_d d'
  refine p.trans_le ?_
  have I0 : 0 ≤ s.I := h.a_pos.le.trans h.I_ge
  have P0 : 0 ≤ s.P := by
    unfold Nums.P
    have := mul_pos h.t_pos h.z0
    have : s.d < s.t * s.a := by linarith only [h.s0, h.e_pos]
    linarith
  have PP : s.P ≤ s'.P := by
    change 1 + s.t * (s.a + s.z) - s.d ≤ 1 + s.t * (s.a + s.z) - s'.d
    linarith only [h.d0, d']
  have UU : s'.U ≤ s.U := by
    change s.a - s.n * s'.k - 1 ≤ s.a - s.n * s.k - 1
    linarith only [mul_le_mul_of_nonneg_left kk h.n0]
  have JJ : s.J s.I ≤ s'.J s.I := by
    change s.J0 + s.b * (s.k - 1) / (s.D + s.z) * s.I / s.b ≤ s.J0 + s.b * (s'.k - 1) / (s.D + s.z) * s.I / s.b
    have := h.b_pos.le
    have := h.Dz_pos.le
    gcongr
  have eI : s'.I = s.I := rfl
  have e : ∀ q : Nums, q.H q.I = q.U * q.I / q.b - q.B0 - q.P / q.F * q.J q.I := fun q => by
    unfold Nums.H Nums.J; ring
  rw [e s, e s', eI]
  change s'.U * s.I / s.b - s.B0 - s'.P / s.F * s'.J s.I ≤ s.U * s.I / s.b - s.B0 - s.P / s.F * s.J s.I
  have m1 : s'.U * s.I / s.b ≤ s.U * s.I / s.b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right UU I0) h.b_pos.le
  have m2 : s.P / s.F * s.J s.I ≤ s'.P / s.F * s'.J s.I :=
    mul_le_mul (div_le_div_of_nonneg_right PP h.F_pos.le) JJ (h.J_pos I0).le (div_nonneg (P0.trans PP) h.F_pos.le)
  linarith only [m1, m2]

/-! ### The combinations -/

end Nums.Dom

/-- The eight rows in the six products of `m`, `g` and `y`. -/
structure Nums.Gram (s : Nums) (mm mg my gg gy yy : ℝ) : Prop where
  A2 : 0 ≤ -mm - 2 * s.a * mg + (s.z - s.D) * my - s.a ^ 2 * gg + s.a * (s.z - s.D) * gy + s.z * s.D * yy
  A : 0 ≤ -mm - 2 * s.a * mg + (s.z - s.D) * my - s.a ^ 2 * gg + s.a * (s.z - s.D) * gy + s.z * s.D * yy
    + s.P * (mm + s.a * mg + s.D * my)
  A' : 0 ≤ s.e * (mm + s.a * mg + s.D * my) + s.b * (mg + s.a * gg + s.D * gy)
  B : 0 ≤ -s.V * mm - mg - s.j * my + s.b * s.V * mg + s.b * gg + s.b * s.j * gy
  C : 0 ≤ -(my + s.N * mg + gy + s.N * gg + yy + s.N * gy)
  S : 0 ≤ -gy
  R : 0 ≤ s.F * (-mm - s.a * mg + s.z * my) - s.P * (-mm + s.b * mg)
  Q : 0 ≤ mg

namespace Nums.Dom

variable {s : Nums} (h : s.Dom) {mm mg my gg gy yy : ℝ} (G : s.Gram mm mg my gg gy yy) (m0 : 0 < mm)
include h G m0

/-- The signs that make `Nums.identity` a contradiction. -/
theorem cert {u x : ℝ} (um : s.C0 / s.l0 ≤ u) (uI : u ≤ s.I) (x0 : 0 ≤ x) (xP : x ≤ s.P) (δ0 : 0 ≤ s.X u - x)
    (q0 : s.b * s.H u ≤ s.La * (s.X u - x)) (mpos : s.T * (s.X u - x) < s.H u) : False := by
  have u0 : 0 ≤ u := (div_pos h.C0_pos h.l0_pos).le.trans um
  have I := s.identity h.a_pos.ne' h.b_pos.ne' h.e_pos.ne' h.F_pos.ne' h.Dz_pos.ne' h.z0.ne' u x mm mg my gg gy yy
  simp only at I
  have ρ : 0 ≤ (s.J u + s.D * (s.X u - x) / s.z) / s.F :=
    div_nonneg (add_nonneg (h.J_pos u0).le (div_nonneg (mul_nonneg h.D_pos.le δ0) h.z0.le)) h.F_pos.le
  have P0 : 0 < s.P := by
    have : s.d < s.t * s.a := by linarith only [h.s0, h.e_pos]
    unfold Nums.P
    linarith only [this, mul_pos h.t_pos h.z0]
  -- the first two rows together
  have hub : 0 ≤ -mm - 2 * s.a * mg + (s.z - s.D) * my - s.a ^ 2 * gg + s.a * (s.z - s.D) * gy + s.z * s.D * yy
      + x * (mm + s.a * mg + s.D * my) := by
    have p1 := mul_nonneg (sub_nonneg.2 xP) G.A2
    have p2 := mul_nonneg x0 G.A
    refine nonneg_of_mul_nonneg_right (a := s.P) ?_ P0
    linear_combination p1 + p2
  have p3 := mul_nonneg (div_nonneg (sub_nonneg.2 uI) h.b_pos.le) G.A'
  have p4 := mul_nonneg (div_nonneg (mul_nonneg h.a_pos.le u0) h.b_pos.le) G.B
  have p5 := mul_nonneg (mul_nonneg h.z0.le h.D_pos.le) G.C
  have p6 := mul_nonneg (mul_nonneg h.b_pos.le (sub_nonneg.2 ((div_le_iff₀ h.l0_pos).1 um))) G.S
  have p7 := mul_nonneg ρ G.R
  have p8 := mul_nonneg (sub_nonneg.2 q0) G.Q
  have p9 := mul_pos (sub_pos.2 mpos) m0
  linarith only [I, hub, p3, p4, p5, p6, p7, p8, p9]

/-- The combination that uses only `A2` and `A` among the first three inequalities of `Nums.Gram`. -/
theorem cert_Xstar {u : ℝ} (um : s.C0 / s.l0 ≤ u) (uI : u ≤ s.I) (Hu : 0 < s.H u)
    (X0 : 0 ≤ s.X u - s.b * s.H u / s.La) (XP : s.X u - s.b * s.H u / s.La ≤ s.P) : False := by
  have L := h.La_pos
  have δ : s.X u - (s.X u - s.b * s.H u / s.La) = s.b * s.H u / s.La := sub_sub_cancel _ _
  refine h.cert G m0 um uI X0 XP ?_ ?_ ?_
  · rw [δ]; exact div_nonneg (mul_nonneg h.b_pos.le Hu.le) L.le
  · rw [δ, mul_div_cancel₀ _ L.ne']
  · rw [δ, ← mul_div_assoc, div_lt_iff₀ L]
    have w : 0 < s.D * (s.D + s.z) / s.z := div_pos (mul_pos h.D_pos h.Dz_pos) h.z0
    have e : s.La = s.D * (s.D + s.z) / s.z + s.b * s.T := rfl
    have := mul_pos Hu w
    rw [e]
    linarith only [this]

/-- **The two conditions on the shape close it.** -/
theorem false_of_gram (hs : s.T * s.W0 < s.H s.I ∨ 0 < s.G0) : False := by
  have ha := h.a_pos
  have hb := h.b_pos
  have L := h.La_pos
  have uI : s.C0 / s.l0 < s.I := h.umin_lt.trans_le h.I_ge
  have HI := h.H_I_pos
  have XsI : 0 < s.X s.I - s.b * s.H s.I / s.La := by
    rw [sub_pos, div_lt_iff₀ L, mul_comm (s.X s.I)]
    exact h.Xstar_I
  -- the first certificate
  by_cases c7 : s.X s.I - s.b * s.H s.I / s.La ≤ s.P
  · exact h.cert_Xstar G m0 uI.le le_rfl HI XsI.le c7
  have c7' := not_le.1 c7
  have W : s.b * s.H s.I / s.La < s.W0 := by unfold Nums.W0; linarith only [c7']
  have W00 : 0 < s.W0 := (div_pos (mul_pos hb HI) L).trans W
  have P0 : 0 ≤ s.P := by
    have : s.d < s.t * s.a := by linarith only [h.s0, h.e_pos]
    unfold Nums.P
    linarith only [this, mul_pos h.t_pos h.z0]
  rcases hs with c8 | c9
  · have δ : s.X s.I - s.P = s.W0 := rfl
    refine h.cert G m0 uI.le le_rfl P0 le_rfl (δ ▸ W00.le) ?_ (δ ▸ c8)
    have := (div_lt_iff₀ L).1 W
    rw [δ, mul_comm s.La]
    exact this.le
  · set up := s.b * (s.P - 1 + s.I / s.E - s.B0 - s.J0) / (s.F + s.K) with hup
    have FK : 0 < s.F + s.K := add_pos h.F_pos h.K_pos
    have X1 : ∀ u, s.X u = 1 - s.I / s.E + s.B0 + s.J0 + (s.F + s.K) / s.b * u := fun u => by
      unfold Nums.X Nums.J; ring
    have Xup : s.X up = s.P := by
      have := FK.ne'; have := hb.ne'
      rw [X1, hup]; field_simp; ring
    have Hup : 0 < s.H up := by
      have e : s.H up * (s.F + s.K) = s.G0 := by
        have := FK.ne'; have := hb.ne'; have := h.F_pos.ne'
        rw [hup]
        unfold Nums.H Nums.G0
        field_simp
        ring
      exact pos_of_mul_pos_left (e ▸ c9) FK.le
    have mono : ∀ u v, s.X u < s.X v → u < v := fun u v e => by
      rw [X1, X1, add_lt_add_iff_left] at e
      exact lt_of_mul_lt_mul_left e (div_pos FK hb).le
    have upI : up < s.I := mono _ _ (by
      rw [Xup]; unfold Nums.W0 at W00; linarith only [W00])
    have umup : s.C0 / s.l0 < up := mono _ _ (by rw [Xup]; exact h.X_umin)
    set Xs := fun u => s.X u - s.b * s.H u / s.La with hXs
    have lo : Xs up < s.P := by
      change s.X up - s.b * s.H up / s.La < s.P
      have := div_pos (mul_pos hb Hup) L
      linarith only [this, Xup]
    have hi : s.P < Xs s.I := c7'
    have d : 0 < Xs s.I - Xs up := sub_pos.2 (lo.trans hi)
    set θ := (s.P - Xs up) / (Xs s.I - Xs up) with hθ
    have θ0 : 0 < θ := div_pos (sub_pos.2 lo) d
    have θ1 : θ < 1 := (div_lt_one d).2 (by linarith only [hi])
    set u := up + θ * (s.I - up) with hu
    have aff : Xs u = Xs up + θ * (Xs s.I - Xs up) := by
      simp only [hXs, hu, Nums.X, Nums.J, Nums.H]; ring
    have XsP : Xs u = s.P := by
      rw [aff, hθ, div_mul_cancel₀ _ d.ne']; ring
    have Haff : s.H u = (1 - θ) * s.H up + θ * s.H s.I := by
      simp only [hu, Nums.H]; ring
    have Hu : 0 < s.H u := by
      rw [Haff]; exact add_pos (mul_pos (sub_pos.2 θ1) Hup) (mul_pos θ0 HI)
    have m := mul_pos θ0 (sub_pos.2 upI)
    have m' : θ * (s.I - up) ≤ s.I - up := mul_le_of_le_one_left (sub_pos.2 upI).le θ1.le
    have XsP' : s.X u - s.b * s.H u / s.La = s.P := XsP
    exact h.cert_Xstar G m0 (u := u) (by linarith only [umup, m, hu]) (by linarith only [m', hu]) Hu
      (XsP' ▸ P0) XsP'.le

end Nums.Dom

/-! ### The shape and the rows -/

/-- The numbers of the caps `L` and `W`. -/
def nums (d1 d3 b12 b13 b31 b32 : ℝ) : Nums := ⟨d1, b31, d3, b32 - d3, b12 / b32, b13 * b31 / d3 - d1⟩

section

variable {d1 d3 b12 b13 b31 b32 : ℝ}

theorem Shape.dom (S : Shape d1 d3 b12 b13 b31 b32) : (nums d1 d3 b12 b13 b31 b32).Dom := by
  have d30 := S.d3_pos
  have b310 := S.b31_pos
  have b320 := S.b32_pos
  have ed : (nums d1 d3 b12 b13 b31 b32).d = d1 - b12 := by
    change d1 - b12 / b32 * (d3 + (b32 - d3)) = d1 - b12
    rw [add_sub_cancel, div_mul_cancel₀ _ b320.ne']
  refine ⟨S.d3_ge, S.b31_gt, sub_nonneg.2 S.b32_gt.le, ed ▸ sub_nonneg.2 S.b12_le, ?_, ?_, ?_⟩
  · change 0 < b13 * b31 / d3 - d1
    rw [sub_pos, lt_div_iff₀ d30]; exact S.tq
  · change (b13 * b31 / d3 - d1) * d3 ≤ d1 * (b31 - d3)
    rw [sub_mul, div_mul_cancel₀ _ d30.ne']
    linarith only [mul_le_mul_of_nonneg_right S.b13_le b310.le]
  · rw [ed]
    change b31 + (b32 - d3) < d3 / b31 * d1 - (d1 - b12)
    refine lt_of_mul_lt_mul_left (a := b31) ?_ b310.le
    have e : b31 * (d3 / b31 * d1 - (d1 - b12)) = d3 * d1 - b31 * (d1 - b12) := by
      have := b310.ne'; field_simp
    rw [e]
    linarith only [S.close]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {l m w L W : V}

/-- The eight rows as `Nums.Gram`. -/
theorem Rows.gram (R : Rows l m w L W d1 d3 b12 b13 b31 b32) (S : Shape d1 d3 b12 b13 b31 b32)
    (A' : 0 ≤ ⟪W, d1 • l + d3 • w - (d1 + d3 - 1) • m⟫) :
    let s := nums d1 d3 b12 b13 b31 b32
    let g := l - m - s.t • (w - m)
    let y := s.t • (w - m)
    s.Gram ⟪m, m⟫ ⟪m, g⟫ ⟪m, y⟫ ⟪g, g⟫ ⟪g, y⟫ ⟪y, y⟫ := by
  intro s g y
  have h : s.Dom := S.dom
  have d30 := S.d3_pos
  have b310 := S.b31_pos
  have b320 := S.b32_pos
  have d10 := S.d1_pos
  have b120 := S.b12_pos
  have P0 : 0 < D1 d1 b12 b13 := S.D1_pos
  have F0 : 0 < D3 d3 b31 b32 := S.D3_pos
  have eP : s.P = D1 d1 b12 b13 := by
    change 1 + d3 / b31 * (d1 + (b13 * b31 / d3 - d1)) - (d1 - b12 / b32 * (d3 + (b32 - d3))) = _
    unfold D1
    have := d30.ne'; have := b310.ne'; have := b320.ne'
    field_simp
    ring
  have eF : s.F = D3 d3 b31 b32 := by
    change 1 + (b31 + (b32 - d3)) = _; unfold D3; ring
  have ee : s.e = D3 d3 b31 b32 - 1 := by rw [← eF, Nums.F]; ring
  have tz : s.t * (s.a + s.z) = b13 := by
    change d3 / b31 * (d1 + (b13 * b31 / d3 - d1)) = b13
    have := d30.ne'; have := b310.ne'
    field_simp
    ring
  have t0 : s.t ≠ 0 := h.t_pos.ne'
  have eL : l = m + g + y := by simp only [g, y]; module
  have ew : w = m + s.t⁻¹ • y := by
    simp only [y, smul_smul, inv_mul_cancel₀ t0, one_smul]; abel
  have ek : d1 • l + d3 • w - (d1 + d3 - 1) • m = m + s.a • g + s.D • y := by
    have e1 : s.a = d1 := rfl
    have e2 : s.D = d1 + b31 := rfl
    have e3 : s.t = d3 / b31 := rfl
    have e4 : d1 + b31 = d1 + d3 * s.t⁻¹ := by rw [e3, inv_div, mul_div_cancel₀ _ d30.ne']
    rw [e1, e2, e4]
    conv_lhs => rw [eL, ew]
    module
  have PL : D1 d1 b12 b13 • (L - m) = -m - s.a • g + s.z • y := by
    have e1 : s.a = d1 := rfl
    have e2 : s.z = b13 * s.t⁻¹ - d1 := by
      change b13 * b31 / d3 - d1 = b13 * (d3 / b31)⁻¹ - d1
      rw [inv_div, mul_div_assoc]
    rw [smul_sub, R.capL, e1, e2]
    unfold D1
    conv_lhs => rw [eL, ew]
    module
  have FW : D3 d3 b31 b32 • (W - m) = -m + s.b • g := by
    have e1 : s.b = b31 := rfl
    have e3 : d3 = b31 * s.t := by change d3 = b31 * (d3 / b31); rw [mul_div_cancel₀ _ b310.ne']
    have c : (d3 • w : V) = d3 • m + b31 • y := by
      simp only [y, smul_smul, ← e3]; module
    rw [smul_sub, R.capW, c, e1]
    unfold D3
    conv_lhs => rw [eL]
    module
  have comm1 : ⟪g, m⟫ = ⟪m, g⟫ := real_inner_comm _ _
  have comm2 : ⟪y, m⟫ = ⟪m, y⟫ := real_inner_comm _ _
  have comm3 : ⟪y, g⟫ = ⟪g, y⟫ := real_inner_comm _ _
  have inn : ∀ v : V, D1 d1 b12 b13 * ⟪L - m, v⟫ = ⟪-m - s.a • g + s.z • y, v⟫ := fun v => by
    rw [← real_inner_smul_left, PL]
  have innW : ∀ v : V, D3 d3 b31 b32 * ⟪W - m, v⟫ = ⟪-m + s.b • g, v⟫ := fun v => by
    rw [← real_inner_smul_left, FW]
  have A2 : D1 d1 b12 b13 * ⟪L - m, m + s.a • g + s.D • y⟫
      = -⟪m, m⟫ - 2 * s.a * ⟪m, g⟫ + (s.z - s.D) * ⟪m, y⟫ - s.a ^ 2 * ⟪g, g⟫ + s.a * (s.z - s.D) * ⟪g, y⟫
        + s.z * s.D * ⟪y, y⟫ := by
    rw [inn]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, comm1, comm2, comm3]
    ring
  have mk : ⟪m, m + s.a • g + s.D • y⟫ = ⟪m, m⟫ + s.a * ⟪m, g⟫ + s.D * ⟪m, y⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  have gk : ⟪g, m + s.a • g + s.D • y⟫ = ⟪m, g⟫ + s.a * ⟪g, g⟫ + s.D * ⟪g, y⟫ := by
    simp only [inner_add_right, real_inner_smul_right, comm1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← A2, ← ek]; exact mul_nonneg P0.le R.A''
  · rw [← A2, eP, ← mk, ← mul_add, ← inner_add_left, sub_add_cancel, ← ek]; exact mul_nonneg P0.le R.A
  · rw [← mk, ← gk, ee]
    have c := innW (m + s.a • g + s.D • y)
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, inner_sub_left] at c
    rw [ek] at A'
    have := mul_nonneg F0.le A'
    linear_combination this + c
  · have e1 : (d1 / b12) • l + (d3 / b32) • w - m = (b12 / b32 * (d3 + (b32 - d3)) / s.a)⁻¹ • (s.V • m + g + s.j • y) := by
      have p : b12 / b32 * (d3 + (b32 - d3)) / s.a = b12 / d1 := by
        rw [add_sub_cancel, div_mul_cancel₀ _ b320.ne']; rfl
      have V : s.V = 1 - b12 / d1 + b12 / d1 * (d3 / b32) := by
        change 1 - (b32 - d3) * (b12 / b32) / d1 = _
        have := d10.ne'; have := b320.ne'; field_simp; ring
      have j : s.j = 1 + b12 / d1 * (d3 / b32) / s.t := by
        change 1 + b31 * (b12 / b32) / d1 = 1 + b12 / d1 * (d3 / b32) / (d3 / b31)
        have := d10.ne'; have := b320.ne'; have := d30.ne'; have := b310.ne'; field_simp
      rw [p, inv_div, V, j]
      conv_lhs => rw [eL, ew]
      match_scalars <;> field_simp <;> ring
    have B := R.B
    rw [e1, real_inner_smul_right] at B
    have p : 0 < (b12 / b32 * (d3 + (b32 - d3)) / s.a)⁻¹ := by
      rw [add_sub_cancel, div_mul_cancel₀ _ b320.ne']
      exact inv_pos.2 (div_pos b120 d10)
    replace B := nonneg_of_mul_nonneg_right B p
    have c := innW (s.V • m + g + s.j • y)
    have := mul_nonneg F0.le B
    rw [c] at this
    simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      comm1] at this
    linear_combination this
  · have e1 : m - (1 - d3 / b32) • l - (d3 / b32) • w = (-(s.e / b32)) • (y + s.N • g) := by
      have E : s.e = b31 + (b32 - d3) := rfl
      have N : s.N = (b32 - d3) / (b31 + (b32 - d3)) := rfl
      have t : s.t = d3 / b31 := rfl
      have : b31 + (b32 - d3) ≠ 0 := E ▸ h.e_pos.ne'
      have := b310.ne'
      have := b320.ne'
      simp only [g, y, E, N, t]
      match_scalars <;> field_simp <;> ring
    have C := R.C
    rw [e1, real_inner_smul_right, neg_mul, ← mul_neg] at C
    have c := nonneg_of_mul_nonneg_right C (div_pos h.e_pos b320)
    rw [eL] at c
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, comm3] at c
    linear_combination c
  · have S' := R.S
    have e1 : m - w = (-s.t⁻¹) • y := by rw [ew]; module
    have e2 : l - (d3 / b31) • w - (1 - d3 / b31) • m = g := by
      change l - s.t • w - (1 - s.t) • m = g
      simp only [g]; module
    rw [e1, e2, real_inner_smul_left, comm3, neg_mul, ← mul_neg] at S'
    exact nonneg_of_mul_nonneg_right S' (inv_pos.2 h.t_pos)
  · have c : s.F * (-⟪m, m⟫ - s.a * ⟪m, g⟫ + s.z * ⟪m, y⟫) - s.P * (-⟪m, m⟫ + s.b * ⟪m, g⟫)
        = D1 d1 b12 b13 * D3 d3 b31 b32 * ⟪m, L - W⟫ := by
      have a := inn m
      have b := innW m
      simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left, comm1, comm2] at a b
      rw [eF, eP, inner_sub_right m L W, real_inner_comm L, real_inner_comm W]
      linear_combination -(D3 d3 b31 b32) * a + D1 d1 b12 b13 * b
    rw [c]; exact mul_nonneg (mul_pos P0 F0).le R.R
  · have Q := R.Q
    have e2 : l - (d3 / b31) • w - (1 - d3 / b31) • m = g := by
      change l - s.t • w - (1 - s.t) • m = g
      simp only [g]; module
    rwa [e2] at Q

end

end

end Minimality.OneClose
