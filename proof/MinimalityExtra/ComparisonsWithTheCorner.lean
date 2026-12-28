module

public import MinimalityExtra.NineInequalities
public import MinimalityExtra.ThreeNumbers

@[expose] public section

/-!
# The linear motion: two comparisons with the slope `Cm`

The notation is that of `Shape` and `Rows` in `MinimalityExtra.NineInequalities`, with `⟪w, m⟫ = 1`. We write `u = b·v`, `t = 1 - al`,
`s = e - 1 + al`, `ρ = 1 - u`, `τ = κ/u`, and `p = mm`. The motion has the constants `a1 ≥ 63/20` and `a2 ≥ 7/5`.
The two comparisons are `-X_M < Cm` and `-X_L < Cm`: `cm_small` for `τ ≤ 1/2` and `e ≤ 1`, and `cm_large` for `τ > 1/2` with the further hypothesis
`NL`, an inequality in the products. The second one uses the inequality in three numbers `ρ`, `t`, `τ` of `ThreeNumbers`.
-/

namespace Minimality.NineInequalities

namespace Cm

/-- The inequalities in the numbers. `be` is `β`, `p = mm`, `a = lw - 1`, `δ = ww - lw`, `U = Mm/n`, `W = Mw/n`, `V = (Mw - Ml)/n`. -/
structure Numbers (u t τ s b be y p a δ U W V : ℝ) : Prop where
  t0 : 0 < t
  tu : t < u
  u1 : u < 1
  τ0 : 0 < τ
  τ1 : τ ≤ 1
  ρs : 1 - u ≤ s * τ
  b1 : 1 ≤ b
  sim : b * (s + t) * (1 - u + u * τ) ≤ u * (u - t)
  ube : u < be
  be1 : be ≤ 1
  yu : y < u
  a0 : 0 ≤ a
  V0 : 0 ≤ V
  i0 : 0 ≤ 1 + a - W
  r0 : 0 ≤ t * W - y * U - V
  cap : (1 - 1 / b) * (1 + a) ≤ U
  row7 : V + t * (1 + a - W) ≤ (1 - t) / τ * (U - 1) + (1 - t) * δ
  row9 : (1 + u * τ - t) * ((1 - t) * δ - t * a - (s + t))
      + (b * (s + t) - s) * ((be + s + ((1 - t) * δ - t * a - (s + t))) - (be - y) * p)
      + (1 + u * τ - u * (1 - 1 / b)) * (t * W - y * U - V) ≤ (s + y) * ((be - y) * p - (1 + u * τ - t))
  N : (1 + u * τ - u * (1 - 1 / b)) * U ≤ τ * (u + s)
  eqU : (u - y) * p = (1 + u * τ - t) - (1 + u * τ - u * (1 - 1 / b)) * U
  eqW : (1 + u * τ - u * (1 - 1 / b)) * W = (1 - u + u * τ) + (1 + u * τ) * a + u * τ * δ
  Ω0 : 0 ≤ (be - y) * p - (1 + u * τ - t)
  B0 : 0 ≤ (1 - t) * δ - t * a - (s + t)
  hK : 1 + u * τ - t ≤ be + s
  foot : (be - y) * p ≤ be + s + ((1 - t) * δ - t * a - (s + t))
  caps : (be + s) * W ≤ be + s + ((1 - t) * δ - t * a - (s + t))

variable {u t τ s b be y p a δ U W V : ℝ}

local notation "κ" => (u * τ)
local notation "ρ" => (1 - u)
local notation "gg" => (1 + u * τ)
local notation "KK" => (1 + u * τ - t)
local notation "lam" => (1 - 1 / b)
local notation "nn" => (1 + u * τ - u * (1 - 1 / b))
local notation "BB" => ((1 - t) * δ - t * a - (s + t))
local notation "hh" => (be + s)
local notation "FF" => (1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U)

theorem shape (H : Numbers u t τ s b be y p a δ U W V) :
    0 < u ∧ 0 < ρ ∧ 0 < κ ∧ κ ≤ u ∧ ρ ≤ s ∧ ρ ≤ u * (u - t) ∧ ρ < 382 / 1000 ∧ 0 ≤ lam ∧ lam < 1 ∧ 0 < nn ∧ ρ ≤ nn ∧ nn ≤ gg ∧ 0 < KK ∧ KK ≤ gg ∧ u ≤ gg := by
  have u0 : 0 < u := H.t0.trans H.tu
  have r0 : 0 < ρ := by linarith [H.u1]
  have k0 : 0 < κ := mul_pos u0 H.τ0
  have ku : κ ≤ u := mul_le_of_le_one_right u0.le H.τ1
  have s0 : 0 < s := pos_of_mul_pos_left (r0.trans_le H.ρs) H.τ0.le
  have rs : ρ ≤ s := H.ρs.trans (mul_le_of_le_one_right s0.le H.τ1)
  have b0 : 0 < b := one_pos.trans_le H.b1
  have ru : ρ ≤ u * (u - t) := by
    have h1 : ρ ≤ s * (ρ + κ) := by
      nlinarith [mul_le_mul_of_nonneg_left H.ρs u0.le, mul_le_mul_of_nonneg_right rs r0.le]
    have h2 : s * (ρ + κ) ≤ b * (s + t) * (ρ + κ) := by
      have : s ≤ b * (s + t) := by nlinarith [H.t0, H.b1, s0]
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith [H.sim]
  have r382 : ρ < 382 / 1000 := by
    have : ρ ≤ u * u := ru.trans (mul_le_mul_of_nonneg_left (by linarith [H.t0]) u0.le)
    nlinarith
  have l0 : 0 ≤ lam := by
    have : 1 / b ≤ 1 := (div_le_one b0).2 H.b1
    linarith
  have l1 : lam < 1 := by
    have : 0 < 1 / b := one_div_pos.2 b0
    linarith
  have ul : u * lam ≤ u := mul_le_of_le_one_right u0.le l1.le
  have ul0 : 0 ≤ u * lam := mul_nonneg u0.le l0
  have t1 : t < 1 := H.tu.trans H.u1
  exact ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, by linarith, by linarith, by linarith, by linarith, by linarith [H.t0], by linarith [H.u1]⟩

/-- `U` is less than `1`. -/
theorem U_bounds (H : Numbers u t τ s b be y p a δ U W V) : lam ≤ U ∧ 0 ≤ U ∧ u * U ≤ u - t ∧ U < 1 ∧ 0 < FF ∧ FF ≤ gg := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  have b0 : 0 < b := one_pos.trans_le H.b1
  have lU : lam ≤ U := (le_mul_of_one_le_right l0 (by linarith [H.a0])).trans H.cap
  have U0 : 0 ≤ U := l0.trans lU
  have s0 : 0 < s := r0.trans_le rs
  have ut : 0 < u - t := by linarith [H.tu]
  have hn : (ρ + κ) * (u + s) ≤ nn * (u - t) := by
    have e : nn = (ρ + κ) + u / b := by ring
    have h1 : (s + t) * (ρ + κ) ≤ u / b * (u - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ b0]
      linarith [H.sim]
    rw [e, add_mul]; linarith
  have uU : u * U ≤ u - t := by
    have h1 : nn * U * u ≤ τ * (u + s) * u := mul_le_mul_of_nonneg_right H.N u0.le
    have h2 : κ * (u + s) ≤ (ρ + κ) * (u + s) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine le_of_mul_le_mul_left ?_ n0
    linarith
  have U1 : U < 1 := by
    have : u * U < u * 1 := by linarith [H.t0]
    exact lt_of_mul_lt_mul_left this u0.le
  have e : FF = nn * (1 - U) + u * lam := by ring
  have F0 : 0 < FF := by
    have b1 : 0 < nn * (1 - U) := mul_pos n0 (by linarith)
    rw [e]; linarith [mul_nonneg u0.le l0]
  exact ⟨lU, U0, uU, U1, F0, by linarith [mul_nonneg n0.le U0]⟩

/-- The lower bound for `ρp`. -/
theorem rotation (H : Numbers u t τ s b be y p a δ U W V) : t + FF * (ρ / κ + ρ * (ρ + κ) / (u * KK)) ≤ ρ * p := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  have b0 : 0 < b := one_pos.trans_le H.b1
  have s0 : 0 < s := r0.trans_le rs
  have D0 : 0 < s + t := by linarith [H.t0]
  obtain ⟨E, hE⟩ : ∃ E, E = u + b * (s + t) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; linarith [mul_pos b0 D0]
  obtain ⟨k, hk⟩ : ∃ k, k = be - u := ⟨_, rfl⟩
  have k0' : 0 < k := by rw [hk]; linarith [H.ube]
  have kr : k ≤ ρ := by rw [hk]; linarith [H.be1]
  have j0 : 0 ≤ b * (s + t) - s := by nlinarith [H.t0, H.b1, s0]
  have H1 : (1 - t) / τ * (1 - U) - s - y * U ≤ BB + (t * W - y * U - V) := by
    have h7 := H.row7
    have h1 : 0 ≤ t * a := mul_nonneg H.t0.le H.a0
    linear_combination h7
  have H2 : nn * (BB + (t * W - y * U - V)) + (b * (s + t) - s) * (hh - KK) ≤ (b * (s + t) + y) * (k * p - nn * U) := by
    have hΩ : k * p - nn * U = (be - y) * p - KK := by rw [hk]; linear_combination (-1 : ℝ) * H.eqU
    have c : nn ≤ KK + (b * (s + t) - s) := by
      have h1 : 0 ≤ (b - 1) * (s + t) := mul_nonneg (by linarith [H.b1]) D0.le
      linarith [mul_nonneg u0.le l0]
    have h9 := H.row9
    rw [hΩ]
    linarith [mul_le_mul_of_nonneg_right c H.B0]
  have H3 : (b * (s + t) - s) * (nn + hh - KK) + ((1 - t) / τ - b * (s + t)) * (nn - nn * U) + k * (KK - nn * U) ≤ E * (k * p) := by
    have h1 := mul_le_mul_of_nonneg_left H1 n0.le
    have e : y * (k * p) = u * (k * p) - k * (KK - nn * U) := by linear_combination (-k) * H.eqU
    rw [hE]
    linear_combination h1 + H2 + e
  have H4 : (b * (s + t) - s) * (nn + hh - KK) = (t + s * lam) * E + (b * (s + t) - s) * k := by
    have e : nn + hh - KK = u / b + (s + t) + k := by rw [hk]; ring
    have e2 : (b * (s + t) - s) * (u / b + (s + t)) = (t + s * lam) * E := by
      rw [hE]; field_simp; ring
    rw [e, mul_add, e2]
  have H5 : ρ * E / κ ≤ (1 - t) / τ - b * (s + t) := by
    rw [div_le_iff₀ k0]
    have e : ((1 - t) / τ - b * (s + t)) * κ = u * (1 - t) - b * (s + t) * κ := by
      have := H.τ0.ne'
      field_simp
    rw [e, hE]
    linarith [H.sim]
  have nN : 0 ≤ nn - nn * U := by
    have := mul_le_mul_of_nonneg_left U1.le n0.le
    linarith
  have H6 : E * (t + s * lam + ρ * (nn - nn * U) / κ) + k * ((b * (s + t) - s) + KK - nn * U) ≤ E * (k * p) := by
    have h1 := mul_le_mul_of_nonneg_right H5 nN
    have e : ρ * E / κ * (nn - nn * U) = E * (ρ * (nn - nn * U) / κ) := by ring
    linear_combination H3 + h1 - H4 - e
  have H7 : ρ * FF / κ ≤ s * lam + ρ * (nn - nn * U) / κ := by
    have h1 : ρ * u * lam / κ ≤ s * lam := by
      rw [div_le_iff₀ k0]
      have := mul_le_mul_of_nonneg_right H.ρs (mul_nonneg u0.le l0)
      linear_combination this
    have e : ρ * FF / κ = ρ * u * lam / κ + ρ * (nn - nn * U) / κ := by ring
    linarith
  have H8 : FF ≤ (b * (s + t) - s) + KK - nn * U := by
    have h1 : 0 ≤ (b - 1) * (s + t) := mul_nonneg (by linarith [H.b1]) D0.le
    linarith
  have H9 : t + ρ * FF / κ + k * FF / E ≤ k * p := by
    have e : E * (t + ρ * FF / κ + k * FF / E) = E * (t + ρ * FF / κ) + k * FF := by
      have := E0.ne'
      field_simp
    refine le_of_mul_le_mul_left ?_ E0
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left H8 k0'.le
    have h2 := mul_le_mul_of_nonneg_left H7 E0.le
    linear_combination H6 + h1 + h2
  have c0 : 0 ≤ t + ρ * FF / κ := add_nonneg H.t0.le (div_nonneg (mul_nonneg r0.le F0.le) k0.le)
  have H10 : t + ρ * FF / κ + ρ * FF / E ≤ ρ * p := by
    have h1 := mul_le_mul_of_nonneg_left H9 r0.le
    have h2 := mul_le_mul_of_nonneg_right kr c0
    have e : ρ * (t + ρ * FF / κ + k * FF / E) = ρ * (t + ρ * FF / κ) + k * (ρ * FF / E) := by ring
    refine le_of_mul_le_mul_left ?_ k0'
    linear_combination h1 + h2 + e
  have H11 : ρ * (ρ + κ) / (u * KK) ≤ ρ / E := by
    rw [div_le_div_iff₀ (mul_pos u0 K0) E0, hE]
    have h1 := mul_le_mul_of_nonneg_left H.sim r0.le
    linear_combination h1
  have h1 := mul_le_mul_of_nonneg_left H11 F0.le
  have e : FF * (ρ / κ) = ρ * FF / κ := by ring
  have e2 : FF * (ρ / E) = ρ * FF / E := by ring
  rw [mul_add]; linarith

/-- `y` is greater than `t`. -/
theorem t_lt_y (H : Numbers u t τ s b be y p a δ U W V) : t < y := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  have rot := rotation H
  have ut : 0 < u - t := by linarith [H.tu]
  have h1 : FF * (ρ / u) < FF * (ρ / κ + ρ * (ρ + κ) / (u * KK)) := by
    refine mul_lt_mul_of_pos_left ?_ F0
    have h2 : ρ / u ≤ ρ / κ := div_le_div_of_nonneg_left r0.le k0 ku
    have h3 : 0 < ρ * (ρ + κ) / (u * KK) := div_pos (mul_pos r0 (by linarith)) (mul_pos u0 K0)
    linarith
  have h4 : t + FF * ρ / u < ρ * p := by
    have e : FF * (ρ / u) = FF * ρ / u := by ring
    linarith
  have h5 : ρ * (FF - t) < (u - t) * (ρ * p) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h4 ut)
    have e : (u - t) * (t + FF * ρ / u) - ρ * (FF - t) = t * ((u - t) + ρ - ρ * FF / u) := by
      have := u0.ne'
      field_simp
      ring
    have h6 : ρ * FF / u ≤ (u - t) + ρ := by
      rw [div_le_iff₀ u0]
      have h7 : FF ≤ 1 + u := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h7 r0.le]
    have := mul_nonneg H.t0.le (sub_nonneg.2 h6)
    linarith
  have h8 : FF - t < (u - t) * p := lt_of_mul_lt_mul_left (a := ρ) (by linear_combination h5) r0.le
  have p0 : 0 < p := by
    have h9 : 0 < ρ * p := by
      have : 0 ≤ FF * ρ / u := div_nonneg (mul_nonneg F0.le r0.le) u0.le
      linarith [H.t0]
    exact pos_of_mul_pos_right h9 r0.le
  refine lt_of_mul_lt_mul_right (a := p) ?_ p0.le
  linear_combination h8 + H.eqU

/-- The height of the cap `L`, and the excess `i = 1 + a - W`. -/
theorem height (H : Numbers u t τ s b be y p a δ U W V) :
    U ≤ W ∧ 1 - U ≤ τ * δ ∧ gg ^ 2 * (1 + a - W) ≤ u * (nn * U) ∧ gg * BB ≤ (hh + t) * (ρ * p - t) + t * u * lam + nn * V ∧ t ≤ ρ * p := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  have ty := t_lt_y H
  have s0 : 0 < s := r0.trans_le rs
  have g0 : 0 < gg := by linarith
  have UW : U ≤ W := by
    refine le_of_mul_le_mul_left ?_ H.t0
    linarith [mul_le_mul_of_nonneg_right ty.le U0, H.r0, H.V0]
  have dU : 1 - U ≤ τ * δ := by
    have h1 : 0 ≤ (1 - t) / τ * (U - 1 + τ * δ) := by
      have e : (1 - t) / τ * (U - 1 + τ * δ) = (1 - t) / τ * (U - 1) + (1 - t) * δ := by
        have := H.τ0.ne'
        field_simp
      rw [e]
      linarith [H.row7, H.V0, mul_nonneg H.t0.le H.i0]
    have h2 : 0 < (1 - t) / τ := div_pos (by linarith [H.tu, H.u1]) H.τ0
    linarith [nonneg_of_mul_nonneg_right h1 h2]
  have gi : gg * (1 + a - W) ≤ u * (U - lam * U) := by
    have e : u * (τ * δ) = u - u * (lam * W) - gg * (1 + a - W) := by linear_combination -H.eqW
    linarith [mul_le_mul_of_nonneg_left dU u0.le, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left UW l0) u0.le]
  have gi2 : gg ^ 2 * (1 + a - W) ≤ u * (nn * U) := by
    have h1 := mul_le_mul_of_nonneg_left gi g0.le
    have h2 : gg * (1 - lam) ≤ nn := by
      have := mul_le_mul_of_nonneg_right ug l0
      linear_combination this
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg u0.le U0)
    linear_combination h1 + h3
  have tp : t ≤ ρ * p := by
    have h1 := rotation H
    have : 0 ≤ FF * (ρ / κ + ρ * (ρ + κ) / (u * KK)) :=
      mul_nonneg F0.le (add_nonneg (div_nonneg r0.le k0.le) (div_nonneg (mul_nonneg r0.le (by linarith)) (mul_pos u0 K0).le))
    linarith
  refine ⟨UW, dU, gi2, ?_, tp⟩
  have p0 : 0 < p := pos_of_mul_pos_right (H.t0.trans_le tp) r0.le
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = (be - y) * p - KK := ⟨_, rfl⟩
  have Ω0 : 0 ≤ Ω := by rw [hΩ]; exact H.Ω0
  have ΩP : Ω ≤ ρ * p - nn * U := by
    have e : Ω = (be - u) * p - nn * U := by rw [hΩ]; linear_combination H.eqU
    linarith [mul_le_mul_of_nonneg_right (show be - u ≤ ρ by linarith [H.be1]) p0.le]
  have j0 : t ≤ b * (s + t) - s := by
    have : 0 ≤ (b - 1) * (s + t) := mul_nonneg (by linarith [H.b1]) (by linarith [H.t0])
    linarith
  have zq : 0 ≤ hh + BB - (be - y) * p := by linarith [H.foot]
  have h9 : (1 + κ - t) * BB + t * (hh + BB - (be - y) * p) + nn * (t * W - y * U - V) ≤ (s + y) * Ω := by
    have := mul_le_mul_of_nonneg_right j0 zq
    rw [hΩ]; linarith [H.row9]
  have h10 : (s + y + t) * Ω ≤ (hh + t) * (ρ * p - nn * U) := by
    refine mul_le_mul (by linarith [H.yu, H.ube]) ΩP Ω0 (by linarith [H.ube, H.t0])
  have h11 : nn * t * (1 - (1 + a - W)) ≤ nn * (t * W) := by
    have := mul_nonneg (mul_nonneg n0.le H.t0.le) H.a0
    linear_combination this
  have h12 : nn * (1 + a - W) ≤ nn * U := by
    have h1 : u * nn ≤ gg ^ 2 := by
      rw [sq]; exact mul_le_mul ug ng n0.le g0.le
    refine le_of_mul_le_mul_left ?_ (pow_pos g0 2)
    have h2 := mul_le_mul_of_nonneg_left gi2 n0.le
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg n0.le U0)
    linear_combination h2 + h3
  have h13 := mul_le_mul_of_nonneg_left h12 H.t0.le
  have h14 : nn * U * y ≤ nn * U * hh := mul_le_mul_of_nonneg_left (by linarith [H.yu, H.ube]) (mul_nonneg n0.le U0)
  have h15 : 0 ≤ t * (nn * U) := mul_nonneg H.t0.le (mul_nonneg n0.le U0)
  have eΩ : hh + BB - (be - y) * p = hh + BB - KK - Ω := by rw [hΩ]; ring
  rw [eΩ] at h9
  linear_combination h9 + h10 + h11 + h13 + h14

/-- `2tx/C` times the comparison is at least this. `L` is the speed `a1 (s + x) + (a2/2)(1 + ρ) t`. -/
theorem reduce (H : Numbers u t τ s b be y p a δ U W V) {a1 a2 fm fM wj fj : ℝ} (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hm : fm = u / 2 * p + t - y * p) (hM : fM = u / 2 * U + V)
    (hfj : u / 2 * U ≤ fj) (hw : wj ≤ 1 + BB / hh)
    (pos : 0 < ρ * (a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t) * (u * p - 2 * FF + u * U)
      - t * ((1 + ρ) * (FF - u * U - V) + u * BB / hh)) :
    let θ := a1 * ρ * (s + u / 2) / (t * (u / 2))
    let c₂ := (1 + a2 * ρ) / (u / 2)
    let μ := 2 * lam / (1 + nn)
    let C := 1 / (1 - u / 2)
    0 < C - μ ∧ 0 < U + c₂ * fM + μ * (θ * fM - W) - (p + c₂ * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fj - wj) := by
  intro θ c₂ μ C
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨UW, -⟩ := height H
  have s0 : 0 < s := r0.trans_le rs
  have x1 : 0 < 1 - u / 2 := by linarith [H.u1]
  have C0 : 0 < C := one_div_pos.2 x1
  have μ0 : 0 ≤ μ := div_nonneg (mul_nonneg two_pos.le l0) (by linarith)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ * (1 - u / 2) := ⟨_, rfl⟩
  have ν0 : 0 ≤ ν := hν ▸ mul_nonneg μ0 x1.le
  have ν1 : ν < 1 := by
    have h1 : μ * (1 + nn) = 2 * lam := div_mul_cancel₀ _ (by linarith)
    have h2 : μ * (1 + ρ) ≤ μ * (1 + nn) := mul_le_mul_of_nonneg_left (by linarith) μ0
    have e : μ * (1 + ρ) = 2 * ν := by rw [hν]; ring
    linarith
  have eμ : μ = ν * C := by
    have h2 : 1 - u / 2 ≠ 0 := x1.ne'
    rw [hν]; simp only [C]; rw [mul_one_div, mul_div_cancel_right₀ _ h2]
  have Cμ : 0 < C - μ := by
    have e : C - μ = (1 - ν) * C := by rw [eμ]; ring
    rw [e]; exact mul_pos (by linarith) C0
  refine ⟨Cμ, ?_⟩
  have θ0 : 0 ≤ θ := div_nonneg (mul_nonneg (mul_nonneg ha1 r0.le) (by linarith)) (mul_pos H.t0 (by linarith)).le
  have hfM : u / 2 * U ≤ fM := by linarith [H.V0]
  have conv : u / 2 * U ≤ ν * fM + (1 - ν) * fj := by
    have h1 := mul_le_mul_of_nonneg_left hfM ν0
    have h2 := mul_le_mul_of_nonneg_left hfj (sub_nonneg.2 ν1.le)
    linarith
  have h0 : 0 < hh := by linarith [H.ube]
  have W1 : W ≤ 1 + BB / hh := by
    have h1 : W - 1 ≤ BB / hh := by
      rw [le_div_iff₀ h0]; linarith [H.caps]
    linarith
  have convW : ν * W + (1 - ν) * wj ≤ 1 + BB / hh := by
    have h1 := mul_le_mul_of_nonneg_left W1 ν0
    have h2 := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 ν1.le)
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = U + c₂ * fM + μ * (θ * fM - W) - (p + c₂ * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fj - wj) := ⟨_, rfl⟩
  rw [← hG]
  have eG : G = C * (θ * (ν * fM + (1 - ν) * fj - fm) + c₂ * (1 - u / 2) * (fM - fm) + (1 - u / 2) * (U - p) + 1 - (ν * W + (1 - ν) * wj)) := by
    have eC : C * (1 - u / 2) = 1 := one_div_mul_cancel x1.ne'
    rw [hG, eμ]
    linear_combination (-(c₂ * (fM - fm) + (U - p))) * eC
  have eθ : θ * (t * u) = 2 * a1 * ρ * (s + u / 2) := by
    have h1 := H.t0.ne'
    have h2 := u0.ne'
    simp only [θ]; field_simp
  have ec : c₂ * u = 2 * (1 + a2 * ρ) := by
    have h2 := u0.ne'
    simp only [c₂]; field_simp
  have key : 0 < t * u * (θ * (ν * fM + (1 - ν) * fj - fm) + c₂ * (1 - u / 2) * (fM - fm) + (1 - u / 2) * (U - p) + 1 - (ν * W + (1 - ν) * wj)) := by
    obtain ⟨A, hA⟩ : ∃ A, A = ν * fM + (1 - ν) * fj := ⟨_, rfl⟩
    obtain ⟨Aw, hAw⟩ : ∃ Aw, Aw = ν * W + (1 - ν) * wj := ⟨_, rfl⟩
    rw [← hA, ← hAw]
    rw [← hA] at conv
    rw [← hAw] at convW
    have e : t * u * (θ * (A - fm) + c₂ * (1 - u / 2) * (fM - fm) + (1 - u / 2) * (U - p) + 1 - Aw)
        = 2 * a1 * ρ * (s + u / 2) * (A - fm) + 2 * t * (1 + a2 * ρ) * (1 - u / 2) * (fM - fm) + t * u * (1 - u / 2) * (U - p) + t * u * (1 - Aw) := by
      linear_combination (A - fm) * eθ + t * (1 - u / 2) * (fM - fm) * ec
    rw [e]
    have h1 : 2 * a1 * ρ * (s + u / 2) * (u / 2 * U - fm) ≤ 2 * a1 * ρ * (s + u / 2) * (A - fm) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ha1) r0.le) (by linarith))
    have h2 : t * u * (-(BB / hh)) ≤ t * u * (1 - Aw) := mul_le_mul_of_nonneg_left (by linarith) (mul_pos H.t0 u0).le
    have eF : FF = t + u * p - y * p := by linear_combination (-1 : ℝ) * H.eqU
    have E0 : fM - fm = (u / 2 * p - FF + u / 2 * U) + V := by rw [hM, hm, eF]; ring
    have E1 : u / 2 * U - fm = (u * p - 2 * FF + u * U) / 2 := by rw [hm, eF]; ring
    have h3 : 0 ≤ a2 * ρ * t * (1 + ρ) * V :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha2 r0.le) H.t0.le) (by linarith)) H.V0
    have e2 : u * BB / hh = u * (BB / hh) := by ring
    have h4 : t * u * (1 - u / 2) * (U - p) = t * (1 + ρ) * (u / 2 * U - u / 2 * p) := by ring
    rw [e2] at pos
    rw [E1] at h1
    rw [E0, h4]
    linear_combination pos + h1 + h2 + h3
  have := pos_of_mul_pos_right key (mul_pos H.t0 u0).le
  rw [eG]; exact mul_pos C0 this

/-- The base inequality for `τ ≤ 1/2`. -/
theorem base_small (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (hτ : τ ≤ 1 / 2) {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2) :
    0 < ρ * (a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t) * (u * p - 2 * FF + u * U)
      - t * ((1 + ρ) * (FF - u * U - V) + u * BB / hh) := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨UW, dU, gi2, gB, tp⟩ := height H
  have s0 : 0 < s := r0.trans_le rs
  have g0 : 0 < gg := by linarith
  have h1 : 1 ≤ hh := by linarith [H.ube]
  have h0 : 0 < hh := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = 63 / 20 * (s + u / 2) + 7 / 10 * (1 + ρ) * t := ⟨_, rfl⟩
  have LL : L0 ≤ L := by
    have q1 := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ s + u / 2 by linarith)
    have q2 := mul_le_mul_of_nonneg_right ha2 (mul_nonneg (show 0 ≤ (1 + ρ) / 2 by linarith) H.t0.le)
    rw [hL, hL0]; linear_combination q1 + q2
  rw [← hL]
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + t / hh := ⟨_, rfl⟩
  have m0 : 0 ≤ m := hm ▸ add_nonneg zero_le_one (div_nonneg H.t0.le h0.le)
  have mt : m ≤ 1 + t := by
    have : t / hh ≤ t := div_le_self H.t0.le h1
    linarith
  -- the height
  have B1 : u * BB / hh ≤ u * m / gg * (ρ * p - t) + u ^ 2 * t * lam / (hh * gg) + (1 + ρ) * V := by
    have q1 := mul_le_mul_of_nonneg_left gB (div_nonneg u0.le (mul_pos g0 h0).le)
    have e3 : u / (gg * hh) * (gg * BB) = u * BB / hh := by
      have := g0.ne'
      have := h0.ne'
      field_simp
    have e4 : u / (gg * hh) * ((hh + t) * (ρ * p - t) + t * u * lam + nn * V)
        = u * m / gg * (ρ * p - t) + u ^ 2 * t * lam / (hh * gg) + u * nn / (gg * hh) * V := by
      have := g0.ne'
      have := h0.ne'
      rw [hm]; field_simp
    have q2 : u * nn / (gg * hh) ≤ 1 := by
      rw [div_le_one (mul_pos g0 h0), mul_comm gg]
      exact mul_le_mul (by linarith [H.u1]) ng n0.le h0.le
    have q3 : u * nn / (gg * hh) * V ≤ (1 + ρ) * V := mul_le_mul_of_nonneg_right (by linarith) H.V0
    rw [e3, e4] at q1
    linarith
  have B2 : u ^ 2 * t * lam / (hh * gg) ≤ u * U := by
    rw [div_le_iff₀ (mul_pos h0 g0)]
    have q1 : u * t ≤ hh * gg := mul_le_mul (by linarith [H.u1]) (by linarith [H.tu, H.u1]) H.t0.le h0.le
    have q2 := mul_le_mul q1 lU l0 (mul_pos h0 g0).le
    have := mul_le_mul_of_nonneg_left q2 u0.le
    linear_combination this
  obtain ⟨L', hL'⟩ : ∃ L', L' = L - t * m / gg := ⟨_, rfl⟩
  -- the speed
  have t2 : t ≤ 1 - 2 * ρ := by
    have : s * τ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hτ s0.le
    linarith [H.ρs]
  have s2 : 2 * ρ ≤ s := by
    have : s * τ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hτ s0.le
    linarith [H.ρs]
  have g2 : gg ≤ 1 + u / 2 := by
    have := mul_le_mul_of_nonneg_left hτ u0.le
    linarith
  have tg : 1 / 2 ≤ 1 / τ - gg := by
    have : 2 ≤ 1 / τ := by
      rw [le_div_iff₀ H.τ0]; linarith
    linarith [H.u1]
  obtain ⟨L0', hL0'⟩ : ∃ L0', L0' = L0 - t * m / gg := ⟨_, rfl⟩
  have tm : t * m / gg ≤ t * (1 + t) := by
    have q1 : t * m / gg ≤ t * m := div_le_self (mul_nonneg H.t0.le m0) (by linarith)
    have := mul_le_mul_of_nonneg_left mt H.t0.le
    linarith
  have P1 : t * (275 / 1000 + 7875 / 1000 * ρ) ≤ L0' := by
    have q1 : 1575 / 1000 + 4725 / 1000 * ρ - 13 / 10 * t ≤ L0' := by
      have : t * t ≤ t := mul_le_of_le_one_left H.t0.le (by linarith [H.tu, H.u1])
      have : 0 ≤ ρ * t := mul_nonneg r0.le H.t0.le
      rw [hL0', hL0]; linarith
    have q2 := mul_le_mul_of_nonneg_right t2 (show 0 ≤ 1575 / 1000 + 7875 / 1000 * ρ by linarith)
    have := sq_nonneg ρ
    linarith
  have P2 : 75 / 1000 + 15 / 100 * ρ - 4225 / 1000 * ρ ^ 2 - 68 / 1000 ≤ u * L0 - (1 + ρ) * gg - 2 * ρ * m := by
    have q1 : u * (63 / 20 * (2 * ρ + u / 2) + 7 / 10 * (1 + ρ) * t) ≤ u * L0 := by
      rw [hL0]; exact mul_le_mul_of_nonneg_left (by linarith) u0.le
    have q2 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 1 + ρ by linarith)
    have q3 := mul_le_mul_of_nonneg_left mt (show 0 ≤ 2 * ρ by linarith)
    have q4 : -(68 / 1000) ≤ (7 / 10 * (1 - ρ ^ 2) - 2 * ρ) * t := by
      rcases le_or_gt 0 (7 / 10 * (1 - ρ ^ 2) - 2 * ρ) with c | c
      · linarith [mul_nonneg c H.t0.le]
      · have r3 : 3 / 10 < ρ := by
          by_contra! r4
          have : ρ ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ r0.le r4 2
          linarith
        have t4 : t ≤ 4 / 10 := by linarith
        have c1 : -(17 / 100) ≤ 7 / 10 * (1 - ρ ^ 2) - 2 * ρ := by
          have : ρ ^ 2 ≤ (382 / 1000) ^ 2 := pow_le_pow_left₀ r0.le r382.le 2
          linarith
        have := mul_le_mul_of_nonpos_left t4 c.le
        linarith
    have e : u * (63 / 20 * (2 * ρ + u / 2) + 7 / 10 * (1 + ρ) * t) - (1 + ρ) * (1 + u / 2) - 2 * ρ * (1 + t)
        = 75 / 1000 + 15 / 100 * ρ - 4225 / 1000 * ρ ^ 2 + (7 / 10 * (1 - ρ ^ 2) - 2 * ρ) * t := by ring
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = t * (u * L - (1 + ρ) * gg - 2 * ρ * m) + ρ * L' * (1 / τ - gg) := ⟨_, rfl⟩
  have L0'0 : 0 ≤ L0' := (mul_nonneg H.t0.le (by linarith)).trans P1
  have S0 : 0 < S := by
    have q1 := mul_le_mul_of_nonneg_left P2 H.t0.le
    have q2 : L0' * (1 / 2) ≤ L0' * (1 / τ - gg) := mul_le_mul_of_nonneg_left tg L0'0
    have q3 := mul_le_mul_of_nonneg_left q2 r0.le
    have q4 := mul_le_mul_of_nonneg_left P1 (show 0 ≤ ρ / 2 by linarith)
    have q5 : 0 ≤ (L - L0) * (t * u + ρ * (1 / τ - gg)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_pos H.t0 u0).le (mul_nonneg r0.le (by linarith)))
    have e : S = t * (u * L0 - (1 + ρ) * gg - 2 * ρ * m) + ρ * (L0' * (1 / τ - gg)) + (L - L0) * (t * u + ρ * (1 / τ - gg)) := by
      rw [hS, hL', hL0']; ring
    have c : 0 < t * (7 / 1000 + 2875 / 10000 * ρ * (1 - ρ)) :=
      mul_pos H.t0 (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) r0.le) (by linarith)))
    linarith
  have L'0 : 0 ≤ L' := by
    have : L0' ≤ L' := by rw [hL', hL0']; linarith
    exact L0'0.trans this
  -- the rotation
  have R1 : FF * (u * t / gg + ρ * (1 / τ + (ρ + κ) / gg)) ≤ u * (ρ * p) := by
    have q1 := mul_le_mul_of_nonneg_left (rotation H) u0.le
    have e3 : u * (t + FF * (ρ / κ + ρ * (ρ + κ) / (u * KK))) = u * t + FF * ρ * (1 / τ + (ρ + κ) / KK) := by
      have := u0.ne'
      have := H.τ0.ne'
      have := K0.ne'
      field_simp
    have q2 : (ρ + κ) / gg ≤ (ρ + κ) / KK := div_le_div_of_nonneg_left (by linarith) K0 Kg
    have q3 := mul_le_mul_of_nonneg_left q2 (mul_nonneg F0.le r0.le)
    have q4 : FF * (u * t / gg) ≤ u * t := by
      have e4 : FF * (u * t / gg) = u * t * (FF / gg) := by ring
      rw [e4]
      exact mul_le_of_le_one_right (mul_pos u0 H.t0).le ((div_le_one g0).2 Fg)
    linear_combination q1 + q3 + q4 - e3
  have R2 : FF * (u * t ^ 2 * m / gg ^ 2) ≤ u * t ^ 2 * m / gg := by
    have e4 : ∀ G F : ℝ, F * (u * t ^ 2 * m / G ^ 2) = u * t ^ 2 * m / G * (F / G) := fun _ _ => by ring
    rw [e4 gg FF]
    exact mul_le_of_le_one_right (div_nonneg (mul_nonneg (mul_nonneg u0.le (sq_nonneg t)) m0) g0.le) ((div_le_one g0).2 Fg)
  have R3 : FF * (S / gg) = L' * (FF * (u * t / gg + ρ * (1 / τ + (ρ + κ) / gg))) - (2 * ρ * L + t * (1 + ρ)) * FF + FF * (u * t ^ 2 * m / gg ^ 2) := by
    have := g0.ne'
    have := H.τ0.ne'
    rw [hS, hL']; field_simp; ring
  have R4 : 0 < FF * (S / gg) := mul_pos F0 (div_pos S0 g0)
  have q1 := mul_le_mul_of_nonneg_left R1 L'0
  have q2 := mul_le_mul_of_nonneg_left B1 H.t0.le
  have q3 := mul_le_mul_of_nonneg_left B2 H.t0.le
  have L00 : 0 ≤ L := by
    have : 0 ≤ t * m / gg := div_nonneg (mul_nonneg H.t0.le m0) g0.le
    linarith
  have q4 : 0 ≤ (ρ * L + t * (1 + ρ) - t) * (u * U) :=
    mul_nonneg (by linarith [mul_nonneg r0.le L00, mul_nonneg H.t0.le r0.le]) (mul_nonneg u0.le U0)
  have e5 : ρ * L * (u * p - 2 * FF + u * U) = u * L' * (ρ * p) + u * t * m / gg * (ρ * p) - 2 * ρ * L * FF + ρ * L * (u * U) := by
    rw [hL']; ring
  have e6 : t * (u * m / gg * (ρ * p - t)) = u * t * m / gg * (ρ * p) - u * t ^ 2 * m / gg := by ring
  linear_combination R4 + q1 + q2 + q3 + q4 + R2 + R3 - e5 + e6

theorem b_lt (H : Numbers u t τ s b be y p a δ U W V) (hτ : 1 / 2 < τ) : b < 4 ∧ 3 / 4 * (1 + ρ) ≤ KK ∧ t < 3 / 4 ∧ κ ≤ s + t ∧ ρ * (1 + (s + t) / u) ≤ (1 - t) - τ * (s + t) := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  have s0 : 0 < s := r0.trans_le rs
  have D0 : 0 < s + t := by linarith [H.t0]
  have kD : κ ≤ s + t := by linarith [H.hK, H.be1]
  have sim1 : (s + t) * (ρ + κ) ≤ u * (u - t) := by
    have : s + t ≤ b * (s + t) := le_mul_of_one_le_left D0.le H.b1
    exact (mul_le_mul_of_nonneg_right this (by linarith)).trans H.sim
  have m1 : ρ * (1 + (s + t) / u) ≤ (1 - t) - τ * (s + t) := by
    have e : (s + t) / u * u = s + t := div_mul_cancel₀ _ u0.ne'
    refine le_of_mul_le_mul_right ?_ u0
    have e2 : ρ * (1 + (s + t) / u) * u = ρ * (u + (s + t)) := by
      have := u0.ne'
      field_simp
    rw [e2]; linear_combination sim1
  have b4 : b < 4 := by
    have q1 : b * κ * κ ≤ b * (s + t) * (ρ + κ) := by
      have b0 : 0 ≤ b := by linarith [H.b1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left kD b0) (by linarith) k0.le (mul_nonneg b0 D0.le)
    have q2 : u * (u - t) ≤ u * u := mul_le_mul_of_nonneg_left (by linarith [H.t0]) u0.le
    have q3 : b * τ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_left (a := u ^ 2) ?_ (pow_pos u0 2)
      linear_combination q1 + q2 + H.sim
    have q4 : (1 / 2) ^ 2 < τ ^ 2 := by gcongr
    by_contra! c
    have := mul_le_mul c q4.le (by positivity) (by linarith)
    have : 4 * τ ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right c (sq_nonneg τ)).trans q3
    linarith
  have m2 : ρ ≤ KK - τ * gg := by
    have q1 := mul_le_mul_of_nonneg_left (H.τ1) r0.le
    have q2 := mul_le_mul_of_nonneg_left kD H.τ0.le
    have q3 : ρ * τ ≤ ρ * ((s + t) / u) := by
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      rw [le_div_iff₀ u0]; linarith
    linear_combination m1 + q2 + q3
  have K75 : 3 / 4 * (1 + ρ) ≤ KK := by
    have q1 : (1 / 2) * gg ≤ τ * gg := mul_le_mul_of_nonneg_right hτ.le (by linarith)
    have q2 : u * (1 / 2) ≤ κ := mul_le_mul_of_nonneg_left hτ.le u0.le
    linarith
  have t75 : t < 3 / 4 := by
    have q1 : 0 ≤ ρ * ((s + t) / u) := mul_nonneg r0.le (div_nonneg D0.le u0.le)
    have q2 : u * τ * (1 / 2) ≤ u * τ * τ := mul_le_mul_of_nonneg_left hτ.le k0.le
    have q3 : u * τ * τ ≤ τ * (s + t) := by
      have := mul_le_mul_of_nonneg_left kD H.τ0.le
      linear_combination this
    have q4 : u * (1 / 4) < u * τ * τ := by
      have : (1 / 2) ^ 2 < τ ^ 2 := by gcongr
      have := mul_lt_mul_of_pos_left this u0
      linear_combination this
    linarith [H.u1]
  exact ⟨b4, K75, t75, kD, m1⟩

/-- The three-number bound for `A/(1 - U)` from a failure of the base inequality, `τ > 1/2`. -/
theorem upper_large (H : Numbers u t τ s b be y p a δ U W V) (hτ : 1 / 2 < τ) {a1 a2 L2 : ℝ}
    (L20 : 0 < L2) (hL2 : L2 ≤ a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t - t / KK)
    (fail : ρ * (a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t) * (u * p - 2 * FF + u * U)
      - t * ((1 + ρ) * (FF - u * U - V) + u * BB / hh) ≤ 0) :
    u * p - FF ≤ (1 - U) * (gg + t / ρ * (((1 + ρ) * gg * KK + 2 * ρ * gg - u * t) / (KK * L2))) := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨UW, dU, gi2, gB, tp⟩ := height H
  obtain ⟨b4, K75, t75, -⟩ := b_lt H hτ
  have s0 : 0 < s := r0.trans_le rs
  have g0 : 0 < gg := by linarith
  have h1 : 1 ≤ hh := by linarith [H.ube]
  have h0 : 0 < hh := by linarith
  have b0 : 0 < b := one_pos.trans_le H.b1
  obtain ⟨L, hL⟩ : ∃ L, L = a1 * (s + u / 2) + a2 / 2 * (1 + ρ) * t := ⟨_, rfl⟩
  rw [← hL] at fail hL2
  have L0 : 0 ≤ L := by
    have : 0 ≤ t / KK := div_nonneg H.t0.le K0.le
    linarith
  have B1 : u * BB / hh ≤ u * (ρ * p - t) / KK + u ^ 2 * t * lam / (KK * gg) + (1 + ρ) * V := by
    have q1 := mul_le_mul_of_nonneg_left gB (div_nonneg u0.le (mul_pos g0 h0).le)
    have e3 : u / (gg * hh) * (gg * BB) = u * BB / hh := by
      have := g0.ne'
      have := h0.ne'
      field_simp
    have e4 : u / (gg * hh) * ((hh + t) * (ρ * p - t) + t * u * lam + nn * V)
        = u * (ρ * p - t) * ((hh + t) / (gg * hh)) + u ^ 2 * t * lam / (gg * hh) + u * nn / (gg * hh) * V := by ring
    have q2 : u * nn / (gg * hh) ≤ 1 := by
      rw [div_le_one (mul_pos g0 h0), mul_comm gg]
      exact mul_le_mul (by linarith [H.u1]) ng n0.le h0.le
    have q3 : u * nn / (gg * hh) * V ≤ (1 + ρ) * V := mul_le_mul_of_nonneg_right (by linarith) H.V0
    have q4 : (hh + t) / (gg * hh) ≤ 1 / KK := by
      rw [div_le_div_iff₀ (mul_pos g0 h0) K0]
      have := mul_le_mul_of_nonneg_left H.hK H.t0.le
      linear_combination this
    have q5 := mul_le_mul_of_nonneg_left q4 (mul_nonneg u0.le (sub_nonneg.2 tp))
    have q6 : u ^ 2 * t * lam / (gg * hh) ≤ u ^ 2 * t * lam / (KK * gg) := by
      refine div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg u) H.t0.le) l0) (mul_pos K0 g0) ?_
      rw [mul_comm KK]
      exact mul_le_mul_of_nonneg_left H.hK g0.le
    have e5 : u * (ρ * p - t) * (1 / KK) = u * (ρ * p - t) / KK := by ring
    rw [e3, e4] at q1
    linarith
  -- what the excess height leaves
  have C1 : 0 ≤ u * (ρ * L + t * (1 + ρ)) * (1 - lam) * U - u * t / KK * (ρ * lam * U - t * U + u * t * lam / gg) := by
    have q1 : u * t * lam / gg ≤ t * U := by
      rw [div_le_iff₀ g0]
      have q2 := mul_le_mul ug lU l0 g0.le
      have := mul_le_mul_of_nonneg_left q2 H.t0.le
      linear_combination this
    have q3 : ρ * lam ≤ (1 + ρ) * KK * (1 - lam) := by
      have c1 : 1 / 4 ≤ 1 - lam := by
        have : 1 / 4 ≤ 1 / b := one_div_le_one_div_of_le b0 b4.le
        linarith
      have c2 : ρ * lam ≤ ρ * (3 / 4) := mul_le_mul_of_nonneg_left (by linarith) r0.le
      have c3 := mul_le_mul (mul_le_mul_of_nonneg_left K75 (show 0 ≤ 1 + ρ by linarith)) c1 (by norm_num) (mul_nonneg (by linarith) K0.le)
      have c4 := sq_nonneg (1 - ρ)
      linarith
    have q4 : t / KK * (ρ * lam) ≤ (ρ * L + t * (1 + ρ)) * (1 - lam) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ K0]
      have c1 := mul_le_mul_of_nonneg_left q3 H.t0.le
      have c2 : 0 ≤ ρ * L * (1 - lam) * KK := mul_nonneg (mul_nonneg (mul_nonneg r0.le L0) (by linarith)) K0.le
      linear_combination c1 + c2
    have q5 := mul_le_mul_of_nonneg_left q4 (mul_nonneg u0.le U0)
    have q6 := mul_le_mul_of_nonneg_left q1 (div_nonneg (mul_nonneg u0.le H.t0.le) K0.le)
    linear_combination q5 + q6
  have C2 : ρ * (L - t / KK) * (u * p - FF) ≤ (1 - U) * ((ρ * L + t * (1 + ρ)) * gg + t / KK * (ρ * gg - u * t)) := by
    have q2 := mul_le_mul_of_nonneg_left B1 H.t0.le
    have e : ρ * (L - t / KK) * (u * p - FF) - (1 - U) * ((ρ * L + t * (1 + ρ)) * gg + t / KK * (ρ * gg - u * t))
        = ρ * L * (u * p - 2 * FF + u * U) - (ρ * L + t * (1 + ρ)) * 0 - t * (1 + ρ) * (FF - u * U)
          - t * (u * (ρ * p - t) / KK + u ^ 2 * t * lam / (KK * gg))
          - (u * (ρ * L + t * (1 + ρ)) * (1 - lam) * U - u * t / KK * (ρ * lam * U - t * U + u * t * lam / gg)) := by
      have := g0.ne'
      have := K0.ne'
      field_simp
      ring
    linarith
  obtain ⟨Hh, hH⟩ : ∃ Hh, Hh = (1 + ρ) * gg * KK + 2 * ρ * gg - u * t := ⟨_, rfl⟩
  rw [← hH]
  have H0 : 0 ≤ Hh := by
    have c1 : u * t ≤ KK := by
      have : u * t ≤ t := mul_le_of_le_one_left H.t0.le H.u1.le
      linarith
    have c2 : 1 ≤ (1 + ρ) * gg := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have c3 := le_mul_of_one_le_left K0.le c2
    have c4 : 0 ≤ 2 * ρ * gg := mul_nonneg (by linarith) g0.le
    linarith
  have e : (ρ * L + t * (1 + ρ)) * gg + t / KK * (ρ * gg - u * t) = ρ * (L - t / KK) * gg + t * Hh / KK := by
    have := K0.ne'
    rw [hH]; field_simp; ring
  rw [e] at C2
  have L'0 : 0 < L - t / KK := L20.trans_le hL2
  have C3 : t * Hh / KK ≤ ρ * (L - t / KK) * (t / ρ * (Hh / (KK * L2))) := by
    have e2 : ρ * (L - t / KK) * (t / ρ * (Hh / (KK * L2))) = t * Hh / KK * ((L - t / KK) / L2) := by
      have := r0.ne'
      field_simp
    rw [e2]
    exact le_mul_of_one_le_right (div_nonneg (mul_nonneg H.t0.le H0) K0.le) ((one_le_div L20).2 hL2)
  refine le_of_mul_le_mul_left (a := ρ * (L - t / KK)) ?_ (mul_pos r0 L'0)
  have c := mul_le_mul_of_nonneg_left C3 (show 0 ≤ 1 - U by linarith)
  linear_combination C2 + c

end Cm

/-! ### The three numbers -/

/-- `K = 1 + u τ - t`, where `u = 1 - ρ`. -/
def threeK (ρ t τ : ℝ) : ℝ := 1 + (1 - ρ) * τ - t

/-- The lower bound `L₂` for the speed, with the constants `63/20` and `7/5`. -/
noncomputable def threeL (ρ t τ : ℝ) : ℝ := 63 / 20 * (max (ρ / τ) ((1 - ρ) * τ - t) + (1 - ρ) / 2) + 7 / 10 * (1 + ρ) * t - t / threeK ρ t τ

/-- The upper bound `J₀`. -/
noncomputable def threeJ (ρ t τ : ℝ) : ℝ :=
  (1 + (1 - ρ) * τ) + t / ρ * (((1 + ρ) * (1 + (1 - ρ) * τ) * threeK ρ t τ + 2 * ρ * (1 + (1 - ρ) * τ) - (1 - ρ) * t) / (threeK ρ t τ * threeL ρ t τ))

/-- The first lower bound `B₁`. -/
noncomputable def threeB1 (ρ t τ : ℝ) : ℝ := 1 / τ + (1 - ρ) * t / ρ + (ρ + (1 - ρ) * τ) * t / threeK ρ t τ

/-- The second lower bound `B₂`. -/
noncomputable def threeB2 (ρ t τ : ℝ) : ℝ := threeK ρ t τ / ((1 - t) - τ * ((1 - ρ) * τ))

/-- The inequality in three numbers, `lt_max_of_three_numbers`, with the names above. -/
theorem three_lt {ρ t τ : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (htu : t < 1 - ρ) (hτ : 1 / 2 ≤ τ) (hτ1 : τ ≤ 1)
    (h : (t + max (ρ / τ) ((1 - ρ) * τ - t)) * (ρ + (1 - ρ) * τ) ≤ (1 - ρ) * (1 - ρ - t)) :
    threeJ ρ t τ < max (threeB1 ρ t τ) (threeB2 ρ t τ) := by
  have k := MinimalityExtra.ThreeNumbers.lt_max_of_three_numbers ρ t τ hρ ht htu hτ hτ1 h
  dsimp only at k
  rw [show (3.15 : ℝ) = 63 / 20 by norm_num, show (1.4 : ℝ) / 2 = 7 / 10 by norm_num, mul_div_assoc] at k
  exact k

namespace Cm

variable {u t τ s b be y p a δ U W V : ℝ}

/-- The base inequality for `τ > 1/2`. -/
theorem base_large (H : Numbers u t τ s b be y p a δ U W V) (hτ : 1 / 2 < τ) {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2)
    (NL : δ * (u * τ + (1 - u) * p - (1 + u * τ - u * (1 - 1 / b)) * U) ≤ a * (u * p - (1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U))) :
    0 < (1 - u) * (a1 * (s + u / 2) + a2 / 2 * (1 + (1 - u)) * t) * (u * p - 2 * (1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U) + u * U)
      - t * ((1 + (1 - u)) * ((1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U) - u * U - V) + u * ((1 - t) * δ - t * a - (s + t)) / (be + s)) := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨UW, dU, gi2, gB, tp⟩ := height H
  obtain ⟨b4, K75, t75, kD, m1⟩ := b_lt H hτ
  have s0 : 0 < s := r0.trans_le rs
  have g0 : 0 < 1 + u * τ := by linarith
  have h0 : 0 < be + s := by linarith [H.ube]
  have p0 : 0 < p := pos_of_mul_pos_right (H.t0.trans_le tp) r0.le
  have eu : 1 - (1 - u) = u := by ring
  have eK : threeK (1 - u) t τ = 1 + u * τ - t := by rw [threeK, eu]
  have m2 : max ((1 - u) / τ) (u * τ - t) ≤ s := by
    refine max_le ?_ (by linarith)
    rw [div_le_iff₀ H.τ0]; exact H.ρs
  have m3 : 1 - u ≤ max ((1 - u) / τ) (u * τ - t) :=
    ((le_div_iff₀ H.τ0).2 (mul_le_of_le_one_right r0.le H.τ1)).trans (le_max_left _ _)
  have tK : t / (1 + u * τ - t) < 1 := by
    rw [div_lt_one K0]; linarith
  have L20 : 0 < threeL (1 - u) t τ := by
    rw [threeL, eu, eK]
    have : 0 ≤ (1 + (1 - u)) * t := mul_nonneg (by linarith) H.t0.le
    linarith
  have L2le : threeL (1 - u) t τ ≤ a1 * (s + u / 2) + a2 / 2 * (1 + (1 - u)) * t - t / (1 + u * τ - t) := by
    rw [threeL, eu, eK]
    have q1 := mul_le_mul ha1 (show max ((1 - u) / τ) (u * τ - t) + u / 2 ≤ s + u / 2 by linarith) (by linarith) (by linarith)
    have q2 := mul_le_mul_of_nonneg_right ha2 (mul_nonneg (show 0 ≤ (1 + (1 - u)) / 2 by linarith) H.t0.le)
    linear_combination q1 + q2
  have reg := three_lt (t := t) (τ := τ) r0 H.t0 (by rw [eu]; exact H.tu) hτ.le H.τ1 (by
    rw [eu]
    have c : t + max ((1 - u) / τ) (u * τ - t) ≤ b * (s + t) := by
      have := le_mul_of_one_le_left (show 0 ≤ s + t by linarith [H.t0]) H.b1
      linarith
    exact (mul_le_mul_of_nonneg_right c (by linarith)).trans H.sim)
  by_contra! fail
  have up := upper_large H hτ L20 L2le fail
  have eJ : (1 + u * τ) + t / (1 - u) * (((1 + (1 - u)) * (1 + u * τ) * (1 + u * τ - t) + 2 * (1 - u) * (1 + u * τ) - u * t) / ((1 + u * τ - t) * threeL (1 - u) t τ))
      = threeJ (1 - u) t τ := by rw [threeJ, eK, eu]
  rw [eJ] at up
  have U1' : 0 < 1 - U := by linarith
  have J0 : 0 < threeJ (1 - u) t τ := by
    have c1 : u * t ≤ 1 + u * τ - t := by
      have : u * t ≤ t := mul_le_of_le_one_left H.t0.le H.u1.le
      linarith
    have c2 : 1 ≤ (1 + (1 - u)) * (1 + u * τ) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have c3 := le_mul_of_one_le_left K0.le c2
    have c4 : 0 ≤ 2 * (1 - u) * (1 + u * τ) := mul_nonneg (by linarith) g0.le
    rw [← eJ]
    refine add_pos_of_pos_of_nonneg g0 (mul_nonneg (div_nonneg H.t0.le r0.le) (div_nonneg (by linarith) (mul_pos K0 L20).le))
  rcases lt_max_iff.1 reg with h | h
  · -- the rotation
    have q1 : (1 - U) * threeB1 (1 - u) t τ ≤ u * p - (1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U) := by
      obtain ⟨F, hF⟩ : ∃ F, F = 1 + u * τ - (1 + u * τ - u * (1 - 1 / b)) * U := ⟨_, rfl⟩
      have rot := rotation H
      rw [← hF] at rot F0 ⊢
      have c1 : u * t / (1 - u) + F * (1 / τ + (1 - u + u * τ) / (1 + u * τ - t)) ≤ u * p := by
        have e : u / (1 - u) * (t + F * ((1 - u) / (u * τ) + (1 - u) * (1 - u + u * τ) / (u * (1 + u * τ - t))))
            = u * t / (1 - u) + F * (1 / τ + (1 - u + u * τ) / (1 + u * τ - t)) := by
          have := r0.ne'
          have := u0.ne'
          have := H.τ0.ne'
          have := K0.ne'
          field_simp
        have e2 : u / (1 - u) * ((1 - u) * p) = u * p := by
          have := r0.ne'
          field_simp
        have := mul_le_mul_of_nonneg_left rot (div_nonneg u0.le r0.le)
        rwa [e, e2] at this
      have c2 : (1 + u * τ) * (1 - U) ≤ F := by
        have : 0 ≤ u * (1 - 1 / b) * U := mul_nonneg (mul_nonneg u0.le l0) U0
        rw [hF]; linarith
      have c3 : 0 ≤ 1 / τ + (1 - u + u * τ) / (1 + u * τ - t) - 1 := by
        have : 1 ≤ 1 / τ := (one_le_div H.τ0).2 H.τ1
        have : 0 ≤ (1 - u + u * τ) / (1 + u * τ - t) := div_nonneg (by linarith) K0.le
        linarith
      have c4 := mul_le_mul_of_nonneg_right c2 c3
      have c5 : (1 - U) * (u * t / (1 - u)) ≤ u * t / (1 - u) :=
        mul_le_of_le_one_left (div_nonneg (mul_pos u0 H.t0).le r0.le) (by linarith)
      have e : (1 + u * τ) * (1 / τ + (1 - u + u * τ) / (1 + u * τ - t) - 1) = 1 / τ + (1 - u + u * τ) * t / (1 + u * τ - t) := by
        have := H.τ0.ne'
        have := K0.ne'
        field_simp
        ring
      have eB : threeB1 (1 - u) t τ = (1 + u * τ) * (1 / τ + (1 - u + u * τ) / (1 + u * τ - t) - 1) + u * t / (1 - u) := by
        rw [e, threeB1, eK, eu]; ring
      rw [eB]
      linear_combination c1 + c4 + c5
    have q2 := q1.trans up
    exact absurd (le_of_mul_le_mul_left q2 U1') (not_le.2 h)
  · -- the metric inequality
    obtain ⟨D, hD⟩ : ∃ D, D = (1 - t) - τ * (u * τ) := ⟨_, rfl⟩
    have D0 : 0 < D := by
      have c1 : 0 < (1 - u) * (1 + (s + t) / u) :=
        mul_pos r0 (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by linarith [H.t0]) u0.le))
      have c2 := mul_le_mul_of_nonneg_left kD H.τ0.le
      rw [hD]; linarith
    have eB : threeB2 (1 - u) t τ = (1 + u * τ - t) / D := by rw [threeB2, eK, eu, hD]
    rw [eB, lt_div_iff₀ D0] at h
    obtain ⟨J, hJ⟩ : ∃ J, J = threeJ (1 - u) t τ := ⟨_, rfl⟩
    rw [← hJ] at h up J0
    obtain ⟨K, hK⟩ : ∃ K, K = 1 + u * τ - t := ⟨_, rfl⟩
    have K0' : 0 < K := hK ▸ K0
    rw [← hK] at h
    obtain ⟨z, hz⟩ : ∃ z, z = (1 - u) * p - (1 + u * τ - u * (1 - 1 / b)) * U := ⟨_, rfl⟩
    have Ωz : (be - y) * p - (1 + u * τ - t) ≤ z := by
      have e : (be - y) * p - (1 + u * τ - t) = (be - u) * p - (1 + u * τ - u * (1 - 1 / b)) * U := by linear_combination H.eqU
      rw [e, hz]
      linarith [mul_le_mul_of_nonneg_right (show be - u ≤ 1 - u by linarith [H.be1]) p0.le]
    have z0 : 0 ≤ z := H.Ω0.trans Ωz
    obtain ⟨B, hB⟩ : ∃ B, B = (1 - t) * δ - t * a - (s + t) := ⟨_, rfl⟩
    have B0 : 0 ≤ B := hB ▸ H.B0
    have KB : K * B ≤ (be + s) * z := by
      have c1 : 0 ≤ (b * (s + t) - s) := by
        have := le_mul_of_one_le_left (show 0 ≤ s + t by linarith [H.t0]) H.b1
        linarith [H.t0]
      have c2 := mul_nonneg c1 (sub_nonneg.2 H.foot)
      have c3 := mul_nonneg n0.le H.r0
      have c4 : (s + y) * ((be - y) * p - (1 + u * τ - t)) ≤ (be + s) * z :=
        mul_le_mul (by linarith [H.yu, H.ube]) Ωz H.Ω0 h0.le
      rw [hK, hB]; linarith [H.row9]
    have W1 : W - 1 ≤ z / K := by
      rw [le_div_iff₀ K0']
      refine le_of_mul_le_mul_left ?_ h0
      have c1 := mul_le_mul_of_nonneg_left H.caps K0'.le
      rw [← hB] at c1
      linear_combination c1 + KB
    obtain ⟨q, hq⟩ : ∃ q, q = (1 - t) / τ := ⟨_, rfl⟩
    have eq1 : q * τ = 1 - t := by rw [hq]; exact div_mul_cancel₀ _ H.τ0.ne'
    have q0 : 0 < q := hq ▸ div_pos (by linarith [H.tu, H.u1]) H.τ0
    have dW : τ * δ = 1 - (1 - 1 / b) * W - (1 + u * τ) * (1 + a - W) / u := by
      have := u0.ne'
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← mul_right_inj' u0.ne', mul_add, mul_add, mul_div_cancel₀ _ u0.ne']
      linear_combination -H.eqW
    have Bq : B = q * (τ * δ) - t * a - (s + t) := by rw [hB, ← eq1]; ring
    have c13 : (be + s + t) * a ≤ q - (s + t) - (q * (1 + u * τ) / u - (be + s)) * (1 + a - W) := by
      have c1 : (be + s) * (a - (1 + a - W)) ≤ B := by
        have := H.caps
        rw [← hB] at this
        linear_combination this
      have c2 : 0 ≤ q * ((1 - 1 / b) * W) := mul_nonneg q0.le (mul_nonneg l0 (U0.trans UW))
      have e : q * (τ * δ) = q - q * ((1 - 1 / b) * W) - q * (1 + u * τ) / u * (1 + a - W) := by rw [dW]; ring
      linear_combination c1 + c2 + Bq + e
    have qg : be + s ≤ q * (1 + u * τ) / u := by
      rw [le_div_iff₀ u0]
      have c1 : (be + s) * u ≤ (1 + s) * u := mul_le_mul_of_nonneg_right (by linarith [H.be1]) u0.le
      have c2 : s + t ≤ q * 1 := by
        rw [mul_one, hq, le_div_iff₀ H.τ0]
        have : 0 ≤ (1 - u) * (1 + (s + t) / u) :=
          mul_nonneg r0.le (add_nonneg zero_le_one (div_nonneg (by linarith [H.t0]) u0.le))
        linarith
      have e : q * (1 + u * τ) = q + u * (1 - t) := by linear_combination u * eq1
      have c5 : u * (s + t) ≤ s + t := mul_le_of_le_one_left (by linarith [H.t0]) H.u1.le
      linear_combination c1 + c2 + c5 - e
    have c14 : a ≤ u * D / K + (1 - t - (u * τ) ^ 2) * z / K ^ 2 := by
      have c2 : (t + q * (1 + u * τ) / u) * a ≤ q - (s + t) + (q * (1 + u * τ) / u - (be + s)) * (z / K) := by
        have c3 := mul_le_mul_of_nonneg_left (show a - z / K ≤ 1 + a - W by linarith) (sub_nonneg.2 qg)
        linear_combination c13 + c3
      have c4 : (t + q * (1 + u * τ) / u) * a ≤ q - u * τ + (q * (1 + u * τ) / u - K) * (z / K) := by
        have c5 := mul_le_mul_of_nonneg_right (show q * (1 + u * τ) / u - (be + s) ≤ q * (1 + u * τ) / u - K by rw [hK]; linarith [H.hK]) (div_nonneg z0 K0'.le)
        linarith
      have e1' : (u * τ) * (t + q * (1 + u * τ) / u) = K := by
        have := u0.ne'
        rw [hK]; field_simp
        linear_combination (1 + u * τ) * eq1
      have e2' : (u * τ) * (q * (1 + u * τ) / u - K) = 1 - t - (u * τ) ^ 2 := by
        have e3 : (u * τ) * (q * (1 + u * τ) / u - K) = (u * τ) * (t + q * (1 + u * τ) / u) - (u * τ) * (t + K) := by ring
        rw [e3, e1', hK]; ring
      have e3' : (u * τ) * (q - u * τ) = u * D := by
        rw [hD]; linear_combination u * eq1
      have c6 := mul_le_mul_of_nonneg_left c4 k0.le
      have e4' : u * τ * ((t + q * (1 + u * τ) / u) * a) = K * a := by rw [← e1']; ring
      have e5' : u * τ * (q - u * τ + (q * (1 + u * τ) / u - K) * (z / K)) = u * D + (1 - t - (u * τ) ^ 2) * (z / K) := by
        rw [← e3', ← e2']; ring
      rw [e4', e5'] at c6
      refine le_of_mul_le_mul_left ?_ K0'
      have e6 : K * (u * D / K + (1 - t - (u * τ) ^ 2) * z / K ^ 2) = u * D + (1 - t - (u * τ) ^ 2) * (z / K) := by
        have := K0'.ne'
        field_simp
      rw [e6]; exact c6
    have NL' : δ * (u * τ + z) ≤ a * (J * (1 - U)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (up.trans_eq (mul_comm _ _)) H.a0)
      have e : u * τ + z = u * τ + (1 - u) * p - (1 + u * τ - u * (1 - 1 / b)) * U := by rw [hz]; ring
      rw [e]; exact NL
    have c7 : u * τ + z ≤ τ * (a * J) := by
      have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_right ((show 0 ≤ 1 - U by linarith).trans dU) H.τ0
      refine le_of_mul_le_mul_right ?_ U1'
      have c1 := mul_le_mul_of_nonneg_right dU (show 0 ≤ u * τ + z by linarith)
      have c2 := mul_le_mul_of_nonneg_left NL' H.τ0.le
      linear_combination c1 + c2
    have slope : J * (1 - t - (u * τ) ^ 2) * τ ≤ K ^ 2 := by
      have c1 : τ * (1 - t - (u * τ) ^ 2) ≤ K * D := by
        have c2 : 0 ≤ (1 - t) * (K - τ * (1 + u * τ)) := by
          refine mul_nonneg (by linarith [H.tu, H.u1]) ?_
          have m4 : (1 - u) * τ ≤ (1 - u) * ((s + t) / u) := by
            refine mul_le_mul_of_nonneg_left ?_ r0.le
            rw [le_div_iff₀ u0]
            linarith [mul_le_of_le_one_left u0.le H.τ1]
          have m5 := mul_le_mul_of_nonneg_left kD H.τ0.le
          have m6 := mul_le_mul_of_nonneg_left H.τ1 r0.le
          rw [hK]; linarith
        have e : K * D - τ * (1 - t - (u * τ) ^ 2) = (1 - t) * (K - τ * (1 + u * τ)) := by rw [hK, hD]; ring
        linarith
      have c3 := mul_le_mul_of_nonneg_left c1 J0.le
      have c4 := mul_le_mul_of_nonneg_left h.le K0'.le
      linear_combination c3 + c4
    have fin : τ * (a * J) < u * τ + z := by
      have c1 := mul_le_mul_of_nonneg_right c14 (mul_nonneg H.τ0.le J0.le)
      have c2 : τ * u * (J * D / K) < τ * u := by
        refine mul_lt_of_lt_one_right (mul_pos H.τ0 u0) ?_
        rwa [div_lt_one K0']
      have c3 : J * (1 - t - (u * τ) ^ 2) * τ / K ^ 2 * z ≤ 1 * z :=
        mul_le_mul_of_nonneg_right ((div_le_one (pow_pos K0' 2)).2 slope) z0
      have e : (u * D / K + (1 - t - (u * τ) ^ 2) * z / K ^ 2) * (τ * J) = τ * u * (J * D / K) + J * (1 - t - (u * τ) ^ 2) * τ / K ^ 2 * z := by ring
      linear_combination c1 + c2 + c3 + e
    exact absurd c7 (not_le.2 fin)

end Cm

/-! ### The comparisons for `Shape` and `Rows` -/

/-- The angle of the motion. -/
noncomputable def cmθ (a1 al e b v : ℝ) : ℝ := a1 * (1 - b * v) * (e - 1 + al + b * v / 2) / ((1 - al) * (b * v / 2))

/-- The second constant of the motion. -/
noncomputable def cmc (a2 b v : ℝ) : ℝ := (1 + a2 * (1 - b * v)) / (b * v / 2)

/-- `μ`. -/
noncomputable def cmμ (b n : ℝ) : ℝ := 2 * (1 - 1 / b) / (1 + n)

/-- `C`. -/
noncomputable def cmC (b v : ℝ) : ℝ := 1 / (1 - b * v / 2)

/-- The slope `Cm`. -/
noncomputable def cmSlope (θ c₂ μ C p fm fM U W : ℝ) : ℝ := (U + c₂ * fM + μ * (θ * fM - W) - (p + c₂ * fm) - C * (θ * fm - 1)) / (C - μ)

/-- `Δ` for the slope `X`. -/
noncomputable def cmΔ (θ c₂ μ C t x p fm fM U W X : ℝ) : ℝ :=
  2 * t * x / C * (U + c₂ * fM + μ * (θ * fM - W) - (p + c₂ * fm) - C * (θ * fm - 1) + (C - μ) * X)

variable {al be e b v κ z y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- `Shape` and `Rows` give the inequalities in the numbers. -/
theorem numbers_of_rows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) :
    Cm.Numbers (b * v) (1 - al) (κ / (b * v)) (e - 1 + al) b be y mm (lw - 1) (ww - lw) (Mm / n) (Mw / n) ((Mw - Ml) / n) := by
  have b0 := S.b0
  have u0 := S.u0
  have yu := R.yu S
  have rule := R.rule S
  have foot := R.foot_ge S
  have capge := R.cap_ge S
  have en := R.en
  have n0 : 0 < n := by rw [en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have h0 : 0 < h := by rw [R.eh]; linarith [S.ube, S.s0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ u0.ne'
  have en' : 1 + κ - b * v * (1 - 1 / b) = n := by
    rw [en]; field_simp; ring
  have eU : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have eW : n * (Mw / n) = Mw := mul_div_cancel₀ _ n0.ne'
  have eV : n * ((Mw - Ml) / n) = Mw - Ml := mul_div_cancel₀ _ n0.ne'
  have eLm : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  have eB : (1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al)) = Lw - h := by
    rw [R.eLw, R.eh]; ring
  have eer : (1 - al) * (Mw / n) - y * (Mm / n) - (Mw - Ml) / n = (Ml - al * Mw - y * Mm) / n := by ring
  refine ⟨by linarith [S.al1], ?_, ?_, div_pos S.κ0 u0, (div_le_one u0).2 S.κu, ?_, S.b1, ?_, S.ube, S.be1, yu, by linarith [R.mwlw], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- t < u
    have : 0 < b * e * (1 - b * v + κ) := mul_pos (mul_pos b0 S.e0) (by linarith [S.ube, S.be1, S.κ0])
    have := pos_of_mul_pos_right (this.trans_le S.similar) u0.le
    linarith
  · linarith [S.ube, S.be1]
  · rw [← mul_div_assoc, le_div_iff₀ u0]
    exact (mul_le_mul_of_nonneg_right S.fold u0.le).trans (S.zs.trans_eq (mul_comm _ _))
  · rw [eκ]
    refine le_of_eq_of_le ?_ S.similar
    ring
  · exact div_nonneg (by linarith [R.side]) n0.le
  · have : Mw / n ≤ lw := by
      rw [div_le_iff₀ n0]; linarith [R.low]
    linarith
  · rw [eer]
    exact div_nonneg R.angle n0.le
  · rw [le_div_iff₀ n0]
    have e1 : (1 - 1 / b) * (1 + (lw - 1)) * n = (b - 1) * (n * lw) / b := by
      field_simp; ring
    rw [e1, div_le_iff₀ b0]; linarith
  · have e : (κ * (Ml - n * lw) + al * (b * v) * (Mm - n * 1) - al * κ * (Mw - n * ww)) / (κ * n)
        = (1 - (1 - al)) / (κ / (b * v)) * (Mm / n - 1) + (1 - (1 - al)) * (ww - lw) - ((Mw - Ml) / n + (1 - al) * (1 + (lw - 1) - Mw / n)) := by
      have := S.κ0.ne'
      have := n0.ne'
      have := S.b0.ne'
      have := S.v0.ne'
      field_simp
      ring
    have := div_nonneg R.second (mul_pos S.κ0 n0).le
    linarith
  · rw [eκ, en', eer]
    have e1 : n * ((Ml - al * Mw - y * Mm) / n) = Ml - al * Mw - y * Mm := mul_div_cancel₀ _ n0.ne'
    rw [e1, eB, ← eLm]
    have id : (e - 1 + al + y) * (Lm - (1 + κ - (1 - al))) - ((1 + κ - (1 - al)) * (Lw - h) + (b * (e - 1 + al + (1 - al)) - (e - 1 + al)) * (be + (e - 1 + al) + (Lw - h) - Lm) + (Ml - al * Mw - y * Mm))
        = Ll + b * e * Lm + (e - 1 - b * e) * Lw := by
      rw [R.eh, R.eLl, R.eLm, R.eLw, R.eMl, R.eMm, R.eMw, R.ey]; ring
    linarith [R.third]
  · rw [eκ, en', eU]
    have ee : κ / (b * v) * (b * v + (e - 1 + al)) = κ + κ * (e - 1 + al) / (b * v) := by
      have := S.b0.ne'
      have := S.v0.ne'
      field_simp
    have hz : z ≤ κ * (e - 1 + al) / (b * v) := (le_div_iff₀ u0).2 S.zs
    rw [ee, R.eMm]
    linarith [R.first2]
  · rw [eκ, en', eU, R.eMm, R.ey]; ring
  · rw [eκ, en', eW, R.eMw]; ring
  · rw [eκ, ← eLm]; linarith
  · rw [eB]; linarith [R.edge]
  · rw [eκ]; linarith
  · rw [eB, ← eLm]; linarith [R.foot, R.eh]
  · rw [eB, ← R.eh, ← mul_div_assoc, div_le_iff₀ n0]
    linarith [R.caps]

/-- `y` is greater than `t = 1 - al`. -/
theorem Rows.t_lt_y (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : 1 - al < y :=
  Cm.t_lt_y (numbers_of_rows S R)

/-- The cap `5` against the line of the motion. -/
theorem cm_cap5 (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) :
    b * v / 2 * (Mm / n) ≤ (b * v / 2 * Lm + Lw - Ll) / h := by
  have H := numbers_of_rows S R
  obtain ⟨u0, r0, k0, -⟩ := Cm.shape H
  obtain ⟨-, U0, -, U1, -⟩ := Cm.U_bounds H
  have rule := R.rule S
  have yu := R.yu S
  have h0 : 0 < h := by rw [R.eh]; linarith [S.ube, S.s0]
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eMm : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have Ω0 : al + κ ≤ Lm := by linarith [R.foot_ge S]
  have r0' := R.angle
  have eQ : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  have eN : Mm = al + κ - (b * v - y) * mm := by rw [R.eMm, R.ey]; ring
  have c1 : (be - y) * Mm ≤ (be - b * v) * (al + κ) := by
    have e : (be - y) * Mm = (be - b * v) * (al + κ) - (b * v - y) * (Lm - (al + κ)) := by rw [eN, eQ]; ring
    have := mul_nonneg (sub_nonneg.2 yu.le) (sub_nonneg.2 Ω0)
    linarith
  have id : b * v / 2 * Lm + Lw - Ll = (1 + κ) * Lw - b * v / 2 * Lm - (be - y) * Mm + (Ml - al * Mw - y * Mm) := by
    rw [R.eLl, R.eLm, R.eLw, R.eMl, R.eMm, R.eMw, R.ey]; ring
  have c2 : (be - b * v) * (al + κ) ≤ (be - b * v) * Lw :=
    mul_le_mul_of_nonneg_left (Ω0.trans R.foot) (by linarith [S.ube])
  have c3 : b * v / 2 * Lm ≤ b * v / 2 * Lw := mul_le_mul_of_nonneg_left R.foot (div_nonneg u0.le two_pos.le)
  have hw : h ≤ Lw := by linarith [R.edge]
  have c4 : b * v / 2 * Lw ≤ (1 + κ - b * v / 2 - (be - b * v)) * Lw :=
    mul_le_mul_of_nonneg_right (by linarith [S.be1, S.κ0]) (h0.le.trans hw)
  have c5 : b * v / 2 * (h * (Mm / n)) ≤ b * v / 2 * Lw :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right h0.le U1.le).trans hw) (div_nonneg u0.le two_pos.le)
  rw [le_div_iff₀ h0, id]
  linear_combination c1 + c2 + c3 + c4 + c5 + r0'

/-- The comparisons, cleared of the denominator `C - μ`. In the second case `NL` and `ThreeNumberInequality` are used. -/
theorem cm_gaps (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw)
    {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2)
    (two : κ / (b * v) ≤ 1 / 2 ∧ e ≤ 1 ∨ 1 / 2 < κ / (b * v) ∧ (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1)) :
    let θ := cmθ a1 al e b v
    let c₂ := cmc a2 b v
    let μ := cmμ b n
    let C := cmC b v
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    0 < C - μ
      ∧ 0 < Mm / n + c₂ * fM + μ * (θ * fM - Mw / n) - (mm + c₂ * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fM - Mw / n)
      ∧ 0 < Mm / n + c₂ * fM + μ * (θ * fM - Mw / n) - (mm + c₂ * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fL - Lw / h) := by
  intro θ c₂ μ C fm fM fL
  have H := numbers_of_rows S R
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have h0 : 0 < h := by rw [R.eh]; linarith [S.ube, S.s0, S.u0]
  have en' : 1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b) = n := by
    have := S.b0.ne'
    have := S.v0.ne'
    rw [R.en]; field_simp; ring
  have base : 0 < (1 - b * v) * (a1 * (e - 1 + al + b * v / 2) + a2 / 2 * (1 + (1 - b * v)) * (1 - al))
          * (b * v * mm - 2 * (1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n)) + b * v * (Mm / n))
        - (1 - al) * ((1 + (1 - b * v)) * ((1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n)) - b * v * (Mm / n) - (Mw - Ml) / n)
          + b * v * ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al))) / (be + (e - 1 + al))) := by
    rcases two with ⟨hτ, e1⟩ | ⟨hτ, NL⟩
    · exact Cm.base_small H (by linarith) hτ ha1 ha2
    · refine Cm.base_large H hτ ha1 ha2 ?_
      have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ S.u0.ne'
      have eU : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
      have eA : b * v * mm - (1 + κ - Mm) = lm - 1 := by rw [R.eMm]; ring
      rw [en', eκ, eU, eA]
      exact NL
  have m1 : fm = b * v / 2 * mm + (1 - al) - y * mm := by simp only [fm]; rw [R.ey]; ring
  have m2 : fM = b * v / 2 * (Mm / n) + (Mw - Ml) / n := by simp only [fM]; ring
  have eL : Lw / h = 1 + ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al))) / (be + (e - 1 + al)) := by
    have eB : (1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al)) = Lw - h := by rw [R.eLw, R.eh]; ring
    rw [eB, ← R.eh]
    have := h0.ne'
    field_simp
    ring
  have a10 : 0 ≤ a1 := by linarith
  have a20 : 0 ≤ a2 := by linarith
  have hM : b * v / 2 * (Mm / n) ≤ fM := by
    rw [m2]; linarith [H.V0]
  have wM : Mw / n ≤ 1 + ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al))) / (be + (e - 1 + al)) := by
    rw [← eL, div_le_div_iff₀ n0 h0]
    linarith [R.caps]
  have rM := Cm.reduce H a10 a20 m1 m2 hM wM base
  have rL := Cm.reduce H a10 a20 m1 m2 (cm_cap5 R S) eL.le base
  rw [en'] at rM rL
  exact ⟨rM.1, rM.2, rL.2⟩

private theorem lt_slope {G D X : ℝ} (D0 : 0 < D) (h : 0 < G + D * X) : -X < G / D := by
  rw [lt_div_iff₀ D0]; linarith

/-- **The two comparisons for `τ ≤ 1/2`.** `-X_M < Cm` and `-X_L < Cm`. -/
theorem cm_small (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1)
    (hτ : κ / (b * v) ≤ 1 / 2) {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2) :
    let θ := cmθ a1 al e b v
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    let cmS := cmSlope θ (cmc a2 b v) (cmμ b n) (cmC b v) mm fm fM (Mm / n) (Mw / n);
    -(θ * fM - Mw / n) < cmS ∧ -(θ * fL - Lw / h) < cmS := by
  intro θ fm fM fL cmS
  obtain ⟨D0, gM, gL⟩ := cm_gaps S R ha1 ha2 (Or.inl ⟨hτ, e1⟩)
  exact ⟨lt_slope D0 gM, lt_slope D0 gL⟩

/-- **The two comparisons for `τ > 1/2`**, with the inequality `NL` as a hypothesis. -/
theorem cm_large (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw)
    (hτ : 1 / 2 < κ / (b * v)) (NL : (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1))
    {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2) :
    let θ := cmθ a1 al e b v
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    let cmS := cmSlope θ (cmc a2 b v) (cmμ b n) (cmC b v) mm fm fM (Mm / n) (Mw / n);
    -(θ * fM - Mw / n) < cmS ∧ -(θ * fL - Lw / h) < cmS := by
  intro θ fm fM fL cmS
  obtain ⟨D0, gM, gL⟩ := cm_gaps S R ha1 ha2 (Or.inr ⟨hτ, NL⟩)
  exact ⟨lt_slope D0 gM, lt_slope D0 gL⟩

/-- `Δ_M > 0` and `Δ_L > 0`. -/
theorem cm_delta (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw)
    {a1 a2 : ℝ} (ha1 : 63 / 20 ≤ a1) (ha2 : 7 / 5 ≤ a2)
    (two : κ / (b * v) ≤ 1 / 2 ∧ e ≤ 1 ∨ 1 / 2 < κ / (b * v) ∧ (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1)) :
    let θ := cmθ a1 al e b v
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    let Δ := cmΔ θ (cmc a2 b v) (cmμ b n) (cmC b v) (1 - al) (b * v / 2) mm fm fM (Mm / n) (Mw / n);
    0 < Δ (θ * fM - Mw / n) ∧ 0 < Δ (θ * fL - Lw / h) := by
  intro θ fm fM fL Δ
  obtain ⟨-, gM, gL⟩ := cm_gaps S R ha1 ha2 two
  have C0 : 0 < cmC b v := by
    have : b * v < 1 := S.ube.trans_le S.be1
    exact one_div_pos.2 (by linarith [S.u0])
  have c : 0 < 2 * (1 - al) * (b * v / 2) / cmC b v :=
    div_pos (mul_pos (mul_pos two_pos (by linarith [S.al1])) (div_pos S.u0 two_pos)) C0
  exact ⟨mul_pos c gM, mul_pos c gL⟩

/-! ### Examples for the hypotheses -/

/-- `τ = 3/10`. -/
example := cm_small rows_example.1 rows_example.2 le_rfl (by norm_num) (a1 := 63 / 20) (a2 := 7 / 5) le_rfl le_rfl

/-- `τ = 7/10`, with `NL`. -/
theorem rows_example_large : Shape (17 / 20) 1 (7 / 10) 1 (9 / 10) (63 / 100) (97 / 400)
    ∧ Rows (17 / 20) 1 (7 / 10) 1 (9 / 10) (63 / 100) (97 / 400) (824 / 1115) (163 / 100) (31 / 20) (415 / 64) 6 (5 / 4) (223 / 32) 1 (39 / 16)
      (37 / 64) (291 / 160) (583 / 320) (599 / 320) (573 / 1600) (3017 / 1600) := by
  constructor <;> constructor <;> norm_num

/-- The other hypotheses of `cm_large` at this example, and `τ > 1/2`. -/
example := cm_large rows_example_large.1 rows_example_large.2 (by norm_num) (by norm_num) (a1 := 63 / 20) (a2 := 7 / 5) le_rfl le_rfl

end Minimality.NineInequalities
