module

public import MinimalityExtra.ComparisonsWithTheCorner

@[expose] public section

/-!
# The four comparisons with the hub for `t ≥ 4/5`

The numbers are those of `Cm.Numbers`. `s + t` is `e`, and `t ≥ 4/5`.

* `Cm.h13_of_row13`: the row of the hypothesis `row13`, written in the numbers.
* `Cm.four_high_t`: four sufficient comparisons, each with a factor `11/9` to spare.
* `eh_high_t`: the four comparisons `EH < Cm`, `EH < Dm`, `EH < DL`, `EH < Xl` for `Shape` and `Rows`.
-/

namespace Minimality.NineInequalities

namespace Cm

/-- The row `13` in the numbers. -/
def Row13 (u t τ s b be y p δ U V : ℝ) : Prop :=
  (1 + u * τ - u * (1 - 1 / b)) * V + be * ((1 + u * τ - u * (1 - 1 / b)) * U)
    ≤ (u + s) * (τ * δ + τ * (1 - u) - (1 + τ) * ((1 - u) - (be - u)) - ((be - y) * p - (1 + u * τ - t)))

variable {u t τ s b be y p a δ U W V : ℝ}

local notation "κ" => (u * τ)
local notation "ρ" => (1 - u)
local notation "gg" => (1 + u * τ)
local notation "KK" => (1 + u * τ - t)
local notation "lam" => (1 - 1 / b)
local notation "nn" => (1 + u * τ - u * (1 - 1 / b))
local notation "BB" => ((1 - t) * δ - t * a - (s + t))
local notation "hh" => (be + s)

/-- The sizes of the numbers for `t ≥ 4/5`. -/
theorem high_sizes (H : Numbers u t τ s b be y p a δ U W V) (he : s + t ≤ 1) (ht : 4 / 5 ≤ t) :
    ρ ≤ 1 / 30 ∧ τ ≤ 1 / 4 ∧ s ≤ 1 / 5 ∧ U ≤ 1 / 5 ∧ 4 / 5 ≤ nn ∧ nn ≤ 5 / 4 ∧ 4 / 5 ≤ W ∧ 1 - U ≤ τ * δ := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  have s0 : 0 < s := r0.trans_le rs
  have D0 : 0 < s + t := by linarith
  have sim1 : (s + t) * (ρ + κ) ≤ u * (u - t) := by
    have : s + t ≤ b * (s + t) := le_mul_of_one_le_left D0.le H.b1
    exact (mul_le_mul_of_nonneg_right this (by linarith)).trans H.sim
  have sa : s ≤ 1 - t := by linarith
  have h1 : ρ ≤ s * (ρ + κ) := by
    nlinarith [mul_le_mul_of_nonneg_left H.ρs u0.le, mul_le_mul_of_nonneg_right rs r0.le]
  have h2 : s ≤ (1 - t) * (s + t) := by nlinarith [mul_le_mul_of_nonneg_right sa H.t0.le]
  have h3 : ρ ≤ (1 - t) * (u * (u - t)) := by
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ρ + κ by linarith)
    have := mul_le_mul_of_nonneg_left sim1 (show 0 ≤ 1 - t by linarith)
    linarith
  have r30 : ρ ≤ 1 / 30 := by
    have ut : 0 ≤ u - t := by linarith [H.tu]
    have h4 : (1 - t) * (u * (u - t)) ≤ (1 / 5) * (u * (1 / 5 - ρ)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) u0.le) (mul_nonneg u0.le ut) (by norm_num)
    by_contra! c
    nlinarith
  have tD : τ * (s + t) ≤ u - t := by
    refine le_of_mul_le_mul_left ?_ u0
    have := mul_nonneg D0.le r0.le
    linarith
  have τ4 : τ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (show 4 / 5 ≤ s + t by linarith) H.τ0.le
    linarith [H.u1]
  have U5 : U ≤ 1 / 5 := by
    refine le_of_mul_le_mul_left ?_ u0
    linarith [H.u1]
  have k4 : κ ≤ 1 / 4 := (mul_le_of_le_one_left H.τ0.le H.u1.le).trans τ4
  have n8 : 4 / 5 ≤ nn := by
    have : u * lam ≤ 1 / 5 := (mul_le_of_le_one_left l0 H.u1.le).trans (lU.trans U5)
    linarith
  have τδ : 1 - U ≤ τ * δ := by
    have i0 := mul_nonneg H.t0.le H.i0
    have k := mul_le_mul_of_nonneg_left H.row7 H.τ0.le
    have e : τ * ((1 - t) / τ * (U - 1) + (1 - t) * δ) = (1 - t) * (U - 1 + τ * δ) := by
      have := H.τ0.ne'
      field_simp
    rw [e] at k
    have : 0 ≤ (1 - t) * (U - 1 + τ * δ) := (mul_nonneg H.τ0.le (add_nonneg H.V0 i0)).trans k
    have := nonneg_of_mul_nonneg_right this (show 0 < 1 - t by linarith [H.tu, H.u1])
    linarith
  have W8 : 4 / 5 ≤ W := by
    have e : u * (τ * δ) = gg * (W - 1 - a) + u - u * (lam * W) := by linear_combination (-1 : ℝ) * H.eqW
    have k := mul_le_mul_of_nonneg_left τδ u0.le
    have i : gg * (1 + a - W) ≤ u * (U - lam * W) := by linarith
    have W0 : 0 ≤ W := by
      have := H.r0
      have := mul_nonneg (H.t0.trans (t_lt_y H)).le U0
      exact nonneg_of_mul_nonneg_right (show 0 ≤ t * W by linarith [H.V0]) H.t0
    have : u * (1 + a - W) ≤ u * U := by
      have := mul_le_mul_of_nonneg_right ug H.i0
      have := mul_nonneg u0.le (mul_nonneg l0 W0)
      linarith
    have := le_of_mul_le_mul_left this u0
    linarith [H.a0]
  exact ⟨r30, τ4, by linarith, U5, n8, by linarith [mul_nonneg u0.le l0], W8, τδ⟩

/-- `k p ≥ t`. -/
theorem kp_ge (H : Numbers u t τ s b be y p a δ U W V) : t ≤ (be - u) * p := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  have b0 : 0 < b := one_pos.trans_le H.b1
  have s0 : 0 < s := r0.trans_le rs
  have D0 : 0 < s + t := by linarith [H.t0]
  obtain ⟨E, hE⟩ : ∃ E, E = u + b * (s + t) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; linarith [mul_pos b0 D0]
  obtain ⟨k, hk⟩ : ∃ k, k = be - u := ⟨_, rfl⟩
  have k0' : 0 < k := by rw [hk]; linarith [H.ube]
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
  have H5 : 0 ≤ (1 - t) / τ - b * (s + t) := by
    have h1 : 0 ≤ ρ * E / κ := div_nonneg (mul_nonneg r0.le E0.le) k0.le
    refine h1.trans ?_
    rw [div_le_iff₀ k0]
    have e : ((1 - t) / τ - b * (s + t)) * κ = u * (1 - t) - b * (s + t) * κ := by
      have := H.τ0.ne'
      field_simp
    rw [e, hE]
    linarith [H.sim]
  have nN : 0 ≤ nn - nn * U := by
    have := mul_le_mul_of_nonneg_left U1.le n0.le
    linarith
  have key : E * t ≤ E * (k * p) := by
    have h1 := mul_nonneg H5 nN
    have h2 : 0 ≤ k * (KK - nn * U) := by
      refine mul_nonneg k0'.le ?_
      have : (u - y) * p = KK - nn * U := H.eqU
      have p0 : 0 ≤ p := by
        have : 0 < ρ * p := by
          have := rotation H
          have : 0 ≤ (1 + u * τ - nn * U) * (ρ / κ + ρ * (ρ + κ) / (u * KK)) :=
            mul_nonneg F0.le (add_nonneg (div_nonneg r0.le k0.le) (div_nonneg (mul_nonneg r0.le (by linarith)) (mul_pos u0 K0).le))
          linarith [H.t0]
        exact (pos_of_mul_pos_right this r0.le).le
      rw [← H.eqU]
      exact mul_nonneg (by linarith [H.yu]) p0
    have h3 := mul_nonneg j0 k0'.le
    have h4 := mul_nonneg (mul_nonneg s0.le l0) E0.le
    linear_combination H3 + h1 + h2 + h3 + h4 - H4
  rw [hk] at key
  exact le_of_mul_le_mul_left key E0

/-- The bound for `V`. -/
theorem V_le (H : Numbers u t τ s b be y p a δ U W V) (he : s + t ≤ 1) (ht : 4 / 5 ≤ t) (h13 : Row13 u t τ s b be y p δ U V) :
    V ≤ 291 / 1000 := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨r30, τ4, s5, U5, n8, n54, W8, τδ⟩ := high_sizes H he ht
  have kp := kp_ge H
  have s0 : 0 < s := r0.trans_le rs
  have k0' : 0 < be - u := by linarith [H.ube]
  obtain ⟨e, he'⟩ : ∃ e, e = 1 - t + τ * ρ := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he']; have := mul_nonneg H.τ0.le r0.le; linarith [H.tu, H.u1]
  have e209 : e ≤ 5 / 24 := by
    have := mul_le_mul τ4 r30 r0.le (by norm_num)
    rw [he']; linarith
  have τδ' : τ * δ ≤ 1 - lam * W := by
    have h1 : u * (τ * δ) = gg * (W - 1 - a) + u - u * (lam * W) := by linear_combination (-1 : ℝ) * H.eqW
    have h2 : 0 ≤ gg * (1 + a - W) := mul_nonneg (by linarith) H.i0
    refine le_of_mul_le_mul_left ?_ u0
    linarith
  have step : nn * V ≤ (u + s) * (e - lam * W) + (s - (be - u)) * (nn * U) := by
    have hQ : (be - y) * p - KK = (be - u) * p - nn * U := by linear_combination H.eqU
    have h := h13
    unfold Row13 at h
    rw [hQ] at h
    have h1 : τ * δ + τ * ρ - (1 + τ) * (ρ - (be - u)) - ((be - u) * p - nn * U) ≤ e - lam * W + nn * U := by
      have := mul_nonneg (show 0 ≤ 1 + τ by linarith [H.τ0]) (show 0 ≤ ρ - (be - u) by linarith [H.be1])
      rw [he']; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u + s by linarith)
    linarith
  have h1 : e - lam * W ≤ nn * e := by
    have h2 : u * e ≤ W := by
      have := mul_le_mul_of_nonneg_right H.u1.le e0
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 l0
    have h4 := mul_le_mul_of_nonneg_right (show 1 - u * lam ≤ nn by linarith) e0
    linarith
  have h2 : nn * V ≤ nn * ((u + s) * e + s * U) := by
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u + s by linarith)
    have h4 := mul_nonneg k0'.le (mul_nonneg n0.le U0)
    linarith
  have h3 := le_of_mul_le_mul_left h2 n0
  have h4 : (u + s) * e ≤ (6 / 5) * (5 / 24) := mul_le_mul (by linarith [H.u1]) e209 e0 (by norm_num)
  have h5 : s * U ≤ (1 / 5) * (1 / 5) := mul_le_mul s5 U5 U0 (by norm_num)
  linarith

/-- The hub functional, on abstract numbers. -/
theorem T_le {x B m L U V y : ℝ} (x1 : 29 / 60 ≤ x) (x2 : x ≤ 1 / 2) (B2 : B ≤ 1 - x) (m0 : 0 ≤ m) (m2 : m ≤ 278 / 1000)
    (L1 : 1 ≤ L) (L2 : L ≤ 1068 / 1000) (U0 : 0 ≤ U) (U2 : U ≤ 1 / 5) (V0 : 0 ≤ V) (V2 : V ≤ 291 / 1000) (y1 : 4 / 5 ≤ y) (y2 : y ≤ 1) :
    0 ≤ x * (1 + L) * U + L * V - x * m * (y * U + V) ∧
      x * (1 + L) * U + L * V - x * m * (y * U + V) ≤ 54 / 100 * (1 - m * B) := by
  have x0 : 0 ≤ x := by linarith
  have xm : x * m ≤ (1 / 2) * (278 / 1000) := mul_le_mul x2 m2 m0 (by norm_num)
  have xL : x * (1 + L) ≤ (1 / 2) * (2068 / 1000) := mul_le_mul x2 (by linarith) (by linarith) (by norm_num)
  have c1 : x * (1 + L) - x * m * y ≤ 1083 / 1000 * (1 - m * B) := by
    have h1 : 1083 / 1000 * B - x * y ≤ 175 / 1000 := by
      have := mul_le_mul_of_nonneg_left y1 x0
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 m0
    linarith
  have c2 : L - x * m ≤ 1091 / 1000 * (1 - m * B) := by
    have h1 : 1091 / 1000 * B - x ≤ 81 / 1000 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 m0
    linarith
  have d1 : 0 ≤ x * (1 + L) - x * m * y := by
    have h1 := mul_le_mul_of_nonneg_left y2 (mul_nonneg x0 m0)
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + L by linarith) x0
    linarith
  have d2 : 0 ≤ L - x * m := by linarith
  have mB : 0 ≤ 1 - m * B := by
    have := mul_le_mul m2 (show B ≤ 1 by linarith) 
    have h1 := mul_le_mul_of_nonneg_left (show B ≤ 1 by linarith) m0
    linarith
  have e : x * (1 + L) * U + L * V - x * m * (y * U + V) = (x * (1 + L) - x * m * y) * U + (L - x * m) * V := by ring
  rw [e]
  refine ⟨add_nonneg (mul_nonneg d1 U0) (mul_nonneg d2 V0), ?_⟩
  have k1 := mul_le_mul c1 U2 U0 (mul_nonneg (by norm_num) mB)
  have k2 := mul_le_mul c2 V2 V0 (mul_nonneg (by norm_num) mB)
  linarith

/-- The common last step of the four comparisons. -/
theorem spare {k kmax T ε R lo : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ kmax) (T0 : 0 ≤ T) (T1 : T ≤ 54 / 100 * (1 - ε)) (e0 : 0 < 1 - ε)
    (hR : lo ≤ R) (num : 11 / 9 * kmax * (54 / 100) < lo) : 11 / 9 * k * T < (1 - ε) * R := by
  have h1 : k * T ≤ kmax * (54 / 100 * (1 - ε)) := mul_le_mul k1 T1 T0 (k0.trans k1)
  have h2 := mul_lt_mul_of_pos_left (num.trans_le hR) e0
  linarith

set_option maxHeartbeats 2000000 in
/-- **The four sufficient comparisons for `t ≥ 4/5`.** The last one is given in a form that is stronger than with `R_l`:
it has neither `x (1 + a₋)` on the right. -/
theorem four_high_t (H : Numbers u t τ s b be y p a δ U W V) (he : s + t ≤ 1) (ht : 4 / 5 ≤ t) (h13 : Row13 u t τ s b be y p δ U V) :
    let x := u / 2
    let S := s + x
    let B := be - u + x
    let m := 2 * ((1 - 1 / b) / t) / (1 + nn)
    let ε := m * B
    let J := 63 / 20 * ρ * S / t
    let G := 1 + 7 / 5 * ρ
    let c := 1 - 7 / 4 * ρ
    let L := G + t * m * J
    let T := x * (1 + L) * U + L * V - x * m * (y * U + V)
    let C := 1 / (1 - x)
    let F := gg - nn * U
    let h := be + s
    let Q := (be - y) * p
    let w := (y * U + V) / t
    let z := max 1 (max (Q / h) w)
    let q := (1 - t) / τ
    let A := y * p - t
    let ℓ := (u + (ρ * p - nn * U) / τ) / A
    let d7 := 1 - U + V / q
    let am := max (ℓ * d7) (w - 1)
    let Rm := c * F + (1 - c) * x * p + x * t / S
    let RL := (c * gg + x * t / S) * z + ((1 - c) * x * Q - c * (be - y) * (nn * U)) / h
    let RC := (G + C * J - 1) * x * p - (G + C * J) * F + C * x
    let Rl := x * (1 + am) + J * (x * (A - 1) + u * d7 - nn * V)
    ε < 1 ∧ 11 / 9 * (1 + B / S) * T < (1 - ε) * Rm ∧ 11 / 9 * (1 + B / S) * T < (1 - ε) * RL
      ∧ 11 / 9 * max 0 (C * B - t) * T < (1 - ε) * (t * RC) ∧ 11 / 9 * B * T < (1 - ε) * (t * Rl)
      ∧ 11 / 9 * B * T < (1 - ε) * (t * (J * (x * (A - 1) + u * d7 - nn * V))) ∧ 0 ≤ T := by
  intro x S B m ε J G c L T C F h Q w z q A ℓ d7 am Rm RL RC Rl
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := U_bounds H
  obtain ⟨r30, τ4, s5, U5, n8, n54, W8, τδ⟩ := high_sizes H he ht
  have kp := kp_ge H
  have V2 := V_le H he ht h13
  have ty := t_lt_y H
  have t0 := H.t0
  have τ0 := H.τ0
  have s0 : 0 < s := r0.trans_le rs
  have b0 : 0 < b := one_pos.trans_le H.b1
  have u29 : 29 / 30 ≤ u := by linarith
  have k0' : 0 < be - u := by linarith [H.ube]
  have kr : be - u ≤ ρ := by linarith [H.be1]
  have p0 : 0 < p := pos_of_mul_pos_right (t0.trans_le kp) k0'.le
  have P8 : t ≤ ρ * p := kp.trans (mul_le_mul_of_nonneg_right kr p0.le)
  have nN0 : 0 ≤ nn * U := mul_nonneg n0.le U0
  have N4 : nn * U ≤ 1 / 4 := (mul_le_mul n54 U5 U0 (by norm_num)).trans (by norm_num)
  have F95 : 19 / 20 ≤ F := by
    have h1 := H.N
    have h2 := mul_le_mul τ4 (show s ≤ 1 / 5 by linarith) s0.le (by norm_num)
    have e : F = gg - nn * U := rfl
    rw [e]; linarith
  have F54 : F ≤ 5 / 4 := by
    have e : F = gg - nn * U := rfl
    have := mul_le_of_le_one_left τ0.le H.u1.le
    rw [e]; linarith
  have x1 : 29 / 60 ≤ x := by simp only [x]; linarith
  have x2 : x ≤ 1 / 2 := by simp only [x]; linarith [H.u1]
  have S1 : 1 / 2 ≤ S := by simp only [S, x]; linarith [H.u1]
  have S2 : S ≤ 7 / 10 := by simp only [S, x]; linarith [H.u1]
  have S0 : 0 < S := by linarith
  have B0 : 0 ≤ B := by simp only [B, x]; linarith
  have B2 : B ≤ 1 - x := by simp only [B, x]; linarith [H.be1]
  have BS : B ≤ S := by simp only [B, S]; linarith
  have lam5 : 1 - 1 / b ≤ 1 / 5 := lU.trans U5
  have l4 : (1 - 1 / b) / t ≤ 1 / 4 := by rw [div_le_iff₀ t0]; linarith
  have m0 : 0 ≤ m := div_nonneg (mul_nonneg two_pos.le (div_nonneg l0 t0.le)) (by linarith)
  have m2 : m ≤ 278 / 1000 := by
    simp only [m]; rw [div_le_iff₀ (by linarith)]; linarith
  have eL : L = G + 63 / 20 * ρ * (S * m) := by
    have := t0.ne'
    simp only [L, J]; field_simp
  have Sm : S * m ≤ (7 / 10) * (278 / 1000) := mul_le_mul S2 m2 m0 (by norm_num)
  have Sm0 : 0 ≤ S * m := mul_nonneg S0.le m0
  have L1 : 1 ≤ L := by
    have := mul_nonneg r0.le Sm0
    rw [eL]; simp only [G]; linarith
  have L2 : L ≤ 1068 / 1000 := by
    have := mul_le_mul r30 Sm Sm0 (by norm_num)
    rw [eL]; simp only [G]; linarith
  have y1 : 4 / 5 ≤ y := by linarith
  obtain ⟨T0, T1⟩ : 0 ≤ T ∧ T ≤ 54 / 100 * (1 - ε) :=
    T_le x1 x2 B2 m0 m2 L1 L2 U0 U5 H.V0 V2 y1 (by linarith [H.yu, H.u1])
  have e1 : 0 < 1 - ε := by
    have h1 := mul_le_mul m2 (show B ≤ 31 / 60 by linarith) B0 (by norm_num)
    simp only [ε]; linarith
  have c94 : 94 / 100 ≤ c := by simp only [c]; linarith
  have c1 : c ≤ 1 := by simp only [c]; linarith
  have xS : 55 / 100 ≤ x * t / S := by
    rw [le_div_iff₀ S0]
    have := mul_le_mul x1 ht (by norm_num) (by linarith)
    linarith
  have BS1 : B / S ≤ 1 := (div_le_one S0).2 BS
  have BS0 : 0 ≤ 1 + B / S := add_nonneg zero_le_one (div_nonneg B0 S0.le)
  have Rm1 : 144 / 100 ≤ Rm := by
    have h1 := mul_le_mul c94 F95 (by norm_num) (by linarith)
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 c1) (show 0 ≤ x by linarith)) p0.le
    simp only [Rm]; linarith
  have z1 : 1 ≤ z := le_max_left _ _
  have hh0 : 0 < h := by simp only [h]; linarith [H.ube]
  have Q0 : 0 ≤ Q := by
    have := H.Ω0
    simp only [Q]; linarith
  have Qz : Q / h ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have RL1 : 148 / 100 ≤ RL := by
    have NQ : (be - y) * (nn * U) ≤ ρ * Q := by
      have h1 : nn * U ≤ (be - u) * p := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ be - y by linarith [H.ube, H.yu])
      have h3 := mul_le_mul_of_nonneg_right kr Q0
      have e : (be - y) * ((be - u) * p) = (be - u) * Q := by simp only [Q]; ring
      linarith
    have num : -(ρ / 8) * Q ≤ (1 - c) * x * Q - c * (be - y) * (nn * U) := by
      have h1 := mul_le_mul_of_nonneg_left NQ (show 0 ≤ c by linarith)
      have h2 : -(ρ / 8) ≤ (1 - c) * x - c * ρ := by
        have e : (1 - c) * x - c * ρ = ρ * (3 / 4 - 7 / 8 * u) := by simp only [c, x]; ring
        have := mul_le_mul_of_nonneg_left (show -(1 / 8) ≤ 3 / 4 - 7 / 8 * u by linarith [H.u1]) r0.le
        rw [e]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 Q0
      linarith
    have k : -(ρ / 8) * z ≤ ((1 - c) * x * Q - c * (be - y) * (nn * U)) / h := by
      have h1 := mul_le_mul_of_nonneg_left Qz (show 0 ≤ ρ / 8 by linarith)
      have h2 := div_le_div_of_nonneg_right num hh0.le
      have e : -(ρ / 8) * Q / h = -(ρ / 8 * (Q / h)) := by ring
      linarith
    have cg : 94 / 100 ≤ c * gg := c94.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    have h1 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ c * gg + x * t / S - ρ / 8 by linarith)
    simp only [RL]; linarith
  have C1 : 60 / 31 ≤ C := by
    simp only [C]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have C0 : 0 < C := by linarith
  have CB : C * B ≤ 1 := by
    have e : C * B = B / (1 - x) := by simp only [C]; ring
    rw [e, div_le_one (by linarith)]; exact B2
  have RC1 : 67 / 100 ≤ t * RC := by
    have tJ : t * J = 63 / 20 * ρ * S := by simp only [J]; field_simp
    have e : t * RC = 7 / 5 * t * x * (ρ * p) + 63 / 20 * (C * S) * (x * (ρ * p) - ρ * F) - t * (G * F - C * x) := by
      have e1 : t * RC = t * ((G - 1) * x * p - G * F + C * x) + C * (t * J) * (x * p - F) := by simp only [RC]; ring
      rw [e1, tJ]; simp only [G]; ring
    have P45 : 4 / 5 ≤ ρ * p := ht.trans P8
    have h1 : 0 ≤ 7 / 5 * t * x * (ρ * p) - 2 / 5 := by
      have h2 := mul_le_mul ht x1 (by norm_num) t0.le
      have h3 := mul_le_mul h2 P45 (by norm_num) (mul_nonneg t0.le (by linarith))
      linarith
    have h4 : 3 / 10 ≤ x * (ρ * p) - ρ * F := by
      have h5 := mul_le_mul x1 P45 (by norm_num) (show 0 ≤ x by linarith)
      have h6 := mul_le_mul r30 F54 (by linarith) (by norm_num)
      linarith
    have h7 : 9 / 10 ≤ C * S := (mul_le_mul C1 S1 (by norm_num) C0.le).trans' (by norm_num)
    have h8 : 9 / 10 * (3 / 10) ≤ C * S * (x * (ρ * p) - ρ * F) := mul_le_mul h7 h4 (by norm_num) (by linarith)
    have Cx : 29 / 31 ≤ C * x := (mul_le_mul C1 x1 (by norm_num) C0.le).trans' (by norm_num)
    have GF : G * F ≤ (1 + 7 / 150) * (5 / 4) := mul_le_mul (by simp only [G]; linarith) F54 (by linarith) (by norm_num)
    have h9 : t * (G * F - C * x) ≤ 2 / 5 := by
      have := mul_le_mul_of_nonneg_left (show G * F - C * x ≤ 2 / 5 by linarith) t0.le
      linarith [H.tu, H.u1]
    rw [e]; linarith
  have A0 : 0 < A := by
    have h1 : 1 < p := by
      have := mul_le_mul_of_nonneg_right r30 p0.le
      linarith
    have := mul_lt_mul_of_pos_left h1 (show 0 < y by linarith)
    simp only [A]; linarith
  have q0 : 0 < q := div_pos (by linarith [H.tu, H.u1]) τ0
  have d70 : 0 ≤ d7 := add_nonneg (by linarith) (div_nonneg H.V0 q0.le)
  have am0 : 0 ≤ am := by
    refine (mul_nonneg (div_nonneg (add_nonneg u0.le (div_nonneg ?_ τ0.le)) A0.le) d70).trans (le_max_left _ _)
    linarith
  have J0 : 0 ≤ J := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) r0.le) S0.le) t0.le
  have Rl1 : 51 / 100 ≤ t * (J * (x * (A - 1) + u * d7 - nn * V)) := by
    have eA : A = u * p - F := by
      have e : (u - y) * p = gg - t - nn * U := H.eqU
      simp only [A, F]; linear_combination (-1 : ℝ) * e
    have e : t * (J * (x * (A - 1) + u * d7 - nn * V)) = 63 / 20 * S * (x * (u * (ρ * p) - ρ * (F + 1)) - ρ * (nn * V))
        + t * J * (u * d7) := by
      have tJ : t * J = 63 / 20 * ρ * S := by simp only [J]; field_simp
      have e1 : t * (J * (x * (A - 1) + u * d7 - nn * V)) = (t * J) * (x * (A - 1) - nn * V) + t * J * (u * d7) := by ring
      rw [e1, tJ, eA]; ring
    have h1 : 773 / 1000 ≤ u * (ρ * p) := (mul_le_mul u29 (ht.trans P8) (by norm_num) u0.le).trans' (by norm_num)
    have h2 : ρ * (F + 1) ≤ (1 / 30) * (9 / 4) := mul_le_mul r30 (by linarith) (by linarith) (by norm_num)
    have h3 : 698 / 1000 ≤ u * (ρ * p) - ρ * (F + 1) := by linarith
    have h4 : 29 / 60 * (698 / 1000) ≤ x * (u * (ρ * p) - ρ * (F + 1)) := mul_le_mul x1 h3 (by norm_num) (by linarith)
    have h5 : nn * V ≤ (5 / 4) * (291 / 1000) := mul_le_mul n54 V2 H.V0 (by norm_num)
    have h6 : ρ * (nn * V) ≤ (1 / 30) * ((5 / 4) * (291 / 1000)) := mul_le_mul r30 h5 (mul_nonneg n0.le H.V0) (by norm_num)
    have h7 : 325 / 1000 ≤ x * (u * (ρ * p) - ρ * (F + 1)) - ρ * (nn * V) := by linarith
    have h8 := mul_le_mul S1 h7 (by norm_num) S0.le
    have h9 := mul_nonneg (mul_nonneg t0.le J0) (mul_nonneg u0.le d70)
    rw [e]; linarith
  have Rl2 : t * (J * (x * (A - 1) + u * d7 - nn * V)) ≤ t * Rl := by
    refine mul_le_mul_of_nonneg_left ?_ t0.le
    have := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 1 + am by linarith)
    simp only [Rl]; linarith
  have B31 : B ≤ 31 / 60 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_, spare B0 B31 T0 T1 e1 (Rl1.trans Rl2) (by norm_num), spare B0 B31 T0 T1 e1 Rl1 (by norm_num), T0⟩
  · exact spare BS0 (by linarith : 1 + B / S ≤ 2) T0 T1 e1 Rm1 (by norm_num)
  · exact spare BS0 (by linarith : 1 + B / S ≤ 2) T0 T1 e1 RL1 (by norm_num)
  · exact spare (le_max_left _ _) (max_le (by norm_num) (by linarith) : max 0 (C * B - t) ≤ 1 / 5) T0 T1 e1 RC1 (by norm_num)

/-! ### From the sufficient comparisons to the comparisons with the hub

`H` is the hub, `B = k + x`, `S = s + x`, `E = t / B`, `D = t / S`, `μ = t m`, `ε = m B` and `x H ≤ T`. -/

/-- For `Dm` and `DL`. -/
theorem lift_D {H T Y x B S t m R : ℝ} (x0 : 0 < x) (B0 : 0 < B) (S0 : 0 < S) (t0 : 0 < t) (m0 : 0 ≤ m) (HT : x * H ≤ T) (T0 : 0 ≤ T)
    (cmp : 11 / 9 * (1 + B / S) * T < (1 - m * B) * R) (hR : R ≤ x * Y) (e0 : 0 < 1 - m * B) :
    H < (t / B - t * m) * ((Y - H) / (t / S + t * m)) := by
  have D0 : 0 < t / S + t * m := add_pos_of_pos_of_nonneg (div_pos t0 S0) (mul_nonneg t0.le m0)
  have k0 : 0 ≤ 1 + B / S := add_nonneg zero_le_one (div_nonneg B0.le S0.le)
  have h1 : x * (H * (1 + B / S)) < x * ((1 - m * B) * Y) := by
    have h2 := mul_le_mul_of_nonneg_right HT k0
    have h3 := mul_nonneg k0 T0
    have h4 := mul_le_mul_of_nonneg_left hR e0.le
    linarith
  have h5 := lt_of_mul_lt_mul_left h1 x0.le
  rw [← mul_div_assoc, lt_div_iff₀ D0]
  have e : (t / B - t * m) * (Y - H) - H * (t / S + t * m) = t / B * ((1 - m * B) * Y - H * (1 + B / S)) := by
    have := B0.ne'
    have := S0.ne'
    field_simp
    ring
  have := mul_pos (div_pos t0 B0) (sub_pos.2 h5)
  linarith

/-- For `Cm`. -/
theorem lift_C {H T Z x B t m C R : ℝ} (x0 : 0 < x) (B0 : 0 < B) (H0 : 0 ≤ H) (HT : x * H ≤ T) (T0 : 0 ≤ T)
    (cmp : 11 / 9 * max 0 (C * B - t) * T < (1 - m * B) * (t * R)) (hR : R = x * Z) (D0 : 0 < C - t * m) :
    H < (t / B - t * m) * ((H + Z) / (C - t * m)) := by
  have h1 : x * (H * (C * B - t)) < x * ((1 - m * B) * (t * Z)) := by
    have h2 : x * H * (C * B - t) ≤ T * max 0 (C * B - t) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg x0.le H0)).trans (mul_le_mul_of_nonneg_right HT (le_max_left _ _))
    have h3 := mul_nonneg (le_max_left 0 (C * B - t)) T0
    have e : (1 - m * B) * (t * R) = x * ((1 - m * B) * (t * Z)) := by rw [hR]; ring
    linarith
  have h5 := lt_of_mul_lt_mul_left h1 x0.le
  rw [← mul_div_assoc, lt_div_iff₀ D0]
  have e : (t / B - t * m) * (H + Z) - H * (C - t * m) = ((1 - m * B) * (t * Z) - H * (C * B - t)) / B := by
    have := B0.ne'
    field_simp
    ring
  have := div_pos (sub_pos.2 h5) B0
  linarith

/-- For `Xl`. -/
theorem lift_X {H T Z x B t m R : ℝ} (x0 : 0 < x) (B0 : 0 < B) (t0 : 0 ≤ t) (HT : x * H ≤ T)
    (cmp : 11 / 9 * B * T < (1 - m * B) * (t * R)) (T0 : 0 ≤ T) (hR : R ≤ x * Z) (e0 : 0 < 1 - m * B) :
    H < (t / B - t * m) * Z := by
  have h1 : x * (H * B) < x * ((1 - m * B) * (t * Z)) := by
    have h2 := mul_le_mul_of_nonneg_right HT B0.le
    have h3 := mul_nonneg B0.le T0
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR t0) e0.le
    linarith
  have h5 := lt_of_mul_lt_mul_left h1 x0.le
  have e : (t / B - t * m) * Z - H = ((1 - m * B) * (t * Z) - H * B) / B := by
    have := B0.ne'
    field_simp
  have := div_pos (sub_pos.2 h5) B0
  linarith

end Cm

/-! ### The comparisons for `Shape` and `Rows` -/

variable {al be e b v κ z y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- The hypothesis `row13` of `xl_dm_rows` in the numbers. -/
theorem h13_of_row13 (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw)
    (row13 : (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ)) + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be))) :
    Cm.Row13 (b * v) (1 - al) (κ / (b * v)) (e - 1 + al) b be y mm (ww - lw) (Mm / n) ((Mw - Ml) / n) := by
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ S.u0.ne'
  have en' : 1 + κ - b * v * (1 - 1 / b) = n := by
    have := S.b0.ne'
    have := S.v0.ne'
    rw [R.en]; field_simp; ring
  have eU : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have eV : n * ((Mw - Ml) / n) = Mw - Ml := mul_div_cancel₀ _ n0.ne'
  have eLm : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  unfold Cm.Row13
  rw [eκ, en', eU, eV]
  refine row13.trans_eq ?_
  rw [eLm]
  ring

set_option maxHeartbeats 2000000 in
/-- **The four comparisons with the hub, for `t = 1 - al ≥ 4/5`.** `H` is the hub, `E` the fourth slope. The bounds are
`EH < Cm`, `EH < Dm`, `EH < DL` and `EH < Xl`. -/
theorem eh_high_t (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1)
    (t4 : 4 / 5 ≤ 1 - al)
    (row13 : (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ)) + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be))) :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let C := cmC b v
    let D := (1 - al) / (e - 1 + al + b * v / 2)
    let E := (1 - al) / (be - b * v + b * v / 2)
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    let fl := b * v / 2 * lm + lw - ll
    let H := Mm / n + c₂ * fM + μ * (θ * fM - Mw / n)
    H < (E - μ) * cmSlope θ c₂ μ C mm fm fM (Mm / n) (Mw / n)
      ∧ H < (E - μ) * (((mm + c₂ * fm) - D * (θ * fm - 1) - H) / (D + μ))
      ∧ H < (E - μ) * (((Lm / h + c₂ * fL) - D * (θ * fL - Lw / h) - H) / (D + μ))
      ∧ H < (E - μ) * (lw - θ * fl) := by
  intro θ c₂ μ C D E fm fM fL fl H
  have N := numbers_of_rows S R
  have h13 := h13_of_row13 S R row13
  have he : (e - 1 + al) + (1 - al) ≤ 1 := by linarith
  have F := Cm.four_high_t N he t4 h13
  obtain ⟨r30, τ4, s5, U5, n8, n54, W8, τδ⟩ := Cm.high_sizes N he t4
  have u0 := S.u0
  have b0 := S.b0
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have h0 : 0 < h := by rw [R.eh]; linarith [S.ube, S.s0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ u0.ne'
  have en' : 1 + κ - b * v * (1 - 1 / b) = n := by
    have := S.v0.ne'
    have := b0.ne'
    rw [R.en]; field_simp; ring
  have eq3 : (1 - al) - (1 - al) = 0 := sub_self _
  have eU : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have eW : n * (Mw / n) = Mw := mul_div_cancel₀ _ n0.ne'
  have eV : n * ((Mw - Ml) / n) = Mw - Ml := mul_div_cancel₀ _ n0.ne'
  have eQ : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  simp only [eκ, en', eU] at F n8 n54
  obtain ⟨F1, F2, F3, F4, -, F6, F7⟩ := F
  -- the names of `four_high_t`
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - al := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = b * v / 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Mm / n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Mw / n := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (Mw - Ml) / n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = e - 1 + al := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = be - b * v + x := ⟨_, rfl⟩
  obtain ⟨Sx, hSx⟩ : ∃ Sx, Sx = s + x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * ((1 - 1 / b) / t) / (1 + n) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; linarith
  have x0 : 0 < x := by rw [hx]; exact half_pos u0
  have B0 : 0 < B := by rw [hB]; linarith [S.ube]
  have s0 : 0 < s := by rw [hs]; exact S.s0
  have S0 : 0 < Sx := by rw [hSx]; linarith
  have eμ : μ = t * m := by
    have := t0.ne'
    simp only [μ, cmμ, hm]; field_simp
  have eE : E = t / B := by simp only [E, hB, hx, ht]
  have eD : D = t / Sx := by simp only [D, hSx, hs, hx, ht]
  have l0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := (div_le_one b0).2 S.b1
    linarith
  have m0 : 0 ≤ m := by
    rw [hm]; exact div_nonneg (mul_nonneg two_pos.le (div_nonneg l0 t0.le)) (by linarith)
  have U0 : 0 ≤ U := by rw [hU]; exact (Cm.U_bounds N).2.1
  have V0 : 0 ≤ V := by rw [hV]; exact N.V0
  have r0 : 0 ≤ t * W - y * U - V := by rw [ht, hW, hU, hV]; exact N.r0
  have efM : fM = x * U + V := by simp only [fM, hx, hU, hV]; ring
  have fM0 : 0 ≤ fM := by rw [efM]; exact add_nonneg (mul_nonneg x0.le U0) V0
  -- the motion
  have eθ : x * θ = 63 / 20 * (1 - b * v) * Sx / t := by
    have := x0.ne'
    have := t0.ne'
    simp only [θ, cmθ, ← ht, ← hx, ← hs, hSx]; field_simp
  have ec : x * c₂ = 1 + 7 / 5 * (1 - b * v) := by
    have := x0.ne'
    simp only [c₂, cmc, ← hx]; field_simp
  have xH : x * H = x * U + (x * c₂) * fM + μ * ((x * θ) * fM - x * W) := by simp only [H, ← hU, ← hW]; ring
  have θ0 : 0 ≤ θ := by
    have : 0 ≤ x * θ := by
      rw [eθ]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [S.ube, S.be1])) S0.le) t0.le
    exact nonneg_of_mul_nonneg_right this x0
  -- the hub is not negative
  have H0 : 0 ≤ H := by
    have μW : μ * W ≤ 2 * U := by
      have i0 : W ≤ 1 + (lw - 1) := by
        have := N.i0
        rw [hW]; linarith
      have cap : (1 - 1 / b) * (1 + (lw - 1)) ≤ U := by rw [hU]; exact N.cap
      have h1 := (mul_le_mul_of_nonneg_left i0 l0).trans cap
      have e : μ * W = 2 * ((1 - 1 / b) * W) / (1 + n) := by simp only [μ, cmμ]; ring
      rw [e, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + n by linarith) (mul_nonneg two_pos.le U0)
      linarith
    have h1 : U ≤ c₂ * fM := by
      have h2 : x * U ≤ x * (c₂ * fM) := by
        have h3 : fM ≤ (x * c₂) * fM := le_mul_of_one_le_left fM0 (by rw [ec]; linarith [S.ube, S.be1])
        have h4 := mul_nonneg x0.le U0
        linarith [efM]
      exact le_of_mul_le_mul_left h2 x0
    have h5 : 0 ≤ μ * (θ * fM) := mul_nonneg (by rw [eμ]; exact mul_nonneg t0.le m0) (mul_nonneg θ0 fM0)
    have e : H = U + c₂ * fM + (μ * (θ * fM) - μ * W) := by simp only [H, ← hU, ← hW]; ring
    rw [e]; linarith
  -- the sufficient quantities
  have e2 : 1 - b * v / 2 = 1 - x := by rw [hx]
  simp only [← ht, ← hx, ← hU, ← hV, ← hs, ← hB, ← hSx] at F1 F2 F3 F4 F6 F7
  simp only [← hm] at F1 F2 F3 F4 F6 F7
  have eL : 1 + 7 / 5 * (1 - b * v) + t * m * (63 / 20 * (1 - b * v) * Sx / t) = x * c₂ + μ * (x * θ) := by
    rw [ec, eθ, eμ]
  rw [eL] at F2 F3 F4 F6 F7
  set T := x * (1 + (x * c₂ + μ * (x * θ))) * U + (x * c₂ + μ * (x * θ)) * V - x * m * (y * U + V) with hT
  have HT : x * H ≤ T := by
    have e : T - x * H = x * m * (t * W - y * U - V) := by rw [hT, xH, efM, eμ]; ring
    have := mul_nonneg (mul_nonneg x0.le m0) r0
    linarith
  have e0 : 0 < 1 - m * B := by linarith
  have tJ : t * (63 / 20 * (1 - b * v) * Sx / t) = 63 / 20 * (1 - b * v) * Sx := mul_div_cancel₀ _ t0.ne'
  have hu : b * v = 2 * x := by rw [hx]; ring
  have efm : 1 + κ - Mm = fm + x * mm := by
    simp only [fm, ← hx]
    rw [R.eMm, R.ey, hu]; ring
  have ecD : 1 - 7 / 4 * (1 - b * v) = x * c₂ - D * (x * θ) := by
    have := S0.ne'
    have := t0.ne'
    rw [ec, eD, eθ]; field_simp; ring
  rw [eE, eμ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have C0 : 0 < C - t * m := by
      have h1 := (cm_gaps S R (a1 := 63 / 20) (a2 := 7 / 5) le_rfl le_rfl (Or.inl ⟨by linarith, e1⟩)).1
      rwa [← eμ]
    have eC : C = 1 / (1 - x) := by simp only [C, cmC, e2]
    have k := Cm.lift_C (Z := -(mm + c₂ * fm) - C * (θ * fm - 1)) x0 B0 H0 HT F7 (m := m) (C := C) (by rw [eC]; exact F4) ?_ C0
    · refine k.trans_eq ?_
      rw [← eμ]
      simp only [cmSlope, H, ← hU, ← hW]
      ring
    · rw [efm, ← ec, ← eθ, eC]; ring
  · rw [← eμ, eD, eμ]
    refine Cm.lift_D x0 B0 S0 t0 m0 HT F7 F2 ?_ e0
    refine le_of_eq ?_
    rw [efm, ecD, ← eD]
    have eDx : x * t / Sx = D * x := by rw [eD]; ring
    rw [eDx]; ring
  · rw [← eμ, eD, eμ]
    refine Cm.lift_D x0 B0 S0 t0 m0 HT F7 F3 ?_ e0
    -- the height `ζ` of the cap `L`
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Lw / h := ⟨_, rfl⟩
    have eLw : Lw = h * ζ := by rw [hζ, mul_div_cancel₀ _ h0.ne']
    have eh : be + s = h := by rw [hs, R.eh]
    have ζ1 : 1 ≤ ζ := by rw [hζ, le_div_iff₀ h0]; linarith [R.edge]
    have ζQ : (be - y) * mm / h ≤ ζ := by
      rw [hζ, ← eQ]; exact div_le_div_of_nonneg_right R.foot h0.le
    have ζW : (y * U + V) / t ≤ ζ := by
      have h1 : (y * U + V) / t ≤ W := by rw [div_le_iff₀ t0]; linarith
      have h2 : W ≤ Lw / h := by
        rw [hW, div_le_div_iff₀ n0 h0]; linarith [R.caps]
      rw [hζ]; exact h1.trans h2
    have zζ := max_le ζ1 (max_le ζQ ζW)
    have r' : 0 ≤ Ml - al * Mw - y * Mm := R.angle
    have efL : h * fL = (1 + κ) * Lw - x * ((be - y) * mm) - (be - y) * Mm + (Ml - al * Mw - y * Mm) := by
      have e : x * Lm + Lw - Ll = (1 + κ) * Lw - x * Lm - (be - y) * Mm + (Ml - al * Mw - y * Mm) := by
        rw [R.eLl, R.eLm, R.eLw, R.eMl, R.eMm, R.eMw, R.ey, hu]; ring
      rw [← eQ]
      refine Eq.trans ?_ e
      simp only [fL, ← hx]
      exact mul_div_cancel₀ _ h0.ne'
    have c0 : 0 ≤ 1 - 7 / 4 * (1 - b * v) := by linarith
    have key : x * ((Lm / h + c₂ * fL) - (t / Sx) * (θ * fL - Lw / h))
        = ((1 - 7 / 4 * (1 - b * v)) * (1 + κ) + x * t / Sx) * ζ
          + ((1 - (1 - 7 / 4 * (1 - b * v))) * x * ((be - y) * mm) - (1 - 7 / 4 * (1 - b * v)) * (be - y) * Mm) / h
          + (1 - 7 / 4 * (1 - b * v)) * (Ml - al * Mw - y * Mm) / h := by
      rw [← eD]
      have e1 : x * ((Lm / h + c₂ * fL) - D * (θ * fL - Lw / h))
          = x * (Lm / h) + (x * c₂ - D * (x * θ)) * fL + x * D * (Lw / h) := by ring
      have efL' : fL = ((1 + κ) * Lw - x * ((be - y) * mm) - (be - y) * Mm + (Ml - al * Mw - y * Mm)) / h := by
        rw [← efL, mul_div_cancel_left₀ _ h0.ne']
      have eDx : x * t / Sx = x * D := by rw [eD]; ring
      rw [e1, ← ecD, efL', eQ, eDx, eLw]
      have := h0.ne'
      field_simp
      ring
    rw [key, eh]
    have h1 := mul_le_mul_of_nonneg_left zζ (show 0 ≤ (1 - 7 / 4 * (1 - b * v)) * (1 + κ) + x * t / Sx from
      add_nonneg (mul_nonneg c0 (by linarith [S.κ0])) (div_nonneg (mul_nonneg x0.le t0.le) S0.le))
    have h2 : 0 ≤ (1 - 7 / 4 * (1 - b * v)) * (Ml - al * Mw - y * Mm) / h := div_nonneg (mul_nonneg c0 r') h0.le
    linarith
  · refine Cm.lift_X x0 B0 t0.le HT F6 F7 ?_ e0
    have d7τ : 1 - U + V / ((1 - t) / (κ / (b * v))) ≤ κ / (b * v) * (ww - lw) := by
      have τ0 : 0 < κ / (b * v) := div_pos S.κ0 u0
      have t1 : 0 < 1 - t := by rw [ht]; linarith [S.al0]
      have h7 : V + t * (1 + (lw - 1) - W) ≤ (1 - t) / (κ / (b * v)) * (U - 1) + (1 - t) * (ww - lw) := by
        rw [ht, hV, hW, hU]; exact N.row7
      have i0 : 0 ≤ 1 + (lw - 1) - W := by rw [hW]; exact N.i0
      have k := mul_le_mul_of_nonneg_left h7 τ0.le
      have e : κ / (b * v) * ((1 - t) / (κ / (b * v)) * (U - 1) + (1 - t) * (ww - lw))
          = (1 - t) * (U - 1 + κ / (b * v) * (ww - lw)) := by
        have := S.κ0.ne'
        have := S.b0.ne'
        have := S.v0.ne'
        field_simp
      rw [e] at k
      have h1 : κ / (b * v) * V ≤ (1 - t) * (U - 1 + κ / (b * v) * (ww - lw)) := by
        have := mul_nonneg τ0.le (mul_nonneg t0.le i0)
        linarith
      have h2 : V / ((1 - t) / (κ / (b * v))) = κ / (b * v) * V / (1 - t) := by
        rw [div_div_eq_mul_div, mul_comm]
      have h3 : κ / (b * v) * V / (1 - t) ≤ U - 1 + κ / (b * v) * (ww - lw) := by
        rw [div_le_iff₀ t1]; linarith
      rw [h2]; linarith
    have efl : lw - θ * fl = lw + θ * (x * (y * mm - t - 1) + κ * (ww - lw) - n * V) := by
      have e : fl = -(x * (y * mm - t - 1) + κ * (ww - lw) - n * V) := by
        have enV : n * V = Mw - Ml := by rw [hV]; exact eV
        simp only [fl, ← hx]
        have ell : ll = Ml + b * v * lm - κ * lw := by rw [R.eMl]; ring
        rw [enV, ell, R.eMw, R.ey, hu, ht]; ring
      rw [e]; ring
    have κd : b * v * (1 - U + V / ((1 - t) / (κ / (b * v)))) ≤ κ * (ww - lw) := by
      refine (mul_le_mul_of_nonneg_left d7τ u0.le).trans_eq ?_
      rw [← mul_assoc, eκ]
    have J0 : 0 ≤ x * θ := mul_nonneg x0.le θ0
    have lw0 : 0 ≤ lw := (R.mw0.trans R.mwlw).le
    rw [← eθ, efl]
    have h1 := mul_le_mul_of_nonneg_left (show x * (y * mm - t - 1) + b * v * (1 - U + V / ((1 - t) / (κ / (b * v)))) - n * V
      ≤ x * (y * mm - t - 1) + κ * (ww - lw) - n * V by linarith) J0
    have h2 := mul_nonneg x0.le lw0
    linarith

/-! ### An example for the hypotheses -/

/-- `t = 161/199`. The numbers are exact; they are not those of a known solid. -/
theorem rows_example_high : Shape (38 / 199) (914 / 915) (146003 / 151439) (357 / 356) (286936 / 289527) (61256 / 351163) (5 / 811)
    ∧ Rows (38 / 199) (914 / 915) (146003 / 151439) (357 / 356) (286936 / 289527) (61256 / 351163) (5 / 811) (549 / 553) (146884585 / 125365191) (803524 / 696315) (34472150746736869655225 / 198960077947601442368) (574022358634633 / 3310421882558) (269 / 258) (247529110404581 / 1418752235382) 1 (166043 / 26187) (186683284292285290468579 / 1274339299254387238367040) (9735100582620673 / 9087108067621710) (3709870663 / 3178839930) (144896055050405 / 130066887123264) (15129112255 / 84496138734) (7079932235 / 6130603654) := by
  constructor <;> constructor <;> norm_num

example := eh_high_t rows_example_high.1 rows_example_high.2 (by norm_num) (by norm_num) (by norm_num)

end Minimality.NineInequalities
