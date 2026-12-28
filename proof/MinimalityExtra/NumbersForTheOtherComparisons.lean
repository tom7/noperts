module

public import MinimalityExtra.NineInequalities
public import MinimalityExtra.ComparisonsWithTheCorner

@[expose] public section

/-!
# The linear motion: the comparisons with `DL`, `Dm` and `Xl` as inequalities in numbers

The notation is that of `ComparisonsWithTheCorner`. The inequalities of `Numbers` come from `Shape` and `Rows`. See `ComparisonsWithTheCap` for the statements about
`Shape` and `Rows`.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace

namespace Minimality.NineInequalities

namespace Dm

open Cm (Numbers)

/-- Facts that follow from `Numbers`. -/
structure DmFacts (u t τ s b be y p a δ U W V : ℝ) : Prop where
  u0 : 0 < u
  r0 : 0 < (1 - u)
  k0 : 0 < (u * τ)
  u6 : 618 / 1000 < u
  r382 : (1 - u) < 382 / 1000
  rs : (1 - u) ≤ s
  s0 : 0 < s
  τsim : τ * (s + t) ≤ u - t
  h1 : 1 ≤ (be + s)
  hK : (1 + u * τ - t) ≤ (be + s)
  K0 : 0 < (1 + u * τ - t)
  l0 : 0 ≤ (1 - 1 / b)
  U0 : 0 ≤ U
  lU : (1 - 1 / b) ≤ U
  uU : u * U ≤ u - t
  U1 : U < 1
  n0 : 0 < (1 + u * τ - u * (1 - 1 / b))
  ng : (1 + u * τ - u * (1 - 1 / b)) ≤ (1 + u * τ)
  nR : ((1 - u) + (u * τ)) * (u + s) ≤ (1 + u * τ - u * (1 - 1 / b)) * (u - t)
  n4 : 4 * (1 - u) ≤ (1 + u * τ - u * (1 - 1 / b))
  nk : 4 * (be - u) ≤ (1 + u * τ - u * (1 - 1 / b))
  Ω0 : (1 + u * τ - t) ≤ ((be - y) * p)
  ΩP : ((be - y) * p) - (1 + u * τ - t) + (1 + u * τ - u * (1 - 1 / b)) * U ≤ (1 - u) * p
  NK : (1 + u * τ - u * (1 - 1 / b)) * U ≤ (1 + u * τ - t)
  uN : (u - y) * ((1 + u * τ - u * (1 - 1 / b)) * U) ≤ (be - u) * ((1 + u * τ - t) - (1 + u * τ - u * (1 - 1 / b)) * U)
  ty : t < y
  ζ1 : 1 ≤ ((be + s + ((1 - t) * δ - t * a - (s + t))) / (be + s))
  Wζ : W ≤ ((be + s + ((1 - t) * δ - t * a - (s + t))) / (be + s))
  Qζ : ((be - y) * p) / (be + s) ≤ ((be + s + ((1 - t) * δ - t * a - (s + t))) / (be + s))
  UW : U ≤ W
  dU : 1 - U ≤ τ * δ
  δ0 : 0 < δ

variable {u t τ s b be y p a δ U W V : ℝ}

local notation "κ" => (u * τ)
local notation "ρ" => (1 - u)
local notation "gg" => (1 + u * τ)
local notation "KK" => (1 + u * τ - t)
local notation "lam" => (1 - 1 / b)
local notation "nn" => (1 + u * τ - u * (1 - 1 / b))
local notation "BB" => ((1 - t) * δ - t * a - (s + t))
local notation "hh" => (be + s)
local notation "xx" => (u / 2)
local notation "QQ" => ((be - y) * p)
local notation "ζ" => ((be + s + ((1 - t) * δ - t * a - (s + t))) / (be + s))
local notation "fM" => (u / 2 * U + V)
local notation "fL" => (((1 + u * τ) * (be + s + ((1 - t) * δ - t * a - (s + t))) - u / 2 * ((be - y) * p)
  - (be - y) * ((1 + u * τ - u * (1 - 1 / b)) * U) + (1 + u * τ - u * (1 - 1 / b)) * (t * W - y * U - V)) / (be + s))

/-! ### Shape and signs -/

theorem facts (H : Numbers u t τ s b be y p a δ U W V) : DmFacts u t τ s b be y p a δ U W V := by
  obtain ⟨u0, r0, k0, ku, rs, ru, r382, l0, l1, n0, rn, ng, K0, Kg, ug⟩ := Cm.shape H
  obtain ⟨lU, U0, uU, U1, F0, Fg⟩ := Cm.U_bounds H
  obtain ⟨UW, dU, -⟩ := Cm.height H
  have ty := Cm.t_lt_y H
  have b0 : 0 < b := one_pos.trans_le H.b1
  have s0 : 0 < s := r0.trans_le rs
  have D0 : 0 < s + t := by linarith [H.t0]
  have u6 : 618 / 1000 < u := by linarith
  have h1 : 1 ≤ hh := by linarith [H.ube]
  have h0 : 0 < hh := by linarith
  have τsim : τ * (s + t) ≤ u - t := by
    have h2 : (s + t) * κ ≤ b * (s + t) * (ρ + κ) :=
      mul_le_mul (le_mul_of_one_le_left D0.le H.b1) (by linarith) k0.le (mul_nonneg b0.le D0.le)
    refine le_of_mul_le_mul_left ?_ u0
    linear_combination h2 + H.sim
  have nR : (ρ + κ) * (u + s) ≤ nn * (u - t) := by
    have e : nn = (ρ + κ) + u / b := by ring
    have h2 : (s + t) * (ρ + κ) ≤ u / b * (u - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ b0]
      linarith [H.sim]
    rw [e, add_mul]; linarith
  have n4 : 4 * ρ ≤ nn := by
    have h2 : ρ * (u + s) ≤ (ρ + κ) * s := by
      have := mul_le_mul_of_nonneg_left H.ρs u0.le
      linear_combination this
    have h3 : 4 * ρ * u * s ≤ (ρ + κ) * (u + s) * s := by
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u + s by linarith)
      have h5 := mul_nonneg r0.le (sq_nonneg (u - s))
      linear_combination h4 + h5
    have h6 : 4 * ρ * u ≤ (ρ + κ) * (u + s) := le_of_mul_le_mul_right h3 s0
    have h7 : nn * (u - t) ≤ nn * u := mul_le_mul_of_nonneg_left (by linarith [H.t0]) n0.le
    exact le_of_mul_le_mul_right (by linarith) u0
  have nk : 4 * (be - u) ≤ nn := by linarith [H.be1]
  have ut : 0 < u - t := by linarith [H.tu]
  have p0 : 0 < p := by
    obtain ⟨-, -, -, -, tp⟩ := Cm.height H
    exact pos_of_mul_pos_right (H.t0.trans_le tp) r0.le
  have Ω0 : KK ≤ QQ := by linarith [H.Ω0]
  have ΩP : QQ - KK + nn * U ≤ ρ * p := by
    have e : QQ - KK + nn * U = (be - u) * p := by linear_combination H.eqU
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [H.be1]) p0.le
  have NK : nn * U ≤ KK := by
    have := mul_nonneg (sub_nonneg.2 H.yu.le) p0.le
    linarith [H.eqU]
  have uN : (u - y) * (nn * U) ≤ (be - u) * (KK - nn * U) := by
    have h2 := mul_nonneg (sub_nonneg.2 H.yu.le) (sub_nonneg.2 Ω0)
    have e : (be - u) * (KK - nn * U) - (u - y) * (nn * U) = (u - y) * (QQ - KK) := by
      linear_combination (y - be) * H.eqU
    linarith
  have B0 : 0 ≤ BB := H.B0
  have ζ1 : 1 ≤ ζ := by
    rw [le_div_iff₀ h0]; linarith
  have Wζ : W ≤ ζ := by
    rw [le_div_iff₀ h0, mul_comm]; exact H.caps
  have Qζ : QQ / hh ≤ ζ := div_le_div_of_nonneg_right H.foot h0.le
  have δ0 : 0 < δ := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) dU) H.τ0.le
  exact ⟨u0, r0, k0, u6, r382, rs, s0, τsim, h1, H.hK, K0, l0, U0, lU, uU, U1, n0, ng, nR, n4, nk, Ω0, ΩP, NK, uN, ty, ζ1, Wζ, Qζ, UW, dU, δ0⟩

/-- With `s + t ≤ 1`: `2sτ ≤ n`, and `n` is at least `(t + ρ)(2 - t - ρ)`. -/
theorem n_lower (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) : 2 * (s * τ) ≤ nn ∧ t * (2 - t) ≤ nn := by
  have F := facts H
  have u0 := F.u0
  have D0 : 0 < s + t := by linarith [F.s0, H.t0]
  refine ⟨?_, ?_⟩
  · have s1 : s ≤ 1 := by linarith [H.t0]
    have h2 : τ * (u + s) ≤ (ρ + κ) * (u + s) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left H.τ1 F.r0.le]) (by linarith [F.s0])
    have h3 : nn * (u - t) ≤ nn * u := mul_le_mul_of_nonneg_left (by linarith [H.t0]) F.n0.le
    have h4 : 2 * s * u ≤ u + s := by
      have h5 := mul_le_mul_of_nonneg_left H.u1.le F.s0.le
      have h6 := mul_le_mul_of_nonneg_right s1 u0.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left h4 H.τ0.le
    refine le_of_mul_le_mul_right ?_ u0
    linear_combination h7 + h2 + F.nR + h3
  · have h2 : lam * nn ≤ τ * (u + s) := by
      have := mul_le_mul_of_nonneg_right F.lU F.n0.le
      linarith [H.N]
    have h3 : (1 - u * lam) * (u + s) ≤ nn * (u + s - u * lam) := by
      have h4 := mul_le_mul_of_nonneg_left h2 u0.le
      linear_combination h4
    have ul : u * lam ≤ u - t := (mul_le_mul_of_nonneg_left F.lU u0.le).trans F.uU
    have h5 : (ρ + t) * (u + s) ≤ nn * (s + t) := by
      have h6 : (ρ + t) * (u + s - u * lam) ≤ (s + t) * (1 - u * lam) := by
        have h7 := mul_nonneg (sub_nonneg.2 ul) (sub_nonneg.2 F.rs)
        linear_combination h7
      have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ u + s by linarith [F.s0])
      have h9 := mul_le_mul_of_nonneg_left h3 D0.le
      have c : 0 < u + s - u * lam := by linarith [F.s0, H.t0]
      refine le_of_mul_le_mul_right ?_ c
      linear_combination h8 + h9
    have h10 : (s + t) * (2 - t - ρ) ≤ u + s := by
      have := mul_nonneg (show 0 ≤ u - t by linarith [H.tu]) (sub_nonneg.2 e1)
      linear_combination this
    have h11 : (ρ + t) * (2 - t - ρ) ≤ nn := by
      have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ ρ + t by linarith [F.r0, H.t0])
      refine le_of_mul_le_mul_right ?_ D0
      linear_combination h12 + h5
    have := mul_nonneg F.r0.le (show 0 ≤ 2 - 2 * t - ρ by linarith [H.tu, H.u1])
    linear_combination h11 + this

/-- `g·B ≤ (s + t + y)Ω - t(h - K)`, from `row9` and `foot`. -/
theorem upperB (H : Numbers u t τ s b be y p a δ U W V) : gg * BB ≤ (s + t + y) * (QQ - KK) - t * (hh - KK) := by
  have F := facts H
  have j0 : t ≤ b * (s + t) - s := by
    have : 0 ≤ (b - 1) * (s + t) := mul_nonneg (by linarith [H.b1]) (by linarith [F.s0, H.t0])
    linarith
  have zq : 0 ≤ hh + BB - QQ := by linarith [H.foot]
  have h1 := mul_le_mul_of_nonneg_right j0 zq
  have h2 : 0 ≤ nn * (t * W - y * U - V) := mul_nonneg F.n0.le H.r0
  linear_combination H.row9 + h1 + h2

/-- `g(ζ - 1) ≤ (1 + t/h)Ω - t(h - K)/h`. -/
theorem height1 (H : Numbers u t τ s b be y p a δ U W V) : gg * (ζ - 1) ≤ ((hh + t) * (QQ - KK) - t * (hh - KK)) / hh := by
  have F := facts H
  have h0 : 0 < hh := by linarith [F.h1]
  have c : (s + t + y) * (QQ - KK) ≤ (hh + t) * (QQ - KK) :=
    mul_le_mul_of_nonneg_right (by linarith [H.yu, H.ube]) (sub_nonneg.2 F.Ω0)
  have e : gg * (ζ - 1) = gg * BB / hh := by
    have := h0.ne'
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [upperB H]) h0.le

/-- `ρ ≤ α²/(1 + α)` with `α = 1 - t`. -/
theorem rho_le (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) : ρ * (1 + (1 - t)) ≤ (1 - t) ^ 2 ∧ s * τ ≤ (1 - t) ^ 2 := by
  have F := facts H
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  have h2 : s ≤ (1 - t) * (s + t) := by
    have := mul_le_mul_of_nonneg_left (show s ≤ 1 - t by linarith) H.t0.le
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 H.τ0.le
  have h4 := mul_le_mul_of_nonneg_left F.τsim α0
  have h5 : s * τ ≤ (1 - t) * (u - t) := by linear_combination h3 + h4
  have h6 := mul_le_mul_of_nonneg_left (show u - t ≤ 1 - t by linarith [H.u1]) α0
  refine ⟨?_, by linear_combination h5 + h6⟩
  linear_combination H.ρs + h5

theorem kn_le (H : Numbers u t τ s b be y p a δ U W V) : (be - u) / nn ≤ (1 - t) / 4 := by
  have F := facts H
  have u0 := F.u0
  rw [div_le_iff₀ F.n0]
  have h1 : 4 * ρ * u ≤ nn * (u - t) := by
    have h2 : ρ * (u + s) ≤ (ρ + κ) * s := by
      have := mul_le_mul_of_nonneg_left H.ρs u0.le
      linear_combination this
    have h3 : 4 * ρ * u * s ≤ (ρ + κ) * (u + s) * s := by
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u + s by linarith [F.s0])
      have h5 := mul_nonneg F.r0.le (sq_nonneg (u - s))
      linear_combination h4 + h5
    exact (le_of_mul_le_mul_right h3 F.s0).trans F.nR
  have h6 : nn * (u - t) ≤ nn * ((1 - t) * u) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left H.u1.le H.t0.le]) F.n0.le
  have h7 : 4 * ρ ≤ nn * (1 - t) := le_of_mul_le_mul_right (by linear_combination h1 + h6) u0
  linarith [H.be1]

/-- The case of a large `x μ`: then `t < 1/4`. -/
theorem fast (H : Numbers u t τ s b be y p a δ U W V) (lev : lam * y ≤ t) (c : t + t * nn < u * lam) :
    t < 1 / 4 ∧ 3 / 4 * KK ≤ nn ∧ u * lam - t ≤ (be - u) / nn * KK := by
  have F := facts H
  have u0 := F.u0
  have t0 := H.t0
  have n0 := F.n0
  have k0 : 0 ≤ be - u := by linarith [H.ube]
  have ly : lam * u - t ≤ (u - y) * U := by
    have h1 := mul_le_mul_of_nonneg_left F.lU (sub_nonneg.2 H.yu.le)
    linear_combination h1 + lev
  have σ : nn * (u * lam - t) ≤ (be - u) * KK := by
    have h1 := mul_le_mul_of_nonneg_left ly n0.le
    have h2 := mul_nonneg k0 (mul_nonneg n0.le F.U0)
    linear_combination h1 + F.uN + h2
  have σ1 : u * lam - t ≤ (be - u) / nn * KK := by
    rw [div_mul_eq_mul_div, le_div_iff₀ n0]
    linear_combination σ
  have σK : (be - u) / nn * KK ≤ (1 - t) / 4 * KK := mul_le_mul_of_nonneg_right (kn_le H) F.K0.le
  have t4 : t < 1 / 4 := by
    by_contra! t4
    have h1 : t * nn < (1 - t) / 4 * KK := by linarith
    have h2 : KK ≤ nn + (1 - t) / 4 * KK := by
      have : u * lam ≤ u := mul_le_mul_of_nonneg_left (by linarith [F.lU, F.U1]) u0.le |>.trans (mul_one u).le
      linarith
    have h3 : (3 + t) / 4 * KK ≤ nn := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 t0.le
    have h5 : t * (3 + t) / 4 * KK < (1 - t) / 4 * KK := by linear_combination h4 + h1
    have h6 := lt_of_mul_lt_mul_right h5 F.K0.le
    have h7 := mul_le_mul t4 t4 (by norm_num) t0.le
    linarith
  refine ⟨t4, ?_, σ1⟩
  have h1 : u * lam - t ≤ (1 - t) / 4 * KK := σ1.trans σK
  have h2 : KK - nn ≤ u * lam - t := by linarith
  have h3 := mul_nonneg t0.le F.K0.le
  linarith

/-- `f(L) ≥ (x + κ)ζ`. -/
theorem fL_ge (H : Numbers u t τ s b be y p a δ U W V) : (xx + κ) * ζ ≤ fL := by
  have F := facts H
  have h0 : 0 < hh := by linarith [F.h1]
  have NB : (be - y) * (nn * U) ≤ (be - u) * (hh + BB) := by
    have h1 : (be - y) * (nn * U) ≤ (be - u) * KK := by
      linear_combination F.uN
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith [F.hK, H.B0]) (by linarith [H.ube]))
  have h2 : xx * QQ ≤ xx * (hh + BB) := mul_le_mul_of_nonneg_left H.foot (by linarith [F.u0])
  have h3 : 0 ≤ nn * (t * W - y * U - V) := mul_nonneg F.n0.le H.r0
  have h4 : 0 ≤ (1 - be) * (hh + BB) := mul_nonneg (by linarith [H.be1]) (by linarith [H.B0])
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ h0.le
  linear_combination NB + h2 + h3 + h4

/-- `fL - fM + x(mL - U) ≥ K(1 - k/h - k/n)ζ + t(ζ - W)`. -/
theorem Tstar (H : Numbers u t τ s b be y p a δ U W V) :
    KK * (1 - (be - u) / hh - (be - u) / nn) * ζ + t * (ζ - W) ≤ fL - fM + xx * (QQ / hh - U) := by
  have F := facts H
  have h0 : 0 < hh := by linarith [F.h1]
  have k0 : 0 ≤ be - u := by linarith [H.ube]
  have r0 : 0 ≤ t * W - y * U - V := H.r0
  have N0 : 0 ≤ nn * U := mul_nonneg F.n0.le F.U0
  have B1 : (be - y) * (nn * U) / hh ≤ KK * ((be - u) / hh) * ζ := by
    have h1 : (be - y) * (nn * U) ≤ (be - u) * KK := by linear_combination F.uN
    have h2 := div_le_div_of_nonneg_right h1 h0.le
    have h3 : KK * ((be - u) / hh) * 1 ≤ KK * ((be - u) / hh) * ζ :=
      mul_le_mul_of_nonneg_left F.ζ1 (mul_nonneg F.K0.le (div_nonneg k0 h0.le))
    have e : (be - u) * KK / hh = KK * ((be - u) / hh) := by ring
    linarith
  have B2 : (u - y) * U ≤ KK * ((be - u) / nn) * ζ := by
    have h1 : (u - y) * U ≤ KK * ((be - u) / nn) := by
      have e : KK * ((be - u) / nn) = (be - u) * KK / nn := by ring
      rw [e, le_div_iff₀ F.n0]
      have := mul_nonneg k0 N0
      linear_combination F.uN + this
    have h3 : KK * ((be - u) / nn) * 1 ≤ KK * ((be - u) / nn) * ζ :=
      mul_le_mul_of_nonneg_left F.ζ1 (mul_nonneg F.K0.le (div_nonneg k0 F.n0.le))
    linarith
  have e : fL - fM + xx * (QQ / hh - U) = KK * ζ + t * (ζ - W) - (be - y) * (nn * U) / hh - (u - y) * U
      + (1 + nn / hh) * (t * W - y * U - V) := by
    have := h0.ne'
    field_simp
    ring
  have h5 : 0 ≤ (1 + nn / hh) * (t * W - y * U - V) := mul_nonneg (add_nonneg zero_le_one (div_nonneg F.n0.le h0.le)) r0
  rw [e]
  linear_combination B1 + B2 + h5

/-! ### `AM < DL` -/

theorem am_dl (H : Numbers u t τ s b be y p a δ U W V) :
    0 < (1 - 7 * ρ / 4) * (fL - fM) + xx * (QQ / hh - U) + t * (xx / (s + xx)) * (ζ - W) := by
  have F := facts H
  have h0 : 0 < hh := by linarith [F.h1]
  have x0 : 0 < xx := by linarith [F.u0]
  have c0 : 331 / 1000 < 1 - 7 * ρ / 4 := by linarith [F.r382]
  have c1 : 1 - 7 * ρ / 4 ≤ 1 := by linarith [F.r0]
  have j0 : 0 ≤ t * (xx / (s + xx)) * (ζ - W) :=
    mul_nonneg (mul_nonneg H.t0.le (div_nonneg x0.le (by linarith [F.s0]))) (sub_nonneg.2 F.Wζ)
  have T := Tstar H
  have T' : KK * (1 - (be - u) / hh - (be - u) / nn) ≤ fL - fM + xx * (QQ / hh - U) := by
    have k0 : 0 ≤ be - u := by linarith [H.ube]
    have tW : 0 ≤ t * (ζ - W) := mul_nonneg H.t0.le (sub_nonneg.2 F.Wζ)
    have c : 0 ≤ KK * (1 - (be - u) / hh - (be - u) / nn) := by
      have h1 : (be - u) / hh ≤ 1 / 2 := by
        rw [div_le_iff₀ h0]; linarith [F.h1, F.r382, H.be1]
      have h2 : (be - u) / nn ≤ 1 / 4 := by
        rw [div_le_iff₀ F.n0]; linarith [F.nk]
      exact mul_nonneg F.K0.le (by linarith)
    linarith [le_mul_of_one_le_right c F.ζ1]
  have mU : KK * (1 / hh - 1 / nn) ≤ QQ / hh - U := by
    have h1 : KK / hh ≤ QQ / hh := div_le_div_of_nonneg_right F.Ω0 h0.le
    have h2 : U ≤ KK / nn := by
      rw [le_div_iff₀ F.n0]; linarith [F.NK]
    have e : KK * (1 / hh - 1 / nn) = KK / hh - KK / nn := by ring
    linarith
  have key : 0 < (1 - 7 * ρ / 4) * (1 - (be - u) / nn) - (7 * ρ / 4) * xx / nn + ((7 * ρ / 4) * xx - (1 - 7 * ρ / 4) * (be - u)) / hh := by
    have h1 : (be - u) / nn ≤ 1 / 4 := by
      rw [div_le_iff₀ F.n0]; linarith [F.nk]
    have h2 : (7 * ρ / 4) * xx / nn ≤ 7 / 32 := by
      rw [div_le_iff₀ F.n0]
      have := mul_le_mul_of_nonneg_left H.u1.le F.r0.le
      linarith [F.n4]
    have h3 := mul_le_mul_of_nonneg_left (show 3 / 4 ≤ 1 - (be - u) / nn by linarith) (show 0 ≤ 1 - 7 * ρ / 4 by linarith)
    by_cases c : 0 ≤ (7 * ρ / 4) * xx - (1 - 7 * ρ / 4) * (be - u)
    · have := div_nonneg c h0.le
      linarith
    · have h4 : ρ * (7 * ρ - 1) / 8 ≤ (7 * ρ / 4) * xx - (1 - 7 * ρ / 4) * (be - u) := by
        have := mul_le_mul_of_nonneg_left (show be - u ≤ ρ by linarith [H.be1]) (show 0 ≤ 1 - 7 * ρ / 4 by linarith)
        linear_combination this
      have r7 : ρ < 1 / 7 := by
        by_contra! r7
        have := mul_nonneg F.r0.le (show 0 ≤ 7 * ρ - 1 by linarith)
        exact c (by linarith)
      have h5 : -(ρ / 8) ≤ ((7 * ρ / 4) * xx - (1 - 7 * ρ / 4) * (be - u)) / hh := by
        rw [le_div_iff₀ h0]
        have := mul_le_mul_of_nonneg_left F.h1 (show 0 ≤ ρ / 8 by linarith [F.r0])
        have := mul_nonneg F.r0.le F.r0.le
        linarith
      linarith
  have m1 := mul_le_mul_of_nonneg_left T' (show 0 ≤ 1 - 7 * ρ / 4 by linarith)
  have m2 := mul_le_mul_of_nonneg_left mU (show 0 ≤ (7 * ρ / 4) * xx from mul_nonneg (by linarith [F.r0]) x0.le)
  have m3 := mul_pos F.K0 key
  have e1 : KK * ((1 - 7 * ρ / 4) * (1 - (be - u) / nn) - (7 * ρ / 4) * xx / nn + ((7 * ρ / 4) * xx - (1 - 7 * ρ / 4) * (be - u)) / hh)
      = (1 - 7 * ρ / 4) * (KK * (1 - (be - u) / hh - (be - u) / nn)) + (7 * ρ / 4) * xx * (KK * (1 / hh - 1 / nn)) := by ring
  linear_combination m3 + m1 + m2 + j0 + e1

/-! ### `XL < DL` -/

theorem cubic_le {t : ℝ} (t0 : 0 ≤ t) : t * (2 - t ^ 2) + (1 - t) ≤ 3 / 2 := by
  nlinarith [sq_nonneg (t - 57 / 100), mul_nonneg t0 (sq_nonneg (t - 57 / 100))]

theorem xl_dl_poly {r t : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 382 / 1000) (t0 : 0 ≤ t) (t4 : t ≤ 1 / 4) :
    (1 - r) / 2 < (1 - t + 3 / 5 * r) * (59 / 100 - r / (1 + r) + 41 / 100 * t) := by
  have g1 : 0 < 1 + r := by linarith
  have P0 : 0 < (1 + 3 / 5 * r) * (59 / 100 * (1 + r) - r) - (1 - r ^ 2) / 2 := by
    nlinarith [mul_nonneg r0 r0]
  have P4 : 0 < (3 / 4 + 3 / 5 * r) * ((59 / 100 + 41 / 400) * (1 + r) - r) - (1 - r ^ 2) / 2 := by
    nlinarith [mul_nonneg r0 r0]
  have P : 0 < (1 - t + 3 / 5 * r) * ((59 / 100 + 41 / 100 * t) * (1 + r) - r) - (1 - r ^ 2) / 2 := by
    have i : (1 - t + 3 / 5 * r) * ((59 / 100 + 41 / 100 * t) * (1 + r) - r) - (1 - r ^ 2) / 2
        = (1 - 4 * t) * ((1 + 3 / 5 * r) * (59 / 100 * (1 + r) - r) - (1 - r ^ 2) / 2)
          + 4 * t * ((3 / 4 + 3 / 5 * r) * ((59 / 100 + 41 / 400) * (1 + r) - r) - (1 - r ^ 2) / 2)
          + 41 / 100 * (1 + r) * (t * (1 / 4 - t)) := by ring
    rw [i]
    have h3 : 0 ≤ 41 / 100 * (1 + r) * (t * (1 / 4 - t)) :=
      mul_nonneg (by linarith) (mul_nonneg t0 (by linarith))
    rcases t0.lt_or_eq with t0' | t0'
    · have h1 := mul_nonneg (show 0 ≤ 1 - 4 * t by linarith) P0.le
      have h2 := mul_pos (show 0 < 4 * t by linarith) P4
      linarith
    · rw [← t0']; linarith
  have i : (1 - t + 3 / 5 * r) * (59 / 100 - r / (1 + r) + 41 / 100 * t) - (1 - r) / 2
      = ((1 - t + 3 / 5 * r) * ((59 / 100 + 41 / 100 * t) * (1 + r) - r) - (1 - r ^ 2) / 2) / (1 + r) := by
    have c : 1 + r ≠ 0 := g1.ne'
    field_simp
    ring
  have := div_pos P g1
  linarith

set_option maxHeartbeats 800000 in
theorem xl_dl (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (lev : lam * y ≤ t) :
    0 < xx * (QQ / hh - U) + (1 + 7 * ρ / 5 + 2 * lam / (1 + nn) * (63 * ρ * (s + xx) / (20 * t))) * (fL - fM)
      - xx * (2 * lam / (1 + nn)) * (ζ - W) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have h0 : 0 < hh := by linarith [F.h1]
  have t0 := H.t0
  have s0 := F.s0
  have x0 : 0 < xx := by linarith
  have n0 := F.n0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * lam / (1 + nn) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t)) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  have M0 : 0 ≤ M := by
    rw [hM]
    exact add_nonneg (by linarith) (mul_nonneg μ0 (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))
  have eμ : xx * μ * (1 + nn) = u * lam := by
    have c : 1 + nn ≠ 0 := by linarith
    rw [hμ]; generalize 1 - 1 / b = l at c ⊢; field_simp
  have e2 : 1 + 7 * ρ / 5 + 2 * lam / (1 + nn) * (63 * ρ * (s + xx) / (20 * t)) = 1 + M := by
    rw [hM, hμ]; ring
  rw [e2, ← hμ]
  obtain ⟨L, hL⟩ : ∃ L, L = KK * (1 - (be - u) / hh - (be - u) / nn) := ⟨_, rfl⟩
  have k0 : 0 ≤ be - u := by linarith [H.ube]
  have kh : (be - u) / hh ≤ ρ / (1 + ρ) := by
    have h1 : 1 + (be - u) ≤ hh := by linarith [F.rs]
    have h2 : (be - u) / hh ≤ (be - u) / (1 + (be - u)) := div_le_div_of_nonneg_left k0 (by linarith) h1
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [H.be1]
  have kh2 : (be - u) / hh ≤ 1 / 2 := by
    rw [div_le_iff₀ h0]; linarith [F.h1, F.r382, H.be1]
  have kn := kn_le H
  have L0 : 0 < L := by
    rw [hL]; exact mul_pos F.K0 (by linarith)
  have T : L * ζ + t * (ζ - W) ≤ fL - fM + xx * (QQ / hh - U) := hL ▸ Tstar H
  have key : M * xx + max 0 (xx * μ - t) < (1 + M) * L := by
    by_cases c : xx * μ ≤ t
    · rw [max_eq_left (by linarith), add_zero]
      have M11 : M * u ≤ 11 * ρ := by
        have h1 : μ * (63 * ρ * (s + xx) / (20 * t)) ≤ 63 * ρ * (s + xx) / (20 * xx) := by
          have h2 : μ * (63 * ρ * (s + xx) / (20 * t)) = (xx * μ / t) * (63 * ρ * (s + xx) / (20 * xx)) := by
            have := u0.ne'
            have := t0.ne'
            field_simp
          rw [h2]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) ((div_le_one t0).2 c)
        have e3 : 63 * ρ * (s + xx) / (20 * xx) * u = ρ * (63 / 10 * (s + xx)) := by
          have := u0.ne'
          field_simp
          ring
        have h4 := mul_le_mul_of_nonneg_right h1 u0.le
        have h5 : ρ * (7 / 5 * u + 63 / 10 * (s + xx)) ≤ ρ * 11 :=
          mul_le_mul_of_nonneg_left (by linarith [H.u1, t0]) r0.le
        rw [hM]
        linear_combination h4 + h5 + e3
      obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt (ρ / u) := ⟨_, rfl⟩
      have v0 : 0 < v := hv ▸ Real.sqrt_pos.2 (div_pos r0 u0)
      have v2 : u * v ^ 2 = ρ := by
        rw [hv, Real.sq_sqrt (div_nonneg r0.le u0.le)]
        exact mul_div_cancel₀ _ u0.ne'
      have v1 : v < 1 := by
        by_contra! v1
        have h1 : 1 ≤ v ^ 2 := one_le_pow₀ v1
        have h2 := mul_le_mul_of_nonneg_left h1 u0.le
        linarith [F.u6, F.r382]
      have Kv : 2 * (u * v) ≤ KK := by
        have h1 : (2 * (u * v)) ^ 2 ≤ (s + κ) ^ 2 := by
          have h2 : (2 * (u * v)) ^ 2 = 4 * u * ρ := by linear_combination 4 * u * v2
          have h3 : 4 * u * ρ ≤ 4 * s * κ := by
            have := mul_le_mul_of_nonneg_left H.ρs u0.le
            linear_combination 4 * this
          have h4 := sq_nonneg (s - κ)
          linear_combination h3 + h4 + h2
        have h5 := (pow_le_pow_iff_left₀ (mul_nonneg two_pos.le (mul_nonneg u0.le v0.le)) (by linarith [F.k0]) two_ne_zero).1 h1
        linarith
      have Lv : u * (3 / 2 * v - v ^ 2) ≤ L := by
        have h1 : 3 / 4 * KK - (be - u) ≤ L := by
          have h2 : (be - u) / hh * KK ≤ (be - u) * 1 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ h0]
            exact (mul_le_mul_of_nonneg_left (show KK ≤ 1 * hh by linarith [F.hK]) k0).trans_eq (by ring)
          have h3 : (be - u) / nn * KK ≤ 1 / 4 * KK := by
            refine mul_le_mul_of_nonneg_right ?_ F.K0.le
            rw [div_le_iff₀ n0]; linarith [F.nk]
          rw [hL]; linear_combination h2 + h3
        have h4 : be - u ≤ u * v ^ 2 := by linarith [H.be1]
        linear_combination h1 + h4 + 3 / 4 * Kv
      have poly : 11 / 2 * v ^ 2 < (3 / 2 * v - v ^ 2) * (1 + 11 * v ^ 2) := by
        have h1 : 0 < 22 * v ^ 2 - 11 * v + 2 := by nlinarith [sq_nonneg (v - 1 / 4)]
        have h2 := mul_pos (sub_pos.2 v1) h1
        have h3 := mul_pos v0 (show 0 < (1 - v) * (22 * v ^ 2 - 11 * v + 2) + 1 by linarith)
        linear_combination h3 / 2
      -- `M x < (1 + M) L`
      by_cases c2 : xx ≤ L
      · have := mul_le_mul_of_nonneg_left c2 M0
        linarith
      · have h1 : (xx - L) * M ≤ (xx - u * (3 / 2 * v - v ^ 2)) * (11 * v ^ 2) := by
          have M2 : M ≤ 11 * v ^ 2 := by
            refine le_of_mul_le_mul_right ?_ u0
            linear_combination M11 - 11 * v2
          exact mul_le_mul (by linarith) M2 M0 (by linarith)
        have h2 := mul_lt_mul_of_pos_left poly u0
        linear_combination h1 + h2 + Lv
    · push Not at c
      rw [max_eq_right (by linarith)]
      have e0 : (xx * μ - t) * (1 + nn) = u * lam - t - t * nn := by linear_combination eμ
      have tn : t + t * nn < u * lam := by
        have := mul_pos (sub_pos.2 c) (show 0 < 1 + nn by linarith)
        linarith
      obtain ⟨t4, nK, σ1⟩ := fast H lev tn
      have K34 : 3 / 4 < KK := by linarith [F.k0]
      have e16 : xx * μ - t ≤ 16 / 25 * ((be - u) / nn * KK) := by
        have h1 : xx * μ - t ≤ (u * lam - t) / (1 + nn) := by
          rw [le_div_iff₀ (by linarith)]
          have := mul_nonneg t0.le n0.le
          linarith
        have h2 : (u * lam - t) / (1 + nn) ≤ (be - u) / nn * KK / (25 / 16) :=
          div_le_div₀ (mul_nonneg (div_nonneg k0 n0.le) F.K0.le) σ1 (by norm_num) (by linarith)
        linear_combination h1 + h2
      have low : xx < KK * (1 - (be - u) / hh - 41 / 25 * ((be - u) / nn)) := by
        have h1 : 59 / 100 - ρ / (1 + ρ) + 41 / 100 * t ≤ 1 - (be - u) / hh - 41 / 25 * ((be - u) / nn) := by
          linarith
        have h2 : 1 - t + 3 / 5 * ρ ≤ KK := by
          have h3 := mul_le_mul_of_nonneg_right F.u6.le r0.le
          have h4 : ρ ≤ τ := H.ρs.trans (mul_le_of_le_one_left H.τ0.le (by linarith))
          have h5 := mul_le_mul_of_nonneg_left h4 u0.le
          linarith
        have poly := xl_dl_poly r0.le F.r382.le t0.le t4.le
        have ex : (1 - ρ) / 2 = xx := by ring
        rw [ex] at poly
        have h7 : 0 ≤ 59 / 100 - ρ / (1 + ρ) + 41 / 100 * t := by
          have : ρ / (1 + ρ) ≤ 59 / 100 := by
            rw [div_le_iff₀ (by linarith)]; linarith [F.r382]
          linarith
        exact poly.trans_le (mul_le_mul h2 h1 h7 F.K0.le)
      have Lx : xx < L - (xx * μ - t) := by
        have i : KK * (1 - (be - u) / hh - 41 / 25 * ((be - u) / nn)) = L - 16 / 25 * ((be - u) / nn * KK) := by rw [hL]; ring
        linarith
      have := mul_le_mul_of_nonneg_left (show xx ≤ L by linarith) M0
      linarith
  have Z1 := F.ζ1
  have ζW := sub_nonneg.2 F.Wζ
  have mL : QQ / hh - U ≤ ζ := by linarith [F.Qζ, F.U0]
  have h1 := mul_le_mul_of_nonneg_left T (show 0 ≤ 1 + M by linarith)
  have h2 := mul_le_mul_of_nonneg_left mL (mul_nonneg M0 x0.le)
  have h3 : xx * μ * (ζ - W) ≤ (max 0 (xx * μ - t) + (1 + M) * t) * (ζ - W) := by
    refine mul_le_mul_of_nonneg_right ?_ ζW
    have := le_max_right 0 (xx * μ - t)
    have := mul_nonneg M0 t0.le
    linarith
  have h4 : max 0 (xx * μ - t) * (ζ - W) ≤ max 0 (xx * μ - t) * ζ :=
    mul_le_mul_of_nonneg_left (by linarith [F.UW, F.U0]) (le_max_left _ _)
  have h5 := mul_pos (sub_pos.2 key) (show 0 < ζ by linarith)
  linear_combination h5 + h1 + h2 + h3 + h4

/-! ### `AM < Dm` and `XL < Dm` -/

/-- `z = c/u` with `c = 1 - 7ρ/4`. -/
theorem z_bounds (H : Numbers u t τ s b be y p a δ U W V) :
    1 / 2 ≤ (1 - 7 * ρ / 4) / u ∧ (1 - 7 * ρ / 4) / u ≤ 1 ∧ (1 - 7 * ρ / 4) / u ≤ 49 * u / 48 := by
  have F := facts H
  have u0 := F.u0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ u0]; linarith [F.r382]
  · rw [div_le_one u0]; linarith [F.r0]
  · rw [div_le_iff₀ u0]; linarith [sq_nonneg (7 * u - 6)]

/-- The part `P₀` that is free of `Ω` and of the height. -/
theorem P0_bounds (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) :
    0 < (1 - 7 * ρ / 4) / u * (1 - t - s * τ) + (7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + (1 - 7 * ρ / 4) / u * y) * U
    ∧ (1 - 7 * ρ / 4) / u * (1 - t - s * τ) + (7 * (t * (2 - t)) / 8 - 1 + t) * U
      ≤ (1 - 7 * ρ / 4) / u * (1 - t - s * τ) + (7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + (1 - 7 * ρ / 4) / u * y) * U := by
  have F := facts H
  have u0 := F.u0
  obtain ⟨n2, nt⟩ := n_lower H e1
  obtain ⟨z2, z1, -⟩ := z_bounds H
  have ty := F.ty
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - 7 * ρ / 4) / u := ⟨_, rfl⟩
  have zu : z * u = 1 - 7 * ρ / 4 := by rw [hz]; exact div_mul_cancel₀ _ u0.ne'
  rw [← hz] at z1 z2 ⊢
  have z0 : 0 < z := by linarith
  have zy : z * t ≤ z * y := mul_le_mul_of_nonneg_left ty.le z0.le
  have zt : 7 * ρ / 8 ≤ (1 - z) * t + 7 * ρ / 8 - (1 - z) * t := by linarith
  have c2 : (1 - z) * t ≤ 7 * ρ / 8 := by
    have h1 : (1 - z) * t ≤ (1 - z) * u := mul_le_mul_of_nonneg_left H.tu.le (by linarith)
    linarith [F.r0]
  have α : s * τ ≤ 1 - t - ρ := by
    have := mul_nonneg H.τ0.le H.t0.le
    linarith [F.τsim]
  refine ⟨?_, ?_⟩
  · have coef : 0 ≤ 7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + z * (1 - s * τ) := by
      have h1 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ z / 2 by linarith)
      have h2 := mul_le_mul_of_nonneg_left F.n4 (show 0 ≤ 7 / 8 - z / 2 by linarith)
      have h3 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ 2 * ρ by linarith [F.r0])
      have h4 : (1 - z) * u = 3 * ρ / 4 := by linear_combination -zu
      have h5 : 1 - z ≤ 5 / 4 * ρ := by
        have := mul_le_mul_of_nonneg_left F.u6.le (show 0 ≤ 1 - z by linarith)
        linarith [F.r0]
      linarith [F.r0]
    have h6 : 0 < z * (1 - t - s * τ) * (1 - U) :=
      mul_pos (mul_pos z0 (by linarith [F.r0])) (sub_pos.2 F.U1)
    have h7 := mul_nonneg coef F.U0
    have h8 := mul_le_mul_of_nonneg_right zy F.U0
    linear_combination h6 + h7 + h8
  · have h1 : 7 * (t * (2 - t)) / 8 - 1 + t ≤ 7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + z * y := by
      linarith
    have := mul_le_mul_of_nonneg_right h1 F.U0
    linarith

/-- The inequality in the numbers that finishes `AM < Dm`, for `t > 8/25`. -/
theorem am_dm_step {u t τ s z h : ℝ} (u1 : u ≤ 1) (u0 : 0 < u) (tu : t < u) (t3 : 8 / 25 < t) (τ0 : 0 < τ) (s0 : 0 < s) (e1 : s + t ≤ 1)
    (τs : τ * (s + t) ≤ u - t) (ρs : 1 - u ≤ s * τ) (z2 : 1 / 2 ≤ z) (z3 : z ≤ 49 * u / 48) (z34 : 1 - u ≤ 1 / 4 → 3 / 4 ≤ z)
    (h1 : 1 ≤ h) (hK : 1 + u * τ - t ≤ h) :
    s / (1 + s) + z * (s - (1 - t) + s * τ) + max 0 (1 - 15 * t / 8) * (1 - t)
      < s * (7 / (8 * t * (1 + t))) * (1 + u * τ) + 7 * t * (h - (1 + u * τ - t)) / (8 * (h + t)) := by
  have t0 : 0 < t := by linarith
  have T0 : 0 ≤ 7 * t * (h - (1 + u * τ - t)) / (8 * (h + t)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  obtain ⟨P, hP⟩ : ∃ P, P = 7 / (8 * t * (1 + t)) := ⟨_, rfl⟩
  have ePt : P * (8 * t * (1 + t)) = 7 := by rw [hP]; exact div_mul_cancel₀ _ (by positivity)
  have P0 : 0 < P := hP ▸ div_pos (by norm_num) (by positivity)
  have Pge : ∀ c : ℝ, c * (8 * t * (1 + t)) ≤ 7 → c ≤ P := fun c hc =>
    le_of_mul_le_mul_right (hc.trans_eq ePt.symm) (by positivity)
  have Ple : ∀ c : ℝ, 7 ≤ c * (8 * t * (1 + t)) → P ≤ c := fun c hc =>
    le_of_mul_le_mul_right (ePt.trans_le hc) (by positivity)
  rw [← hP]
  have sα : s ≤ 1 - t := by linarith
  have sτu : s * τ ≤ (1 - t) * (u - t) := by
    have h2 : s ≤ (1 - t) * (s + t) := by
      have := mul_le_mul_of_nonneg_left sα t0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 τ0.le
    have h4 := mul_le_mul_of_nonneg_left τs (show 0 ≤ 1 - t by linarith)
    linear_combination h3 + h4
  have sqs : s / (1 + s) < s := by
    rw [div_lt_iff₀ (by linarith)]
    linarith [mul_pos s0 s0]
  by_cases c1 : t ≤ 8 / 15
  · have P49 : 49 / 48 ≤ P := by
      refine Pge _ ?_
      have := mul_le_mul c1 c1 t0.le (by norm_num)
      linarith
    have Pd : 1 + max 0 (1 - 15 * t / 8) ≤ P := by
      have : max 0 (1 - 15 * t / 8) ≤ P - 1 := by
        refine max_le (by linarith) ?_
        have : 2 - 15 * t / 8 ≤ P := by
          refine Pge _ ?_
          nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 t3.le), mul_nonneg t0.le t0.le,
            mul_nonneg (mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 t3.le)) t0.le]
        linarith
      linarith
    have dz : max 0 (1 - 15 * t / 8) < z := by
      have : max 0 (1 - 15 * t / 8) ≤ 2 / 5 := max_le (by norm_num) (by linarith)
      linarith
    have zP : z ≤ P * u := by
      have := mul_le_mul_of_nonneg_right P49 u0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left zP (mul_nonneg s0.le τ0.le)
    have h3 := mul_nonneg (sub_nonneg.2 dz.le) (sub_nonneg.2 sα)
    have h4 := mul_le_mul_of_nonneg_left Pd s0.le
    linear_combination sqs + h2 + h3 + h4 + T0
  · push Not at c1
    have d0 : max 0 (1 - 15 * t / 8) = 0 := max_eq_left (by linarith)
    rw [d0, zero_mul, add_zero]
    have α0 : 0 ≤ 1 - t := by linarith
    have ρ4 : 1 - u ≤ 1 / 4 := by
      have h2 : (1 - t) * (u - t) ≤ (7 / 15) * (7 / 15) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    have z75 := z34 ρ4
    have sτ2 : s * τ ≤ (1 - t) ^ 2 := by
      have := sτu.trans (mul_le_mul_of_nonneg_left (show u - t ≤ 1 - t by linarith) α0)
      linear_combination this
    have P1 : P ≤ 1071 / 1000 := by
      refine Ple _ ?_
      have := mul_le_mul c1.le c1.le (by norm_num) t0.le
      linarith
    have mono : ∀ q : ℝ, P ≤ q → q ≤ 1071 / 1000 → (P - z) * ((1 + (1 - t)) * (1 + s)) ≤ 1 := by
      intro q _ _
      by_cases c : P ≤ z
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))).trans zero_le_one
      · have h2 : (1 + (1 - t)) * (1 + s) ≤ (22 / 15) * (22 / 15) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        have h3 : (P - z) * ((1 + (1 - t)) * (1 + s)) ≤ (321 / 1000) * ((22 / 15) * (22 / 15)) :=
          mul_le_mul (by linarith) h2 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
        linarith
    have m := mono P le_rfl P1
    have mono2 : s / (1 + s) + (z - P) * s ≤ (1 - t) / (1 + (1 - t)) + (z - P) * (1 - t) := by
      have e : (1 - t) / (1 + (1 - t)) - s / (1 + s) = (1 - t - s) / ((1 + (1 - t)) * (1 + s)) := by
        have c : 1 + (1 - t) ≠ 0 := by linarith
        have c' : 1 + s ≠ 0 := by linarith
        field_simp
        ring
      have h2 : (P - z) * (1 - t - s) ≤ (1 - t - s) / ((1 + (1 - t)) * (1 + s)) := by
        rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
        have := mul_le_mul_of_nonneg_left m (show 0 ≤ 1 - t - s by linarith)
        linear_combination this
      linear_combination h2 - e
    have zsτ : s * τ * (z - P * u) ≤ (1 - t) ^ 2 * max 0 (103 / 100 - P) := by
      refine (mul_le_mul_of_nonneg_left (show z - P * u ≤ max 0 (103 / 100 - P) from ?_) (mul_nonneg s0.le τ0.le)).trans
        (mul_le_mul_of_nonneg_right sτ2 (le_max_left _ _))
      have h2 : z - P * u ≤ u * (103 / 100 - P) := by linarith
      refine h2.trans ?_
      refine (mul_le_mul_of_nonneg_left (le_max_right 0 _) u0.le).trans ?_
      exact mul_le_of_le_one_left (le_max_left _ _) u1
    have eα : (1 - t) / (1 + (1 - t)) * (1 + (1 - t)) = 1 - t := div_mul_cancel₀ _ (by linarith)
    have inv : 1 / (1 + (1 - t)) * (1 + (1 - t)) = 1 := div_mul_cancel₀ _ (by linarith)
    by_cases c2 : t ≤ 64 / 100
    · have P56 : 5 / 6 ≤ P := by
        refine Pge _ ?_
        have := mul_le_mul c2 c2 t0.le (by norm_num)
        linarith
      have fin : (1 - t) / (1 + (1 - t)) - (1 - t) * P + (1 - t) ^ 2 * max 0 (103 / 100 - P) < 0 := by
        have h2 : 1 / (1 + (1 - t)) ≤ 1 / (136 / 100) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h3 : max 0 (103 / 100 - P) ≤ 103 / 100 - 5 / 6 := max_le (by norm_num) (by linarith)
        have h4 : (1 - t) * max 0 (103 / 100 - P) ≤ (7 / 15) * (103 / 100 - 5 / 6) :=
          mul_le_mul (by linarith) h3 (le_max_left _ _) (by norm_num)
        have h5 : 1 / (1 + (1 - t)) + (1 - t) * max 0 (103 / 100 - P) - P < 0 := by linarith
        have h6 := mul_neg_of_pos_of_neg (show 0 < 1 - t by linarith) h5
        have e : (1 - t) / (1 + (1 - t)) = (1 - t) * (1 / (1 + (1 - t))) := by ring
        rw [e]; linear_combination h6
      linear_combination mono2 + zsτ + fin + T0
    · push Not at c2
      have P103 : P ≤ 103 / 100 := by
        refine Ple _ ?_
        have := mul_le_mul c2.le c2.le (by norm_num) t0.le
        linarith
      rw [max_eq_right (by linarith)] at zsτ
      have T : P * (t ^ 3 - t * (1 - t)) ≤ 7 * t * (h - (1 + u * τ - t)) / (8 * (h + t)) := by
        have ht : 0 < h + t := by linarith
        have K0 : 0 ≤ 1 + u * τ - t := by linarith [mul_pos u0 τ0]
        have h2 : (t - u * τ) / (1 + t) ≤ (h - (1 + u * τ - t)) / (h + t) := by
          rw [div_le_div_iff₀ (by linarith) ht]
          have := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ t + (1 + u * τ - t) by linarith)
          linear_combination this
        have h3 : t * (u * τ) ≤ 1 - t := by
          have h4 : t * τ ≤ 1 - t := by
            have := mul_nonneg τ0.le s0.le
            linarith
          have h5 := mul_le_mul_of_nonneg_right u1 (mul_nonneg t0.le τ0.le)
          linarith
        have h6 : t ^ 3 - t * (1 - t) ≤ t ^ 2 * (t - u * τ) := by
          have := mul_le_mul_of_nonneg_left h3 t0.le
          linear_combination this
        have h7 := mul_le_mul_of_nonneg_left h6 P0.le
        have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 7 * t / 8 by linarith)
        have e1 : 7 * t / 8 * ((t - u * τ) / (1 + t)) = P * (t ^ 2 * (t - u * τ)) := by
          rw [hP]; have := t0.ne'; have c : 1 + t ≠ 0 := by linarith
          field_simp
        have e2 : 7 * t / 8 * ((h - (1 + u * τ - t)) / (h + t)) = 7 * t * (h - (1 + u * τ - t)) / (8 * (h + t)) := by
          have := ht.ne'
          field_simp
        linarith
      have fin : (1 - t) / (1 + (1 - t)) - (1 - t) * P + (1 - t) ^ 2 * (103 / 100 - P) < P * (t ^ 3 - t * (1 - t)) := by
        obtain ⟨α, hα⟩ : ∃ α, α = 1 - t := ⟨_, rfl⟩
        have et : t = 1 - α := by linarith
        have a0 : 0 ≤ α := by linarith
        have a1 : α ≤ 36 / 100 := by linarith
        have h2 : α / (1 + α) ≤ α - 7 / 10 * α ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          have := mul_nonneg (mul_nonneg a0 a0) (show 0 ≤ 3 / 10 - 7 / 10 * α by linarith)
          linear_combination this
        have h3 : α + α ^ 2 / 3 < P * (2 * α ^ 2 + (1 - α) ^ 3) := by
          have c : 0 < 8 * (1 - α) * (1 - α + 1) := by
            have : 0 < 1 - α := by linarith
            positivity
          have eP : P * (8 * (1 - α) * (1 - α + 1)) = 7 := by
            rw [← et, show 8 * t * (t + 1) = 8 * t * (1 + t) by ring]; exact ePt
          refine lt_of_mul_lt_mul_right ?_ c.le
          have poly : (α + α ^ 2 / 3) * (8 * (1 - α) * (1 - α + 1)) < 7 * (2 * α ^ 2 + (1 - α) ^ 3) := by
            have q1 := mul_nonneg (sub_nonneg.2 a1) (show 0 ≤ 38 / 100 - α by linarith)
            have q2 : α ^ 3 ≤ 36 / 100 * α ^ 2 := by
              have := mul_le_mul_of_nonneg_left a1 (sq_nonneg α)
              linear_combination this
            have q3 : α ^ 4 ≤ 36 / 100 * α ^ 3 := by
              have := mul_le_mul_of_nonneg_left a1 (pow_nonneg a0 3)
              linear_combination this
            linear_combination 50 * q1 + 796 / 100 * q2 + 8 / 3 * q3 + (11 / 3 - 796 / 100 * (36 / 100)) * sq_nonneg α
          refine poly.trans_eq ?_
          linear_combination -(2 * α ^ 2 + (1 - α) ^ 3) * eP
        rw [← hα, et]
        have i : P * ((1 - α) ^ 3 - (1 - α) * α) = P * (2 * α ^ 2 + (1 - α) ^ 3) - α * P - α ^ 2 * P := by ring
        have j : (0:ℝ) ≤ α ^ 2 := sq_nonneg α
        linarith
      linear_combination mono2 + zsτ + fin + T

theorem am_dm (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (row12 : a * (1 - s * τ) ≤ s * (τ * δ) + s * τ - ρ) :
    0 < 7 * ρ / 4 * xx * p + (1 - 7 * ρ / 4) * (gg - nn * U) - xx * U - (1 - 7 * ρ / 4) * (xx * U + V) + t * (xx / (s + xx)) * (1 - W) := by
  have F := facts H
  have u0 := F.u0
  have t0 := H.t0
  have s0 := F.s0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  obtain ⟨P0, P1⟩ := P0_bounds H e1
  obtain ⟨z2, z1, z3⟩ := z_bounds H
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - 7 * ρ / 4) / u := ⟨_, rfl⟩
  have zu : z * u = 1 - 7 * ρ / 4 := by rw [hz]; exact div_mul_cancel₀ _ u0.ne'
  rw [← hz] at P0 P1 z2 z1 z3
  obtain ⟨Q0, hQ⟩ : ∃ Q0, Q0 = z * (1 - t - s * τ) + (7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + z * y) * U := ⟨_, rfl⟩
  rw [← hQ] at P0 P1
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = QQ - KK := ⟨_, rfl⟩
  have Ω0 : 0 ≤ Ω := by rw [hΩ]; exact sub_nonneg.2 F.Ω0
  obtain ⟨w, hw⟩ : ∃ w, w = t * (W - 1) := ⟨_, rfl⟩
  have low : u * (7 * Ω / 8 + Q0 - (z + 1 / (2 * s + u)) * w)
      ≤ 7 * ρ / 4 * xx * p + (1 - 7 * ρ / 4) * (gg - nn * U) - xx * U - (1 - 7 * ρ / 4) * (xx * U + V) + t * (xx / (s + xx)) * (1 - W) := by
    have j : xx / (s + xx) = u * (1 / (2 * s + u)) := by
      have c1 : s + u / 2 ≠ 0 := by linarith
      have c2 : 2 * s + u ≠ 0 := by linarith
      field_simp
    have g1 : 1 - s * τ ≤ gg - nn * U := by linarith [H.N]
    have c0 : 0 ≤ 1 - 7 * ρ / 4 := by linarith [F.r382]
    have q1 := mul_le_mul_of_nonneg_left F.ΩP (show 0 ≤ 7 * u / 8 by linarith)
    have q2 := mul_le_mul_of_nonneg_left g1 c0
    have q3 := mul_nonneg c0 H.r0
    have i : u * (7 * Ω / 8 + Q0 - (z + 1 / (2 * s + u)) * w)
        = 7 * u / 8 * (Ω + nn * U) + (1 - 7 * ρ / 4) * (1 - s * τ) - xx * U - (1 - 7 * ρ / 4) * (xx * U + t * W - y * U)
          + t * (u * (1 / (2 * s + u))) * (1 - W) := by
      rw [hQ, hw, ← zu]; ring
    rw [i, j, hΩ]
    linear_combination q1 + q2 + q3
  refine lt_of_lt_of_le (mul_pos u0 ?_) low
  have j0 : 0 < 1 / (2 * s + u) := one_div_pos.2 (by linarith)
  have j1 : 1 / (2 * s + u) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith [F.rs])
  by_cases cw : w ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z + 1 / (2 * s + u) by linarith) cw
    linarith
  push Not at cw
  have d1 : τ * δ ≤ 1 := by
    have h2 : u * (τ * δ) ≤ u * 1 := by
      have e : u * (τ * δ) = u - u * (lam * W) - gg * (1 + a - W) := by linear_combination -H.eqW
      have W0 : 0 ≤ W := F.U0.trans F.UW
      have := mul_nonneg u0.le (mul_nonneg F.l0 W0)
      have := mul_nonneg (show 0 ≤ gg by linarith [F.k0]) H.i0
      linarith
    exact le_of_mul_le_mul_left h2 u0
  have ta : t * a ≤ s := by
    have h2 : t * (1 + τ) ≤ 1 - s * τ := by linarith [F.τsim, H.u1]
    have h3 : 0 < 1 - s * τ := lt_of_lt_of_le (mul_pos t0 (by linarith [H.τ0])) h2
    have h4 : a * (1 - s * τ) ≤ s * (1 + τ) := by
      have := mul_le_mul_of_nonneg_left d1 s0.le
      linarith [F.r0]
    have h5 := mul_le_mul_of_nonneg_left h4 t0.le
    have h6 := mul_le_mul_of_nonneg_left h2 s0.le
    exact le_of_mul_le_mul_right (by linear_combination h5 + h6) h3
  have ws : w ≤ s := by
    have := mul_le_mul_of_nonneg_left (show W - 1 ≤ a by linarith [H.i0]) t0.le
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = 7 * t * (hh - KK) / (8 * (hh + t)) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 F.hK)) (by linarith)
  obtain ⟨P, hP⟩ : ∃ P, P = 7 / (8 * t * (1 + t)) := ⟨_, rfl⟩
  have P0' : 0 < P := hP ▸ div_pos (by norm_num) (by positivity)
  have big : P * gg * w + T ≤ 7 * Ω / 8 := by
    have W1 : 0 < W - 1 := pos_of_mul_pos_right (hw ▸ cw) t0.le
    have g0 : 0 ≤ gg := by linarith [F.k0]
    have q1 : gg * (hh * (W - 1)) ≤ gg * BB := by
      have := H.caps
      exact mul_le_mul_of_nonneg_left (by linarith) g0
    have q2 : (s + t + y) * Ω ≤ (hh + t) * Ω := mul_le_mul_of_nonneg_right (by linarith [H.yu, H.ube]) Ω0
    have q3 : gg * (hh * (W - 1)) + t * (hh - KK) ≤ (hh + t) * Ω := by
      have := upperB H
      rw [← hΩ] at this
      linarith
    have q4 : gg * (W - 1) / (1 + t) + t * (hh - KK) / (hh + t) ≤ Ω := by
      have c1 : 0 < hh + t := by linarith
      have r1 : 1 / (1 + t) ≤ hh / (hh + t) := by
        rw [div_le_div_iff₀ (by linarith) c1]
        have := mul_le_mul_of_nonneg_right h1 t0.le
        linarith
      have r2 := mul_le_mul_of_nonneg_left r1 (mul_nonneg g0 W1.le)
      have r3 : (gg * (hh * (W - 1)) + t * (hh - KK)) / (hh + t) ≤ Ω := by
        rw [div_le_iff₀ c1]; linear_combination q3
      have e : (gg * (hh * (W - 1)) + t * (hh - KK)) / (hh + t) = gg * (W - 1) * (hh / (hh + t)) + t * (hh - KK) / (hh + t) := by ring
      have e2 : gg * (W - 1) / (1 + t) = gg * (W - 1) * (1 / (1 + t)) := by ring
      linarith
    have e : P * gg * w + T = 7 / 8 * (gg * (W - 1) / (1 + t) + t * (hh - KK) / (hh + t)) := by
      have c1 : hh + t ≠ 0 := by linarith
      have c2 : 1 + t ≠ 0 := by linarith
      have c3 := t0.ne'
      have q : P * w = 7 / 8 * ((W - 1) / (1 + t)) := by
        rw [hP, hw]; field_simp
      have q' : T = 7 / 8 * (t * (hh - KK) / (hh + t)) := by rw [hT]; field_simp
      rw [q']
      linear_combination gg * q
    linarith
  by_cases cP : z + 1 / (2 * s + u) ≤ P * gg
  · have := mul_le_mul_of_nonneg_right cP cw.le
    linarith
  push Not at cP
  have t3 : 8 / 25 < t := by
    by_contra! t3
    have P2 : 2 ≤ P := by
      rw [hP, le_div_iff₀ (by positivity)]
      have := mul_le_mul t3 t3 t0.le (by norm_num)
      linarith
    have q1 : P ≤ P * gg := le_mul_of_one_le_right P0'.le (by linarith [F.k0])
    have q2 : 1 / (1 + s) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have z34 : 1 - u ≤ 1 / 4 → 3 / 4 ≤ z := fun r => by
    rw [hz, le_div_iff₀ u0]; linarith
  have step := am_dm_step H.u1.le u0 H.tu t3 H.τ0 s0 e1 F.τsim H.ρs z2 z3 z34 h1 F.hK
  rw [← hP, ← hT] at step
  have Q1 : z * (1 - t - s * τ) - max 0 (1 - 15 * t / 8) * (1 - t) ≤ Q0 := by
    have I : -max 0 (1 - 15 * t / 8) ≤ 7 * (t * (2 - t)) / 8 - 1 + t := by
      have := le_max_right 0 (1 - 15 * t / 8)
      have := mul_nonneg t0.le (show 0 ≤ 1 - t by linarith [H.tu, H.u1])
      linarith
    have q1 := mul_le_mul_of_nonneg_right I F.U0
    have Uα : U ≤ 1 - t := by
      have h2 : u * U ≤ u * (1 - t) := by
        have := mul_le_mul_of_nonneg_right H.u1.le t0.le
        linarith [F.uU]
      exact le_of_mul_le_mul_left h2 u0
    have q2 := mul_le_mul_of_nonneg_left Uα (le_max_left 0 (1 - 15 * t / 8))
    linarith
  have q1 := mul_le_mul_of_nonneg_left ws (show 0 ≤ z + 1 / (2 * s + u) - P * gg by linarith)
  have q2 := mul_le_mul_of_nonneg_right j1 s0.le
  have e : 1 / (1 + s) * s = s / (1 + s) := by ring
  linear_combination step + q1 + q2 + Q1 + big + e

/-- The bound `m₁ d₀ ≤ .03` of the comparison `XL < Dm`. -/
theorem m1d0_le {m d M q A s α τ c : ℝ} (M0 : 0 ≤ M) (q0 : 0 < q) (τ0 : 0 ≤ τ) (s0 : 0 ≤ s) (hm : m ≤ M * s * τ)
    (hd : d ≤ max 0 (A - q * τ)) (d0 : 0 ≤ d) (sα : s ≤ α) (hc : α * A ^ 2 ≤ c) (fin : M * c ≤ 4 * q * (3 / 100)) : m * d ≤ 3 / 100 := by
  rcases le_or_gt (A - q * τ) 0 with h | h
  · rw [max_eq_left h] at hd
    rw [le_antisymm hd d0, mul_zero]; norm_num
  rw [max_eq_right h.le] at hd
  have h1 : m * d ≤ M * s * τ * (A - q * τ) := mul_le_mul hm hd d0 (mul_nonneg (mul_nonneg M0 s0) τ0)
  have h2 : 4 * q * (τ * (A - q * τ)) ≤ A ^ 2 := by
    have := sq_nonneg (A - 2 * q * τ)
    linear_combination this
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg M0 s0)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sα (sq_nonneg A)) M0
  have h5 := mul_le_mul_of_nonneg_left hc M0
  have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * q by linarith)
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * q by linarith)
  linear_combination h6 + h3 + h4 + h5 + fin

/-- The comparison `XL < Dm` at the largest `Ω`, for `8/25 ≤ t ≤ 1/2`. -/
theorem xl_dm_low {t s τ z : ℝ} (t3 : 8 / 25 ≤ t) (t5 : t ≤ 1 / 2) (s0 : 0 < s) (e1 : s + t ≤ 1) (τs : τ * (s + t) ≤ 1 - t)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    (z + 1 / (1 + s)) * (5 * t / 4) - z * (1 - t - s * τ) + max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) * (1 - t) < 7 / 8 := by
  have s1 : 0 < 1 + s := by linarith
  have j : 1 / (1 + s) ≤ 1 := (div_le_one s1).2 (by linarith)
  have sα : s ≤ 1 - t := by linarith
  have d1 : max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) ≤ 21 / 100 := by
    refine max_le (by norm_num) ?_
    nlinarith [mul_nonneg (sub_nonneg.2 t3) (sub_nonneg.2 t5)]
  have d0 : 0 ≤ max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) := le_max_left _ _
  have dα : max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) * (1 - t) ≤ 21 / 100 * (68 / 100) :=
    mul_le_mul d1 (by linarith) (by linarith) (by norm_num)
  by_cases c : 5 * t / 4 ≤ 1 - t - s * τ
  · have h1 := mul_nonneg z0 (sub_nonneg.2 c)
    have h2 := mul_le_mul_of_nonneg_right j (show 0 ≤ 5 * t / 4 by linarith)
    linear_combination h1 + h2 + dα + (5 / 4) * t5 + (893 / 10000 - 1 / 100 * 0) * (le_refl (1:ℝ))
  push Not at c
  have h1 := mul_le_mul_of_nonneg_right z1 (show 0 ≤ 5 * t / 4 - (1 - t - s * τ) by linarith)
  have st : 0 < s + t := by linarith
  have h2 : s * τ ≤ s * (1 - t) / (s + t) := by
    rw [le_div_iff₀ st]
    have := mul_le_mul_of_nonneg_left τs s0.le
    linear_combination this
  have F : s * (1 - t) / (s + t) - 5 * t * s / (4 * (1 + s)) ≤ 1 / 20 + 2 * (1 / 2 - t) := by
    have e : s * (1 - t) / (s + t) - 5 * t * s / (4 * (1 + s))
        = (4 * s * (1 - t) * (1 + s) - 5 * t * s * (s + t)) / (4 * (s + t) * (1 + s)) := by
      have c1 := st.ne'
      have c2 := s1.ne'
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have u1 := mul_nonneg (sub_nonneg.2 t3) (sub_nonneg.2 t5)
    have u2 := mul_nonneg s0.le (sub_nonneg.2 t5)
    have u3 := mul_nonneg (sq_nonneg s) (sub_nonneg.2 t5)
    have u4 := mul_nonneg s0.le u1
    nlinarith [sq_nonneg (s - 32 / 100), sq_nonneg (s - 1 / 2)]
  have eq : 1 / (1 + s) * (5 * t / 4) = 5 * t / 4 - 5 * t * s / (4 * (1 + s)) := by
    have := s1.ne'
    field_simp
    ring
  have fin : 1 / 20 + 3 / 2 * t + max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) * (1 - t) < 7 / 8 := by
    by_cases c4 : t ≤ 2 / 5
    · linarith
    push Not at c4
    have d2 : max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) ≤ 1 / 25 := by
      refine max_le (by norm_num) ?_
      nlinarith [mul_nonneg (sub_nonneg.2 c4.le) (sub_nonneg.2 t5)]
    have : max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) * (1 - t) ≤ 1 / 25 * (3 / 5) :=
      mul_le_mul d2 (by linarith) (by linarith) (by norm_num)
    linarith
  linear_combination h1 + h2 + F + fin + eq

/-- The comparison `XL < Dm` at the largest `Ω`, for `1/2 ≤ t`. The bound `B` is the value of the left side at the right end of the range. -/
theorem xl_dm_top {t s τ z v a b B : ℝ} (ta : a ≤ t) (tb : t ≤ b) (a5 : 1 / 2 ≤ a) (b1 : b ≤ 1) (τ0 : 0 ≤ τ) (v0 : 0 ≤ v) (v1 : v ≤ 13 / 20)
    (s0 : 0 < s) (e1 : s + t ≤ 1) (τs : τ * (s + t) ≤ 1 - t) (z1 : z ≤ 1)
    (hB : B ≤ 7 / 8 + (1 - b) - 2 * (1 - v) * b - (2 - v) * b ^ 2 * (1 - b)) (hs : (a < 3 / 5 ∧ 47 / 400 < B) ∨ (3 / 5 ≤ a ∧ 27 / 400 < B)) :
    0 < z * (1 - t - s * τ) + 7 / 8 - (z + 1 / (1 + s)) * (t * (1 + t * (1 - t))) + v * t * (2 + t * (1 - t)) - 27 / 400 := by
  have t5 : 1 / 2 ≤ t := a5.trans ta
  have t1 : t ≤ 1 := tb.trans b1
  have t0 : 0 < t := by linarith
  have s1 : 0 < 1 + s := by linarith
  have st : 0 < s + t := by linarith
  have tα : 0 ≤ t * (1 - t) := mul_nonneg t0.le (by linarith)
  have q : 5 / 8 ≤ t * (1 + t * (1 - t)) := by
    have := mul_nonneg (sub_nonneg.2 t5) (show 0 ≤ 1 + t / 2 - t ^ 2 by nlinarith)
    nlinarith
  have sτ : s * τ ≤ s * ((1 - t) / (s + t)) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ st).2 τs) s0.le
  have zc : 1 - t - s * τ - t * (1 + t * (1 - t)) ≤ 0 := by
    linarith [mul_nonneg s0.le τ0]
  have lhs : B ≤ 7 / 8 + (1 - t) - 2 * (1 - v) * t - (2 - v) * t ^ 2 * (1 - t) := by
    refine hB.trans ?_
    have q : 0 ≤ 1 + (b + t - b ^ 2 - b * t - t ^ 2) := by
      have b0 : 0 ≤ b := t0.le.trans tb
      have h1 := mul_nonneg b0 (sub_nonneg.2 b1)
      have h2 := mul_nonneg t0.le (sub_nonneg.2 t1)
      have h3 := mul_le_mul b1 t1 t0.le zero_le_one
      linear_combination h1 + h2 + h3
    have h4 := mul_nonneg (sub_nonneg.2 tb) (show 0 ≤ 1 + 2 * (1 - v) + (2 - v) * (b + t - b ^ 2 - b * t - t ^ 2) by
      have := mul_nonneg (show 0 ≤ 2 - v by linarith) q
      linarith)
    linear_combination h4
  have G : s * ((1 - t) / (s + t) - t * (1 + t * (1 - t)) / (1 + s)) < B - 27 / 400 := by
    rcases hs with ⟨_, hB1⟩ | ⟨h6, hB1⟩
    · have h1 : s * ((1 - t) / (s + t) - t * (1 + t * (1 - t)) / (1 + s)) ≤ s * ((1 / 2) / (s + 1 / 2) - (5 / 8) / (1 + s)) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) s0.le
        · exact div_le_div₀ (by norm_num) (by linarith) (by linarith) (by linarith)
        · exact div_le_div_of_nonneg_right q s1.le
      have h2 : s * ((1 / 2) / (s + 1 / 2) - (5 / 8) / (1 + s)) ≤ 1 / 20 := by
        have e : s * ((1 / 2) / (s + 1 / 2) - (5 / 8) / (1 + s)) = s * (3 / 16 - s / 8) / ((s + 1 / 2) * (1 + s)) := by
          have c1 : s + 1 / 2 ≠ 0 := by linarith
          have c2 := s1.ne'
          field_simp
          ring
        rw [e, div_le_iff₀ (mul_pos (by linarith) s1)]
        nlinarith [sq_nonneg (s - 1 / 3)]
      linarith
    · have t6 : 3 / 5 ≤ t := h6.trans ta
      have h1 : (1 - t) / (s + t) ≤ t * (1 + t * (1 - t)) / (1 + s) := by
        rw [div_le_div_iff₀ st s1]
        have h2 : (1 - t) * (1 + s) ≤ (1 - t) / t * (s + t) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ t0]
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 t1) s0.le) (show 0 ≤ 1 - t by linarith)
          nlinarith [mul_nonneg (mul_nonneg s0.le (sub_nonneg.2 t1)) (sub_nonneg.2 t1)]
        have h3 : (1 - t) / t ≤ t * (1 + t * (1 - t)) := by
          rw [div_le_iff₀ t0]
          have := mul_nonneg (sub_nonneg.2 t6) (show 0 ≤ 1 - t by linarith)
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 t6) t0.le) (sub_nonneg.2 t1)]
        exact h2.trans (mul_le_mul_of_nonneg_right h3 st.le)
      have h4 := mul_nonpos_of_nonneg_of_nonpos s0.le (sub_nonpos.2 h1)
      linarith
  have z := mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 (show 1 - t - s * τ - t * (1 + t * (1 - t)) ≤ 0 from zc))
  have vv := mul_nonneg (mul_nonneg v0 t0.le) tα
  have e : t * (1 + t * (1 - t)) / (1 + s) = 1 / (1 + s) * (t * (1 + t * (1 - t))) := by ring
  have e2 : s * (t * (1 + t * (1 - t)) / (1 + s)) = t * (1 + t * (1 - t)) - 1 / (1 + s) * (t * (1 + t * (1 - t))) := by
    have := s1.ne'
    field_simp
    ring
  have e3 : s * ((1 - t) / (s + t) - t * (1 + t * (1 - t)) / (1 + s)) = s * ((1 - t) / (s + t)) - s * (t * (1 + t * (1 - t)) / (1 + s)) := by ring
  linear_combination G + sτ + z + lhs + e2 + e3

theorem cube_le {t b c : ℝ} (t5 : 1 / 2 ≤ t) (tb : t ≤ b) (h : (1 - b) * (b - 1 / 2) ^ 2 ≤ c) (b7 : b ≤ 4 / 5 := by norm_num) :
    (1 - t) * (t - 1 / 2) ^ 2 ≤ c := by
  refine le_trans ?_ h
  have h1 : 0 ≤ (b - 1 / 2) + (t - 1 / 2) - ((b - 1 / 2) ^ 2 + (b - 1 / 2) * (t - 1 / 2) + (t - 1 / 2) ^ 2) * 2 := by
    have u := mul_nonneg (sub_nonneg.2 t5) (show 0 ≤ 4 / 5 - b by linarith)
    have v := mul_nonneg (sub_nonneg.2 t5) (show 0 ≤ 4 / 5 - t by linarith)
    have w := mul_nonneg (show 0 ≤ b - 1 / 2 by linarith) (show 0 ≤ 4 / 5 - b by linarith)
    nlinarith
  have := mul_nonneg (sub_nonneg.2 tb) h1
  nlinarith

theorem dm_range (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) {z L μ m : ℝ} (hz : z = (1 - 7 * ρ / 4) / u) (hμ : μ = 2 * lam / (1 + nn))
    (hL : L = 1 + 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t))) (um : u * m = L - (1 - 7 * ρ / 4)) :
    ∀ α0 r E M z0 : ℝ, α0 < 1 → 1 - t ≤ α0 → α0 ^ 2 ≤ r * (1 + α0) → r ≤ 1 / 4 → 0 ≤ E → α0 ≤ E * ((1 - α0) * (1 + (1 - α0) * (1 + α0))) → 0 ≤ M →
        63 / 20 * (1 + E * (1 + 2 * α0 / (1 - r))) ≤ M * (1 - r) → z0 * (1 - r) ≤ 1 - 7 * r / 4 → z0 ≤ 1 →
        1 - r ≤ u ∧ z0 ≤ z ∧ xx * μ ≤ E * t ∧ m ≤ M * s * τ := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have n0 := F.n0
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  obtain ⟨-, nt⟩ := n_lower H e1
  obtain ⟨ρα, -⟩ := rho_le H e1
  have eμ : xx * μ * (1 + nn) = u * lam := by
    have c : 1 + nn ≠ 0 := by linarith
    rw [hμ]; generalize 1 - 1 / b = l at c ⊢; field_simp
  intro α0' r' E M z0 α1 hα hr1 hr4 E0 hE M0 hM hz0 z01
  have α00 : 0 ≤ α0' := α0.trans hα
  have ρr : ρ ≤ r' := by
    have h2 : ρ * (1 + α0') ≤ α0' ^ 2 := by
      -- `α²/(1 + α)` is increasing
      have h3 : ρ * (1 + (1 - t)) * (1 + α0') ≤ α0' ^ 2 * (1 + (1 - t)) := by
        have h4 := mul_le_mul_of_nonneg_right ρα (show 0 ≤ 1 + α0' by linarith)
        have h5 := mul_nonneg (sub_nonneg.2 hα) (show 0 ≤ (1 - t) * α0' + (1 - t) + α0' by
          have := mul_nonneg α0 α00
          linarith)
        linear_combination h4 + h5
      exact le_of_mul_le_mul_right (show ρ * (1 + α0') * (1 + (1 - t)) ≤ α0' ^ 2 * (1 + (1 - t)) by linear_combination h3) (show 0 < 1 + (1 - t) by linarith)
    exact le_of_mul_le_mul_right (h2.trans hr1) (show 0 < 1 + α0' by linarith)
  have ur : 1 - r' ≤ u := by linarith
  have r0'' : 0 < 1 - r' := by linarith
  have Ee : xx * μ ≤ E * t := by
    have h2 : u * lam ≤ 1 - t := by
      have := (mul_le_mul_of_nonneg_left F.lU u0.le).trans F.uU
      linarith [H.u1]
    have h3 : E * ((1 - α0') * (1 + (1 - α0') * (1 + α0'))) ≤ E * (t * (1 + nn)) → u * lam ≤ E * t * (1 + nn) := fun h => by
      linarith
    have h5 : u * lam ≤ E * t * (1 + nn) := by
      have h6 : 0 ≤ 1 - α0' := by linarith
      refine h3 (mul_le_mul_of_nonneg_left ?_ E0)
      have h4 : 1 - α0' ≤ t := by linarith
      have h7 : (1 - α0') * (1 + α0') ≤ t * (2 - t) := by
        have := mul_nonneg (sub_nonneg.2 h4) (show 0 ≤ 2 - t - (1 - α0') by linarith [H.tu, H.u1])
        linear_combination this
      refine mul_le_mul h4 (by linarith) ?_ t0.le
      have := mul_nonneg h6 (show 0 ≤ 1 + α0' by linarith)
      linarith
    exact le_of_mul_le_mul_right (eμ.trans_le h5) (by linarith [F.n0])
  refine ⟨ur, ?_, Ee, ?_⟩
  · have h2 : z0 ≤ (1 - 7 * ρ / 4) / u := by
      rw [le_div_iff₀ u0]
      have h3 : 0 ≤ (7 / 4 - z0) * (r' - ρ) := mul_nonneg (by linarith) (sub_nonneg.2 ρr)
      linarith
    rwa [← hz] at h2
  · have h2 : μ * (s + xx) / t ≤ E * (1 + 2 * α0' / (1 - r')) := by
      have e : μ * (s + xx) / t = xx * μ / t * (1 + 2 * s / u) := by
        have := u0.ne'
        have := t0.ne'
        field_simp
        ring
      rw [e]
      refine mul_le_mul ((div_le_iff₀ t0).2 Ee) ?_ (add_nonneg zero_le_one (div_nonneg (by linarith) u0.le)) E0
      have h3 : 2 * s / u ≤ 2 * α0' / (1 - r') :=
        div_le_div₀ (by linarith) (by linarith) r0'' ur
      linarith
    have h3 : L - (1 - 7 * ρ / 4) = ρ * (63 / 20 * (1 + μ * (s + xx) / t)) := by rw [hL]; ring
    have h4 : 63 / 20 * (1 + μ * (s + xx) / t) ≤ M * u := by
      have := mul_le_mul_of_nonneg_left ur M0
      linarith
    have h5 : u * m ≤ u * (M * s * τ) := by
      rw [um, h3]
      have h6 := mul_le_mul H.ρs h4 (mul_nonneg (by norm_num) (add_nonneg zero_le_one (div_nonneg (mul_nonneg μ0 (by linarith)) t0.le))) (mul_nonneg s0.le τ0.le)
      linear_combination h6
    exact le_of_mul_le_mul_left h5 u0

set_option maxHeartbeats 800000 in
theorem dm_low (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (lev : lam * y ≤ t) (t5 : t ≤ 1 / 2)
    {z Q0 C Ω w L μ br r : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (P1 : z * (1 - t - s * τ) + (7 * (t * (2 - t)) / 8 - 1 + t) * U ≤ Q0) (hC : C = z + 1 / (2 * s + u)) (Ω0 : 0 ≤ Ω) (Ω2 : Ω ≤ 1 + τ * ρ)
    (w0 : 0 ≤ w) (eζ : ζ = 1 + w) (line : gg * w ≤ ((hh + t) * Ω - t * (hh - KK)) / hh) (hμ : μ = 2 * lam / (1 + nn))
    (hL : L = 1 + 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t))) (br0 : (xx + κ - t) * (ζ - U) ≤ br)
    (P0 : 0 < Q0) (hr : r = t * W - y * U - V) :
    0 < u * (7 * Ω / 8 + Q0 - C * (t * w)) + ((L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r)) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  have n0 := F.n0
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  have J0 : 0 ≤ 63 * ρ * (s + xx) / (20 * t) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have L1 : 1 ≤ L := by rw [hL]; linarith [mul_nonneg μ0 J0]
  have Lc : 1 - 7 * ρ / 4 ≤ L := by linarith
  have r0' : 0 ≤ r := hr ▸ H.r0
  have ζW : 0 ≤ ζ - W := sub_nonneg.2 F.Wζ
  have j0 : 0 < 1 / (2 * s + u) := one_div_pos.2 (by linarith)
  have j1 : 1 / (2 * s + u) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith [F.rs])
  have C0 : 0 ≤ C := by linarith
  have hK0 : 0 ≤ hh - KK := sub_nonneg.2 F.hK
  have g1 : 1 ≤ gg := by linarith [F.k0]
  have g0 : 0 < gg := by linarith
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  obtain ⟨O0, hO⟩ : ∃ O0, O0 = t * (hh - KK) / (hh + t) := ⟨_, rfl⟩
  have ht : 0 < hh + t := by linarith
  have O00 : 0 ≤ O0 := hO ▸ div_nonneg (mul_nonneg t0.le hK0) ht.le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun o => ((hh + t) * o - t * (hh - KK)) / (hh * gg) := ⟨_, rfl⟩
  have wℓ : w ≤ ℓ Ω := by
    have e : ℓ Ω = ((hh + t) * Ω - t * (hh - KK)) / hh / gg := by rw [hℓ]; simp only [div_div]
    rw [e, le_div_iff₀ g0, mul_comm]; exact line
  have ℓO0 : ℓ O0 = 0 := by
    have : (hh + t) * O0 - t * (hh - KK) = 0 := by
      rw [hO, mul_div_cancel₀ _ ht.ne', sub_self]
    simp only [hℓ, this, zero_div]
  have OΩ : O0 ≤ Ω := by
    have h2 : 0 ≤ ((hh + t) * Ω - t * (hh - KK)) / hh := (mul_nonneg g0.le w0).trans line
    rw [le_div_iff₀ h0, zero_mul] at h2
    rw [hO, div_le_iff₀ ht]; linarith
  obtain ⟨ρα, sτ⟩ := rho_le H e1
  have ℓO : ℓ (1 + τ * ρ) ≤ 1 + t * (1 - t) := by
    have c : 0 < hh * gg := mul_pos h0 g0
    simp only [hℓ]
    rw [div_le_iff₀ c]
    have h2 : 1 + τ * ρ - hh + KK ≤ (1 - t) + τ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 t0.le
    have h4 : t * ((1 - t) + τ) ≤ t * ((1 - t) + τ) * hh :=
      le_mul_of_one_le_right (mul_nonneg t0.le (by linarith)) h1
    have h5 : 2 * ρ ≤ 1 - t := by
      have := mul_nonneg α0 t0.le
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (1 - t) by linarith)
      linear_combination 2 * ρα + this
    have h6 : 1 + τ * ρ + t * ((1 - t) + τ) ≤ gg * (1 + t * (1 - t)) := by
      have h7 : ρ + t ≤ u * (1 + t * (1 - t)) := by
        have := mul_nonneg u0.le (mul_nonneg t0.le α0)
        linarith
      have := mul_le_mul_of_nonneg_left h7 τ0.le
      linear_combination this
    have h8 := mul_le_mul_of_nonneg_left h6 h0.le
    linear_combination h3 + h4 + h8
  have Uα : U ≤ 1 - t := by
    have h2 : u * U ≤ u * (1 - t) := by
      have := mul_le_mul_of_nonneg_right H.u1.le t0.le
      linarith [F.uU]
    exact le_of_mul_le_mul_left h2 u0
  have aff : ∀ A B lo hi o : ℝ, 0 < A + B * lo → 0 < A + B * hi → lo ≤ o → o ≤ hi → 0 < A + B * o := by
    intro A B lo hi o h2 h3 h4 h5
    rcases le_or_gt 0 B with c | c
    · linarith [mul_le_mul_of_nonneg_left h4 c]
    · linarith [mul_le_mul_of_nonpos_left h5 c.le]
  have j2 : 1 / (2 * s + u) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [F.rs]
  have eμ : xx * μ * (1 + nn) = u * lam := by
    have c : 1 + nn ≠ 0 := by linarith
    rw [hμ]; generalize 1 - 1 / b = l at c ⊢; field_simp
  have xμ0 : 0 ≤ xx * μ := mul_nonneg (by linarith) μ0
  have rest : 0 ≤ (L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r) := by
    have half : 1 / 2 ≤ xx + κ := by
      have h2 : ρ ≤ τ := H.ρs.trans (mul_le_of_le_one_left τ0.le (by linarith [H.t0]))
      have h3 := mul_le_mul_of_nonneg_left h2 u0.le
      have h4 := mul_nonneg F.r0.le (show 0 ≤ u - 1 / 2 by linarith [F.u6])
      linarith
    have brn : 0 ≤ br := (mul_nonneg (by linarith) (by linarith [F.ζ1, F.U1])).trans br0
    have Lr : 0 ≤ L * r := mul_nonneg (by linarith) r0'
    by_cases c : xx * μ ≤ t
    · have h2 : 0 ≤ (L * t - xx * μ) * (ζ - W) :=
        mul_nonneg (by linarith [le_mul_of_one_le_left t0.le L1]) ζW
      have h3 := mul_nonneg (sub_nonneg.2 Lc) brn
      linarith
    push Not at c
    have tn : t + t * nn < u * lam := by
      have := mul_pos (sub_pos.2 c) (show 0 < 1 + nn by linarith)
      linarith
    obtain ⟨t4, nK, σ1⟩ := fast H lev tn
    have e43 : xx * μ - t ≤ 4 * ρ / 3 := by
      have h2 : xx * μ - t ≤ u * lam - t := by
        have := mul_nonneg xμ0 n0.le
        linarith
      have h3 : (be - u) / nn * KK ≤ 4 * ρ / 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ n0]
        have h4 := mul_le_mul_of_nonneg_right (show be - u ≤ ρ by linarith [H.be1]) F.K0.le
        have h5 := mul_le_mul_of_nonneg_left nK F.r0.le
        linear_combination h4 + 4 / 3 * h5
      linarith
    have Lbig : 63 * ρ / 10 ≤ L - (1 - 7 * ρ / 4) := by
      have h2 : 63 * ρ / 20 ≤ μ * (63 * ρ * (s + xx) / (20 * t)) := by
        have e : μ * (63 * ρ * (s + xx) / (20 * t)) = 63 * ρ / 20 * (μ * (s + xx) / t) := by ring
        have h3 : 1 ≤ μ * (s + xx) / t := by
          rw [le_div_iff₀ t0]
          have := mul_nonneg μ0 s0.le
          linarith
        rw [e]
        exact le_mul_of_one_le_right (by linarith) h3
      rw [hL]; linarith
    have b4 : (ζ - W) / 4 ≤ br := by
      have h2 : 1 / 4 * (ζ - W) ≤ (xx + κ - t) * (ζ - U) :=
        mul_le_mul (by linarith) (by linarith [F.UW]) ζW (by linarith)
      linarith
    have h2 := mul_le_mul Lbig b4 (div_nonneg ζW (by norm_num)) (sub_nonneg.2 Lc)
    have h3 : -(4 * ρ / 3) * (ζ - W) ≤ (L * t - xx * μ) * (ζ - W) :=
      mul_le_mul_of_nonneg_right (by linarith [le_mul_of_one_le_left t0.le L1]) ζW
    have h4 := mul_nonneg F.r0.le ζW
    linarith
  have main0 : 0 < 7 * Ω / 8 + Q0 - C * (t * w) := by
    by_cases t3 : t ≤ 8 / 25
    · have h2 : w ≤ (1 + t) * Ω := by
        have h3 : ((hh + t) * Ω - t * (hh - KK)) / hh ≤ (1 + t) * Ω := by
          rw [div_le_iff₀ h0]
          have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg t0.le Ω0)
          have h5 := mul_nonneg t0.le hK0
          linear_combination h4 + h5
        exact (le_mul_of_one_le_left w0 g1).trans (line.trans h3)
      have h3 : C * (t * w) ≤ 2 * (8 / 25 * ((1 + 8 / 25) * Ω)) := by
        refine mul_le_mul (by linarith) (mul_le_mul t3 (h2.trans ?_) w0 (by norm_num)) (mul_nonneg t0.le w0) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) Ω0
      linarith
    push Not at t3
    have Ct : 0 ≤ C * t := mul_nonneg C0 t0.le
    have h2 := mul_le_mul_of_nonneg_left wℓ Ct
    have eℓ : ∀ o, 7 * o / 8 + Q0 - C * t * ℓ o
        = (Q0 + C * t * (t * (hh - KK)) / (hh * gg)) + (7 / 8 - C * t * (hh + t) / (hh * gg)) * o := by
      intro o; simp only [hℓ]; ring
    have f0 : 0 < 7 * O0 / 8 + Q0 - C * t * ℓ O0 := by
      rw [ℓO0]; linarith
    have f1 : 0 < 7 * (1 + τ * ρ) / 8 + Q0 - C * t * ℓ (1 + τ * ρ) := by
      have low := xl_dm_low (t := t) (s := s) (τ := τ) (z := z) t3.le t5 s0 e1 (F.τsim.trans (by linarith [H.u1])) z0 z1
      have h3 := mul_le_mul_of_nonneg_left ℓO Ct
      have h4 : t * (1 + t * (1 - t)) ≤ 5 * t / 4 := by
        have := mul_nonneg t0.le (sq_nonneg (t - 1 / 2))
        linear_combination this
      have h5 : C * (t * (1 + t * (1 - t))) ≤ (z + 1 / (1 + s)) * (5 * t / 4) :=
        mul_le_mul (by linarith) h4 (mul_nonneg t0.le (by linarith [mul_nonneg t0.le α0]))
          (add_nonneg z0 (one_div_nonneg.2 (by linarith)))
      have I : -max 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8) ≤ 7 * (t * (2 - t)) / 8 - 1 + t := by
        have := le_max_right 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8)
        linarith
      have h6 := mul_le_mul_of_nonneg_right I F.U0
      have h7 := mul_le_mul_of_nonneg_left Uα (le_max_left 0 (1 - 11 * t / 4 + 7 * t ^ 2 / 8))
      have h8 := mul_nonneg τ0.le F.r0.le
      linarith
    rw [eℓ] at f0 f1
    have := aff _ _ O0 (1 + τ * ρ) Ω f0 f1 OΩ Ω2
    rw [← eℓ] at this
    linarith
  have := mul_pos u0 (show 0 < 7 * Ω / 8 + Q0 - C * (t * w) by exact main0)
  linarith

set_option maxHeartbeats 800000 in
theorem dm_step (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (t5 : 1 / 2 < t)
    {z Q0 C Ω w L μ br r : ℝ} (z0 : 0 ≤ z)
    (P1 : z * (1 - t - s * τ) + (7 * (t * (2 - t)) / 8 - 1 + t) * U ≤ Q0) (hC : C = z + 1 / (2 * s + u)) (Ω2 : Ω ≤ 1 + τ * ρ)
    (w0 : 0 ≤ w) (eζ : ζ = 1 + w) (line : gg * w ≤ ((hh + t) * Ω - t * (hh - KK)) / hh) (hμ : μ = 2 * lam / (1 + nn))
    (hL : L = 1 + 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t))) (hbr : br = (xx + κ - t) * ζ + (y - xx) * U)
    (hr : r = t * W - y * U - V) (V1 : V ≤ (u + s) / gg * (1 + τ * ρ - Ω) - be * U)
    {d m O0 : ℝ} (hd : d = max 0 (t - xx - κ)) (hm : m = (L - (1 - 7 * ρ / 4)) / u) (hO : O0 = t * (hh - KK) / (hh + t)) :
    ∀ v : ℝ, 0 ≤ v → v ≤ 13 / 20 → v ≤ z → u * v * t ≤ L * t - xx * μ → m * d ≤ 3 / 100 →
    0 < z * ((1 - t) - s * τ) - v * ((1 - t) + s) + 5 * v * (s * τ) / 3 + 7 * O0 / 8 - m * d →
    0 < z * (1 - t - s * τ) + 7 / 8 - (z + 1 / (1 + s)) * (t * (1 + t * (1 - t))) + v * t * (2 + t * (1 - t)) - 27 / 400 →
    0 < u * (7 * Ω / 8 + Q0 - C * (t * w)) + ((L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r)) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  have n0 := F.n0
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  have J0 : 0 ≤ 63 * ρ * (s + xx) / (20 * t) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have L1 : 1 ≤ L := by rw [hL]; linarith [mul_nonneg μ0 J0]
  have Lc : 1 - 7 * ρ / 4 ≤ L := by linarith
  have r0' : 0 ≤ r := hr ▸ H.r0
  have ζW : 0 ≤ ζ - W := sub_nonneg.2 F.Wζ
  have j0 : 0 < 1 / (2 * s + u) := one_div_pos.2 (by linarith)
  have j1 : 1 / (2 * s + u) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith [F.rs])
  have C0 : 0 ≤ C := by linarith
  have hK0 : 0 ≤ hh - KK := sub_nonneg.2 F.hK
  have g1 : 1 ≤ gg := by linarith [F.k0]
  have g0 : 0 < gg := by linarith
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  have ht : 0 < hh + t := by linarith
  have O00 : 0 ≤ O0 := hO ▸ div_nonneg (mul_nonneg t0.le hK0) ht.le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun o => ((hh + t) * o - t * (hh - KK)) / (hh * gg) := ⟨_, rfl⟩
  have wℓ : w ≤ ℓ Ω := by
    have e : ℓ Ω = ((hh + t) * Ω - t * (hh - KK)) / hh / gg := by rw [hℓ]; simp only [div_div]
    rw [e, le_div_iff₀ g0, mul_comm]; exact line
  have ℓO0 : ℓ O0 = 0 := by
    have : (hh + t) * O0 - t * (hh - KK) = 0 := by
      rw [hO, mul_div_cancel₀ _ ht.ne', sub_self]
    simp only [hℓ, this, zero_div]
  have OΩ : O0 ≤ Ω := by
    have h2 : 0 ≤ ((hh + t) * Ω - t * (hh - KK)) / hh := (mul_nonneg g0.le w0).trans line
    rw [le_div_iff₀ h0, zero_mul] at h2
    rw [hO, div_le_iff₀ ht]; linarith
  obtain ⟨ρα, sτ⟩ := rho_le H e1
  have ℓO : ℓ (1 + τ * ρ) ≤ 1 + t * (1 - t) := by
    have c : 0 < hh * gg := mul_pos h0 g0
    simp only [hℓ]
    rw [div_le_iff₀ c]
    have h2 : 1 + τ * ρ - hh + KK ≤ (1 - t) + τ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 t0.le
    have h4 : t * ((1 - t) + τ) ≤ t * ((1 - t) + τ) * hh :=
      le_mul_of_one_le_right (mul_nonneg t0.le (by linarith)) h1
    have h5 : 2 * ρ ≤ 1 - t := by
      have := mul_nonneg α0 t0.le
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (1 - t) by linarith)
      linear_combination 2 * ρα + this
    have h6 : 1 + τ * ρ + t * ((1 - t) + τ) ≤ gg * (1 + t * (1 - t)) := by
      have h7 : ρ + t ≤ u * (1 + t * (1 - t)) := by
        have := mul_nonneg u0.le (mul_nonneg t0.le α0)
        linarith
      have := mul_le_mul_of_nonneg_left h7 τ0.le
      linear_combination this
    have h8 := mul_le_mul_of_nonneg_left h6 h0.le
    linear_combination h3 + h4 + h8
  have Uα : U ≤ 1 - t := by
    have h2 : u * U ≤ u * (1 - t) := by
      have := mul_le_mul_of_nonneg_right H.u1.le t0.le
      linarith [F.uU]
    exact le_of_mul_le_mul_left h2 u0
  have aff : ∀ A B lo hi o : ℝ, 0 < A + B * lo → 0 < A + B * hi → lo ≤ o → o ≤ hi → 0 < A + B * o := by
    intro A B lo hi o h2 h3 h4 h5
    rcases le_or_gt 0 B with c | c
    · linarith [mul_le_mul_of_nonneg_left h4 c]
    · linarith [mul_le_mul_of_nonpos_left h5 c.le]
  have j2 : 1 / (2 * s + u) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [F.rs]
  have eμ : xx * μ * (1 + nn) = u * lam := by
    have c : 1 + nn ≠ 0 := by linarith
    rw [hμ]; generalize 1 - 1 / b = l at c ⊢; field_simp
  have xμ0 : 0 ≤ xx * μ := mul_nonneg (by linarith) μ0
  have d0 : 0 ≤ d := hd ▸ le_max_left _ _
  have dge : t - xx - κ ≤ d := hd ▸ le_max_right _ _
  have um : u * m = L - (1 - 7 * ρ / 4) := by rw [hm]; exact mul_div_cancel₀ _ u0.ne'
  have m0 : 0 ≤ m := hm ▸ div_nonneg (sub_nonneg.2 Lc) u0.le
  have O1 : t * (t - κ) / (1 + t) ≤ O0 := by
    rw [hO, div_le_div_iff₀ (by linarith) ht]
    have h2 := mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 h1)) (show 0 ≤ t + KK by linarith [F.K0])
    linear_combination h2
  have u56 : 5 / 6 ≤ u := by
    have h2 := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 / 2 by linarith) α0
    have h3 := mul_le_mul_of_nonneg_left (show 1 + (1 - t) ≤ 3 / 2 by linarith) F.r0.le
    by_contra! c
    have h4 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + (1 - t) by linarith) F.r0.le
    have h5 : ρ * 3 ≤ 1 - t := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (1 - t) by linarith)
      have := mul_nonneg α0 (show 0 ≤ 1 - 2 * (1 - t) by linarith)
      linear_combination 3 * ρα + this
    linarith
  have big : d ≠ 0 → 5 / 36 ≤ O0 := by
    intro c
    have c' : xx + κ < t := by
      by_contra! c'
      exact c (hd.trans (max_eq_left (by linarith)))
    refine le_trans ?_ O1
    rw [le_div_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (show 5 / 12 ≤ t - κ by linarith) t0.le
    linarith
  intro v v0 v1 vz ev md E17 E18
  have brd : -(d * (1 + w)) ≤ br := by
    have h2 : 0 ≤ (y - xx) * U := mul_nonneg (by linarith [F.ty, H.u1]) F.U0
    have h3 := mul_le_mul_of_nonneg_right (show -d ≤ xx + κ - t by linarith) (show 0 ≤ ζ by linarith [F.ζ1])
    rw [hbr, ← eζ]; linarith
  have uvL : u * v ≤ L := by
    have : u * v * t ≤ L * t := by linarith
    exact le_of_mul_le_mul_right this t0
  have S1 : t * ζ - (u + s) / gg * (1 + τ * ρ - Ω) ≤ t * (ζ - W) + r := by
    have h2 := mul_le_mul_of_nonneg_right (show y ≤ be by linarith [H.yu, H.ube]) F.U0
    rw [hr]; linarith
  have rest : u * (v * (t * (1 + w) - (u + s) / gg * (1 + τ * ρ - Ω)) - m * d * (1 + w))
      ≤ (L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r) := by
    have h2 := mul_le_mul_of_nonneg_left brd (sub_nonneg.2 Lc)
    have h3 := mul_le_mul_of_nonneg_right ev ζW
    have h4 := mul_le_mul_of_nonneg_right uvL r0'
    have h5 := mul_le_mul_of_nonneg_left S1 (mul_nonneg u0.le v0)
    rw [eζ] at h5 h3 ⊢
    rw [← um] at h2 ⊢
    linear_combination h2 + h3 + h4 + h5
  have main1 : 0 < 7 * Ω / 8 + Q0 - C * (t * w) + (v * (t * (1 + w) - (u + s) / gg * (1 + τ * ρ - Ω)) - m * d * (1 + w)) := by
    obtain ⟨b0, hb0⟩ : ∃ b0, b0 = (u + s) / gg := ⟨_, rfl⟩
    have b00 : 0 ≤ b0 := hb0 ▸ div_nonneg (by linarith) g0.le
    have bO : b0 * (1 + τ * ρ) ≤ 1 + s - 5 / 3 * (s * τ) := by
      have α5 : 1 - t ≤ 1 / 2 := by linarith
      have r6 : ρ ≤ 1 / 6 := by linarith
      have h2 : τ * (1 + s) ≤ 1 := by
        have h3 : (1 - t) * (1 + s) ≤ s + t := by
          have := mul_nonneg s0.le t0.le
          linarith
        have h4 := mul_le_mul_of_nonneg_right (F.τsim.trans (show u - t ≤ 1 - t by linarith [H.u1])) (show 0 ≤ 1 + s by linarith)
        exact le_of_mul_le_mul_right (show τ * (1 + s) * (s + t) ≤ 1 * (s + t) by linear_combination h4 + h3) (show 0 < s + t by linarith)
      have h5 : 2 * s * (1 + τ) ≤ 1 + s := by
        have h6 : s ≤ 1 - t := by linarith
        have h7 := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 / 2 by linarith) α0
        linarith
      have h8 : (u + s) * (1 + τ * ρ) ≤ gg * (1 + s) - 5 / 6 * (τ * (1 + s)) := by
        have h9 := mul_le_mul_of_nonneg_left r6 (show 0 ≤ τ * (1 + s) by exact mul_nonneg τ0.le (by linarith))
        have h10 : u + s ≤ 1 + s := by linarith [H.u1]
        have h11 := mul_le_mul_of_nonneg_right h10 (mul_nonneg τ0.le F.r0.le)
        have h12 := mul_nonneg F.r0.le (sub_nonneg.2 h2)
        linear_combination h9 + h11 + h12
      have h13 : gg ≤ 1 + τ := by linarith [mul_le_mul_of_nonneg_right H.u1.le τ0.le]
      have h14 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 5 / 6 * τ by linarith)
      have h15 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ 5 / 3 * (s * τ) by linarith [mul_nonneg s0.le τ0.le])
      have e : b0 * (1 + τ * ρ) = (u + s) * (1 + τ * ρ) / gg := by rw [hb0]; ring
      rw [e, div_le_iff₀ g0]
      linear_combination h8 + h14 + h15
    rw [← hb0]
    have coef : v * t - C * t - m * d ≤ 0 := by
      have h2 := mul_le_mul_of_nonneg_right (show v ≤ C by linarith) t0.le
      have h3 := mul_nonneg m0 d0
      linarith
    have h2 := mul_le_mul_of_nonpos_left wℓ coef
    have eℓ : ∀ o, 7 * o / 8 + Q0 + (v * t - C * t - m * d) * ℓ o + v * t - v * (b0 * (1 + τ * ρ - o)) - m * d
        = (Q0 - (v * t - C * t - m * d) * (t * (hh - KK)) / (hh * gg) + v * t - v * b0 * (1 + τ * ρ) - m * d)
          + (7 / 8 + (v * t - C * t - m * d) * (hh + t) / (hh * gg) + v * b0) * o := by
      intro o; simp only [hℓ]; ring
    have I : 0 ≤ 7 * (t * (2 - t)) / 8 - 1 + t := by
      have h3 := mul_nonneg (show 0 ≤ t - 1 / 2 by linarith) (show 0 ≤ 3 / 2 - t by linarith [H.tu, H.u1])
      linarith
    have Q1 : z * (1 - t - s * τ) ≤ Q0 := by
      have := mul_nonneg I F.U0
      linarith
    have f0 : 0 < 7 * O0 / 8 + Q0 + (v * t - C * t - m * d) * ℓ O0 + v * t - v * (b0 * (1 + τ * ρ - O0)) - m * d := by
      rw [ℓO0]
      have h3 := mul_le_mul_of_nonneg_left bO v0
      have h4 := mul_nonneg v0 (mul_nonneg b00 O00)
      linear_combination E17 + Q1 + h3 + h4
    have f1 : 0 < 7 * (1 + τ * ρ) / 8 + Q0 + (v * t - C * t - m * d) * ℓ (1 + τ * ρ) + v * t - v * (b0 * (1 + τ * ρ - (1 + τ * ρ))) - m * d := by
      have h3 := mul_le_mul_of_nonpos_left ℓO coef
      have h4 : C * (t * (1 + t * (1 - t))) ≤ (z + 1 / (1 + s)) * (t * (1 + t * (1 - t))) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg t0.le (by linarith [mul_nonneg t0.le α0]))
      have h5 : m * d * (2 + t * (1 - t)) ≤ 3 / 100 * (9 / 4) :=
        mul_le_mul md (by linarith [sq_nonneg (t - 1 / 2)]) (by linarith [mul_nonneg t0.le α0]) (by norm_num)
      have h6 := mul_nonneg τ0.le F.r0.le
      rw [sub_self, mul_zero, mul_zero, sub_zero]
      linear_combination E18 + Q1 + h3 + h4 + h5 + 7 / 8 * h6
    rw [eℓ] at f0 f1
    have := aff _ _ O0 (1 + τ * ρ) Ω f0 f1 OΩ Ω2
    rw [← eℓ] at this
    linarith
  have := mul_pos u0 main1
  linarith
-- the four ranges

set_option maxHeartbeats 3000000 in
theorem dm_high (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (t5 : 1 / 2 < t)
    {z Q0 C Ω w L μ br r : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (hz : z = (1 - 7 * ρ / 4) / u)
    (P1 : z * (1 - t - s * τ) + (7 * (t * (2 - t)) / 8 - 1 + t) * U ≤ Q0) (hC : C = z + 1 / (2 * s + u)) (Ω2 : Ω ≤ 1 + τ * ρ)
    (w0 : 0 ≤ w) (eζ : ζ = 1 + w) (line : gg * w ≤ ((hh + t) * Ω - t * (hh - KK)) / hh) (hμ : μ = 2 * lam / (1 + nn))
    (hL : L = 1 + 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t))) (hbr : br = (xx + κ - t) * ζ + (y - xx) * U)
    (hr : r = t * W - y * U - V) (V1 : V ≤ (u + s) / gg * (1 + τ * ρ - Ω) - be * U) :
    0 < u * (7 * Ω / 8 + Q0 - C * (t * w)) + ((L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r)) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  have n0 := F.n0
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  have J0 : 0 ≤ 63 * ρ * (s + xx) / (20 * t) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have L1 : 1 ≤ L := by rw [hL]; linarith [mul_nonneg μ0 J0]
  have Lc : 1 - 7 * ρ / 4 ≤ L := by linarith
  have r0' : 0 ≤ r := hr ▸ H.r0
  have ζW : 0 ≤ ζ - W := sub_nonneg.2 F.Wζ
  have j0 : 0 < 1 / (2 * s + u) := one_div_pos.2 (by linarith)
  have j1 : 1 / (2 * s + u) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith [F.rs])
  have C0 : 0 ≤ C := by linarith
  have hK0 : 0 ≤ hh - KK := sub_nonneg.2 F.hK
  have g1 : 1 ≤ gg := by linarith [F.k0]
  have g0 : 0 < gg := by linarith
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  obtain ⟨O0, hO⟩ : ∃ O0, O0 = t * (hh - KK) / (hh + t) := ⟨_, rfl⟩
  have ht : 0 < hh + t := by linarith
  have O00 : 0 ≤ O0 := hO ▸ div_nonneg (mul_nonneg t0.le hK0) ht.le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun o => ((hh + t) * o - t * (hh - KK)) / (hh * gg) := ⟨_, rfl⟩
  have wℓ : w ≤ ℓ Ω := by
    have e : ℓ Ω = ((hh + t) * Ω - t * (hh - KK)) / hh / gg := by rw [hℓ]; simp only [div_div]
    rw [e, le_div_iff₀ g0, mul_comm]; exact line
  have ℓO0 : ℓ O0 = 0 := by
    have : (hh + t) * O0 - t * (hh - KK) = 0 := by
      rw [hO, mul_div_cancel₀ _ ht.ne', sub_self]
    simp only [hℓ, this, zero_div]
  have OΩ : O0 ≤ Ω := by
    have h2 : 0 ≤ ((hh + t) * Ω - t * (hh - KK)) / hh := (mul_nonneg g0.le w0).trans line
    rw [le_div_iff₀ h0, zero_mul] at h2
    rw [hO, div_le_iff₀ ht]; linarith
  obtain ⟨ρα, sτ⟩ := rho_le H e1
  have ℓO : ℓ (1 + τ * ρ) ≤ 1 + t * (1 - t) := by
    have c : 0 < hh * gg := mul_pos h0 g0
    simp only [hℓ]
    rw [div_le_iff₀ c]
    have h2 : 1 + τ * ρ - hh + KK ≤ (1 - t) + τ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 t0.le
    have h4 : t * ((1 - t) + τ) ≤ t * ((1 - t) + τ) * hh :=
      le_mul_of_one_le_right (mul_nonneg t0.le (by linarith)) h1
    have h5 : 2 * ρ ≤ 1 - t := by
      have := mul_nonneg α0 t0.le
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (1 - t) by linarith)
      linear_combination 2 * ρα + this
    have h6 : 1 + τ * ρ + t * ((1 - t) + τ) ≤ gg * (1 + t * (1 - t)) := by
      have h7 : ρ + t ≤ u * (1 + t * (1 - t)) := by
        have := mul_nonneg u0.le (mul_nonneg t0.le α0)
        linarith
      have := mul_le_mul_of_nonneg_left h7 τ0.le
      linear_combination this
    have h8 := mul_le_mul_of_nonneg_left h6 h0.le
    linear_combination h3 + h4 + h8
  have Uα : U ≤ 1 - t := by
    have h2 : u * U ≤ u * (1 - t) := by
      have := mul_le_mul_of_nonneg_right H.u1.le t0.le
      linarith [F.uU]
    exact le_of_mul_le_mul_left h2 u0
  have aff : ∀ A B lo hi o : ℝ, 0 < A + B * lo → 0 < A + B * hi → lo ≤ o → o ≤ hi → 0 < A + B * o := by
    intro A B lo hi o h2 h3 h4 h5
    rcases le_or_gt 0 B with c | c
    · linarith [mul_le_mul_of_nonneg_left h4 c]
    · linarith [mul_le_mul_of_nonpos_left h5 c.le]
  have j2 : 1 / (2 * s + u) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [F.rs]
  have eμ : xx * μ * (1 + nn) = u * lam := by
    have c : 1 + nn ≠ 0 := by linarith
    rw [hμ]; generalize 1 - 1 / b = l at c ⊢; field_simp
  have xμ0 : 0 ≤ xx * μ := mul_nonneg (by linarith) μ0
  obtain ⟨d, hd⟩ : ∃ d, d = max 0 (t - xx - κ) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ le_max_left _ _
  have dge : t - xx - κ ≤ d := hd ▸ le_max_right _ _
  obtain ⟨m, hm⟩ : ∃ m, m = (L - (1 - 7 * ρ / 4)) / u := ⟨_, rfl⟩
  have um : u * m = L - (1 - 7 * ρ / 4) := by rw [hm]; exact mul_div_cancel₀ _ u0.ne'
  have m0 : 0 ≤ m := hm ▸ div_nonneg (sub_nonneg.2 Lc) u0.le
  have O1 : t * (t - κ) / (1 + t) ≤ O0 := by
    rw [hO, div_le_div_iff₀ (by linarith) ht]
    have h2 := mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 h1)) (show 0 ≤ t + KK by linarith [F.K0])
    linear_combination h2
  have u56 : 5 / 6 ≤ u := by
    have h2 := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 / 2 by linarith) α0
    have h3 := mul_le_mul_of_nonneg_left (show 1 + (1 - t) ≤ 3 / 2 by linarith) F.r0.le
    by_contra! c
    have h4 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + (1 - t) by linarith) F.r0.le
    have h5 : ρ * 3 ≤ 1 - t := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (1 - t) by linarith)
      have := mul_nonneg α0 (show 0 ≤ 1 - 2 * (1 - t) by linarith)
      linear_combination 3 * ρα + this
    linarith
  have big : d ≠ 0 → 5 / 36 ≤ O0 := by
    intro c
    have c' : xx + κ < t := by
      by_contra! c'
      exact c (hd.trans (max_eq_left (by linarith)))
    refine le_trans ?_ O1
    rw [le_div_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (show 5 / 12 ≤ t - κ by linarith) t0.le
    linarith
  have range := dm_range H e1 hz hμ hL um
  have dmax : ∀ q : ℝ, q ≤ u - s / 2 → d ≤ max 0 ((t - 1 / 2) - q * τ) := by
    intro q hq
    rw [hd]
    refine max_le_max le_rfl ?_
    have h2 := mul_le_mul_of_nonneg_right hq τ0.le
    have h3 := H.ρs
    linarith
  have ev : ∀ v E : ℝ, 0 ≤ v → v ≤ 1 - E → xx * μ ≤ E * t → u * v * t ≤ L * t - xx * μ := by
    intro v E v0 hv hE
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left v0 H.u1.le) t0.le
    have h3 := mul_le_mul_of_nonneg_right hv t0.le
    have h4 := le_mul_of_one_le_left t0.le L1
    linarith
  have md : ∀ M q c : ℝ, 0 ≤ M → 0 < q → m ≤ M * s * τ → q ≤ u - s / 2 → (1 - t) * (t - 1 / 2) ^ 2 ≤ c → M * c ≤ 4 * q * (3 / 100) → m * d ≤ 3 / 100 :=
    fun M q c M0 q0 hm hq hc fin => m1d0_le M0 q0 τ0.le s0.le hm (dmax q hq) d0 (by linarith) hc fin
  have t1 : t ≤ 1 := by linarith [H.tu, H.u1]
  have E17a : ∀ v z0 α1 : ℝ, 0 ≤ v → z0 ≤ z → 1 - t ≤ α1 → 5 * v / 3 ≤ z0 → 0 < z0 * (1 - α1) - 2 * v + 5 * v * α1 / 3 → t < 1 → m * d ≤ 3 / 100 →
      0 < z * ((1 - t) - s * τ) - v * ((1 - t) + s) + 5 * v * (s * τ) / 3 + 7 * O0 / 8 - m * d := by
    intro v z0 α1 v0 hz0 hα hv pos t1' hmd
    have O7 : 0 ≤ 7 * O0 / 8 - m * d := by
      by_cases c : d = 0
      · rw [c, mul_zero]; linarith
      · linarith [big c]
    have αp : 0 < 1 - t := by linarith
    have h2 : 0 < (1 - t) * (z * (1 - (1 - t)) - 2 * v + 5 * v * (1 - t) / 3) := by
      refine mul_pos αp ?_
      have h3 := mul_le_mul_of_nonneg_right hz0 t0.le
      have h4 := mul_nonneg (sub_nonneg.2 hα) (show 0 ≤ z0 - 5 * v / 3 by linarith)
      linarith
    have h5 := mul_le_mul_of_nonneg_left sτ (show 0 ≤ z - 5 * v / 3 by linarith)
    have h6 := mul_le_mul_of_nonneg_left (show s ≤ 1 - t by linarith) v0
    linear_combination h2 + h5 + h6 + O7
  have E17b : ∀ v z0 : ℝ, 0 ≤ v → z0 ≤ z → 7 / 10 ≤ t → m * d ≤ 3 / 100 → -(33 / 500) ≤ (z0 - 2 * v) * (1 - t) + (5 * v / 3 - z0) * (s * τ) →
      0 < z * ((1 - t) - s * τ) - v * ((1 - t) + s) + 5 * v * (s * τ) / 3 + 7 * O0 / 8 - m * d := by
    intro v z0 v0 hz0 t7 hmd pos
    have O7 : 33 / 500 < 7 * O0 / 8 - m * d := by
      have O11 : 11 / 100 ≤ O0 := by
        by_cases c : d = 0
        · have h2 : t - κ ≥ t - (1 - t) / t := by
            have h3 : κ ≤ τ := mul_le_of_le_one_left τ0.le H.u1.le
            have h4 : τ ≤ (1 - t) / t := by
              rw [le_div_iff₀ t0]
              have := mul_nonneg τ0.le s0.le
              have := F.τsim
              linarith [H.u1]
            linarith
          refine le_trans ?_ O1
          rw [le_div_iff₀ (by linarith)]
          have h5 := mul_le_mul_of_nonneg_left h2 t0.le
          have h6 : t * (t - (1 - t) / t) = t ^ 2 - (1 - t) := by
            have := t0.ne'
            field_simp
          have h7 := mul_le_mul t7 t7 (by norm_num) t0.le
          linarith
        · linarith [big c]
      by_cases c : d = 0
      · rw [c, mul_zero]; linarith
      · linarith [big c]
    have h2 := mul_le_mul_of_nonneg_right hz0 (show 0 ≤ (1 - t) - s * τ by
      have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith) α0
      linarith)
    have h6 := mul_le_mul_of_nonneg_left (show s ≤ 1 - t by linarith) v0
    linear_combination h2 + h6 + O7 + pos
  have top : ∀ a b' v B : ℝ, a ≤ t → t ≤ b' → 1 / 2 ≤ a → b' ≤ 1 → 0 ≤ v → v ≤ 13 / 20 →
      B ≤ 7 / 8 + (1 - b') - 2 * (1 - v) * b' - (2 - v) * b' ^ 2 * (1 - b') → (a < 3 / 5 ∧ 47 / 400 < B) ∨ (3 / 5 ≤ a ∧ 27 / 400 < B) →
      0 < z * (1 - t - s * τ) + 7 / 8 - (z + 1 / (1 + s)) * (t * (1 + t * (1 - t))) + v * t * (2 + t * (1 - t)) - 27 / 400 :=
    fun a b' v B h2 h3 h4 h5 h6 h7 h8 h9 => xl_dm_top h2 h3 h4 h5 τ0.le h6 h7 s0 e1 (F.τsim.trans (by linarith [H.u1])) z1 h8 h9
  have t1' : t < 1 := H.tu.trans H.u1
  by_cases c6 : t ≤ 3 / 5
  · obtain ⟨u6, z6, e6, m6⟩ := range (1 / 2) (1 / 6) (4 / 7) (86 / 10) (85 / 100) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q : (58:ℝ) / 100 ≤ u - s / 2 := by linarith
    have md6 := md (86 / 10) (58 / 100) (4 / 1000) (by norm_num) (by norm_num) m6 q
      (cube_le (b := 3 / 5) (by linarith) c6 (by norm_num)) (by norm_num)
    refine dm_step H e1 t5 z0 P1 hC Ω2 w0 eζ line hμ hL hbr hr V1 hd hm hO (28 / 100) (by norm_num) (by norm_num) (by linarith) (ev _ _ (by norm_num) (by norm_num) e6) md6
      (E17a _ (85 / 100) (1 / 2) (by norm_num) z6 (by linarith) (by norm_num) (by norm_num) t1' md6)
      (top (1 / 2) (3 / 5) _ (16 / 100) t5.le c6 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩))
  push Not at c6
  by_cases c7 : t ≤ 7 / 10
  · obtain ⟨u6, z6, e6, m6⟩ := range (2 / 5) (4 / 35) (3624 / 10000) (61 / 10) (9 / 10) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q : (68:ℝ) / 100 ≤ u - s / 2 := by linarith
    have md6 := md (61 / 10) (68 / 100) (12 / 1000) (by norm_num) (by norm_num) m6 q
      (cube_le (b := 7 / 10) (by linarith) c7 (by norm_num)) (by norm_num)
    refine dm_step H e1 t5 z0 P1 hC Ω2 w0 eζ line hμ hL hbr hr V1 hd hm hO (39 / 100) (by norm_num) (by norm_num) (by linarith) (ev _ _ (by norm_num) (by norm_num) e6) md6
      (E17a _ (9 / 10) (2 / 5) (by norm_num) z6 (by linarith) (by norm_num) (by norm_num) t1' md6)
      (top (3 / 5) (7 / 10) _ (8 / 100) c6.le c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩))
  push Not at c7
  by_cases c8 : t ≤ 4 / 5
  · obtain ⟨u6, z6, e6, m6⟩ := range (3 / 10) (9 / 130) (2244 / 10000) (49 / 10) (94 / 100) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q : (78:ℝ) / 100 ≤ u - s / 2 := by linarith
    have md6 := md (49 / 10) (78 / 100) (18 / 1000) (by norm_num) (by norm_num) m6 q
      (cube_le (b := 4 / 5) (by linarith) c8 (by norm_num)) (by norm_num)
    have sτ9 : s * τ ≤ 9 / 100 := by
      have := mul_le_mul (show 1 - t ≤ 3 / 10 by linarith) (show 1 - t ≤ 3 / 10 by linarith) α0 (by norm_num)
      linarith
    refine dm_step H e1 t5 z0 P1 hC Ω2 w0 eζ line hμ hL hbr hr V1 hd hm hO (52 / 100) (by norm_num) (by norm_num) (by linarith) (ev _ _ (by norm_num) (by norm_num) e6) md6
      (E17b _ (94 / 100) (by norm_num) z6 c7.le md6 (by linarith))
      (top (7 / 10) (4 / 5) _ (11 / 100) c7.le c8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩))
  push Not at c8
  obtain ⟨u6, z6, e6, m6⟩ := range (1 / 5) (1 / 30) (1276 / 10000) 4 (97 / 100) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q : (86:ℝ) / 100 ≤ u - s / 2 := by linarith
  have md6 := md 4 (86 / 100) (1 / 54) (by norm_num) (by norm_num) m6 q (by
    have h2 := mul_nonneg (sq_nonneg (1 - t - 1 / 6)) (show 0 ≤ 2 / 3 - (1 - t) by linarith)
    linear_combination h2) (by norm_num)
  refine dm_step H e1 t5 z0 P1 hC Ω2 w0 eζ line hμ hL hbr hr V1 hd hm hO (65 / 100) (by norm_num) (by norm_num) (by linarith) (ev _ _ (by norm_num) (by norm_num) e6) md6
    (E17b _ (97 / 100) (by norm_num) z6 (by linarith) md6 (by linarith [mul_nonneg s0.le τ0.le]))
    (top (4 / 5) 1 _ (17 / 100) c8.le t1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩))

set_option maxHeartbeats 800000 in
theorem xl_dm (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (lev : lam * y ≤ t)
    (row13 : nn * V + be * (nn * U) ≤ (u + s) * (τ * δ - (QQ - KK) + τ * ρ - (1 + τ) * (1 - be))) :
    0 < 7 * ρ / 4 * xx * p + (1 - 7 * ρ / 4) * (gg - nn * U) - xx * U - (1 - 7 * ρ / 4) * (xx * U + V)
      - t * (xx / (s + xx)) * (ζ - 1)
      + (1 + 7 * ρ / 5 + 2 * lam / (1 + nn) * (63 * ρ * (s + xx) / (20 * t)) - (1 - 7 * ρ / 4)) * (fL - fM)
      - xx * (2 * lam / (1 + nn)) * (ζ - W) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  have n0 := F.n0
  obtain ⟨-, nt⟩ := n_lower H e1
  obtain ⟨P0, P1⟩ := P0_bounds H e1
  obtain ⟨z2, z1, -⟩ := z_bounds H
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - 7 * ρ / 4) / u := ⟨_, rfl⟩
  have zu : z * u = 1 - 7 * ρ / 4 := by rw [hz]; exact div_mul_cancel₀ _ u0.ne'
  rw [← hz] at P0 P1 z2 z1
  have z0 : 0 ≤ z := by linarith
  obtain ⟨Q0, hQ⟩ : ∃ Q0, Q0 = z * (1 - t - s * τ) + (7 * nn / 8 - (1 + (1 - 7 * ρ / 4)) / 2 + z * y) * U := ⟨_, rfl⟩
  rw [← hQ] at P0 P1
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = QQ - KK := ⟨_, rfl⟩
  have Ω0 : 0 ≤ Ω := by rw [hΩ]; exact sub_nonneg.2 F.Ω0
  obtain ⟨w, hw⟩ : ∃ w, w = ζ - 1 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; linarith [F.ζ1]
  have eζ : ζ = 1 + w := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * lam / (1 + nn) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := hμ ▸ div_nonneg (mul_nonneg two_pos.le F.l0) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + 7 * ρ / 5 + μ * (63 * ρ * (s + xx) / (20 * t)) := ⟨_, rfl⟩
  have J0 : 0 ≤ 63 * ρ * (s + xx) / (20 * t) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have L1 : 1 ≤ L := by rw [hL]; linarith [mul_nonneg μ0 J0]
  have Lc : 1 - 7 * ρ / 4 ≤ L := by linarith
  rw [← hμ, ← hL]
  obtain ⟨br, hbr⟩ : ∃ br, br = (xx + κ - t) * ζ + (y - xx) * U := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = t * W - y * U - V := ⟨_, rfl⟩
  have r0' : 0 ≤ r := hr ▸ H.r0
  have ζW : 0 ≤ ζ - W := sub_nonneg.2 F.Wζ
  have j : xx / (s + xx) = u * (1 / (2 * s + u)) := by
    have c1 : s + u / 2 ≠ 0 := by linarith
    have c2 : 2 * s + u ≠ 0 := by linarith
    field_simp
  obtain ⟨C, hC⟩ : ∃ C, C = z + 1 / (2 * s + u) := ⟨_, rfl⟩
  have j0 : 0 < 1 / (2 * s + u) := one_div_pos.2 (by linarith)
  have j1 : 1 / (2 * s + u) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith [F.rs])
  have C0 : 0 ≤ C := by linarith
  -- the margin
  have main : u * (7 * Ω / 8 + Q0 - C * (t * w)) + (L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r)
      ≤ 7 * ρ / 4 * xx * p + (1 - 7 * ρ / 4) * (gg - nn * U) - xx * U - (1 - 7 * ρ / 4) * (xx * U + V)
        - t * (xx / (s + xx)) * (ζ - 1) + (L - (1 - 7 * ρ / 4)) * (fL - fM) - xx * μ * (ζ - W) := by
    have g1 : 1 - s * τ ≤ gg - nn * U := by linarith [H.N]
    have c0 : 0 ≤ 1 - 7 * ρ / 4 := by linarith [F.r382]
    have q1 := mul_le_mul_of_nonneg_left F.ΩP (show 0 ≤ 7 * u / 8 by linarith)
    have q2 := mul_le_mul_of_nonneg_left g1 c0
    have q3 : br + t * (ζ - W) + r ≤ fL - fM := by
      have := fL_ge H
      rw [hbr, hr]
      linear_combination this
    have q4 := mul_le_mul_of_nonneg_left q3 (sub_nonneg.2 Lc)
    have i : u * (7 * Ω / 8 + Q0 - C * (t * w))
        = 7 * u / 8 * (Ω + nn * U) + (1 - 7 * ρ / 4) * (1 - s * τ) - xx * U - (1 - 7 * ρ / 4) * (xx * U + V)
          - t * (u * (1 / (2 * s + u))) * w - (1 - 7 * ρ / 4) * (t * (ζ - W) + r) := by
      have eV : V = t * W - y * U - r := by linear_combination hr
      have eW : W = 1 + w - (ζ - W) := by linear_combination (-1 : ℝ) * hw
      generalize ζ - W = D at eW ⊢
      rw [hQ, hC, eV, eW, ← zu]; ring
    have ew : u * (z * (t * w)) = (1 - 7 * ρ / 4) * (t * w) := by rw [← zu]; ring
    rw [j, ← hw, i, hΩ]
    linear_combination q1 + q2 + q4
  refine lt_of_lt_of_le ?_ main
  have key : 0 < u * (7 * Ω / 8 + Q0 - C * (t * w)) + ((L - (1 - 7 * ρ / 4)) * br + ((L * t - xx * μ) * (ζ - W) + L * r)) := by
    have line : gg * w ≤ ((hh + t) * Ω - t * (hh - KK)) / hh := by
      have := height1 H
      rw [← hw, ← hΩ] at this
      exact this
    have hK0 : 0 ≤ hh - KK := sub_nonneg.2 F.hK
    have g1 : 1 ≤ gg := by linarith [F.k0]
    have Ω1 : Ω ≤ 1 + τ * ρ - lam ∧ V ≤ (u + s) / gg * (1 + τ * ρ - Ω) - be * U := by
      have d1 : τ * δ ≤ 1 - lam := by
        have h2 : u * (τ * δ) ≤ u * (1 - lam) := by
          have e : u * (τ * δ) = u - u * (lam * W) - gg * (1 + a - W) := by linear_combination -H.eqW
          have h3 : u * lam * (1 - (1 + a - W)) ≤ u * lam * W :=
            mul_le_mul_of_nonneg_left (by linarith [H.a0]) (mul_nonneg u0.le F.l0)
          have h4 : u * lam ≤ gg := by
            have : u * lam ≤ u := mul_le_of_le_one_right u0.le (by linarith [F.lU, F.U1])
            linarith [F.k0, H.u1]
          have h5 := mul_le_mul_of_nonneg_right h4 H.i0
          linear_combination h3 + h5 + e
        exact le_of_mul_le_mul_left h2 u0
      have us : 0 < u + s := by linarith
      have h6 : nn * V + be * (nn * U) ≤ (u + s) * (1 + τ * ρ - Ω - lam) := by
        refine row13.trans (mul_le_mul_of_nonneg_left ?_ us.le)
        rw [← hΩ]
        have := mul_nonneg (show 0 ≤ 1 + τ by linarith) (show 0 ≤ 1 - be by linarith [H.be1])
        linarith
      have be0 : 0 ≤ be := by linarith [H.ube]
      have h7 : 0 ≤ 1 + τ * ρ - Ω - lam := by
        have h8 : 0 ≤ nn * V + be * (nn * U) :=
          add_nonneg (mul_nonneg n0.le H.V0) (mul_nonneg be0 (mul_nonneg n0.le F.U0))
        exact nonneg_of_mul_nonneg_right (h8.trans h6) us
      refine ⟨by linarith, ?_⟩
      have g0 : 0 < gg := by linarith
      have h9 : (1 + τ * ρ - Ω - lam) * gg ≤ (1 + τ * ρ - Ω) * nn := by
        have h10 : u * (1 + τ * ρ - Ω) ≤ gg := by
          have h11 := mul_le_mul_of_nonneg_left (show 1 + τ * ρ - Ω ≤ 1 + τ * ρ by linarith) u0.le
          have h12 := mul_nonneg (mul_nonneg u0.le τ0.le) u0.le
          linarith [H.u1]
        have h13 := mul_le_mul_of_nonneg_left h10 F.l0
        linear_combination h13
      have h14 : (u + s) * (1 + τ * ρ - Ω - lam) ≤ nn * ((u + s) / gg * (1 + τ * ρ - Ω)) := by
        have e : nn * ((u + s) / gg * (1 + τ * ρ - Ω)) = (u + s) * ((1 + τ * ρ - Ω) * nn) / gg := by ring
        rw [e, le_div_iff₀ g0]
        have := mul_le_mul_of_nonneg_left h9 us.le
        linear_combination this
      have h15 : V + be * U ≤ (u + s) / gg * (1 + τ * ρ - Ω) := by
        refine le_of_mul_le_mul_left ?_ n0
        linear_combination h6 + h14
      linarith
    obtain ⟨Ω1, V1⟩ := Ω1
    have Ω2 : Ω ≤ 1 + τ * ρ := by linarith [F.l0]
    have br0 : (xx + κ - t) * (ζ - U) ≤ br := by
      have h2 : 0 ≤ (κ + y - t) * U := mul_nonneg (by linarith [F.k0, F.ty]) F.U0
      rw [hbr]; linear_combination h2
    rcases le_or_gt t (1 / 2) with t5 | t5
    · exact dm_low H e1 lev t5 z0 z1 P1 hC Ω0 Ω2 w0 eζ line hμ hL br0 P0 hr
    · exact dm_high H e1 t5 z0 z1 hz P1 hC Ω2 w0 eζ line hμ hL hbr hr V1
  linarith

/-! ### `XL < Xl` -/

set_option maxHeartbeats 1500000 in
theorem xl_xl (H : Numbers u t τ s b be y p a δ U W V) (e1 : s + t ≤ 1) (row10 : nn * V ≤ (u + s) * (τ * δ))
    (row13 : nn * V + be * (nn * U) ≤ (u + s) * (τ * δ - (QQ - KK) + τ * ρ - (1 + τ) * (1 - be)))
    (NL : δ * (κ + ρ * p - nn * U) ≤ a * (y * p - t)) {a1 : ℝ} (ha1 : 63 / 20 ≤ a1) :
    0 < a1 * ρ * (s + xx) / (t * xx) * (fL - (xx * (1 - (y * p - t)) - u * (τ * δ) + nn * V)) - (ζ - 1 - a) := by
  have F := facts H
  have u0 := F.u0
  have r0 := F.r0
  have t0 := H.t0
  have s0 := F.s0
  have τ0 := H.τ0
  have n0 := F.n0
  have h1 := F.h1
  have h0 : 0 < hh := by linarith
  have x0 : 0 < xx := by linarith
  have α0 : 0 ≤ 1 - t := by linarith [H.tu, H.u1]
  obtain ⟨A, hA⟩ : ∃ A, A = y * p - t := ⟨_, rfl⟩
  rw [← hA] at NL ⊢
  have d1 := F.dU
  have δ0 := F.δ0
  have Ω0 : 0 ≤ QQ - KK := sub_nonneg.2 F.Ω0
  have A0 : 0 < A := by
    have h2 : 0 < δ * (κ + ρ * p - nn * U) := mul_pos δ0 (by linarith [F.ΩP, F.k0])
    exact pos_of_mul_pos_right (h2.trans_le NL) H.a0
  have fLge := fL_ge H
  have Z1 := F.ζ1
  have nt : nn * t ≤ u := by
    have h2 := mul_le_mul_of_nonneg_right F.ng t0.le
    have h3 : u * τ * t ≤ τ * t := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left τ0.le H.u1.le) t0.le
    have h4 := mul_nonneg τ0.le s0.le
    linarith [F.τsim]
  have Pn : nn * t * (xx + s) ≤ (xx + κ) * (u + s) := by
    have rs1 : ρ ≤ s := F.rs
    have ρu : ρ ≤ u := by linarith [F.u6, F.r382]
    have s1 : s ≤ 1 := by linarith
    have key : 0 ≤ s ^ 2 + κ * (xx + xx * s + s ^ 2) - ρ * (xx + s) := by
      have h2 : u * ρ ≤ κ * s := by
        have := mul_le_mul_of_nonneg_left H.ρs u0.le
        linear_combination this
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ xx + xx * s + s ^ 2 by
        have := mul_nonneg x0.le s0.le
        have := sq_nonneg s
        linarith)
      have h4 : ρ ^ 2 * xx * s ≤ ρ * xx * u := by
        have h5 : ρ * s ≤ u := (mul_le_of_le_one_right r0.le s1).trans ρu
        have := mul_le_mul_of_nonneg_left h5 (mul_nonneg r0.le x0.le)
        linear_combination this
      have h6 : ρ ^ 2 * s ^ 2 ≤ s ^ 3 := by
        have h7 : ρ ^ 2 ≤ s := by
          have := mul_le_mul_of_nonneg_left (show ρ ≤ 1 by linarith) r0.le
          linarith
        have := mul_le_mul_of_nonneg_right h7 (sq_nonneg s)
        linear_combination this
      refine nonneg_of_mul_nonneg_left (b := s) ?_ s0
      linear_combination h3 + h4 + h6
    have h8 : nn * t ≤ (1 + κ) * (1 - s) := mul_le_mul F.ng (by linarith) t0.le (by linarith [F.k0])
    have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ xx + s by linarith)
    linear_combination h9 + key
  have D1 : xx * A ≤ fL - (xx * (1 - A) - u * (τ * δ) + nn * V) := by
    have udd : u * (1 - U) ≤ u * (τ * δ) := mul_le_mul_of_nonneg_left d1 u0.le
    have key : 0 ≤ (xx + κ) * ζ - xx + u * (τ * δ) - nn * V := by
      have nV1 : nn * V ≤ nn * t * ζ - nn * t * U := by
        have h2 := mul_le_mul_of_nonneg_left F.Wζ (mul_nonneg n0.le t0.le)
        have h3 := mul_le_mul_of_nonneg_right F.ty.le (mul_nonneg n0.le F.U0)
        have h4 := mul_nonneg n0.le H.r0
        linear_combination h2 + h3 + h4
      by_cases c : nn * t ≤ xx + κ
      · have h2 := mul_le_mul_of_nonneg_left Z1 (sub_nonneg.2 c)
        have h3 := mul_le_mul_of_nonneg_right nt (sub_nonneg.2 F.U1.le)
        linarith [F.k0]
      push Not at c
      have nt0 : 0 < nn * t := mul_pos n0 t0
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = (xx + κ) / (nn * t) := ⟨_, rfl⟩
      have θnt : θ * (nn * t) = xx + κ := by rw [hθ]; exact div_mul_cancel₀ _ nt0.ne'
      have θ0 : 0 ≤ θ := hθ ▸ div_nonneg (by linarith [F.k0]) nt0.le
      have θ1 : θ ≤ 1 := by rw [hθ, div_le_one nt0]; linarith
      have h2 := mul_le_mul_of_nonneg_left nV1 θ0
      have h3 := mul_le_mul_of_nonneg_left row10 (sub_nonneg.2 θ1)
      have nV2 : nn * V ≤ (xx + κ) * (ζ - U) + (1 - θ) * ((u + s) * (τ * δ)) := by
        have e : θ * (nn * t * ζ - nn * t * U) = (xx + κ) * (ζ - U) := by
          rw [← θnt]; ring
        linear_combination h2 + h3 + e
      have h4 : xx + s ≤ θ * (u + s) := by
        refine le_of_mul_le_mul_right ?_ nt0
        have e : θ * (u + s) * (nn * t) = (xx + κ) * (u + s) := by rw [← θnt]; ring
        rw [e]; linear_combination Pn
      have h5 := mul_le_mul (show xx ≤ θ * (u + s) - s by linarith) d1 (sub_nonneg.2 F.U1.le) (by linarith)
      have h6 := mul_nonneg F.k0.le F.U0
      linear_combination nV2 + h5 + h6
    linear_combination key + fLge
  have g1 : (1 + 0 : ℝ) ≤ gg := by linarith [F.k0]
  have line : gg * (ζ - 1) ≤ ((hh + t) * (QQ - KK) - t * (hh - KK)) / hh := height1 H
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = QQ - KK := ⟨_, rfl⟩
  rw [← hΩ] at Ω0 line row13
  have hK0 : 0 ≤ hh - KK := sub_nonneg.2 F.hK
  have m1 : gg * (ζ - 1) ≤ (1 + t) * Ω := by
    refine line.trans ?_
    rw [div_le_iff₀ h0]
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg t0.le Ω0)
    have h5 := mul_nonneg t0.le hK0
    linear_combination h4 + h5
  have Ω1 : Ω ≤ 1 + τ * ρ := by
    have d2 : τ * δ ≤ 1 := by
      have h2 : u * (τ * δ) ≤ u * 1 := by
        have e : u * (τ * δ) = u - u * (lam * W) - gg * (1 + a - W) := by linear_combination -H.eqW
        have := mul_nonneg u0.le (mul_nonneg F.l0 (F.U0.trans F.UW))
        have := mul_nonneg (show 0 ≤ gg by linarith [F.k0]) H.i0
        linarith
      exact le_of_mul_le_mul_left h2 u0
    have h3 : 0 ≤ nn * V + be * (nn * U) :=
      add_nonneg (mul_nonneg n0.le H.V0) (mul_nonneg (by linarith [H.ube]) (mul_nonneg n0.le F.U0))
    have h4 := nonneg_of_mul_nonneg_right (h3.trans row13) (show 0 < u + s by linarith)
    have := mul_nonneg (show 0 ≤ 1 + τ by linarith) (show 0 ≤ 1 - be by linarith [H.be1])
    linarith
  have m2 : gg * (ζ - 1) ≤ (2 - t ^ 2) * Ω := by
    refine line.trans ?_
    rw [div_le_iff₀ h0]
    have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le (by linarith)
    rcases le_or_gt 0 (hh * (1 - t ^ 2) - t) with c | c
    · have h2 := mul_nonneg c Ω0
      have h3 := mul_nonneg t0.le hK0
      linear_combination h2 + h3
    · have h2 := mul_le_mul_of_nonpos_left Ω1 c.le
      have h3 : 1 ≤ hh * (1 + τ * ρ) := by
        have := mul_nonneg τ0.le r0.le
        exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - t ^ 2 by linarith)
      have h5 : 1 + τ * ρ - hh + KK ≤ (1 - t) + τ := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 t0.le
      have h7 : τ * t ≤ 1 - t := by
        have := mul_nonneg τ0.le s0.le
        linarith [F.τsim, H.u1]
      linear_combination h2 + h4 + h6 + h7
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + min t (1 - t ^ 2) := ⟨_, rfl⟩
  have mΩ : gg * (ζ - 1) ≤ m * Ω := by
    rcases le_total t (1 - t ^ 2) with c | c
    · rw [hm, min_eq_left c]; exact m1
    · rw [hm, min_eq_right c]; exact m2.trans_eq (by ring)
  have m0 : 0 ≤ m := by
    rw [hm]
    have : 0 ≤ min t (1 - t ^ 2) := le_min t0.le (sub_nonneg.2 (pow_le_one₀ t0.le (by linarith)))
    linarith
  have mt : m ≤ 1 + t := by rw [hm]; linarith [min_le_left t (1 - t ^ 2)]
  have mt2 : m ≤ 2 - t ^ 2 := by rw [hm]; linarith [min_le_right t (1 - t ^ 2)]
  -- the depth
  have D2 : ζ - 1 - a < 63 * ρ * (s + xx) / (20 * t) * A := by
    by_contra! c
    obtain ⟨J, hJ⟩ : ∃ J, J = 63 * ρ * (s + xx) / (20 * t) := ⟨_, rfl⟩
    rw [← hJ] at c
    have J0 : 0 < J := hJ ▸ div_pos (mul_pos (mul_pos (by norm_num) r0) (by linarith)) (by linarith)
    have g0 : 0 < gg := by linarith [F.k0]
    have aA : δ * Ω ≤ a * A := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ δ0.le) NL
      rw [hΩ]; linarith [F.ΩP, F.k0]
    have h2 : J * A ^ 2 ≤ (ζ - 1) * A - δ * Ω := by
      have := mul_le_mul_of_nonneg_right c A0.le
      linear_combination this + aA
    have h3 : gg * (J * A ^ 2) ≤ Ω * (m * A - gg * δ) := by
      have h4 := mul_le_mul_of_nonneg_left h2 g0.le
      have h5 := mul_le_mul_of_nonneg_right mΩ A0.le
      linear_combination h4 + h5
    have h6 : 0 < gg * (J * A ^ 2) := mul_pos g0 (mul_pos J0 (pow_pos A0 2))
    have pos : 0 < m * A - gg * δ := pos_of_mul_pos_right (h6.trans_le h3) Ω0
    have up : Ω * u ≤ ρ * (A + gg) := by
      have h7 : Ω ≤ ρ * p := by
        have := mul_nonneg n0.le F.U0
        rw [hΩ]; linarith [F.ΩP]
      have h8 : u * p ≤ A + gg := by
        have h9 : u * p = A + gg - nn * U := by rw [hA]; linear_combination H.eqU
        have := mul_nonneg n0.le F.U0
        linarith
      have h10 := mul_le_mul_of_nonneg_right h7 u0.le
      have h11 := mul_le_mul_of_nonneg_left h8 r0.le
      linear_combination h10 + h11
    have δt : t ≤ (1 - t) * δ := by
      have := H.B0
      have := mul_nonneg t0.le H.a0
      linarith
    have m2' : m ≤ 2 := by linarith [H.tu, H.u1]
    have bound : t * ((A + gg) * (m * A - gg * δ)) ≤ 3 / 2 * A ^ 2 := by
      have h7 : 4 * δ * ((A + gg) * (m * A - gg * δ)) ≤ (4 * δ * m + m ^ 2) * A ^ 2 := by
        have h8 := sq_nonneg (2 * δ * gg - m * A)
        have h9 := mul_nonneg (mul_nonneg δ0.le δ0.le) (mul_nonneg g0.le A0.le)
        linear_combination h8 + 4 * h9
      have h10 : t * (4 * δ * m + m ^ 2) ≤ 4 * δ * (3 / 2) := by
        have h11 : t * m ≤ t * (2 - t ^ 2) := mul_le_mul_of_nonneg_left mt2 t0.le
        have h12 : t * m ^ 2 ≤ (1 - t) * δ * 4 := by
          have h13 : m ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ m0 m2' 2
          have := mul_le_mul_of_nonneg_left h13 t0.le
          linarith
        have h14 : t * (2 - t ^ 2) + (1 - t) ≤ 3 / 2 := by
          exact cubic_le t0.le
        have h15 := mul_le_mul_of_nonneg_left (show t * m + (1 - t) ≤ 3 / 2 by linarith) (show 0 ≤ 4 * δ by linarith)
        linear_combination h12 + h15
      have h16 := mul_le_mul_of_nonneg_left h7 t0.le
      have h17 := mul_le_mul_of_nonneg_right h10 (sq_nonneg A)
      refine le_of_mul_le_mul_left ?_ (show 0 < 4 * δ by linarith)
      linear_combination h16 + h17
    have big : 1 / 2 ≤ u * gg * (s + xx) := by
      have h7 : 1 + ρ ≤ 2 * (s + xx) := by linarith [F.rs]
      have h8 : 1 + u * ρ ≤ gg := by
        have h9 : ρ ≤ τ := H.ρs.trans (mul_le_of_le_one_left τ0.le (by linarith))
        have := mul_le_mul_of_nonneg_left h9 u0.le
        linarith
      have h10 : 1 ≤ u * (1 + ρ) * (1 + u * ρ) := by
        have h11 : 0 ≤ 1 - 2 * ρ - ρ ^ 2 := by
          have := pow_le_pow_left₀ r0.le F.r382.le 2
          linarith [F.r382]
        have h12 := mul_nonneg r0.le h11
        have h13 := pow_nonneg r0.le 4
        have e : u * (1 + ρ) * (1 + u * ρ) = 1 + ρ * (1 - 2 * ρ - ρ ^ 2) + ρ ^ 4 := by ring
        linarith
      have h14 : u * (1 + ρ) * (1 + u * ρ) ≤ u * (2 * (s + xx)) * gg :=
        mul_le_mul (mul_le_mul_of_nonneg_left h7 u0.le) h8 (by linarith [mul_nonneg u0.le r0.le])
          (mul_nonneg u0.le (by linarith))
      linarith
    have h7 := mul_le_mul_of_nonneg_right h3 u0.le
    have h8 := mul_le_mul_of_nonneg_right up pos.le
    have h9 : gg * (J * A ^ 2) * u ≤ ρ * ((A + gg) * (m * A - gg * δ)) := by
      linear_combination h7 + h8
    have eJ : t * J = 63 / 20 * ρ * (s + xx) := by
      rw [hJ]
      have := t0.ne'
      field_simp
    have h10 := mul_le_mul_of_nonneg_left h9 t0.le
    have h11 := mul_le_mul_of_nonneg_left bound r0.le
    have h12 : ρ * (63 / 20 * (u * gg * (s + xx)) * A ^ 2) ≤ ρ * (3 / 2 * A ^ 2) := by
      have e : ρ * (63 / 20 * (u * gg * (s + xx)) * A ^ 2) = t * (gg * (J * A ^ 2) * u) := by
        linear_combination (-(gg * A ^ 2 * u)) * eJ
      linear_combination h10 + h11 + e
    have h13 := le_of_mul_le_mul_left h12 r0
    have h14 := mul_le_mul_of_nonneg_right big (sq_nonneg A)
    have h15 := pow_pos A0 2
    linarith
  have J1 : 63 * ρ * (s + xx) / (20 * t) * A ≤ a1 * ρ * (s + xx) / (t * xx) * (xx * A) := by
    have e : a1 * ρ * (s + xx) / (t * xx) * (xx * A) = a1 * (ρ * (s + xx) / t * A) := by
      have := t0.ne'
      have := u0.ne'
      field_simp
    have e2 : 63 * ρ * (s + xx) / (20 * t) * A = 63 / 20 * (ρ * (s + xx) / t * A) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right ha1 (mul_nonneg (div_nonneg (mul_nonneg r0.le (by linarith)) t0.le) A0.le)
  have θ0 : 0 ≤ a1 * ρ * (s + xx) / (t * xx) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) r0.le) (by linarith)) (mul_pos t0 x0).le
  have := mul_le_mul_of_nonneg_left D1 θ0
  linarith

end Dm

end Minimality.NineInequalities
