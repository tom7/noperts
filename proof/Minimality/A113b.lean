module

public import Minimality.A101
public import Minimality.A113Sc
public import Minimality.A113c

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113b

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A91 (Tp)
open Minimality.A90 (hT5 Tw L0')
open Minimality.A101
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- scalar core of (16)+(17) for `z3`: from the three Gram identities of `Z T*` in the frame `W, I, E` -/
theorem d3s113b (p m h θ lam d0 R0 DD l xs e g3 QQ PP : ℝ) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hDD : 0 < DD) (hl : 0 < l)
    (hml : m = lam - p * l) (hc1 : (1 - θ) * d0 ≤ m) (he : 0 < e)
    (h14 : h * (1 - θ) - p * R0 ≤ lam * (m / d0 - (1 - θ)))
    (hQQ : QQ = p * d0 * PP) (hPP : PP = (R0 + θ * (1 - θ)) * DD)
    (hgB : 0 = (l + xs - 1) * QQ - p * (-((p + m + h) + (l + xs - 1) * p)) * (PP + θ * (θ * DD))
      + (-h * (-((p + m + h) + (l + xs - 1) * p)) - p * ((p + m + h) * xs - (l + xs - 1) * h)) * (θ * DD)
      - h * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + lam * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgE : (p + m + h) * e = (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + ((p + m + h) * xs - (l + xs - 1) * h) * DD) :
    0 < g3 ∧ (h * (1 - θ) - p * R0 < l * (p * θ + h) → lam * e < g3) ∧
    (lam - (1 - θ) * d0 + l * d0) * (g3 - lam * e) = d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) * e := by
  have hZ : 0 < p + m + h := by linarith
  have hden : 0 < lam - (1 - θ) * d0 + l * d0 := by nlinarith [mul_pos hl hd0, mul_pos hp hl]
  have key : (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) =
      d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) * ((p + m + h) * e) := by
    rw [hgE]; subst hQQ hPP hml
    linear_combination (d0 * (1 - l - θ)) * hgB
  have hG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * ((p + m + h) * e) := by
    rw [hgE]; linear_combination hgG
  have h14' : d0 * (h * (1 - θ) - p * R0) ≤ lam * (m - (1 - θ) * d0) := by
    have : lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 := by field_simp
    rw [this, le_div_iff₀ hd0] at h14; linarith
  have hlm : 0 < lam - m := by rw [hml]; nlinarith [mul_pos hp hl]
  have hN : 0 < d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0) := by
    have t1 : 0 < d0 * l * (p * θ + h + lam) :=
      mul_pos (mul_pos hd0 hl) (by have h1 := mul_pos hp hθ0; have h2 : 0 < lam := by linarith
                                   linarith)
    have t2 : 0 < lam * (lam - m) := mul_pos (by linarith) hlm
    linarith
  have hZe : 0 < (p + m + h) * e := mul_pos hZ he
  have hEq : (lam - (1 - θ) * d0 + l * d0) * (g3 - lam * e) =
      d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) * e := by
    apply mul_left_cancel₀ hZ.ne'
    linear_combination (lam - (1 - θ) * d0 + l * d0) * hG + key
  refine ⟨?_, fun hw => ?_, hEq⟩
  swap
  · have hrhs : 0 < ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h))) :=
      mul_pos hZe (mul_pos hd0 (by linarith only [hw]))
    have h1 : 0 < (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) := by rw [key]; linarith only [hrhs]
    have h2 : 0 < (l + xs - 1) * QQ := (mul_pos_iff_of_pos_left hden).1 h1
    have h3 : 0 < (p + m + h) * (g3 - lam * e) := by linarith only [hG, h2]
    linarith only [(mul_pos_iff_of_pos_left hZ).1 h3]
  have hfin : 0 < (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) := by
    have : (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) =
        ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0)) := by
      rw [hG]; linear_combination key
    rw [this]; exact mul_pos hZe hN
  exact (mul_pos_iff_of_pos_left hZ).1 ((mul_pos_iff_of_pos_left hden).1 hfin)


/-- (16)+(17), `z3 > z2`: `w > -lam` at `T*`; zero-depth line monotonicity, `D4 h < p R`, (14), (18) -/
theorem d3x_113b (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧
      (D96J x < l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) →
        (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫) ∧
      ((sdOf x).lam - (1 - (sdOf x).θ) * (sdOf x).d0 + l96J x * (sdOf x).d0) *
        (⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ - (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫) =
      (sdOf x).d0 * (-D96J x + l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) *
        ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
  have a := scA_of_c c
  have c8 := sc8_of_g c
  have hDD := DD_pos F
  have hl := l96_posJ c hQ
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have he := d6_96J c hQ hBC hz2
  have hrep := ZT_rep96'J F (l96J x) xs0
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96J (x := x)
  have hdl := dlt_zero_c c
  have hch := hcDD_g c
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 2 := by module
  rw [hEE, ← hrep, real_inner_smul_right] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [← eP, h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hth : th x = (sdOf x).θ := rfl
  rw [hdl, hθ, hth] at gB gG gE
  exact d3s113b (xs := xs0) (QQ := QQ x) (PP := PP x) (DD := DD x) _ _ _ _ _ _ _ _ _ _ a.hp a.hm a.hh a.hθ0 a.hθ1 a.hd0 hDD hl
    (by linarith) c8.c1 he hDb hQd hPP (by linear_combination gB) (by linear_combination gG)
    (by linear_combination gE)

theorem e1_alg113b {l u v : ℝ} (hu : 0 < u) (hv : 0 < v) (e : (1 - l) / u + l / v = 1) :
    (1 - l) * v + l * u = u * v := by
  have hu' := hu.ne'; have hv' := hv.ne'
  field_simp at e; linarith

/-- `λ <= p R` -/
theorem lam_le_pR_113b (c : WCtx x F s t) : (sdOf x).lam ≤ (sdOf x).p * (sdOf x).R := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k2 := sc10_k2_101k c
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    rw [b.e2]; have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 (by linarith [b.hu1])
    nlinarith [b.hv0]
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have e1' : (1 - (sdOf x).lam) * (sdOf x).v0 + (sdOf x).lam * (sdOf x).u = (sdOf x).u * (sdOf x).v0 := by
    exact e1_alg113b hu0 b.hv0 b.e1
  have hq : 0 < (sdOf x).u - (1 - (sdOf x).lam) := by linarith [b.hu1]
  have hpq : (sdOf x).u - (1 - (sdOf x).lam) ≤ (sdOf x).p := by linarith [a.hhη]
  have h1 : ((sdOf x).u - (1 - (sdOf x).lam)) * (sdOf x).v0 ≤ (sdOf x).p * (sdOf x).R :=
    mul_le_mul hpq hRv b.hv0.le a.hp.le
  nlinarith [mul_nonneg hl0.le (sub_nonneg.2 b.hu1)]

theorem d0_le_one_113b (c : WCtx x F s t) : (sdOf x).d0 ≤ 1 := by
  have a := scA_of_c c
  have c1 := (sc8_of_g c).c1
  have c2 : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd_c c
  nlinarith [a.hmL, a.hhη]

theorem lam_lt_h_113b (c : WCtx x F s t) (hD : (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h)
    (hD4d : (sdOf x).D4 ≤ (sdOf x).d0) : (sdOf x).lam < (sdOf x).h := by
  have a := scA_of_c c
  have h1 := lam_le_pR_113b c
  have h2 := d0_le_one_113b c
  have hD4p : 0 < (sdOf x).D4 := by
    have W := A54.wd_of A54.psiPos c.N
    have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
    have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
    exact div_pos hL4 hF4
  have : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).h := by nlinarith [a.hh]
  linarith

/-- (22) at a wall point -/
theorem est22_of_c (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (h6 : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ)) (hlh : (sdOf x).lam < (sdOf x).h) :
    ((sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ)) * ((sdOf x).lam * ((sdOf x).p + (sdOf x).d0) + (sdOf x).d0 * (sdOf x).h) <
      ((sdOf x).lam - (sdOf x).m) * ((sdOf x).R + (sdOf x).d0 * (sdOf x).θ) * ((sdOf x).p + (sdOf x).d0) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  have k2 := sc10_k2_101k c
  have tg := tang_g c
  have c1 := (sc8_of_g c).c1
  have c2 : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd_c c
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    rw [b.e2]; have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 (by linarith [b.hu1])
    nlinarith [b.hv0]
  have Qmu := Qmu_c a k3
  have hlt : (sdOf x).lam < (sdOf x).θ := by
    by_contra hge; push Not at hge
    have : 0 < (sdOf x).m * (sdOf x).u * (sdOf x).θ :=
      mul_pos (mul_pos a.hm (by linarith [b.hu1])) a.hθ0
    nlinarith [mul_nonneg hl0.le (sub_nonneg.2 hge)]
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  -- m <= λ η / u, i.e. m v0 <= λ (v0 - λ)
  have e1' : (1 - (sdOf x).lam) * (sdOf x).v0 + (sdOf x).lam * (sdOf x).u = (sdOf x).u * (sdOf x).v0 := by
    exact e1_alg113b hu0 b.hv0 b.e1
  have hmu : (sdOf x).m * (sdOf x).u ≤ (sdOf x).lam * (1 - (sdOf x).lam) := by
    have h1 : (sdOf x).m * (sdOf x).u * (sdOf x).θ ≤ (sdOf x).lam * (sdOf x).θ - (sdOf x).lam ^ 2 := by nlinarith [Qmu, hQ]
    have h2 : (sdOf x).m * (sdOf x).u * (sdOf x).θ ≤ (sdOf x).lam * (1 - (sdOf x).lam) * (sdOf x).θ := by
      nlinarith [mul_pos hl0 (sub_pos.2 a.hθ1), mul_pos hl0 hl0]
    exact le_of_mul_le_mul_right h2 a.hθ0
  have hm4 : (sdOf x).m * (sdOf x).v0 ≤ (sdOf x).lam * ((sdOf x).v0 - (sdOf x).lam) := by
    have : (sdOf x).u * ((sdOf x).m * (sdOf x).v0) ≤ (sdOf x).u * ((sdOf x).lam * ((sdOf x).v0 - (sdOf x).lam)) := by
      nlinarith [mul_le_mul_of_nonneg_right hmu b.hv0.le]
    exact le_of_mul_le_mul_left this hu0
  have hRp : (sdOf x).p * (sdOf x).θ ≤ (sdOf x).R := by
    have h1 : (sdOf x).p * (sdOf x).θ * (sdOf x).u ≤ (sdOf x).u * (sdOf x).v0 := by
      nlinarith [mul_nonneg a.hp.le (mul_nonneg (sub_nonneg.2 a.hθ1.le) b.hv0.le), tg]
    have h2 : (sdOf x).p * (sdOf x).θ ≤ (sdOf x).v0 := by nlinarith
    linarith
  have cap : (sdOf x).h * (sdOf x).R ≤ (sdOf x).Q + (sdOf x).p * (sdOf x).d0 * (sdOf x).θ ^ 2 := by
    have := a.eQ; have := a.eP
    have e : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
      rw [a.eQ, a.eP]
    nlinarith [k4]
  have hph : 1 ≤ (sdOf x).p + (sdOf x).h := by linarith [b.hu1]
  have h7 : (sdOf x).v0 - (sdOf x).lam < (sdOf x).p * ((sdOf x).R + (sdOf x).d0 * (sdOf x).θ) := by
    have i1 : (sdOf x).θ ≤ (sdOf x).p * (sdOf x).θ + (sdOf x).h := by nlinarith [mul_nonneg a.hθ0.le (sub_nonneg.2 hph), mul_pos a.hh (sub_pos.2 a.hθ1)]
    have i2 : (sdOf x).p * (sdOf x).θ * ((sdOf x).R + (sdOf x).d0 * (sdOf x).θ) ≥ (sdOf x).R * (sdOf x).θ - (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) := by
      nlinarith [mul_le_mul_of_nonneg_left i1 (show 0 ≤ (sdOf x).R by linarith [b.hv0]), cap, hQ]
    have i3 : (sdOf x).θ * ((sdOf x).v0 - (sdOf x).lam) < (sdOf x).θ * ((sdOf x).p * ((sdOf x).R + (sdOf x).d0 * (sdOf x).θ)) := by
      nlinarith [mul_nonneg a.hθ0.le (sub_nonneg.2 hRv), mul_pos hl0 hl0]
    exact lt_of_mul_lt_mul_left i3 a.hθ0.le
  exact est22 a.hp a.hm (by linarith [a.hmL, show (sdOf x).m < (sdOf x).lam from sub_pos.1 (lm_pos_g c hQ)]) hl0 a.hθ0 a.hθ1 hlt a.hd0 a.hh hlh hph h6 c1 c2 cap hRp hQ hm4 h7

theorem d4_113b (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h)
    (h6 : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ)) (hD4d : (sdOf x).D4 ≤ (sdOf x).d0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ := by
  have a := scA_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
  have hd3 := d3x_113b c h1t hQ hDb h0 h1 hBC hz2
  have hg3 := hd3.1
  have he := d6_96J c hQ hBC hz2
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hW : ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ = (sdOf x).p * ⟪x 0 - x 2, Tp x (l96J x, xs0)⟫ +
      (sdOf x).h * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    have := congrArg (fun v => ⟪v, Tp x (l96J x, xs0)⟫) hB
    simp only [inner_add_left, real_inner_smul_left, hz2, mul_zero, one_mul] at this
    linarith
  have hx4 : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
      (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
    rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, x46_g c]; module
  have hx3 : x 3 - x 2 = WallEdges.Wv x + (sdOf x).lam • (x 6 - x 2) := hT5
  have hg3' : ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ =
      ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ + (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left]
  have hg4' : ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ = WallEdges.F4 x * ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ +
      WallEdges.L4 x * ⟪x 0 - x 2, Tp x (l96J x, xs0)⟫ +
      (WallEdges.K4 x - WallEdges.L4 x + 1) * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    rw [hx4, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hD4 : (sdOf x).D4 = WallEdges.L4 x / WallEdges.F4 x := rfl
  have hR : (sdOf x).R = (1 - WallEdges.L4 x) / WallEdges.F4 x + WallEdges.K4 x / WallEdges.F4 x := rfl
  have hD4p : 0 < (sdOf x).D4 := by rw [hD4]; exact div_pos hL4 hF4
  have hpos : 0 < ((sdOf x).p + (sdOf x).D4) * ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ +
      ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ * ((sdOf x).p * ((sdOf x).R - (sdOf x).lam) -
        (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam)) := by
    obtain ⟨-, hw, hEq⟩ := hd3
    have hlt := hlt_g c h1t hQ hDb
    have hw' := hw hlt
    have hl := l96_posJ c hQ
    have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
      unfold l96J; have := a.hp.ne'; field_simp
    have hlh := lam_lt_h_113b c hD hD4d
    have h22 := est22_of_c c hQ h6 hlh
    have hm_lt : (sdOf x).m < (sdOf x).lam := sub_pos.1 (lm_pos_g c hQ)
    have hRpos : 0 < (sdOf x).R := by
      have := lam_le_pR_113b c
      have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg a.hp.le (neg_nonneg.2 hc)]
    obtain ⟨w, hwd⟩ : ∃ w : ℝ, ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ - (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ =
        w * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ :=
      ⟨(⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ - (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫) /
        ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫, by field_simp⟩
    have hwpos : 0 < w := by
      have : 0 < w * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by rw [← hwd]; linarith
      exact (mul_pos_iff_of_pos_right he).1 this
    have e1 : (l96J x * ((sdOf x).p + (sdOf x).d0) + ((sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ))) =
        (sdOf x).lam - (1 - (sdOf x).θ) * (sdOf x).d0 + l96J x * (sdOf x).d0 := by linear_combination hpl
    have h23 : (l96J x * ((sdOf x).p + (sdOf x).d0) + ((sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ))) * w =
        (sdOf x).d0 * (-D96J x + l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) := by
      apply mul_right_cancel₀ he.ne'
      rw [e1, mul_assoc, ← hwd, hEq]
    have h14 : (sdOf x).d0 * D96J x ≤ (sdOf x).lam * ((sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ)) := by
      have := mul_le_mul_of_nonneg_left hDb a.hd0.le
      have e : (sdOf x).d0 * ((sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ))) =
          (sdOf x).lam * ((sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ)) := by
        have := a.hd0.ne'; field_simp
      linarith
    have hδ : 0 ≤ (sdOf x).m - (sdOf x).d0 * (1 - (sdOf x).θ) := by linarith [(sc8_of_g c).c1]
    have f1 := est24 a.hp a.hd0 hRpos hpl hm_lt hδ h23 h14 h22
    have f0 : 0 < (sdOf x).p * (w + (sdOf x).R) := mul_pos a.hp (by linarith)
    have fD : 0 < ((sdOf x).p + (sdOf x).D4) * w + (sdOf x).p * (sdOf x).R - (sdOf x).D4 * (sdOf x).h := by
      have hk : (sdOf x).d0 * (((sdOf x).p + (sdOf x).D4) * w + (sdOf x).p * (sdOf x).R - (sdOf x).D4 * (sdOf x).h) =
          ((sdOf x).d0 - (sdOf x).D4) * ((sdOf x).p * (w + (sdOf x).R)) + (sdOf x).D4 *
            (((sdOf x).p + (sdOf x).d0) * w + (sdOf x).p * (sdOf x).R - (sdOf x).d0 * (sdOf x).h) := by ring
      have : 0 < (sdOf x).d0 * (((sdOf x).p + (sdOf x).D4) * w + (sdOf x).p * (sdOf x).R - (sdOf x).D4 * (sdOf x).h) := by
        rw [hk]
        have := mul_nonneg (sub_nonneg.2 hD4d) f0.le
        have := mul_pos hD4p f1
        linarith
      exact (mul_pos_iff_of_pos_left a.hd0).1 this
    have e2 : ((sdOf x).p + (sdOf x).D4) * ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ +
        ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ * ((sdOf x).p * ((sdOf x).R - (sdOf x).lam) -
          (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam)) =
        ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ * (((sdOf x).p + (sdOf x).D4) * w + (sdOf x).p * (sdOf x).R - (sdOf x).D4 * (sdOf x).h) := by
      have : ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ = w * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ + (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
        linarith
      rw [this]; ring
    rw [e2]; exact mul_pos he fD
  exact d4sJ _ _ _ _ _ (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x) (sdOf x).p (sdOf x).h (sdOf x).lam
    (sdOf x).D4 (sdOf x).R hF4 hD4 hR hW hg4' a.hp hpos hg3'

theorem depths113b (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h)
    (h6 : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ)) (hD4d : (sdOf x).D4 ≤ (sdOf x).d0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) :
    0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ :=
  ⟨(d3x_113b c h1t hQ hDb h0 h1 hBC hz2).1, d4_113b c h1t hD h6 hD4d hQ hDb h0 h1 hBC hz2, d6_96J c hQ hBC hz2⟩

theorem finish113b (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h)
    (h6 : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ)) (hD4d : (sdOf x).D4 ≤ (sdOf x).d0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0)
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ))) : Gen.SplitAny F := by
  obtain ⟨xs0, h0, h1, hz2⟩ := exists_xs0_96J c hQ hz
  have hBC := bc_neg96J c hQ hz
  obtain ⟨n2, n3, n4, n6⟩ := signs96J c h1t hQ h0 h1
  obtain ⟨d3, d4, d6⟩ := depths113b c h1t hD h6 hD4d hQ hDb h0 h1 hBC hz2
  exact split_of_tstar96J c hQ h0 hBC hz2 n2 n3 n4 n6 d3 d4 d6

theorem scD_vec_113b (c : WCtx x F s t) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Tv x (ys F) = α • (x 4 - x 0) + β • (x 5 - x 0) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hae3 : 0 < a - th x * e := by nlinarith [mul_nonneg hth0.le (neg_nonneg.2 he)]
  have hae' : 0 < a - e := by linarith
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hRp : 0 < enRR x := by rw [hR]; positivity
  have hyp : 0 < ys F := by rw [hys]; positivity
  have hyθ : ys F * th x < enRR x := by
    rw [hys, hR, div_mul_eq_mul_div, div_lt_div_iff₀ hae3 hae']
    nlinarith [mul_pos (mul_pos hae2 ha) (sub_pos.2 hth1), mul_nonneg (mul_nonneg hκ0 ha.le) hae3.le]
  have key : ys F * th x * (enRR x - enKa x - enU x) + enU x * enRR x = ys F * enRR x := by
    have hy : ys F * (a - th x * e) = a - lam x * e := by rw [hys]; exact div_mul_cancel₀ _ hae3.ne'
    have n2 : a ≠ 0 := ha.ne'
    have n3 : a - e ≠ 0 := hae'.ne'
    rw [hu, hR]; field_simp
    linear_combination (-(a - lam x * e + a * enKa x)) * hy
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have h3 : F4 x * enV4 x = 1 - L4 x := by unfold enV4; field_simp
  have h4 : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
  refine ⟨ys F * th x / (F4 x * enRR x), (1 - ys F * th x / enRR x) / F5 x, by positivity, ?_, ?_⟩
  · have : 0 < 1 - ys F * th x / enRR x := by
      rw [sub_pos, div_lt_one hRp]; exact hyθ
    positivity
  have hM : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) + (K4 x + 1 - L4 x) • (x 6 - x 2) := by
    have := WallEdges.id4 F W.H.hO W.H.hR
    rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, this]
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module
  have hN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
    have := WallEdges.id3 F W.H.hhp W.H.hwall
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
  have hF4' := hF4.ne'
  have hF5' := hF5.ne'
  have hR' := hRp.ne'
  have c1 : ys F * th x / (F4 x * enRR x) * F4 x + (1 - ys F * th x / enRR x) / F5 x * F5 x = 1 := by
    field_simp; ring
  have c3 : ys F * th x / (F4 x * enRR x) * (K4 x + 1 - L4 x) = ys F * th x := by
    have : K4 x + 1 - L4 x = F4 x * enRR x := by linarith
    rw [this]; field_simp
  have c2 : ys F * th x / (F4 x * enRR x) * (L4 x - 1) + (1 - ys F * th x / enRR x) / F5 x * (L5 x - 1) =
      -ys F := by
    have e4 : L4 x - 1 = -(F4 x * enV4 x) := by linarith
    have e5 : L5 x - 1 = -(F5 x * enU x) := by linarith
    have ev : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [e4, e5, ev]
    field_simp
    linear_combination (-1 : ℝ) * key
  have hTv : Tv x (ys F) = WallEdges.Wv x - ys F • ((x 0 - x 2) - th x • (x 6 - x 2)) := rfl
  set α := ys F * th x / (F4 x * enRR x)
  set β := (1 - ys F * th x / enRR x) / F5 x
  rw [hM, hN, hTv]
  calc _ = (1 : ℝ) • WallEdges.Wv x + (-ys F) • (x 0 - x 2) + (ys F * th x) • (x 6 - x 2) := by module
    _ = (α * F4 x + β * F5 x) • WallEdges.Wv x + (α * (L4 x - 1) + β * (L5 x - 1)) • (x 0 - x 2) +
        (α * (K4 x + 1 - L4 x)) • (x 6 - x 2) := by rw [c1, c2, c3]
    _ = _ := by module

theorem scD_n8_113b (c : WCtx x F s t) (hs1 : s < 1) : 0 < C4 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec_113b c
  have hM8 := (show 0 < ⟪F.N 8, x 4 - x 0⟫ by rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)])
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hN8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have e := congrArg (fun w => ⟪F.N 8, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
    have hn := F.neg 8 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht0.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 hs1) (neg_pos.2 hn)]
  have hE8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have h1 : 0 < ⟪F.N 8, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM8) (mul_pos hβ hN8)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n8 W] at h1
  have hr := en_r0θ W
  have e : C4 x (ys F) = ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x) := by
    unfold C4 e4 enKa; linear_combination (-(1 - lam x)) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos hE8.le hc
  have e2 : ys F * (⟪F.N 8, x 6 - x 2⟫ * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) =
      ⟪F.N 8, x 6 - x 2⟫ * (ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) := by ring
  linarith


theorem D4_le_d0_113b (c : WCtx x F s t) (hs1 : s < 1) : (sdOf x).D4 ≤ (sdOf x).d0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero_c c
  have hP := PP_pos_c c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hys (by have := scD_n8_113b c hs1; unfold C4 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).2)
  rw [hdl] at g4
  show D4 x ≤ enD0 x
  rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g4]

theorem claim2_core_113b (c : WCtx x F s t) (ht : 1 ≤ t) (hz : z2end (sdOf x) ≤ 0)
    (hD : (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h)
    (h6 : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ)) (hD4d : (sdOf x).D4 ≤ (sdOf x).d0) :
    Gen.SplitAny F := by
  have hQ := hQ_of_t_ge_g c ht
  have hz' := z2_nonpos_g c hz
  by_cases hL : Gen.LexAny F
  · exact absurd hL c.N.1.2.1.1.2.2.2.1
  · exact finish113b c ht hD h6 hD4d hQ hz' (D_bound_g c ht hL hQ hz')

theorem claim2_113 :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), WCtx x F s t → 1 ≤ t →
      z2end (sdOf x) ≤ 0 → (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h → Gen.SplitAny F := by
  intro x F s t c ht hz hD
  exact claim2_core_113b c ht hz hD (Minimality.A113c.h6_113c c) (D4_le_d0_113b c (s_lt_of_t_ge' c ht))

end Minimality.A113b
