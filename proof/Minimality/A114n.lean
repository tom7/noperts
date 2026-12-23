module

public import Minimality.A114m
public import Minimality.A114k
public import Minimality.A114i
public import Minimality.A114g
public import Minimality.A114e
public import Minimality.A114f
public import Minimality.A114L

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114n

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A114g Minimality.A114i Minimality.A114e Minimality.A114k Minimality.A114m
open Minimality.A113c
open Minimality.A82 (a82_ab a82_repM a82_repN a82_key)

open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 1. the raw M gaps for `p < η v` -/

set_option maxHeartbeats 1600000 in
private theorem raw_gaps_114m (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v)
    (h10 : (sdOf x).m ≤ (sdOf x).D4 → (sdOf x).p * (sdOf x).d0 * (1 - (sdOf x).θ) -
      (sdOf x).u * ((sdOf x).lam - (sdOf x).m) ≤ (sdOf x).p * (sdOf x).D5) :
    0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 6 - x 2, x 4 - x 0⟫ ∧
      ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 4 - x 2, x 4 - x 0⟫ := by
  have c2 := ctx2b_of_w3_101b c
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  obtain ⟨q1, q2, k3⟩ := sc8q_2_101b c2
  have d := scD2_101b c2
  have k1 := sc10_k1_101b c2
  have k2 := sc10_k2_101k c.c
  have k4 := (sc10_k4k12_101b c2).1
  have cc2 : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd_101b c2
  have c3 : (sdOf x).p * (sdOf x).d0 * (sdOf x).R0 ≤ (sdOf x).m * (sdOf x).h := (sc_c13_101b c2).2
  have hF := DD_pos F
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hpv : (sdOf x).p < (sdOf x).v := by linarith only [mul_pos hl0 b.hv, hp, hl0]
  obtain ⟨c1, c2', c3'⟩ := gaps_114m a.hp a.hm a.hκ0 a.hκm a.hmL a.hhη a.hθ0 a.hθ1 a.hd0 a.hR0 b.hv hpv
    b.hu1 a.hl1 b.hv0 b.hv01 b.hv0v b.e1 b.e2 a.eP a.eQ a.eR a.eB0 a.eL q1 q2 k1 k2 k3 k4 cc2 c3
    d.d5 d.d5d d.d4 d.d4d h10
  have W := A54.wd_of A54.psiPos c2.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have e5 : WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) =
      ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) / ((sdOf x).u + (sdOf x).D5) := by
    rw [F5_eq_2_101b c2]; ring
  have e4 : WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) =
      ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) / ((sdOf x).v + (sdOf x).D4) := by
    rw [F4_eq_2_101b c2]; ring
  have hc : 0 < WallEdges.F4 x * DD x := mul_pos hF4 hF
  rw [bridge52_2_101b c2, bridge62_2_101b c2, bridge42_2_101b c2, e5, e4]
  exact ⟨mul_pos hc (div_pos c1 (by linarith [d.d5, b.hu1])), mul_lt_mul_of_pos_left c2' hc,
    mul_lt_mul_of_pos_left c3' hc⟩

/-! ### 2. `R0 > 0`, `k <= j`, the secondary level `C` -/

private theorem R0pos_114n (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v) :
    0 < (sdOf x).R0 := by
  have c2 := ctx2b_of_w3_101b c
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  have k4 := (sc10_k4k12_101b c2).1
  have cc2 : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd_101b c2
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hpv : (sdOf x).p < (sdOf x).v := by nlinarith [mul_pos hl0 b.hv]
  obtain ⟨-, hK⟩ := Minimality.A114a.sc_K a.hp a.hκ0 a.hθ0 a.hd0 b.hv hpv a.eR k4 cc2
  by_contra hc; push Not at hc
  linarith only [mul_nonneg b.hv.le (neg_nonneg.2 hc), mul_nonneg a.hκ0 a.hθ0.le, hK, hc]

theorem kj_114n (c : W3 x F s t)
    (hD : (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0 ≤ 0) :
    -q83BC x / DD x ≤ -q83AC x / DD x := by
  have c2 := ctx2b_of_w3_101b c
  have G := gf_of_ctx c2
  obtain ⟨hθ, hH⟩ := dict_theta c2
  have a := scA_of_2_101b c2
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := a.eR0
  obtain ⟨-, d2, d3, -⟩ := dict3 G hθ hH hR0
  have h6 : mm x * (sdOf x).θ ≤ hh x * (1 - (sdOf x).θ) := h6_113c c.c
  have hD' : hh x * (1 - (sdOf x).θ) - pp x * (sdOf x).R0 ≤ 0 := hD
  have hZ := gf_Z G
  by_contra hc; push Not at hc
  have e : (pp x + mm x + hh x) * (-q83AC x / DD x - -q83BC x / DD x) =
      (hh x * (1 - (sdOf x).θ) - mm x * (sdOf x).θ) -
        (hh x * (1 - (sdOf x).θ) - pp x * (sdOf x).R0) := by
    linear_combination d2 - d3
  linarith only [mul_pos hZ (sub_pos.2 hc), d2, d3, h6, hD', hZ, hc]

/-- `<x5 - x0, C> > 0` when `k <= j` -/
private theorem sec5_114n (c : Ctx2b101b x F s t) (hkj : -q83BC x / DD x ≤ -q83AC x / DD x) :
    0 < ⟪x 5 - x 0, x 6 - x 1⟫ := by
  have G := gf_of_ctx c
  have b := reg2_of_101b c
  have hDD : 0 < DD x := DD_pos F
  obtain ⟨a5, b5, c5⟩ := A114e.obl5_114e c
  have W := A54.wd_of A54.psiPos c.N
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have e := zdict F 5 0 0 1
  simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul] at e
  have e0 : ⟪x 0 - x 1, x 6 - x 1⟫ = q83AC x := rfl
  have es : ⟪x 5 - x 0, x 6 - x 1⟫ = ⟪x 5 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [es, e, e0, a5, b5, c5]
  set g := q83A x / DD x with hg
  set i := -q83AB x / DD x with hi
  set j := -q83AC x / DD x with hj
  set k := -q83BC x / DD x with hk
  set X := q83B x / DD x with hX
  set Y := q83C x / DD x with hY
  have key : (1 - WallEdges.F5 x * (enU x - pp x)) * q83AC x + WallEdges.F5 x * (enU x + mm x) * q83BC x +
      WallEdges.F5 x * hh x * q83C x - q83AC x =
      WallEdges.F5 x * DD x * ((enU x - pp x) * j - (enU x + mm x) * k + hh x * Y) := by
    simp only [j, k, Y]; field_simp; ring
  rw [key]
  have hs := sec_C G (u := enU x) (le_trans zero_le_one b.hu1) hkj
  have hu : 0 < (enU x - pp x) * j - (enU x + mm x) * k + hh x * Y := by
    have hZ := gf_Z G
    have : (pp x + mm x + hh x) * ((enU x - pp x) * j - (enU x + mm x) * k + hh x * Y) =
        QQ x / DD x + (pp x + mm x + hh x) * enU x * (j - k) := by
      linear_combination G.eC
    have h2 : 0 < (pp x + mm x + hh x) * ((enU x - pp x) * j - (enU x + mm x) * k + hh x * Y) := by
      rw [this]; exact hs
    exact pos_of_mul_pos_right h2 hZ.le
  exact mul_pos (mul_pos hF5 hDD) hu

theorem l05_of_114n (c : Ctx2b101b x F s t) (T : ℝ³) (h0 : ⟪x 0 - x 1, T⟫ ≤ ⟪x 5 - x 1, T⟫)
    (hkj : -q83BC x / DD x ≤ -q83AC x / DD x) : LL x T (x 6 - x 1) (x 1 - x 2) 0 5 := by
  have hs := sec5_114n c hkj
  refine ll_of_le_tie ?_ ?_
  · simp only [inner_sub_left] at h0 ⊢; linarith
  · simp only [inner_sub_left] at hs ⊢; linarith

/-! ### 3. strict `z5 > z0` for `D > 0` -/

private theorem rowP_z5s {g i j k X Y p m h Q : ℝ} (G : GF g i j k X Y p m h Q) {θ H R0 d u : ℝ} (hθ0 : 0 < θ)
    (hθ : θ = i - j + k + X) (hH : H = g + 2 * i + X) (hR0 : R0 = H - θ)
    (hd : Q = p * d * (R0 + θ * (1 - θ))) (hd0 : 0 < d) (hR00 : 0 < R0)
    (hD : 0 < h * (1 - θ) - p * R0) (hk3 : m * u ≤ p * d * (R0 + (1 - θ))) :
    0 < (p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k)) := by
  have hZ := gf_Z G
  obtain ⟨-, -, -, -, d5, -⟩ := dict3 G hθ hH hR0
  have a0 : (p + m + h) * (p * g - h * j) = Q + (p + m + h) * m * i := by linear_combination G.eA
  have a2 : (p + m + h) * (-p * i - h * k) = Q - (p + m + h) * m * X := by linear_combination G.eB
  have a6 : (p + m + h) * (-p * j + h * Y) = Q + (p + m + h) * m * k := by linear_combination G.eC
  have key : (p + m + h) * ((p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k))) = (p + h) * Q - u * m * (p * H + h * θ) := by
    linear_combination (p - u) * a0 + (m + u) * a2 + h * a6 - m * G.eB - u * m * d5
  have hP : (p + h) * (R0 + θ * (1 - θ)) - (R0 + (1 - θ)) * (p * H + h * θ) = R0 * (h * (1 - θ) - p * R0) := by
    have hHe : H = R0 + θ := by linarith
    rw [hHe]; ring
  have hmu : u * m * (p * H + h * θ) ≤ p * d * (R0 + (1 - θ)) * (p * H + h * θ) := by
    have := mul_le_mul_of_nonneg_right hk3 (show 0 ≤ p * H + h * θ by
      have hHe : H = R0 + θ := by linarith
      rw [hHe]; linarith only [mul_nonneg G.hp.le hR00.le, mul_pos G.hp hθ0, mul_pos G.hh hθ0, hR00, hθ0])
    linarith
  have : 0 < (p + m + h) * ((p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k))) := by
    rw [key]
    have e : (p + h) * Q - p * d * (R0 + (1 - θ)) * (p * H + h * θ) = p * d * (R0 * (h * (1 - θ) - p * R0)) := by
      rw [hd]; linear_combination (p * d) * hP
    linarith only [mul_pos (mul_pos G.hp hd0) (mul_pos hR00 hD), hmu, e, hd0, hR00, hD]
  exact pos_of_mul_pos_right this hZ.le

/-- `z0 < z5` strictly at `T = pA + hC` when `D > 0` -/
theorem rowsP_strict_114n (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v)
    (hD : 0 < hh x * (1 - th x) - pp x * (sdOf x).R0) :
    ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ <
      ⟪x 5 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ := by
  have c2 := ctx2b_of_w3_101b c
  have G := gf_of_ctx c2
  obtain ⟨hθ, hH⟩ := dict_theta c2
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  have W := A54.wd_of A54.psiPos c2.N
  have hF5 := WallEdges.F5_pos F W.H.hhp
  obtain ⟨-, -, k3⟩ := sc8q_2_101b c2
  have hDD : 0 < DD x := DD_pos F
  obtain ⟨a5, b5, c5⟩ := A114e.obl5_114e c2
  have hD' : 0 < hh x * (1 - (sdOf x).θ) - pp x * (sdOf x).R0 := by simpa [sdOf] using hD
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := a.eR0
  have z5 := rowP_z5s G (u := (sdOf x).u) (d := (sdOf x).d0) a.hθ0 hθ hH hR0
    (by have := a.eQ; rw [a.eP] at this; exact this) a.hd0 (R0pos_114n c hp) hD' k3
  have e0 := zdictA (x := x) (pp x) 0 (hh x)
  have e5 := zdict F 5 (pp x) 0 (hh x)
  have eB : pp x * q83AB x + 0 * q83B x + hh x * q83BC x = DD x * (-pp x * (-q83AB x / DD x) - hh x * (-q83BC x / DD x)) := by
    field_simp; ring
  have eA : pp x * q83A x + 0 * q83AB x + hh x * q83AC x = DD x * (pp x * (q83A x / DD x) - hh x * (-q83AC x / DD x)) := by
    field_simp; ring
  have eC : pp x * q83AC x + 0 * q83BC x + hh x * q83C x = DD x * (-pp x * (-q83AC x / DD x) + hh x * (q83C x / DD x)) := by
    field_simp; ring
  rw [e0, e5, eA, eC]
  rw [eB, a5, b5, c5]
  set z0' := pp x * (q83A x / DD x) - hh x * (-q83AC x / DD x)
  set z2' := -pp x * (-q83AB x / DD x) - hh x * (-q83BC x / DD x)
  set z6' := -pp x * (-q83AC x / DD x) + hh x * (q83C x / DD x)
  have h5 : 0 < (pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2') := z5
  have hu5 : enU x = (sdOf x).u := rfl
  rw [hu5]
  have hF5' := mul_pos hF5 h5
  have : DD x * ((1 - F5 x * ((sdOf x).u - pp x)) * z0' + F5 x * ((sdOf x).u + mm x) * z2' + F5 x * hh x * z6') -
      DD x * z0' = DD x * (F5 x * ((pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2'))) := by
    ring
  have := mul_pos hDD hF5'
  linarith

/-! ### 4. facet 6 incidences and (10) from (13) -/

private theorem inc6_114n (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 5) :
    oblX0 x v * ⟪F.N 6, x 0 - x 1⟫ + (oblX2 x v - 1) * ⟪F.N 6, x 2 - x 1⟫ +
      oblX6 x v * ⟪F.N 6, x 6 - x 1⟫ = 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have h0 : ⟪F.N 6, x v - x 2⟫ = 0 := by
    rw [F.inner_sub 6 v 2]
    rcases hv with rfl | rfl <;> rw [F.zero 6 _ (by decide), F.zero 6 2 (by decide)] <;> ring
  have hr := T.rep v
  have e : x v - x 2 = (oblX0 x v) • (x 0 - x 1) + (oblX2 x v - 1) • (x 2 - x 1) +
      (oblX6 x v) • (x 6 - x 1) := by
    have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; exact hr.trans (by abel)
    rw [show x v - x 2 = (x v - x 1) - (x 2 - x 1) by abel, h1]; module
  rw [e] at h0
  simp only [inner_add_right, real_inner_smul_right] at h0
  linarith

set_option maxHeartbeats 1600000 in
/-- (10) from the rows: the common core, for any `ξ` and view `T = pA + (h + mξ)C` -/
private theorem h10_core (c : W3 x F s t) (hV : 0 < Minimality.A101.V3 x F)
    (hD4 : (sdOf x).m ≤ (sdOf x).D4) (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hmp : (sdOf x).d0 * (1 - th x) ≤ mm x * (1 - ξ))
    (T : ℝ³) (hT : T = pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1))
    (z0 : 0 < ⟪x 0 - x 1, T⟫) (z06 : ⟪x 0 - x 1, T⟫ ≤ ⟪x 6 - x 1, T⟫)
    (z63 : ⟪x 6 - x 1, T⟫ < ⟪x 3 - x 1, T⟫) (l05 : LL x T (x 6 - x 1) (x 1 - x 2) 0 5) :
    (sdOf x).p * (sdOf x).d0 * (1 - (sdOf x).θ) - (sdOf x).u * ((sdOf x).lam - (sdOf x).m) ≤
      (sdOf x).p * (sdOf x).D5 := by
  have c2 := ctx2b_of_w3_101b c
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  have d := scD2_101b c2
  have W := A54.wd_of A54.psiPos c2.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hD4' : mm x * WallEdges.F4 x ≤ 1 - WallEdges.F4 x * enV4 x := by
    have h1 : mm x * WallEdges.F4 x ≤ L4 x := by
      have : mm x ≤ L4 x / F4 x := hD4
      exact (le_div_iff₀ hF4).1 this
    have eV : WallEdges.F4 x * enV4 x = 1 - WallEdges.L4 x := by unfold enV4; field_simp
    linarith
  have h8 : 0 < ⟪F.N 8, T⟫ := by rw [hT]; exact h8_114m c ξ hξ0 hD4'
  have n6 := n6_nonneg_114k c ξ hξ0 hξ1 hV T hT z0 z06 z63 l05 h8
  obtain ⟨a5, b5, c5⟩ := obl5_114e c2
  have o3b : oblX2 x 3 = WallEdges.mm x + (1 - WallEdges.lam x) := by unfold WallEdges.mm; ring
  have o3c : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have o3a : oblX0 x 3 = pp x := rfl
  have i3 := inc6_114n F 3 (Or.inl rfl)
  have i5 := inc6_114n F 5 (Or.inr rfl)
  rw [o3a, o3b, o3c] at i3
  rw [a5, b5, c5] at i5
  have hb : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  obtain ⟨I6, hI6⟩ : ∃ I, ⟪F.N 6, x 0 - x 1⟫ = I * ⟪F.N 6, x 2 - x 1⟫ :=
    ⟨⟪F.N 6, x 0 - x 1⟫ / ⟪F.N 6, x 2 - x 1⟫, by field_simp⟩
  obtain ⟨J6, hJ6⟩ : ∃ J, ⟪F.N 6, x 6 - x 1⟫ = J * ⟪F.N 6, x 2 - x 1⟫ :=
    ⟨⟪F.N 6, x 6 - x 1⟫ / ⟪F.N 6, x 2 - x 1⟫, by field_simp⟩
  set b6 := ⟪F.N 6, x 2 - x 1⟫ with hb6
  rw [hI6, hJ6] at i3 i5
  have hI0' : b6 * (pp x * I6 + (mm x - lam x) + (hh x + lam x) * J6) = 0 := by
    linear_combination i3
  have hI0 : pp x * I6 + (mm x - lam x) + (hh x + lam x) * J6 = 0 := by
    rcases mul_eq_zero.1 hI0' with h | h
    · exact absurd h hb.ne'
    · exact h
  have E5' : b6 * ((1 - F5 x * (enU x - pp x)) * I6 + (F5 x * (enU x + mm x) - 1) + F5 x * hh x * J6) = 0 := by
    linear_combination i5
  have E5 : (1 - F5 x * (enU x - pp x)) * I6 + (F5 x * (enU x + mm x) - 1) + F5 x * hh x * J6 = 0 := by
    rcases mul_eq_zero.1 E5' with h | h
    · exact absurd h hb.ne'
    · exact h
  have hFD : F5 x * D5 x = L5 x := by unfold D5; field_simp
  have hu : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
  have hE5 : F5 x * (lam x * (1 - J6)) = F5 x * (D5 x * (1 - I6)) := by
    linear_combination E5 - F5 x * hI0 - (1 - I6) * hFD - (1 - I6) * hu
  have hE : lam x * (1 - J6) = D5 x * (1 - I6) := mul_left_cancel₀ hF5.ne' hE5
  have n6' : 0 ≤ b6 * (lam x - mm x - (lam x - mm x * ξ) * J6) := by
    have : ⟪F.N 6, T⟫ = b6 * (lam x - mm x - (lam x - mm x * ξ) * J6) := by
      rw [hT]; simp only [inner_add_right, real_inner_smul_right]
      rw [hI6, hJ6]; linear_combination b6 * hI0
    rw [← this]; exact n6
  have h13 : 0 ≤ lam x - mm x - (lam x - mm x * ξ) * J6 := nonneg_of_mul_nonneg_right n6' hb
  have hhm : (sdOf x).h + (sdOf x).m ≤ 1 := by linarith [a.hhη, a.hmL]
  have hmp0 : 0 < (sdOf x).d0 * (1 - th x) := mul_pos a.hd0 (sub_pos.2 a.hθ1)
  have hD5 : 0 < D5 x := d.d5
  have := bound10 (p := pp x) (m := mm x) (h := hh x) (lam := lam x) (u := (sdOf x).u) (mp := (sdOf x).d0 * (1 - th x))
    (ξ := ξ) (J6 := J6) (I6 := I6) (D5 := D5 x) a.hp a.hm a.hmL a.hh hξ0 hξ1 hmp0 hmp hhm b.hu1 hD5 h13
    (by linarith) hE
  show pp x * (sdOf x).d0 * (1 - th x) - (sdOf x).u * (lam x - mm x) ≤ pp x * D5 x
  linarith only [this]

theorem h10_114n (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v) :
    (sdOf x).m ≤ (sdOf x).D4 → (sdOf x).p * (sdOf x).d0 * (1 - (sdOf x).θ) -
      (sdOf x).u * ((sdOf x).lam - (sdOf x).m) ≤ (sdOf x).p * (sdOf x).D5 := by
  intro hD4
  have hV := Vpos_114e c hp
  have c2 := ctx2b_of_w3_101b c
  rcases lt_or_ge (hh x * (1 - th x) - pp x * (sdOf x).R0) 0 with hD | hD
  · obtain ⟨ξ, ξ0, ξ1, hmp, -, z0, z06, z63, z05⟩ := rowsN_114k c hD
    have l05 := l05_of_114n c2 _ (by simp only [inner_sub_left] at z05 ⊢; linarith)
      (kj_114n c (by simpa [sdOf] using hD.le))
    exact h10_core c hV hD4 ξ ξ0 ξ1 hmp _ rfl z0 z06 z63 l05
  · obtain ⟨z0, z06, z63, z05⟩ := rowsP_114i c hD
    have hmp : (sdOf x).d0 * (1 - th x) ≤ mm x * (1 - 0) := by
      have := (sc_c13_101b c2).1
      show (sdOf x).d0 * (1 - th x) ≤ mm x * (1 - 0)
      change enD0 x * (1 - th x) ≤ _
      nlinarith
    have hT : pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1) =
        pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * 0) • (x 6 - x 1) := by
      rw [mul_zero, add_zero]
    have l05 : LL x (pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)) (x 6 - x 1) (x 1 - x 2) 0 5 := by
      rcases hD.eq_or_lt with h0 | h0
      · exact l05_of_114n c2 _ z05 (kj_114n c (by simpa [sdOf] using h0.ge))
      · exact ll_of_lt (by have := rowsP_strict_114n c hp h0; simp only [inner_sub_left] at this ⊢; linarith)
    exact h10_core c hV hD4 0 le_rfl zero_lt_one hmp _ hT z0 z06 z63 l05

/-! ### 5. the split -/

private theorem M_gaps_114n (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v) :
    zM x 2 < zM x 5 ∧ zM x 5 < zM x 6 ∧ zM x 5 < zM x 4 ∧ zM x 5 < zM x 3 := by
  have c2 := ctx2b_of_w3_101b c
  obtain ⟨g1, g2, g3⟩ := raw_gaps_114m c hp (h10_114n c hp)
  have hCR := c.c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hst : 1 < s + t := by
    have := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
    linarith
  have h50 := z50_pos_101b c2
  have r := z3_rel_101b F hCR
  simp only [inner_sub_left] at g1 g2 g3 r h50
  simp only [zM]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hA : 0 < ⟪x 4, x 4 - x 0⟫ - ⟪x 5, x 4 - x 0⟫ := by linarith
  linarith only [mul_pos hs hA, mul_pos (sub_pos.2 hst) h50, r, hs, hA, hst, h50]

/-- (i) `V > 0`, the split with the M gaps of `p < η v` -/
theorem split_Vpos_114n (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v)
    (hV : 0 < Minimality.A101.V3 x F) : Gen.SplitAny F := by
  obtain ⟨ha, hDN⟩ := Vpos_core_101b c hV
  obtain ⟨hx, hy, hf, n2, n6, n8⟩ := wallM_facings_101b c.c.N ha c.ht
  obtain ⟨g25, g53, g34, g46⟩ := wallM_dets_101b c.c.N hDN c.ht
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps_114n c hp
  have h21 := z21_nonneg_101b c
  simp only [zM] at h25 h56 h54 h53
  refine A80.splitMA F c.c.N.1 hx hy hf (a82_repM F) n2 n6 n8 g25 g53 g34 g46 ?_ ?_ ?_ ?_ ?_
  · refine Or.inl ?_
    have e : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
      simp only [inner_sub_left]; ring
    rw [e]; linarith
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)

/-- claim 3 of A114 (`p < η v`), verbatim the statement of `A114L.ResRefl9` -/
theorem claim3_114 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v → Gen.SplitAny F :=
  fun _ _ _ _ c hp => split_Vpos_114n c hp (Vpos_114e c hp)

theorem resRefl9_closed : Minimality.A114L.ResRefl9 := claim3_114

end Minimality.A114n
