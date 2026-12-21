module

public import Minimality.A87
public import Minimality.A79
public import Minimality.A86

@[expose] public section

set_option autoImplicit false

/-!
# A89: the wall branch `1 <= s`, `t < 1`, `V > U` (Astra A82 sec. 1c-2c)  -- SKELETON

Plan: `Ctx` is A83's `Ctx` without `hs : s < 1` (A83 uses `c.hs` only in `scD_n8`; refactor A83 so that `Ctx`
drops `hs` and `scD_n8` takes it as an argument, then `scalarsG` below is `A83.scA_of/sc6_of/sc8_of/sc10_of`).
Branch 1 (A59, `j8_split'`): `huv > 0` or `Guard`.  Branch 2 (guard failure (11) `Q <= η(σ-η)`): split 12536/12/6
at the view `T(L0) = L0 W - I` tilted into `n2 < 0` (`split12536` of A79).
-/

namespace Minimality.A89

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Step A: scalars (A83 dictionary) -/

/-- needs: A83's `scA_of, sc6_of, sc8_of, sc10_of` re-run without `hs` (they never use it). -/
theorem scalarsG (c : Ctx x F s t) :
    ScA (sdOf x) ∧ Sc6 (sdOf x) ∧ Sc8 (sdOf x) ∧ Sc10 (sdOf x) :=
  ⟨scA_of c, sc6_of c, sc8_of c, sc10_of c⟩

/-- (11)-(13): `0 < D5 <= d0` from `Cover11.avoid` with `C5(p) > 0` (A83 `scD_n6`, uses `ht` only). -/
theorem D5_le (c : Ctx x F s t) (ht : t < 1) : 0 < (sdOf x).D5 ∧ (sdOf x).D5 ≤ (sdOf x).d0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero c
  have hP := PP_pos' c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g5 := good_side (c := WallEdges.lam x) (e := e5 x) (Q' := QQ x - D5 x * WallEdges.dlt x) (S := D5 x * PP x - WallEdges.dlt x)
    (q5_pos W) W.H.lamp hp0 hys (by have := scD_n6 c ht; unfold C5 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).1)
  rw [hdl] at g5
  refine ⟨?_, ?_⟩
  · exact div_pos (WallEdges.L5_pos F W.H.hhp W.H.hwall) (WallEdges.F5_pos F W.H.hhp)
  · show D5 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g5]

/-! ## Step B: the A59 branch -/

/-- `s >= 1` gives `J8 < 0`. -/
theorem J8_neg (c : Ctx x F s t) (hs1 : 1 ≤ s) : A59.J8 F < 0 := by
  by_contra h
  exact absurd (A59.s_lt_one F c.N.1 c.N.2.1 c.N.2.2.1 (not_lt.1 h)) (not_lt.2 hs1)

/-- `P4 = M . (x3 - x6) = F4 DD (Q - η B0)/DD <= 0` by edge inequality (4) `Q <= η B0` (same shape as `bridge62`). -/
theorem P4_le (c : Ctx x F s t) : Res236K.P4 x ≤ 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hF4' := hF4.ne'
  have hD' := hD.ne'
  have g := (sc8_of c).q2
  have hT : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have e : Res236K.P4 x = WallEdges.F4 x * DD x * ((sdOf x).Q - (1 - WallEdges.lam x) * (sdOf x).B0) := by
    unfold Res236K.P4
    rw [vecM c, hT, gI F, dlt_zero c]
    simp only [sdOf, enV4, enKa, hc]
    field_simp
    ring
  rw [e]
  have : (sdOf x).Q - (1 - WallEdges.lam x) * (sdOf x).B0 ≤ 0 := by
    have : (sdOf x).lam = WallEdges.lam x := rfl
    simp only [this] at g; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hF4 hD).le this

/-- `(x2 - x0) . (x3 - x6) = η θ > 0` (`W . I = 0` from `dlt = 0`). -/
theorem h02_wall (c : Ctx x F s t) : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hT : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hx : x 2 - x 0 = (0:ℝ) • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by module
  have e : ⟪x 2 - x 0, x 3 - x 6⟫ = (1 - WallEdges.lam x) * WallEdges.chi x := by
    rw [hx, hT, gI F, dlt_zero c]; ring
  have h1 : 0 < WallEdges.chi x := W.hχ
  have h2 := W.H.lam1
  rw [inner_sub_left] at e
  nlinarith [mul_pos (sub_pos.2 h2) h1]

/-- A59.j8_split with `h02` supplied instead of the `a20View` hypothesis. -/
theorem j8_split' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (hP4 : Res236K.P4 x ≤ 0) (hJ : A59.J8 F < 0)
    (hg : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x) : Gen.SplitAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hJ' := (A59.j8_neg_iff F).1 hJ
  by_cases huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
  · exact A59.j8a F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) hJ' h02 hP4 huv
  · push Not at huv
    rcases hg with hg | ⟨h30, h31⟩
    · exact absurd hg (not_lt.2 huv)
    exact A59.j8b F hC.1 hC.2.2.1 hr' (A59.k8_pos F hJ') (A59.h40_of F hCR hq hr) hP4 h30 h31 huv
      (A59.hvD_of F hCR hq hr)

/-- guard failure: `Q <= η(σ - η)` (= (11)), from `huv <= 0` and `¬ Guard` (`z3 - z0 = Q + η(η - σ)`,
`z3 - z1 >= z3 - z0` via `Q >= m u θ > m θ η`, (8)). -/
theorem G11_of (c : Ctx x F s t)
    (hn : ¬ (0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x)) :
    (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)) := by
  have a := scalarsG c
  have W := A54.wd_of A54.psiPos c.N
  have hD := DD_pos F
  have hD' := hD.ne'
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hT : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have h30 : x 3 - x 0 = (1:ℝ) • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + WallEdges.lam x • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have e0 : ⟪x 3 - x 0, x 3 - x 6⟫ =
      DD x * ((sdOf x).Q + (1 - (sdOf x).lam) * ((sdOf x).θ - (sdOf x).lam)) := by
    rw [h30, hT, gI F, dlt_zero c, hc, hQ]
    simp only [sdOf]; ring
  have hZ : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 0 - x 1) =
      (1:ℝ) • WallEdges.Wv x + ((sdOf x).m + (sdOf x).h) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
  have e1 : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 0 - x 1, x 3 - x 6⟫ =
      DD x * ((sdOf x).Q + (1 - (sdOf x).lam) * ((sdOf x).h - ((sdOf x).m + (sdOf x).h) * (sdOf x).θ)) := by
    rw [← real_inner_smul_left, hZ, hT, gI F, dlt_zero c, hc, hQ]
    simp only [sdOf]; ring
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by
    have := a.1.hp; have := a.1.hm; have := a.1.hh; linarith
  have hQmu : (sdOf x).θ * ((sdOf x).m * (sdOf x).u) ≤ (sdOf x).Q := by
    have k3 := a.2.2.2.k3
    have hθ := a.1.hθ0
    have hθ1 := a.1.hθ1
    have hp := a.1.hp; have hd := a.1.hd0; have hR0 := a.1.hR0
    rw [a.1.eQ, a.1.eP]
    nlinarith [mul_le_mul_of_nonneg_left k3 hθ.le, mul_nonneg (mul_pos hp hd).le (mul_nonneg hR0 (sub_nonneg.2 hθ1.le))]
  by_contra hlt
  push Not at hlt
  have hη : 0 < 1 - (sdOf x).lam := by have := a.1.hl1; linarith
  have hu : (1 - (sdOf x).lam) < (sdOf x).u := a.2.1.hηu
  have hm := a.1.hm; have hh := a.1.hh; have hθ := a.1.hθ0; have hθ1 := a.1.hθ1
  have pos0 : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
    rw [e0]; apply mul_pos hD; nlinarith
  have pos1 : 0 < ⟪x 0 - x 1, x 3 - x 6⟫ := by
    have : 0 < ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 0 - x 1, x 3 - x 6⟫ := by
      rw [e1]; apply mul_pos hD
      nlinarith [mul_pos hm hθ, mul_pos hm (sub_pos.2 hu), mul_pos (mul_pos hm hθ) (sub_pos.2 hu),
        mul_pos hh (sub_pos.2 hθ1), mul_pos hη (mul_pos hh (sub_pos.2 hθ1)), mul_pos hη hm, mul_pos hη hh]
    exact pos_of_mul_pos_right this hZp.le
  apply hn
  right
  refine ⟨?_, ?_⟩
  · have h : ⟪x 3 - x 0, x 3 - x 6⟫ = ⟪x 3, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ := inner_sub_left _ _ _
    linarith
  · have h : ⟪x 3 - x 0, x 3 - x 6⟫ = ⟪x 3, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ := inner_sub_left _ _ _
    have h2 : ⟪x 0 - x 1, x 3 - x 6⟫ = ⟪x 0, x 3 - x 6⟫ - ⟪x 1, x 3 - x 6⟫ := inner_sub_left _ _ _
    linarith

/-! ## Step C: scalar estimates under (11) (sec. 2, 2a) -/

/-- the determinant-endpoint parameter `L0 = (η - h)/(p η)` -/
noncomputable def L0 (S : SD) : ℝ := ((1 - S.lam) - S.h) / (S.p * (1 - S.lam))

/-- (13) `h <= η(σ-η)/(Rσ) < η`, `0 < L0 < 1/u`, and `L0 < 1/p`. -/
theorem L0_facts {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S)
    (hG : S.Q ≤ (1 - S.lam) * ((1 - S.θ) - (1 - S.lam))) :
    S.h < 1 - S.lam ∧ 0 < L0 S ∧ L0 S < 1 / S.u ∧ S.p * L0 S < 1 := by
  have hu := sc_u0 a b
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hσ : 0 < 1 - S.θ := by have := a.hθ1; linarith
  have hp := a.hp
  have hd0 := a.hd0
  have hh := a.hh
  have hR1 : 1 < S.R := by
    rw [b.e2]
    have : 0 ≤ S.κ / S.u := div_nonneg a.hκ0 hu.le
    have := b.hv01
    nlinarith
  have h8 : (1 - S.θ) * S.h * S.R ≤ S.Q := by
    have hk4 := k.k4
    have e1 : (1 - S.θ) * (S.h * S.R) ≤ (1 - S.θ) * (S.p * S.d0 * (S.R0 + S.θ)) :=
      mul_le_mul_of_nonneg_left hk4 hσ.le
    rw [a.eQ, a.eP]
    nlinarith [mul_nonneg (mul_pos hp hd0).le (mul_nonneg a.hθ0.le a.hR0)]
  have hhη : S.h < 1 - S.lam := by
    have hQ0 := sc_Q_nn a
    have h1 : (1 - S.θ) * (S.h * S.R) < (1 - S.θ) * (1 - S.lam) := by
      nlinarith [mul_pos hη hη]
    have h2 : S.h * S.R < 1 - S.lam := lt_of_mul_lt_mul_left h1 hσ.le
    nlinarith [mul_pos hh (sub_pos.2 hR1)]
  have hpη : 0 < S.p * (1 - S.lam) := mul_pos hp hη
  have hL0 : 0 < L0 S := div_pos (by linarith) hpη
  refine ⟨hhη, hL0, ?_, ?_⟩
  · unfold L0
    rw [div_lt_div_iff₀ hpη hu]
    have := k.k2
    have := b.hηu
    nlinarith [mul_pos hh (sub_pos.2 b.hηu), mul_pos (sub_pos.2 hhη) hh]
  · unfold L0
    rw [mul_div_assoc', div_lt_one hpη]
    nlinarith [mul_pos hp hh]

/-- (14): the three strict depth gaps at `L0`, as scalars: with `F5 = 1/(u+D5)`,
`(Q - D5 L0'..)`: `z3 - z6 = L Q + η θ`, `z2 - z6 = θ`, `(z5 - z6)/F5 = L Q + u θ - D5 R0` all `> 0` and `z3,z5,z2 > z6`. -/
theorem gaps14_scalar {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) (k : Sc10 S)
    (hG : S.Q ≤ (1 - S.lam) * ((1 - S.θ) - (1 - S.lam))) (d5d : S.D5 ≤ S.d0) :
    0 < L0 S * S.Q + S.u * S.θ - S.D5 * S.R0 := by
  have hu := sc_u0 a b
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hσ : 0 < 1 - S.θ := by have := a.hθ1; linarith
  have hp := a.hp
  have hd0 := a.hd0
  have hh := a.hh
  have hθ := a.hθ0
  have hlam : 0 < S.lam := lt_of_lt_of_le a.hm a.hmL
  have hv0 : 1 < S.v0 := b.hv01
  have hR1 : 1 < S.R := by
    rw [b.e2]
    exact hv0.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hv0).le
      (by linarith only [div_nonneg a.hκ0 hu.le]))
  have hRv : S.v0 ≤ S.R := by
    rw [b.e2]
    exact le_mul_of_one_le_right (zero_lt_one.trans hv0).le
      (by linarith only [div_nonneg a.hκ0 hu.le])
  have hQ0 := sc_Q_nn a
  have h8 : (1 - S.θ) * S.h * S.R ≤ S.Q := by
    have hk4 := k.k4
    have e1 : (1 - S.θ) * (S.h * S.R) ≤ (1 - S.θ) * (S.p * S.d0 * (S.R0 + S.θ)) :=
      mul_le_mul_of_nonneg_left hk4 hσ.le
    rw [a.eQ, a.eP]
    linarith only [e1, mul_nonneg (mul_pos hp hd0).le (mul_nonneg a.hθ0.le a.hR0)]
  have hRlt : S.h * S.R < 1 - S.lam := by
    have h1 : (1 - S.θ) * (S.h * S.R) < (1 - S.θ) * (1 - S.lam) := by
      linarith only [h8, hG, mul_pos hη hη]
    exact lt_of_mul_lt_mul_left h1 hσ.le
  -- K1
  have hmu : S.m * S.u ≤ S.Q + S.p * S.d0 * (1 - S.θ) ^ 2 := by
    have := k.k3
    rw [a.eQ, a.eP]; linarith only [this]
  have K1 : (1 - S.θ) * (S.u * S.R - (1 - S.lam)) ≤ (1 - S.θ) * (S.p * (S.u + S.d0 * (1 - S.θ))) := by
    have hk1 := k.k1
    have e1 : S.u * S.R ≤ S.u * (S.p + S.m) := mul_le_mul_of_nonneg_left hk1 hu.le
    have e2 : (1 - S.θ) * (S.u * S.R) ≤ (1 - S.θ) * (S.u * (S.p + S.m)) :=
      mul_le_mul_of_nonneg_left e1 hσ.le
    have e3 : S.Q ≤ (1 - S.lam) * (1 - S.θ) := by linarith only [hG, mul_pos hη hη]
    have e4 : S.m * S.u * (1 - S.θ) ≤ S.m * S.u := by
      have : 0 ≤ S.m * S.u * S.θ := by have := a.hm; positivity
      linarith only [this]
    linarith only [e2, e3, e4, hmu]
  have K2 : S.u * S.lam ≤ S.v0 * (S.u * S.R - (1 - S.lam)) := by
    have := sc_s2 a b
    linarith only [this, mul_nonneg (mul_pos (show 0 < S.v0 by linarith) hu).le (sub_nonneg.2 hR1.le)]
  have K3 : S.u * S.lam ≤ S.R * (S.p * (S.u + S.d0 * (1 - S.θ))) := by
    have hpos : 0 < S.p * (S.u + S.d0 * (1 - S.θ)) := by positivity
    have e1 : (1 - S.θ) * (S.u * S.lam) ≤ (1 - S.θ) * (S.R * (S.p * (S.u + S.d0 * (1 - S.θ)))) := by
      have : S.v0 * ((1 - S.θ) * (S.u * S.R - (1 - S.lam))) ≤ S.v0 * ((1 - S.θ) * (S.p * (S.u + S.d0 * (1 - S.θ)))) :=
        mul_le_mul_of_nonneg_left K1 (by linarith)
      have e5 : S.v0 * (S.p * (S.u + S.d0 * (1 - S.θ))) ≤ S.R * (S.p * (S.u + S.d0 * (1 - S.θ))) :=
        mul_le_mul_of_nonneg_right hRv hpos.le
      linarith only [this, mul_le_mul_of_nonneg_left K2 hσ.le, mul_le_mul_of_nonneg_left e5 hσ.le]
    exact le_of_mul_le_mul_left e1 hσ
  have hQ1 := g.q1
  -- main
  have hL : L0 S * (S.p * (1 - S.lam)) = (1 - S.lam) - S.h := by
    unfold L0; field_simp
  have hpη : 0 < S.p * (1 - S.lam) := mul_pos hp hη
  have hD : S.D5 * S.R0 ≤ S.d0 * S.R0 := mul_le_mul_of_nonneg_right d5d a.hR0
  have hmain : 0 < (1 - S.lam) * S.p * S.θ * (S.u + S.d0 * (1 - S.θ)) - S.h * S.Q := by
    have hX : S.h * S.u * S.lam < (1 - S.lam) * (S.p * (S.u + S.d0 * (1 - S.θ))) := by
      have hpos : 0 < S.p * (S.u + S.d0 * (1 - S.θ)) := by positivity
      linarith only [mul_lt_mul_of_pos_right hRlt hpos, mul_le_mul_of_nonneg_left K3 hh.le]
    have hX' : S.h * S.u * S.lam * S.θ < (1 - S.lam) * (S.p * (S.u + S.d0 * (1 - S.θ))) * S.θ :=
      mul_lt_mul_of_pos_right hX hθ
    have : S.h * S.Q ≤ S.h * (S.u * S.lam * S.θ) := mul_le_mul_of_nonneg_left hQ1 hh.le
    linarith only [this, hX']
  have hsum : 0 < S.p * (1 - S.lam) * (L0 S * S.Q + S.u * S.θ - S.d0 * S.R0) := by
    have e : S.p * (1 - S.lam) * (L0 S * S.Q + S.u * S.θ - S.d0 * S.R0) =
        (1 - S.lam) * S.p * S.θ * (S.u + S.d0 * (1 - S.θ)) - S.h * S.Q := by
      have e1 : S.p * (1 - S.lam) * (L0 S * S.Q) = ((1 - S.lam) - S.h) * S.Q := by
        rw [← hL]; ring
      have e2 : S.Q = S.p * S.d0 * (S.R0 + S.θ * (1 - S.θ)) := by rw [a.eQ, a.eP]
      calc _ = ((1 - S.lam) - S.h) * S.Q + S.p * (1 - S.lam) * (S.u * S.θ - S.d0 * S.R0) := by
            linear_combination e1
        _ = _ := by rw [e2]; ring
    rw [e]; exact hmain
  have : 0 < L0 S * S.Q + S.u * S.θ - S.d0 * S.R0 := pos_of_mul_pos_right hsum hpη.le
  linarith

/-- (15) transition lemma 2b: `mθ - p R0 <= η (h/d0 - θ)` on a survivor (uses `¬ LexAny` and the open convex
region argument in the plane `n2 = 0`) -- GEOMETRIC, the hard step. -/
def Trans15 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx x F s t → t < 1 → 1 ≤ s →
    (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)) →
    (sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)

/-! ## Step D: the view and the split -/

/-- the view `T(L) = L W - I` -/
noncomputable def Tv (x : Fin 7 → ℝ³) (L : ℝ) : ℝ³ := L • WallEdges.Wv x - (x 0 - x 2)

/-- `p L0 η = η - h` -/
theorem L0_eq {S : SD} (a : ScA S) : S.p * L0 S * (1 - S.lam) = (1 - S.lam) - S.h := by
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hp := a.hp
  unfold L0; field_simp

theorem Tn2 (c : Ctx x F s t) (L : ℝ) : ⟪F.N 2, Tv x L⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right, WallEdges.nW2 F W.H.h2, WallEdges.n2_a2 F]; ring

theorem Tn3 (c : Ctx x F s t) (L : ℝ) (hL : L * enU x < 1) : ⟪F.N 3, Tv x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have h1 := en_ua W
  have ha := en_a3 F
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right, ← h1]
  nlinarith

theorem Tn4 (c : Ctx x F s t) (L : ℝ) (hL : 0 < L) : ⟪F.N 4, Tv x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have h1 := WallEdges.nW4_le F W.H.h4
  have h2 : 0 < ⟪F.N 4, x 0 - x 2⟫ := by
    rw [F.inner_sub 4 0 2, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right]
  nlinarith [mul_nonneg hL.le (neg_nonneg.2 h1)]

theorem Tn6 (c : Ctx x F s t) (L : ℝ) (hL : 0 < L) : 0 < ⟪F.N 6, Tv x L⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hL5 := WallEdges.L5_pos F W.H.hhp W.H.hwall
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hn := WallEdges.nW6 F W.H.hS
  have h5 : WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.L5 x * ⟪F.N 6, x 0 - x 2⟫ = 0 := by
    have := congrArg (fun v => ⟪F.N 6, v⟫) (WallEdges.id3 F W.H.hhp W.H.hwall)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at this; linarith
  have hI : ⟪F.N 6, x 0 - x 2⟫ = -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x := by
    field_simp; linarith
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right, hI]
  have : L * ⟪F.N 6, WallEdges.Wv x⟫ - -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x =
      L * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ / WallEdges.L5 x := by ring
  rw [this]; positivity

theorem Tn8 (F : S0xFac 9 s0x_S24 x) (L : ℝ)
    (hL : oblX0 x 3 * L * (1 - WallEdges.lam x) = (1 - WallEdges.lam x) - WallEdges.hh x) :
    oblX0 x 3 * ⟪F.N 8, Tv x L⟫ =
      (oblX0 x 3 + WallEdges.mm x + WallEdges.hh x) * ⟪F.N 8, x 2 - x 1⟫ := by
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - WallEdges.lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide),
      F.zero 8 6 (by decide)]; ring
  have e1 : ⟪F.N 8, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 8, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 8, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 8, x 6 - x 2⟫ = ⟪F.N 8, x 6 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have e02 : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 0 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [e62] at hW
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right, e02]
  linear_combination (oblX0 x 3 * L - 1) * hW + (⟪F.N 8, x 6 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫) * hL + e1

/-- scalar form of the depth rows at `T(L)` (raw inner products, `DD`-scaled) -/
theorem Tz2 (c : Ctx x F s t) (L : ℝ) : ⟪x 2 - x 6, Tv x L⟫ = DD x * (sdOf x).θ := by
  have hD := (DD_pos F).ne'
  have hT : Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold Tv; module
  have hv : x 2 - x 6 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (-1:ℝ) • (x 6 - x 2) := by module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  rw [hv, hT, gI F, dlt_zero c, hc]
  simp only [sdOf]; ring

theorem Tz3 (c : Ctx x F s t) (L : ℝ) :
    ⟪x 3 - x 6, Tv x L⟫ = DD x * (L * (sdOf x).Q + (1 - (sdOf x).lam) * (sdOf x).θ) := by
  have hD := (DD_pos F).ne'
  have hT : Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold Tv; module
  have hv : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  rw [hv, hT, gI F, dlt_zero c, hc, hQ]
  simp only [sdOf]; ring

theorem Tz5 (c : Ctx x F s t) (L : ℝ) :
    ⟪x 5 - x 6, Tv x L⟫ = DD x * (WallEdges.F5 x * (L * (sdOf x).Q + (sdOf x).u * (sdOf x).θ -
      (sdOf x).D5 * (sdOf x).R0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hD := (DD_pos F).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hT : Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold Tv; module
  have hv : x 5 - x 6 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) + (-1:ℝ) • (x 6 - x 2) := by
    have := vec5 c
    rw [show x 5 - x 6 = (x 5 - x 2) - (x 6 - x 2) by abel, this]; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  have hFu : WallEdges.F5 x * (sdOf x).u + WallEdges.L5 x = 1 := by
    simp only [sdOf, enU]; field_simp; ring
  have hLD : WallEdges.L5 x = WallEdges.F5 x * (sdOf x).D5 := by
    simp only [sdOf, A54.D5]; field_simp
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  have hθ : th x = (sdOf x).θ := rfl
  rw [hθ] at hc
  rw [hv, hT, gI F, dlt_zero c]
  rw [hH, hQ, hc, hR0]
  linear_combination ((-(sdOf x).H + (sdOf x).θ) * DD x) * hLD + (-(sdOf x).θ * DD x) * hFu

theorem Tz6 (c : Ctx x F s t) (L : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 6 - x 1, Tv x L⟫ =
      DD x * (L * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ) := by
  have hD := (DD_pos F).ne'
  have hT : Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold Tv; module
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + ((sdOf x).p + (sdOf x).m) • (x 6 - x 2) := by
    rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [← real_inner_smul_left, hv, hT, gI F, dlt_zero c, hH, hQ, hc]
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  rw [hR0]
  simp only [sdOf]; ring

/-- `Tv x L = -xs A + y B + f C` with `xs = 1 - pL, y = 1 + mL, f = hL` (`Wv = pA + mB + hC`, `A - B = I`). -/
theorem Tv_frame (F : S0xFac 9 s0x_S24 x) (L : ℝ) :
    Tv x L = -(1 - (sdOf x).p * L) • (x 0 - x 1) + (1 + (sdOf x).m * L) • (x 2 - x 1) +
      ((sdOf x).h * L) • (x 6 - x 1) := by
  unfold Tv
  rw [WallEdges.Wv_rep F]
  simp only [sdOf, pp]
  module

theorem S53_alg (p h lam L5 F5 D5 u L : ℝ) (hL : p * L * (1 - lam) = (1 - lam) - h)
    (hFu : F5 * u + L5 = 1) (hLD : L5 = F5 * D5) :
    (1 - lam) * p * ((p - (L5 + p * F5)) * (h * L) + ((h + lam) - F5 * h) * (1 - p * L)) =
      h * F5 * ((p + h - (1 - lam)) * D5 + p * (u - (1 - lam))) := by
  linear_combination ((p - (L5 + p * F5)) * h - ((h + lam) - F5 * h) * p) * hL +
    h * (p + h - (1 - lam)) * hLD - h * p * hFu

theorem Tdet53 (F : S0xFac 9 s0x_S24 x) (L : ℝ) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (Tv x L) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) *
        ((oblX0 x 3 - oblX0 x 5) * (WallEdges.hh x * L) +
          (oblX6 x 3 - oblX6 x 5) * (1 - oblX0 x 3 * L)) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E53 : x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, coord_eq F 3, coord_eq F 5]; module
  rw [det3_cc E53 hB (Tv_frame F L)]
  simp only [sdOf, pp]; ring

theorem Tdet36 (F : S0xFac 9 s0x_S24 x) (L : ℝ) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (Tv x L) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) *
        ((-oblX0 x 3) * (WallEdges.hh x * L) + (1 - oblX6 x 3) * (1 - oblX0 x 3 * L)) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  rw [det3_cc E36 hB (Tv_frame F L)]
  simp only [sdOf, pp]; ring

theorem Tdet36A (F : S0xFac 9 s0x_S24 x) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1)) ↔
      0 < (1 - oblX6 x 3) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hnA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have key : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1)) =
      (1 - oblX6 x 3) * (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
    rw [det3_cc E36 hB hnA]; ring
  rw [key]
  exact ⟨fun h => (mul_pos_iff_of_pos_right hdd2).1 h, fun h => mul_pos h hdd2⟩

/-- the strict conditions at `T(L0)`; `hz6` (`z6 > 0`) is a hypothesis (from `trans15`). -/
theorem T0_strict (c : Ctx x F s t) (ht : t < 1) (hs1 : 1 ≤ s)
    (hG : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)))
    (hz6 : 0 < L0 (sdOf x) * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ) :
    0 < 1 - (sdOf x).p * L0 (sdOf x) ∧ 0 < L0 (sdOf x) ∧
    ⟪F.N 2, Tv x (L0 (sdOf x))⟫ = 0 ∧ ⟪F.N 3, Tv x (L0 (sdOf x))⟫ < 0 ∧ ⟪F.N 4, Tv x (L0 (sdOf x))⟫ < 0 ∧
    0 < ⟪F.N 6, Tv x (L0 (sdOf x))⟫ ∧ ⟪F.N 8, Tv x (L0 (sdOf x))⟫ < 0 ∧
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (Tv x (L0 (sdOf x))) ∧
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (Tv x (L0 (sdOf x))) = 0 ∧
    0 < ⟪x 2 - x 6, Tv x (L0 (sdOf x))⟫ ∧ 0 < ⟪x 5 - x 6, Tv x (L0 (sdOf x))⟫ ∧
    0 < ⟪x 3 - x 6, Tv x (L0 (sdOf x))⟫ ∧ 0 < ⟪x 6 - x 1, Tv x (L0 (sdOf x))⟫ := by
  obtain ⟨a1, a2, a3, a4⟩ := scalarsG c
  obtain ⟨hhη, hL0, hLu, hpL⟩ := L0_facts a1 a2 a4 hG
  obtain ⟨hD5, hD5d⟩ := D5_le c ht
  have hLe := L0_eq a1
  have W := A54.wd_of A54.psiPos c.N
  have hD := DD_pos F
  have hu := sc_u0 a1 a2
  have hη : 0 < 1 - (sdOf x).lam := by have := a1.hl1; linarith
  have hp := a1.hp
  have hh := a1.hh
  have hm := a1.hm
  have hθ := a1.hθ0
  have hQ0 := sc_Q_nn a1
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hLe' : oblX0 x 3 * L0 (sdOf x) * (1 - WallEdges.lam x) = (1 - WallEdges.lam x) - WallEdges.hh x := hLe
  refine ⟨by linarith, hL0, Tn2 c _, Tn3 c _ ((lt_div_iff₀ hu).1 hLu), Tn4 c _ hL0,
    Tn6 c _ hL0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Tn8 F _ hLe'
    have hb := (A59.j8_neg_iff F).1 (J8_neg c hs1)
    have hZ : 0 < oblX0 x 3 + WallEdges.mm x + WallEdges.hh x := by
      have := hp; have := hm; have := hh
      simp only [sdOf, pp] at *; linarith
    have hp' : 0 < oblX0 x 3 := hp
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hp'.le hn, mul_neg_of_pos_of_neg hZ hb]
  · rw [Tdet53 F]
    apply mul_pos hdd2
    have hF5 := WallEdges.F5_pos F W.H.hhp
    have hX05 : oblX0 x 5 = WallEdges.L5 x + oblX0 x 3 * WallEdges.F5 x := by unfold WallEdges.L5; ring
    have hX65 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
      have hh0 : WallEdges.hh x ≠ 0 := hh.ne'
      unfold WallEdges.F5; field_simp
    have hX63 : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
    have hFu : WallEdges.F5 x * enU x + WallEdges.L5 x = 1 := by
      simp only [enU]; field_simp; ring
    have hLD : WallEdges.L5 x = WallEdges.F5 x * A54.D5 x := by
      simp only [A54.D5]; field_simp
    have key := S53_alg (oblX0 x 3) (WallEdges.hh x) (WallEdges.lam x) (WallEdges.L5 x) (WallEdges.F5 x)
      (A54.D5 x) (enU x) (L0 (sdOf x)) hLe' hFu hLD
    rw [hX05, hX65, hX63]
    have hk2 := a4.k2
    have hηu := a2.hηu
    have hD5' : 0 < A54.D5 x := hD5
    have hrhs : 0 < WallEdges.hh x * WallEdges.F5 x * ((oblX0 x 3 + WallEdges.hh x - (1 - WallEdges.lam x)) *
        A54.D5 x + oblX0 x 3 * (enU x - (1 - WallEdges.lam x))) := by
      have h1 : 0 < oblX0 x 3 + WallEdges.hh x - (1 - WallEdges.lam x) := by
        simp only [sdOf, pp] at hk2 hηu ⊢; linarith
      have h2 : 0 < enU x - (1 - WallEdges.lam x) := by simp only [sdOf] at hηu ⊢; linarith
      have hh' : 0 < WallEdges.hh x := hh
      have hp' : 0 < oblX0 x 3 := hp
      positivity
    have hη' : 0 < 1 - WallEdges.lam x := hη
    have hp' : 0 < oblX0 x 3 := hp
    have : 0 < (1 - WallEdges.lam x) * oblX0 x 3 * ((oblX0 x 3 - (WallEdges.L5 x + oblX0 x 3 * WallEdges.F5 x)) *
        (WallEdges.hh x * L0 (sdOf x)) + ((WallEdges.hh x + WallEdges.lam x) - WallEdges.F5 x * WallEdges.hh x) *
        (1 - oblX0 x 3 * L0 (sdOf x))) := by rw [key]; exact hrhs
    exact pos_of_mul_pos_right this (mul_pos hη' hp').le
  · rw [Tdet36 F, show (-oblX0 x 3) * (WallEdges.hh x * L0 (sdOf x)) +
        (1 - oblX6 x 3) * (1 - oblX0 x 3 * L0 (sdOf x)) = 0 from ?_]
    · ring
    · have hs : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
      have hη' : (1 - WallEdges.lam x) ≠ 0 := hη.ne'
      apply mul_left_cancel₀ hη'
      rw [hs]
      linear_combination (-(1 - WallEdges.lam x)) * hLe'
  · rw [Tz2 c]; exact mul_pos hD hθ
  · rw [Tz5 c]
    have hF5 := WallEdges.F5_pos F W.H.hhp
    exact mul_pos hD (mul_pos hF5 (gaps14_scalar a1 a2 a3 a4 hG hD5d))
  · rw [Tz3 c]
    exact mul_pos hD (by nlinarith [mul_pos hη hθ, mul_nonneg hL0.le hQ0])
  · have h := Tz6 c (L0 (sdOf x))
    have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith
    have : 0 < ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 6 - x 1, Tv x (L0 (sdOf x))⟫ := by
      rw [h]; exact mul_pos hD hz6
    exact pos_of_mul_pos_right this hZ.le

/-- (3): `p σ <= u` (from `p <= y*`) -/
theorem p_sigma_le_u (c : Ctx x F s t) : (sdOf x).p * (1 - (sdOf x).θ) ≤ (sdOf x).u := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : 0 < ⟪F.N 3, x 6 - x 2⟫ := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hl1 := W.H.lam1
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - WallEdges.lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hys : ys F = (a - WallEdges.lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hae3 : 0 < a - th x * e := by nlinarith
  have hpy : pp x ≤ (a - WallEdges.lam x * e) / (a - th x * e) := by rw [← hys]; exact c.R.1
  rw [le_div_iff₀ hae3] at hpy
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  show pp x * (1 - th x) ≤ enU x
  rw [hu, le_div_iff₀ ha]
  nlinarith [mul_nonneg hp0.le (mul_nonneg hth0.le (sub_nonneg.2 hae.le))]

theorem z6_alg {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S)
    (hG : S.Q ≤ (1 - S.lam) * ((1 - S.θ) - (1 - S.lam))) (hps : S.p * (1 - S.θ) ≤ S.u)
    (h15 : S.m * S.θ - S.p * S.R0 ≤ (1 - S.lam) * (S.h / S.d0 - S.θ)) :
    0 < L0 S * S.Q + S.p * S.R0 - S.m * S.θ := by
  have hu := sc_u0 a b
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hσ : 0 < 1 - S.θ := by have := a.hθ1; linarith
  have hp := a.hp
  have hd0 := a.hd0
  have hh := a.hh
  have hθ := a.hθ0
  have hm := a.hm
  have hR0 := a.hR0
  have hR1 : 1 < S.R := by
    rw [b.e2]
    exact b.hv01.trans_le (le_mul_of_one_le_right (zero_lt_one.trans b.hv01).le
      (by linarith only [div_nonneg a.hκ0 hu.le]))
  have hRv : S.v0 ≤ S.R := by
    rw [b.e2]
    exact le_mul_of_one_le_right (zero_lt_one.trans b.hv01).le
      (by linarith only [div_nonneg a.hκ0 hu.le])
  have hRp : S.p < S.R := lt_of_lt_of_le b.hpv0 hRv
  have hL0 := (L0_facts a b k hG).2.1
  have hLe := L0_eq a
  have hQmu : S.θ * (S.m * S.u) ≤ S.Q := by
    have k3 := k.k3
    rw [a.eQ, a.eP]
    linarith only [mul_le_mul_of_nonneg_left k3 hθ.le, mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 (sub_nonneg.2 a.hθ1.le))]
  have hQpos : 0 < S.Q := by
    rw [a.eQ, a.eP]
    exact mul_pos (mul_pos hp hd0) (add_pos_of_nonneg_of_pos hR0 (mul_pos hθ hσ))
  have h8 : (1 - S.θ) * (S.h * S.R) ≤ S.Q := by
    have e1 : (1 - S.θ) * (S.h * S.R) ≤ (1 - S.θ) * (S.p * S.d0 * (S.R0 + S.θ)) :=
      mul_le_mul_of_nonneg_left k.k4 hσ.le
    rw [a.eQ, a.eP]
    linarith only [e1, mul_nonneg (mul_pos hp hd0).le (mul_nonneg a.hθ0.le a.hR0)]
  have s1 : (1 - S.θ) * S.h * S.R ≤ (1 - S.lam) * ((1 - S.θ) - (1 - S.lam)) := by linarith only [h8, hG]
  have s2 : (1 - S.lam) * ((1 - S.θ) * S.R - (1 - S.θ) + (1 - S.lam)) ≤ (1 - S.θ) * ((1 - S.lam) - S.h) * S.R := by
    linarith only [s1]
  have hση : 0 ≤ (1 - S.θ) * (S.R - 1) := mul_nonneg hσ.le (by linarith)
  have s3 : S.p * (1 - S.θ) * (1 - S.lam) ^ 2 ≤ (1 - S.θ) * ((1 - S.lam) - S.h) * S.R * S.u := by
    have t1 := mul_le_mul_of_nonneg_right s2 hu.le
    have t2 : (1 - S.lam) * S.u * (1 - S.lam) ≤ (1 - S.lam) * S.u * ((1 - S.θ) * S.R - (1 - S.θ) + (1 - S.lam)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos hη hu).le
      linarith only [hση]
    have t3 := mul_le_mul_of_nonneg_right hps (mul_pos hη hη).le
    linarith only [t1, t2, t3]
  have s4 : S.p * (1 - S.lam) ^ 2 ≤ ((1 - S.lam) - S.h) * S.R * S.u := by
    have : (1 - S.θ) * (S.p * (1 - S.lam) ^ 2) ≤ (1 - S.θ) * (((1 - S.lam) - S.h) * S.R * S.u) := by linarith only [s3]
    exact le_of_mul_le_mul_left this hσ
  have hC : 1 - S.lam ≤ L0 S * (S.u * S.R) := by
    have hpη : 0 < S.p * (1 - S.lam) := mul_pos hp hη
    have e : S.p * (1 - S.lam) * (L0 S * (S.u * S.R)) = ((1 - S.lam) - S.h) * S.R * S.u := by
      linear_combination (S.u * S.R) * hLe
    have : S.p * (1 - S.lam) * (1 - S.lam) ≤ S.p * (1 - S.lam) * (L0 S * (S.u * S.R)) := by
      rw [e]; linarith
    exact le_of_mul_le_mul_left this hpη
  have hR : 0 < S.R := by linarith
  rcases le_or_gt (S.m * S.θ - S.p * S.R0) 0 with hD | hD
  · linarith only [hD, mul_pos hL0 hQpos]
  · have hX : (S.h / S.d0) * S.d0 = S.h := div_mul_cancel₀ _ hd0.ne'
    have hXR : (S.h / S.d0) * S.R ≤ S.p * (S.R0 + S.θ) := by
      have : (S.h / S.d0) * S.R * S.d0 ≤ S.p * (S.R0 + S.θ) * S.d0 := by
        linarith only [congrArg (S.R * ·) hX, k.k4]
      exact le_of_mul_le_mul_right this hd0
    have hD2 : (S.m * S.θ - S.p * S.R0) * S.R ≤ (1 - S.lam) * (S.p * S.R0) := by
      have t1 := mul_le_mul_of_nonneg_right h15 hR.le
      have t2 := mul_le_mul_of_nonneg_left hXR hη.le
      have t3 : 0 ≤ (1 - S.lam) * (S.θ * (S.R - S.p)) :=
        mul_nonneg hη.le (mul_nonneg hθ.le (by linarith))
      linarith
    have hD3 : (S.m * S.θ - S.p * S.R0) * S.R < (1 - S.lam) * (S.m * S.θ) := by
      have := mul_lt_mul_of_pos_left (show S.p * S.R0 < S.m * S.θ by linarith) hη
      linarith
    have e := mul_nonneg (sub_nonneg.2 hC) (mul_pos hm hθ).le
    have hLQ : L0 S * (S.θ * (S.m * S.u)) ≤ L0 S * S.Q := mul_le_mul_of_nonneg_left hQmu hL0.le
    have h5 : (S.m * S.θ - S.p * S.R0) * S.R < (L0 S * (S.θ * (S.m * S.u))) * S.R := by
      have : (L0 S * (S.θ * (S.m * S.u))) * S.R = (L0 S * (S.u * S.R) - (1 - S.lam)) * (S.m * S.θ) +
          (1 - S.lam) * (S.m * S.θ) := by ring
      rw [this]; linarith
    have h6 := lt_of_mul_lt_mul_right h5 hR.le
    linarith

/-- (15) => `z6 > 0` at `L0` (Astra A82 sec. 2b, last paragraph) -/
theorem z6_of_trans15 (c : Ctx x F s t)
    (hG : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)))
    (h15 : (sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    0 < L0 (sdOf x) * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ := by
  obtain ⟨a1, a2, a3, a4⟩ := scalarsG c
  exact z6_alg a1 a2 a4 hG (p_sigma_le_u c) h15

/-- **the wall branch `1 <= s`** (uses `trans15`) -/
theorem wall_s_ge (h15 : Trans15) (c : Ctx x F s t) (ht : t < 1) (hs1 : 1 ≤ s) : Gen.SplitAny F := by
  have a := scalarsG c
  by_cases hg : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x
  · exact j8_split' F c.N.1 c.N.2.1 c.N.2.2.1 (h02_wall c) (P4_le c) (J8_neg c hs1) hg
  · have hG := G11_of c hg
    have hz6 := z6_of_trans15 c hG (h15 x F s t c ht hs1 hG)
    obtain ⟨hxs, hL, n2, n3, n4, n6, n8, g53, g36, z2, z5, z3, z1⟩ := T0_strict c ht hs1 hG hz6
    have hy : 0 < 1 + (sdOf x).m * L0 (sdOf x) := by
      have := a.1.hm; positivity
    have hf : 0 < (sdOf x).h * L0 (sdOf x) := by
      have := a.1.hh; positivity
    refine A86.shiftSplitLex12536 F c.N.1 hxs hy hf (Tv_frame F _) ?_ n3 n4 n6 (Or.inl (neg_pos.2 n8)) g53
      (Or.inr ⟨g36, Or.inl ?_⟩) z2 z5 z3 z1
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [n2]; simp
      · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
        linarith [F.neg 2 1 (by decide)]
    · exact (Tdet36A F).2 (by obtain ⟨h1, -⟩ := L0_facts a.1 a.2.1 a.2.2.2 hG; simp only [sdOf] at h1 ⊢; unfold WallEdges.hh at h1; linarith)


/-- **The wall remainder** after A89: `V <= U` or `t >= 1` (the `s >= 1` branch with `V > U`, `t < 1` is
`wall_s_ge`, modulo the transition lemma `Trans15`). -/
def ResRefl4 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x) (1 - WallEdges.lam x) (e4 x) →
  ¬ StrictTan x F → ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ →
  WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ →
  (⟪F.N 3, x 6 - x 2⟫ ≤ 0 ∨ 1 ≤ t) → False

theorem resRefl3_of (h4 : ResRefl4) (h15 : Trans15) : A87.ResRefl3 := by
  intro x F s t hN hC h12 hS hd hχ hor
  by_cases hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  · by_cases ht : t < 1
    · rcases hor with h | h | h
      · linarith
      · exact A48b.noSplit_of_dom F hN.1 (wall_s_ge h15 ⟨hN, hC, h12, hd, hχ, hV⟩ ht h)
      · linarith
    · exact h4 x F s t hN hC h12 hS hd hχ (Or.inr (not_lt.1 ht))
  · exact h4 x F s t hN hC h12 hS hd hχ (Or.inl (not_lt.1 hV))

end Minimality.A89
