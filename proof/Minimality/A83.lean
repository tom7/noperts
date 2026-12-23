module

public import Minimality.A82

@[expose] public section

set_option autoImplicit false

/-!
# A83: the five depth rows of `A82.wall_split_st` (Astra A80 sec. 2)

Normalised scalars (`|E|^2 = 1`, `E = x6 - x2`) are collected in `SD`; the geometric facts
(6)-(13) are the lemmas `sc*_of`; the pure real algebra (14), (16), (17) is `depth_gaps`.
-/

namespace Minimality.A83

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- the normalised wall scalars -/
structure SD where
  p : ℝ
  m : ℝ
  h : ℝ
  κ : ℝ
  u : ℝ
  v : ℝ
  R : ℝ
  lam : ℝ
  θ : ℝ
  d0 : ℝ
  Q : ℝ
  B0 : ℝ
  v0 : ℝ
  D4 : ℝ
  D5 : ℝ
  H : ℝ
  R0 : ℝ
  P : ℝ
  L : ℝ

/-- the data of the wall point, normalised by `|E|^2 = DD x` -/
noncomputable def sdOf (x : Fin 7 → ℝ³) : SD where
  p := pp x
  m := WallEdges.mm x
  h := WallEdges.hh x
  κ := enKa x
  u := enU x
  v := enV4 x
  R := enRR x
  lam := WallEdges.lam x
  θ := th x
  d0 := enD0 x
  Q := QQ x / DD x
  B0 := enV4 x * (1 - th x) + enKa x
  v0 := WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x))
  D4 := D4 x
  D5 := D5 x
  H := ⟪x 0 - x 2, x 0 - x 2⟫ / DD x
  R0 := ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x
  P := PP x / DD x
  L := enV4 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) - enKa x * th x

/-- signs and identities: `0 < θ < 1`, `0 <= κ < m <= λ`, `0 < h <= η`, `R0 >= 0`, `Q = p d0 P`, ... -/
structure ScA (S : SD) : Prop where
  hp : 0 < S.p
  hm : 0 < S.m
  hκ0 : 0 ≤ S.κ
  hκm : S.κ < S.m
  hmL : S.m ≤ S.lam
  hh : 0 < S.h
  hhη : S.h ≤ 1 - S.lam
  hθ0 : 0 < S.θ
  hθ1 : S.θ < 1
  hl1 : S.lam < 1
  hd0 : 0 < S.d0
  hH : 0 < S.H
  hR0 : 0 ≤ S.R0
  eR : S.R = S.v + S.κ
  eR0 : S.R0 = S.H - S.θ
  eP : S.P = S.R0 + S.θ * (1 - S.θ)
  eQ : S.Q = S.p * S.d0 * S.P
  eB0 : S.B0 = S.v * (1 - S.θ) + S.κ
  eL : S.L = S.v * S.R0 - S.κ * S.θ

/-- (6): `η < u < 1 < v0 <= v`, `η/u + λ/v0 = 1`, `R = v0 (1 + κ/u)`, and (7) `p < v0` -/
structure Sc6 (S : SD) : Prop where
  hηu : 1 - S.lam < S.u
  hu1 : S.u < 1
  hv01 : 1 < S.v0
  hv0v : S.v0 ≤ S.v
  e1 : (1 - S.lam) / S.u + S.lam / S.v0 = 1
  e2 : S.R = S.v0 * (1 + S.κ / S.u)
  hpv0 : S.p < S.v0

/-- (8) the two edge inequalities, (9) the Gram cofactor bounds -/
structure Sc8 (S : SD) : Prop where
  q1 : S.Q ≤ S.u * S.lam * S.θ
  q2 : S.Q ≤ (1 - S.lam) * S.B0
  c1 : (1 - S.θ) * S.d0 ≤ S.m
  c2 : S.θ * S.d0 ≤ S.h
  c3 : S.p * S.d0 * S.R0 ≤ S.m * S.h

/-- (10), (12): the two cap inequalities -/
structure Sc10 (S : SD) : Prop where
  k1 : S.R ≤ S.p + S.m
  k2 : S.u ≤ S.p + S.h
  k3 : S.m * S.u ≤ S.p * S.d0 * (S.R0 + (1 - S.θ))
  k4 : S.h * S.R ≤ S.p * S.d0 * (S.R0 + S.θ)
  k12 : S.θ * S.R ≤ S.p * S.H

/-- (13): `0 < D4, D5 <= d0` (from Cover11) -/
structure ScD (S : SD) : Prop where
  d5 : 0 < S.D5
  d4 : 0 < S.D4
  d5d : S.D5 ≤ S.d0
  d4d : S.D4 ≤ S.d0

/-! ## geometric facts -/

/-- the wall context: ResRefl2's hypotheses, `V > U`, `s, t < 1` -/
structure Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  N : N2Hyp x F s t
  C : Cover11 (B5 x) (B4 x) (pp x) (ys F)
  R : Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x)
        (1 - WallEdges.lam x) (e4 x)
  d : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫
  χ : WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫
  hV : 0 < ⟪F.N 3, x 6 - x 2⟫

theorem DD_pos (F : S0xFac 9 s0x_S24 x) : 0 < DD x := WallEdges.D_pos F

theorem dlt_zero (c : Ctx x F s t) : dlt x = 0 := by
  have h := c.d
  have e : Tie236.Vv x = -WallEdges.Wv x := WallEdges.Vv_eq_neg x
  rw [e] at h
  simp only [inner_neg_right] at h
  have hd : dlt x = -⟪x 0 - x 2, WallEdges.Wv x⟫ := rfl
  rw [hd]
  have : ⟪x 0 - x 2, WallEdges.Wv x⟫ = ⟪x 0, WallEdges.Wv x⟫ - ⟪x 2, WallEdges.Wv x⟫ := inner_sub_left _ _ _
  linarith

theorem PP_pos' (c : Ctx x F s t) : 0 < PP x := by
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h1 : pp x ≤ ys F := c.R.1
  rcases (PP_nonneg (x := x)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hJ : Jv x = 0 := inner_self_eq_zero.1 h.symm
    have : ys F = 0 := by unfold ys s3; rw [hJ]; simp
    linarith

private theorem kap_lt (c : Ctx x F s t) : enKa x < WallEdges.mm x := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hbb : oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) := by
    unfold enKa WallEdges.K4; field_simp; ring
  by_contra hc; push Not at hc
  linarith only [mul_nonneg hF4.le (sub_nonneg.2 hc), hb, hbb, hF4, hc]

theorem scA_of (c : Ctx x F s t) : ScA (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hP := PP_pos' c
  have hQ : 0 < QQ x := W.H.Qp
  have hdl := dlt_zero c
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have hth : th x = chi x / DD x := rfl
  have hI : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hAA := en_AA F
  refine ⟨hp0, WallEdges.mm_pos F W.H.hO W.H.hR, div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le,
    kap_lt c, ?_, WallEdges.hh_pos F W.H.hO W.H.hR, ?_, A54.th_pos W, A54.th_lt W, W.H.lam1, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show WallEdges.mm x ≤ WallEdges.lam x
    have := W.H.hq; unfold WallEdges.mm; linarith
  · show WallEdges.hh x ≤ 1 - WallEdges.lam x
    have := W.H.hr; unfold WallEdges.hh; linarith
  · show 0 < enD0 x
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    exact div_pos hQ (mul_pos hp0 hP)
  · exact div_pos hI hD
  · show 0 ≤ ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x
    rw [hth, ← sub_div]; exact div_nonneg (by have := c.χ; linarith) hD.le
  · show PP x / DD x = (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) + th x * (1 - th x)
    rw [hAA, hc]; field_simp; ring
  · show QQ x / DD x = pp x * enD0 x * (PP x / DD x)
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    field_simp

/-- `u = (a - λ e)/a`, `v0 = (a - λ e)/(a - e)` with `a = n3(I)`, `e = n3(E)` -/
theorem sc6_of (c : Ctx x F s t) : Sc6 (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : 0 < ⟪F.N 3, x 6 - x 2⟫ := c.hV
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
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith only [hua]
  have hae' : 0 < a - e := by linarith
  have hd : enU x - (1 - lam x) = lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hdpos : 0 < enU x - (1 - lam x) := by rw [hd]; positivity
  have hae2 : 0 < a - lam x * e := by
    linarith only [hae', mul_pos (sub_pos.2 hl1) he]
  have hae3 : 0 < a - th x * e := by
    linarith only [hae', mul_pos (sub_pos.2 hth1) he]
  have hv0 : lam x * enU x / (enU x - (1 - lam x)) = (a - lam x * e) / (a - e) := by
    have := hae2.ne'
    rw [hd, hu]
    field_simp
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hpy : pp x ≤ (a - lam x * e) / (a - th x * e) := by rw [← hys]; exact c.R.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 - lam x < enU x
    linarith
  · show enU x < 1
    rw [hu, div_lt_one ha]; exact sub_lt_self _ (mul_pos hl0 he)
  · show 1 < lam x * enU x / (enU x - (1 - lam x))
    rw [hv0, lt_div_iff₀ hae']; linarith only [mul_pos (sub_pos.2 hl1) he]
  · show lam x * enU x / (enU x - (1 - lam x)) ≤ enV4 x
    rw [hv0]
    have hR : enRR x = enV4 x + enKa x := rfl
    rw [div_le_iff₀ hae']
    rw [hom] at hRa
    linarith only [hRa, hR, congrArg ((a - e) * ·) hR, mul_nonneg hκ0 he.le]
  · show (1 - lam x) / enU x + lam x / (lam x * enU x / (enU x - (1 - lam x))) = 1
    have hu0 : 0 < enU x := by linarith
    field_simp
    linarith
  · show enRR x = lam x * enU x / (enU x - (1 - lam x)) * (1 + enKa x / enU x)
    have hu0 : 0 < enU x := by linarith
    rw [hv0]; rw [hom] at hRa
    have : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
      rw [eq_div_iff hae'.ne']; linarith
    rw [this, hu]; field_simp
  · show pp x < lam x * enU x / (enU x - (1 - lam x))
    rw [hv0]
    refine lt_of_le_of_lt hpy ?_
    rw [div_lt_div_iff₀ hae3 hae']
    linarith only [mul_pos (mul_pos hae2 he) (sub_pos.2 hth1)]

open Minimality.WallEdges in
/-- `θ d0 <= h` (A57 `en_θd` without `StrictTan`: only `δ = 0`, `P > 0` and the OB1 signs) -/
theorem sc_θd (c : Ctx x F s t) : th x * enD0 x ≤ WallEdges.hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero c, zero_add] at hden
    have := mul_pos hp0' (PP_pos' c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have key := en_algb ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) hθ
  rw [← hl0, ← hcb, ← hWB, hcb, ← hDD] at key
  have hX : 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_nonneg
  have hΔ : ⟪x 0 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [hE, inner_sub_right]
  have hpos : 0 ≤ (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 6 - x 1⟫) +
      (⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫) := by
    linarith only [mul_nonneg hX (neg_nonneg.2 hO.2.1),
      mul_nonneg (neg_nonneg.2 hO.1) (neg_nonneg.2 hO.2.2), hX]
  have h2 : 0 ≤ DD x * (hh x * enL0 x - th x * enWB x) := by rw [key]; exact mul_nonneg hZ.le hpos
  have h3 : 0 ≤ hh x * enL0 x - th x * enWB x := by
    have hD' : 0 < DD x := by unfold DD; exact hD
    by_contra hc; push Not at hc; linarith only [mul_neg_of_pos_of_neg hD' hc, h2, hD', hc]
  rw [← e] at h3
  have h4 : 0 ≤ enL0 x * (hh x - th x * enD0 x) := by
    have : enL0 x * (hh x - th x * enD0 x) = hh x * enL0 x - th x * (enD0 x * enL0 x) := by ring
    rw [this]; exact h3
  have h5 : 0 ≤ hh x - th x * enD0 x := by
    by_contra hc; push Not at hc; linarith only [mul_neg_of_pos_of_neg hl hc, h3, hl, hc]
  linarith


theorem vecM2 (W : WD x F) : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) +
    (K4 x + 1 - L4 x) • (x 6 - x 2) := by
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, this]
  rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module

theorem vecN2 (W : WD x F) : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
  have := WallEdges.id3 F W.H.hhp W.H.hwall
  rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module

/-- (8): the two edge inequalities -/
private theorem sc_q (c : Ctx x F s t) : QQ x / DD x ≤ enU x * lam x * th x ∧
    QQ x / DD x ≤ (1 - lam x) * (enV4 x * (1 - th x) + enKa x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hD := DD_pos F
  have hdl := dlt_zero c
  have b := sc6_of c
  have a := scA_of c
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  have hc : chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨-, -, -, -, h5, h6⟩ := c.N.2.2.2.2.2.2.2.2
  have hx32 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
  have hx36 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by unfold WallEdges.Wv; module
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iWI : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by rw [real_inner_comm]; exact iIW
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have iEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have iWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have e5 : L5 x - 1 = -(F5 x * enU x) := by unfold enU; field_simp; ring
  have e4a : L4 x - 1 = -(F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : K4 x + 1 - L4 x = F4 x * enRR x := by unfold enRR enV4 enKa; field_simp; ring
  have hv : 0 < enV4 x := by have := b.hv01; have := b.hv0v; simp only [sdOf] at *; linarith
  have hκ0 : 0 ≤ enKa x := a.hκ0
  refine ⟨?_, ?_⟩
  · rw [vecN2 W, hx32] at h5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iIW,
      iIE, iWW, e5] at h5
    rw [div_le_iff₀ hD]
    have : F5 x * (QQ x - enU x * lam x * th x * DD x) ≤ 0 := by linarith only [h5]
    by_contra hcon; push Not at hcon
    linarith only [this, mul_pos hF5 (sub_pos.2 hcon)]
  · rcases h6 with h6 | ⟨h6, -⟩
    · rw [vecM2 W, hx36] at h6
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        iWE, iEW, iIW, iIE, iEE, iWW, e4a, e4b] at h6
      rw [div_le_iff₀ hD]
      have : F4 x * (QQ x - (1 - lam x) * (enV4 x * (1 - th x) + enKa x) * DD x) ≤ 0 := by
        have hR : enRR x = enV4 x + enKa x := rfl
        rw [hR] at h6; linarith only [h6]
      by_contra hcon; push Not at hcon
      linarith only [this, mul_pos hF4 (sub_pos.2 hcon)]
    · exfalso
      rw [vecM2 W] at h6
      simp only [inner_add_left, real_inner_smul_left, iWE, iIE, iEE, e4a, e4b] at h6
      have hR : enRR x = enV4 x + enKa x := rfl
      rw [hR] at h6
      have : 0 < F4 x * DD x * (enKa x + enV4 x * (1 - th x)) := by
        exact mul_pos (mul_pos hF4 hD) (add_pos_of_nonneg_of_pos hκ0 (mul_pos hv (sub_pos.2 hth1)))
      linarith only [this, h6]

theorem sc_alg (g ab ac bc X Y p m h θ : ℝ)
    (R1 : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (R2 : p * g + m * ab + h * ac = p * ab + m * X + h * bc)
    (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X) :
    (Y - 2 * bc + X) * (m * (-(ab - X) + θ * (bc - X)) - (1 - θ) * (p * ab + m * X + h * bc)) =
      (p + m + h) * (-ab * Y + ac * bc) ∧
    m * h * (X * Y - Y * ab + ab * bc + ac * bc - ac * X - bc ^ 2) -
      p * (p * ab + m * X + h * bc) * (g - ab - ac + bc) = p * (p + m + h) * (ab * ac - g * bc) := by
  constructor
  · linear_combination (m * (bc - X) + (p * ab + m * X + h * bc)) * hθ + (ab - bc) * R1
  · linear_combination (m * (X - ab)) * R1 + (p * (bc - ab) + m * (bc - X)) * R2

set_option maxHeartbeats 2000000 in
open Minimality.WallEdges in
/-- `σ d0 <= m` and `p d0 R0 <= m h` (Gram cofactor bounds) -/
private theorem sc_c13 (c : Ctx x F s t) : (1 - th x) * enD0 x ≤ mm x ∧
    pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) ≤ mm x * hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero c, zero_add] at hden
    have := mul_pos hp0' (PP_pos' c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith only [this]
  have hg0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  obtain ⟨k1, k3⟩ := sc_alg ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) (by rw [hWA2, hWB, hcb]) hθ
  have hDDp : 0 < DD x := hD
  have hLD : 0 < DD x * enL0 x := mul_pos hDDp hl
  have eWB : enWB x = enD0 x * enL0 x := e.symm
  have hWB' : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 2 - x 1, x 6 - x 1⟫ := by rw [hWB, hcb]
  have hi := hO.1
  have hj := hO.2.1
  have hk := hO.2.2
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hZ0 : 0 < pp x + mm x + hh x := by linarith
  refine ⟨?_, ?_⟩
  · rw [← hl0, ← hWB', ← hDD] at k1
    have h1 : 0 ≤ (pp x + mm x + hh x) * (-⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ +
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg hZ0.le
      have hY : 0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_nonneg
      exact add_nonneg (mul_nonneg (neg_nonneg.2 hi) hY) (mul_nonneg_of_nonpos_of_nonpos hj hk)
    rw [← k1, eWB] at h1
    have h2 : 0 ≤ DD x * enL0 x * (mm x - (1 - th x) * enD0 x) := by
      have e2 : DD x * enL0 x * (mm x - (1 - th x) * enD0 x) =
          DD x * (mm x * enL0 x - (1 - th x) * (enD0 x * enL0 x)) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith
  · have hΛ : DD x * enL0 x = ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 1⟫ +
        ⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ^ 2 := by
      rw [hl0, hDD]
      linear_combination (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) * hθ
    have hth' : th x * DD x = chi x := (gram F).hθ
    have hR0 : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) =
        ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ := by
      have : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = ⟪x 0 - x 2, x 0 - x 2⟫ - th x * DD x := by
        field_simp
      rw [this, hI2, hth', hχ]; ring
    have h1 : 0 ≤ pp x * (pp x + mm x + hh x) * (⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 0 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg (mul_nonneg hp0.le hZ0.le)
      exact sub_nonneg.2 (le_trans (mul_nonpos_of_nonneg_of_nonpos hg0 hk) (mul_nonneg_of_nonpos_of_nonpos hi hj))
    rw [← k3, ← hΛ, ← hWB', ← hR0] at h1
    generalize (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = R0 at h1 ⊢
    have h2 : 0 ≤ DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) := by
      rw [eWB] at h1
      have e2 : DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) =
          mm x * hh x * (DD x * enL0 x) - pp x * (enD0 x * enL0 x) * (DD x * R0) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith only [this]

/-- (8), (9): orthogonal wall coordinates, edge facts of `EdgeHyp`, Gram cofactors -/
theorem sc8_of (c : Ctx x F s t) : Sc8 (sdOf x) :=
  ⟨(sc_q c).1, (sc_q c).2, (sc_c13 c).1, sc_θd c, (sc_c13 c).2⟩

/-- (10), first cap: `R <= p + m` (proved from `A57.en_capR`) -/
private theorem sc10_k1 (c : Ctx x F s t) : (sdOf x).R ≤ (sdOf x).p + (sdOf x).m := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  have b := sc6_of c
  have a := scA_of c
  have hv : 0 < enV4 x := by have := b.hv01; have := b.hv0v; simp only [sdOf] at *; linarith
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith
  have hh := W.H.hhp
  show enRR x ≤ pp x + WallEdges.mm x
  nlinarith [mul_nonneg hR.le hμ0, mul_nonneg hh.le hμ0]


open Minimality.WallEdges (mm hh)

/-- Gram-variable facts at a wall point -/
noncomputable def q83A (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def q83AB (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def q83AC (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def q83BC (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 6 - x 1⟫
noncomputable def q83B (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def q83C (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 1⟫

theorem k4_alg (p m h g ab ac bc X Y μ : ℝ)
    (R1 : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (R2 : p * g + m * ab + h * ac = p * ab + m * X + h * bc)
    (hμM : μ * (g * X - ab ^ 2) = (X - ab) * (-ac) + (g - ab) * (-bc)) (hM : 0 < g * X - ab ^ 2) :
    h * (p + m - h * μ) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) =
      (p + m + h) * (p * ab + m * X + h * bc) * (1 + μ) * (g - 2 * ab + X) := by
  have E : (g * X - ab ^ 2) * (h * (p + m - h * μ) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) -
      (p + m + h) * (p * ab + m * X + h * bc) * (1 + μ) * (g - 2 * ab + X)) = 0 := by
    linear_combination ((1)*p*g^2*X + (-1)*p*g*ab^2 + (-2)*p*g*ab*X + (1)*p*g*X^2 + (2)*p*ab^3 + (-1)*p*ab^2*X + (1)*m*g^2*X + (-1)*m*g*ab^2 + (-2)*m*g*ab*X + (1)*m*g*X^2 + (2)*m*ab^3 + (-1)*m*ab^2*X + (1)*h*g^2*bc + (-1)*h*g*ab*ac + (-3)*h*g*ab*bc + (1)*h*g*ac*X + (1)*h*g*bc*X + (2)*h*ab^2*ac + (2)*h*ab^2*bc + (-3)*h*ab*ac*X + (-1)*h*ab*bc*X + (1)*h*ac*X^2) * R1 + ((1)*p*g*ab*bc + (-1)*p*g*ac*X + (-2)*p*ab^2*bc + (2)*p*ab*ac*X + (1)*p*ab*bc*X + (-1)*p*ac*X^2 + (1)*m*g*ab*bc + (-1)*m*g*ac*X + (-2)*m*ab^2*bc + (2)*m*ab*ac*X + (1)*m*ab*bc*X + (-1)*m*ac*X^2 + (2)*h*g*ab*bc + (-1)*h*g*ab*X + (-1)*h*g*ac*bc + (1)*h*g*bc^2 + (-2)*h*g*bc*X + (1)*h*g*X^2 + (1)*h*ab^3 + (-2)*h*ab^2*ac + (-2)*h*ab^2*bc + (-1)*h*ab^2*X + (1)*h*ab*ac^2 + (4)*h*ab*ac*X + (-1)*h*ab*bc^2 + (2)*h*ab*bc*X + (-1)*h*ac^2*X + (1)*h*ac*bc*X + (-2)*h*ac*X^2) * R2 +
      (-(h ^ 2) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) -
        (p + m + h) * (p * ab + m * X + h * bc) * (g - 2 * ab + X)) * hμM
  rcases mul_eq_zero.1 E with h0 | h0
  · linarith
  · linarith only [h0]

theorem k3_alg (p m h g ab ac bc X Y μ : ℝ)
    (R1 : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (R2 : p * g + m * ab + h * ac = p * ab + m * X + h * bc)
    (hμM : μ * (g * Y - ac ^ 2) = (Y - ac) * (-ab) + (g - ac) * (-bc)) (hM : 0 < g * Y - ac ^ 2) :
    m * (p + h - m * μ) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) =
      (p + m + h) * (p * ab + m * X + h * bc) * (1 + μ) *
        ((g - 2 * ab + X) + (Y - 2 * bc + X) - 2 * (ac - bc - ab + X)) := by
  have E : (g * Y - ac ^ 2) * (m * (p + h - m * μ) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) -
      (p + m + h) * (p * ab + m * X + h * bc) * (1 + μ) *
        ((g - 2 * ab + X) + (Y - 2 * bc + X) - 2 * (ac - bc - ab + X))) = 0 := by
    linear_combination ((-1)*p*g^2*ab + (-1)*p*g^2*bc + (1)*p*g*ab^2 + (3)*p*g*ab*ac + (-1)*p*g*ab*bc + (-1)*p*g*ab*Y + (3)*p*g*ac*bc + (-1)*p*g*bc*Y + (-2)*p*ab^2*ac + (1)*p*ab^2*bc + (1)*p*ab^2*Y + (-2)*p*ab*ac^2 + (-1)*p*ab*ac*bc + (1)*p*ab*ac*Y + (-2)*m*g^2*bc + (1)*m*g^2*Y + (-1)*m*g*ab^2 + (2)*m*g*ab*ac + (1)*m*g*ab*bc + (1)*m*g*ab*X + (-2)*m*g*ab*Y + (-1)*m*g*ac^2 + (4)*m*g*ac*bc + (-1)*m*g*ac*Y + (-1)*m*g*bc^2 + (1)*m*ab^2*ac + (-1)*m*ab^2*bc + (-2)*m*ab*ac^2 + (1)*m*ab*ac*bc + (-2)*m*ab*ac*X + (2)*m*ab*ac*Y + (1)*m*ab*bc*X + (-1)*m*ab*bc*Y + (1)*m*ab*X*Y + (1)*m*ac^3 + (-2)*m*ac^2*bc + (1)*m*ac*bc^2 + (-1)*m*ac*bc*X + (-1)*h*g^2*bc + (1)*h*g*ab*bc + (2)*h*g*ac*bc + (-1)*h*g*bc*Y + (-3)*h*ab*ac*bc + (1)*h*ab*bc^2 + (1)*h*ab*bc*Y + (1)*h*ac^2*bc + (-1)*h*ac*bc^2) * R1 + ((-1)*p*g*ab^2 + (1)*p*g*ab*ac + (-1)*p*g*ab*Y + (1)*p*g*ac*bc + (2)*p*ab^2*ac + (-1)*p*ab^2*bc + (-1)*p*ab^2*Y + (-2)*p*ab*ac^2 + (2)*p*ab*ac*bc + (3)*p*ab*ac*Y + (-1)*p*ab*Y^2 + (-3)*p*ac^2*bc + (1)*p*ac*bc*Y + (-1)*m*g*ab*X + (2)*m*g*ac*bc + (-1)*m*g*ac*Y + (1)*m*g*bc^2 + (-2)*m*g*bc*Y + (1)*m*g*Y^2 + (1)*m*ab^2*ac + (-1)*m*ab^2*Y + (-2)*m*ab*ac^2 + (-2)*m*ab*ac*bc + (2)*m*ab*ac*X + (4)*m*ab*ac*Y + (1)*m*ab*bc^2 + (-1)*m*ab*bc*X + (2)*m*ab*bc*Y + (-1)*m*ab*X*Y + (-2)*m*ab*Y^2 + (1)*m*ac^3 + (-2)*m*ac^2*bc + (-1)*m*ac^2*Y + (-2)*m*ac*bc^2 + (1)*m*ac*bc*X + (2)*m*ac*bc*Y + (-1)*h*g*ab*bc + (1)*h*g*ac*bc + (2)*h*ab*ac*bc + (-1)*h*ab*bc^2 + (-2)*h*ac^2*bc + (1)*h*ac*bc^2) * R2 +
      (-(m ^ 2) * ((g - 2 * ab + X) * (Y - 2 * bc + X) - (ac - bc - ab + X) ^ 2) -
        (p + m + h) * (p * ab + m * X + h * bc) *
          ((g - 2 * ab + X) + (Y - 2 * bc + X) - 2 * (ac - bc - ab + X))) * hμM
  rcases mul_eq_zero.1 E with h0 | h0
  · linarith only [hM, h0]
  · linarith only [h0]

theorem gm_pos83 (c : Ctx x F s t) : 0 < q83A x * q83B x - q83AB x ^ 2 ∧ 0 < q83A x * q83C x - q83AC x ^ 2 ∧
    q83AB x ≤ 0 ∧ q83AC x ≤ 0 ∧ q83BC x ≤ 0 ∧ 0 < q83A x ∧ 0 < q83B x ∧ 0 < q83C x := by
  have W := A54.wd_of A54.psiPos c.N
  have hO := W.H.hO
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have cAC := cs_strict nA0 nC0 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, hg, hX, hY⟩
  · unfold q83A q83B q83AB; linarith
  · unfold q83A q83C q83AC; linarith
  · exact hO.1
  · exact hO.2.1
  · exact hO.2.2

theorem gram_data (c : Ctx x F s t) :
    pp x * q83AC x + mm x * q83BC x + hh x * q83C x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    pp x * q83A x + mm x * q83AB x + hh x * q83AC x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    DD x = q83C x - 2 * q83BC x + q83B x ∧
    ⟪x 0 - x 2, x 0 - x 2⟫ = q83A x - 2 * q83AB x + q83B x ∧
    chi x = q83AC x - q83BC x - q83AB x + q83B x ∧
    pp x * enD0 x * PP x = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) ∧
    PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hP := PP_pos' c
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hd : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [dlt_zero c]; simp
  have hQP := en_QP F
  rw [dlt_zero c] at hQP
  have hQ : pp x * enD0 x * PP x = QQ x := by rw [hd]; field_simp
  have hPP : PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
    have hAE : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; exact WallEdges.haE x
    have hEA : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := WallEdges.haE x
    have hDDe : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    have key : ∀ A E : ℝ³, ⟪A - th x • E, A - th x • E⟫ = ⟪A, A⟫ - 2 * th x * ⟪E, A⟫ + th x ^ 2 * ⟪E, E⟫ := by
      intro A E
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm A E]; ring
    unfold PP Jv sJ
    rw [key, hEA, hDDe]
  refine ⟨?_, ?_, hDD, hI2, hχ, ?_, hPP⟩
  · show _ = _; unfold q83AC q83BC q83C q83AB q83B; rw [hWC, hWB, hcb]
  · unfold q83A q83AB q83AC q83B q83BC; rw [hWA2, hWB, hcb]
  · rw [hQ]; rw [hWB, hcb] at hQP; unfold q83AB q83B q83BC; linarith only [hQP]
  
/-- (10) `h R <= p d0 H` and (12) `θ R <= p H` -/
private theorem sc10_k4k12 (c : Ctx x F s t) : (sdOf x).h * (sdOf x).R ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ) ∧
    (sdOf x).θ * (sdOf x).R ≤ (sdOf x).p * (sdOf x).H := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  obtain ⟨hM4, -, -, -, -, -, -, -⟩ := gm_pos83 c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data c
  have hD := DD_pos F
  have hP := PP_pos' c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have a := scA_of c
  have hd0 : 0 < enD0 x := a.hd0
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : mu012 x * (q83A x * q83B x - q83AB x ^ 2) =
      (q83B x - q83AB x) * (-q83AC x) + (q83A x - q83AB x) * (-q83BC x) := by
    have := FootView012.mu012_eq x
    have e : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
      rw [this]; exact div_mul_cancel₀ _ (by exact hM4.ne')
    exact e
  have K := k4_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (mu012 x)
    R1 R2 hμM hM4
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2] at K
  have K2 : PP x * (hh x * (pp x + mm x - hh x * mu012 x) * DD x -
      pp x * enD0 x * (1 + mu012 x) * ⟪x 0 - x 2, x 0 - x 2⟫) = 0 := by linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : hh x * (pp x + mm x - hh x * mu012 x) =
      pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    have : DD x * (hh x * (pp x + mm x - hh x * mu012 x) -
        pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + mu012 x)) * hHd
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have b := sc6_of c
  have hv : 0 < enV4 x := by have := b.hv01; have := b.hv0v; simp only [sdOf] at *; linarith
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith only [hv, this]
  have h1 := mul_le_mul_of_nonneg_left hcap hhp.le
  have hk4 : hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + mu012 x)
    linarith only [h1, K4]
  have hθd := sc_θd c
  refine ⟨?_, ?_⟩
  · show hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + th x)
    rw [sub_add_cancel]; exact hk4
  · show th x * enRR x ≤ pp x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)
    apply le_of_mul_le_mul_right _ hd0
    linarith only [mul_le_mul_of_nonneg_right hθd hR.le, hk4, hθd, hR]

/-- (10), (12) -/
private theorem sc10_k23 (c : Ctx x F s t) : (sdOf x).u ≤ (sdOf x).p + (sdOf x).h ∧
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83 c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data c
  have hD := DD_pos F
  have hP := PP_pos' c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have a := scA_of c
  have b := sc6_of c
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hAB := (gm_pos83 c).2.2.1
  have hμ0 : 0 ≤ enMu' x := by
    have e : enMu' x = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) /
        (q83A x * q83C x - q83AC x ^ 2) := rfl
    rw [e]
    apply div_nonneg _ hM3.le
    have h1 : 0 ≤ q83C x - q83AC x := by linarith
    have h2 : 0 ≤ q83A x - q83AC x := by linarith
    exact add_nonneg (mul_nonneg h1 (by linarith only [hAB, hBC])) (mul_nonneg h2 (by linarith only [hAB, hBC]))
  have K := k3_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (enMu' x)
    R1 R2 hμM hM3
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2, ← hDD, ← hχ] at K
  have K2 : PP x * (mm x * (pp x + hh x - mm x * enMu' x) * DD x -
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ + DD x - 2 * chi x)) = 0 := by
    linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : mm x * (pp x + hh x - mm x * enMu' x) =
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x) := by
    have : DD x * (mm x * (pp x + hh x - mm x * enMu' x) -
        pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + enMu' x)) * hHd +
        2 * (pp x * enD0 x * (1 + enMu' x)) * hθ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have hu : 0 < enU x := by have := b.hηu; have := a.hl1; simp only [sdOf] at *; linarith
  have h1 := mul_le_mul_of_nonneg_left cap hm.le
  have hmm := mul_nonneg hm.le hμ0
  refine ⟨?_, ?_⟩
  · show enU x ≤ pp x + hh x
    linarith only [mul_nonneg hu.le hμ0, mul_nonneg hm.le hμ0, cap, hmm, hu, hμ0]
  · show mm x * enU x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + (1 - th x))
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + enMu' x)
    linarith only [h1, K4]

theorem sc10_of (c : Ctx x F s t) : Sc10 (sdOf x) :=
  ⟨sc10_k1 c, (sc10_k23 c).1, (sc10_k23 c).2, (sc10_k4k12 c).1, (sc10_k4k12 c).2⟩

/-- the tangent view `Tv(y*)` is a positive combination of `M = x4 - x0` and `N = x5 - x0` -/
theorem scD_vec (c : Ctx x F s t) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Tv x (ys F) = α • (x 4 - x 0) + β • (x 5 - x 0) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : 0 < ⟪F.N 3, x 6 - x 2⟫ := c.hV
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
  have hae2 : 0 < a - lam x * e := by nlinarith only [hl0, hae, hl1, ha]
  have hae3 : 0 < a - th x * e := by nlinarith only [hth0, hae, hth1, ha]
  have hae' : 0 < a - e := by linarith
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hRp : 0 < enRR x := by rw [hR]; positivity
  have hyp : 0 < ys F := by rw [hys]; positivity
  have hyR : ys F < enRR x := by
    rw [hys, hR, div_lt_div_iff₀ hae3 hae']
    nlinarith only [mul_pos hae2 he, mul_nonneg hκ0 ha.le,
      mul_nonneg hκ0 (mul_nonneg ha.le hae3.le), hκ0, ha, hae3, hth1, hae2, he]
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
      rw [sub_pos, div_lt_one hRp]; nlinarith only [hth0, hyR, hth1, hRp]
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
    have : K4 x + 1 - L4 x = F4 x * enRR x := by linarith only [h1]
    rw [this]; field_simp
  have c2 : ys F * th x / (F4 x * enRR x) * (L4 x - 1) + (1 - ys F * th x / enRR x) / F5 x * (L5 x - 1) =
      -ys F := by
    have e4 : L4 x - 1 = -(F4 x * enV4 x) := by linarith
    have e5 : L5 x - 1 = -(F5 x * enU x) := by linarith only [h4]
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

theorem scD_n6 (c : Ctx x F s t) (ht : t < 1) : 0 < C5 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec c
  obtain ⟨-, -, -, -, hM6, -⟩ := A82.wallM_facings c.N c.hV c.R.1 ht
  have hN6 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub 6 5 0, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hE6 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have h1 : 0 < ⟪F.N 6, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM6) (mul_pos hβ hN6)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n6 W] at h1
  have hr := en_r0θ W
  have e : C5 x (ys F) = ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x) := by
    unfold C5 e5; linear_combination (-lam x) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hE6.le) hc
  have e2 : ys F * ((-⟪F.N 6, x 6 - x 2⟫) * (enR0 F (th x) * lam x + lam x / D5 x - th x)) =
      (-⟪F.N 6, x 6 - x 2⟫) * (ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x)) := by ring
  linarith only [h1, this]

private theorem scD_n8 (c : Ctx x F s t) (ht : t < 1) (hs : s < 1) : 0 < C4 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec c
  obtain ⟨-, -, -, -, -, hM8⟩ := A82.wallM_facings c.N c.hV c.R.1 ht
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
    linarith only [mul_nonneg ht0.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 hs) (neg_pos.2 hn), e,
      ht0, hc, hs, hn]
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
  linarith only [h1, this]

theorem scD_of (c : Ctx x F s t) (ht : t < 1) (hs : s < 1) : ScD (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero c
  have hP := PP_pos' c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hys (by have := scD_n6 c ht; unfold C5 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).1)
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hys (by have := scD_n8 c ht hs; unfold C4 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).2)
  rw [hdl] at g5 g4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (WallEdges.L5_pos F W.H.hhp W.H.hwall) (WallEdges.F5_pos F W.H.hhp)
  · exact div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC)
  · show D5 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; linarith only [g5]
  · show D4 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; linarith only [g4]

/-! ## pure real algebra -/

private theorem sc_vp {S : SD} (b : Sc6 S) : S.p < S.v := lt_of_lt_of_le b.hpv0 b.hv0v

theorem sc_u0 {S : SD} (a : ScA S) (b : Sc6 S) : 0 < S.u := by
  have := b.hηu; have := a.hl1; linarith

theorem sc_s2 {S : SD} (a : ScA S) (b : Sc6 S) : S.lam * S.u = S.v0 * (S.u - (1 - S.lam)) := by
  have hu := sc_u0 a b
  have hv : 0 < S.v0 := by have := b.hv01; linarith
  have e := b.e1
  field_simp at e
  linarith

theorem sc_Q_nn {S : SD} (a : ScA S) : 0 ≤ S.Q := by
  rw [a.eQ, a.eP]
  have := a.hp; have := a.hd0; have := a.hR0; have := a.hθ0; have := a.hθ1
  have : 0 ≤ S.R0 + S.θ * (1 - S.θ) := by nlinarith
  positivity

theorem sc_B0_pos {S : SD} (a : ScA S) (b : Sc6 S) : 0 < S.B0 := by
  rw [a.eB0]
  have := sc_vp b; have := a.hp; have := a.hθ1; have := a.hκ0
  nlinarith [mul_pos (show 0 < S.v by linarith) (show 0 < 1 - S.θ by linarith)]

private theorem sc_dL {S : SD} (a : ScA S) : S.p * S.d0 * S.L = S.v * S.Q - S.p * S.d0 * S.θ * S.B0 := by
  rw [a.eL, a.eQ, a.eP, a.eB0]; ring

theorem L_pos {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S) : 0 < S.L := by
  have hvp := sc_vp b
  have hH := a.hH
  have e : S.L = S.v * S.H - S.R * S.θ := by
    rw [a.eL, a.eR0, a.eR]; ring
  have := k.k12
  linarith only [mul_pos (sub_pos.2 hvp) hH, e, this, hvp, hH]

/-- (16): `Q <= u θ B0` -/
private theorem q16 {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) : S.Q ≤ S.u * S.θ * S.B0 := by
  have hu := sc_u0 a b
  have hs2 := sc_s2 a b
  have hB := sc_B0_pos a b
  have hv0 : 1 < S.v0 := b.hv01
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  by_cases hc : (1 - S.lam) ≤ S.u * S.θ
  · have := g.q2
    linarith only [mul_le_mul_of_nonneg_right hc hB.le, this, hc, hB]
  · push Not at hc
    -- σ > λ / v0, B0 >= v0 σ > λ
    have hσ : S.lam < S.v0 * (1 - S.θ) := by
      have h1 : S.u * (1 - S.θ) > S.u - (1 - S.lam) := by nlinarith
      nlinarith only [mul_lt_mul_of_pos_left h1 (show 0 < S.v0 by linarith), hv0, hs2, h1, hu]
    have hB0 : S.v0 * (1 - S.θ) ≤ S.B0 := by
      rw [a.eB0]
      have := b.hv0v; have := a.hκ0; have := a.hθ1
      nlinarith [mul_le_mul_of_nonneg_right b.hv0v (show 0 ≤ 1 - S.θ by linarith)]
    have h2 : S.u * S.lam * S.θ ≤ S.u * S.θ * S.B0 := by
      have : 0 < S.u * S.θ := mul_pos hu a.hθ0
      linarith only [mul_le_mul_of_nonneg_left (show S.lam ≤ S.B0 by linarith) this.le, hσ,
        hB0, this]
    linarith [g.q1]

/-- the key positivity in (17) -/
private theorem key17 {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S) :
    0 < S.u * S.p * S.κ + S.p * S.v * (S.u - (1 - S.lam)) - S.u * (S.v - S.p) * (1 - S.lam) := by
  have hu := sc_u0 a b
  have hs2 := sc_s2 a b
  have hvp := sc_vp b
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hp := a.hp
  have hpη : 1 - S.lam < S.p := by
    have := k.k1; have := b.hv0v; have := a.eR; have := a.hκ0; have := a.hmL; have := b.hv01
    linarith
  have hvp' : S.v - S.p ≤ S.lam - S.κ := by
    have := k.k1; have := a.eR; have := a.hmL; linarith
  have h1 : S.p * S.v * (S.u - (1 - S.lam)) ≥ S.p * S.lam * S.u := by
    have : S.v0 * (S.u - (1 - S.lam)) ≤ S.v * (S.u - (1 - S.lam)) :=
      mul_le_mul_of_nonneg_right b.hv0v (by linarith [b.hηu])
    nlinarith only [mul_le_mul_of_nonneg_left this hp.le, this, hp, hs2]
  have h2 : (S.v - S.p) * (1 - S.lam) < (S.v - S.p) * S.p := mul_lt_mul_of_pos_left hpη (sub_pos.2 hvp)
  have h3 : (S.v - S.p) * S.p ≤ (S.lam - S.κ) * S.p := mul_le_mul_of_nonneg_right hvp' hp.le
  nlinarith only [mul_pos hu hp, mul_nonneg (mul_pos hu hp).le a.hκ0, mul_lt_mul_of_pos_left h2 hu,
    mul_le_mul_of_nonneg_left h3 hu.le, h1, hu, hp, h2, h3]

/-- (17): `Q (v + d0) <= u (Q - d0 L + R B0)` -/
private theorem gap17 {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) (k : Sc10 S) :
    S.Q * (S.v + S.d0) ≤ S.u * (S.Q - S.d0 * S.L + S.R * S.B0) := by
  have hu := sc_u0 a b
  have hp := a.hp
  have hB := sc_B0_pos a b
  have hvp := sc_vp b
  have hd0 := a.hd0
  have h16 := q16 a b g
  have hk := key17 a b k
  have hdL := sc_dL a
  have hQ := g.q2
  have hQ0 := sc_Q_nn a
  have hR : S.R = S.v + S.κ := a.eR
  -- p * (RHS - LHS) >= 0
  have hmain : 0 ≤ S.p * (S.u * (S.Q - S.d0 * S.L + S.R * S.B0) - S.Q * (S.v + S.d0)) := by
    have e : S.p * (S.u * (S.Q - S.d0 * S.L + S.R * S.B0) - S.Q * (S.v + S.d0)) =
        S.u * S.p * S.R * S.B0 + S.u * S.p * S.d0 * S.θ * S.B0 + S.Q * (S.u * S.p - S.u * S.v - S.p * S.v - S.p * S.d0) := by
      have : S.p * S.d0 * S.L = S.v * S.Q - S.p * S.d0 * S.θ * S.B0 := hdL
      linear_combination (-S.u) * this
    rw [e]
    have t1 : S.Q * (S.p * S.d0) ≤ S.u * S.θ * S.B0 * (S.p * S.d0) :=
      mul_le_mul_of_nonneg_right h16 (mul_pos hp hd0).le
    have t2 : S.Q * (S.u * (S.v - S.p) + S.p * S.v) ≤ (1 - S.lam) * S.B0 * (S.u * (S.v - S.p) + S.p * S.v) :=
      mul_le_mul_of_nonneg_right hQ (by linarith only [mul_pos hu (sub_pos.2 hvp), mul_pos hp (show 0 < S.v by linarith), hp, hvp, hu])
    have t3 : 0 ≤ S.B0 * (S.u * S.p * S.κ + S.p * S.v * (S.u - (1 - S.lam)) - S.u * (S.v - S.p) * (1 - S.lam)) :=
      mul_nonneg hB.le hk.le
    rw [hR]
    linarith only [t1, t2, t3]
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hmain hp)

set_option maxHeartbeats 1600000 in
/-- the strict chain behind (14): `(v - p) Q < p d0 θ B0` -/
private theorem key14 {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) (k : Sc10 S) :
    (S.v - S.p) * S.Q < S.p * S.d0 * S.θ * S.B0 := by
  by_contra hcon
  push Not at hcon
  have hvp := sc_vp b
  have hs2 := sc_s2 a b
  have hp := a.hp
  have hd0 := a.hd0
  have hθ := a.hθ0
  have hθ1 := a.hθ1
  have hm := a.hm
  have hκ := a.hκ0
  have hmk : 0 < S.m - S.κ := by linarith [a.hκm]
  have hv0 : 0 < S.v0 := by linarith [b.hv01]
  have hQ0 : 0 < S.Q := by
    rw [a.eQ, a.eP]
    have : 0 < S.R0 + S.θ * (1 - S.θ) := add_pos_of_nonneg_of_pos a.hR0 (mul_pos hθ (sub_pos.2 hθ1))
    positivity
  have hηu := b.hηu
  have hη : 0 < 1 - S.lam := by linarith [a.hl1]
  have c4 : S.m * (S.u - S.h) ≤ S.p * S.d0 * (1 - S.θ) := by
    linarith only [k.k3, g.c3]
  have hB0v : S.v0 * (1 - S.θ) ≤ S.B0 := by
    rw [a.eB0]
    linarith only [hκ, mul_le_mul_of_nonneg_right b.hv0v (show 0 ≤ 1 - S.θ by linarith)]
  have e1 : 0 ≤ (S.m - S.κ - (S.v - S.p)) * S.Q :=
    mul_nonneg (by have := k.k1; have := a.eR; linarith) hQ0.le
  have e2 : 0 ≤ (S.m - S.κ) * (S.u * S.lam * S.θ - S.Q) :=
    mul_nonneg hmk.le (by linarith [g.q1])
  have e3 : 0 ≤ S.v0 * S.θ * (S.m * (1 - S.lam - S.h) + S.κ * (S.u - (1 - S.lam))) :=
    mul_nonneg (mul_pos hv0 hθ).le (add_nonneg (mul_nonneg hm.le (by linarith [a.hhη]))
      (mul_nonneg hκ (by linarith)))
  have e4 : 0 ≤ S.v0 * S.θ * (S.p * S.d0 * (1 - S.θ) - S.m * (S.u - S.h)) :=
    mul_nonneg (mul_pos hv0 hθ).le (by linarith)
  have e5 : 0 ≤ S.p * S.d0 * S.θ * (S.B0 - S.v0 * (1 - S.θ)) :=
    mul_nonneg (mul_pos (mul_pos hp hd0) hθ).le (by linarith)
  have hsum : S.p * S.d0 * S.θ * S.B0 - (S.v - S.p) * S.Q =
      (S.m - S.κ - (S.v - S.p)) * S.Q + (S.m - S.κ) * (S.u * S.lam * S.θ - S.Q) +
      S.v0 * S.θ * (S.m * (1 - S.lam - S.h) + S.κ * (S.u - (1 - S.lam))) +
      S.v0 * S.θ * (S.p * S.d0 * (1 - S.θ) - S.m * (S.u - S.h)) +
      S.p * S.d0 * S.θ * (S.B0 - S.v0 * (1 - S.θ)) := by
    linear_combination (-(S.m - S.κ) * S.θ) * hs2
  have z1 : (S.m - S.κ - (S.v - S.p)) * S.Q = 0 := by linarith only [hsum, hcon, e1, e2, e3, e4, e5]
  have z3 : S.v0 * S.θ * (S.m * (1 - S.lam - S.h) + S.κ * (S.u - (1 - S.lam))) = 0 := by linarith only [hsum, hcon, e1, e2, e3, e4, e5]
  have z4 : S.v0 * S.θ * (S.p * S.d0 * (1 - S.θ) - S.m * (S.u - S.h)) = 0 := by linarith only [hsum, hcon, e1, e2, e3, e4, e5]
  have z5 : S.p * S.d0 * S.θ * (S.B0 - S.v0 * (1 - S.θ)) = 0 := by linarith only [hsum, hcon, e1, e2, e3, e4, e5]
  have w1 : S.m - S.κ = S.v - S.p := by
    rcases mul_eq_zero.1 z1 with h | h
    · linarith
    · linarith
  have w3 : S.m * (1 - S.lam - S.h) + S.κ * (S.u - (1 - S.lam)) = 0 := by
    rcases mul_eq_zero.1 z3 with h | h
    · exact absurd h (mul_pos hv0 hθ).ne'
    · exact h
  have w4 : S.p * S.d0 * (1 - S.θ) - S.m * (S.u - S.h) = 0 := by
    rcases mul_eq_zero.1 z4 with h | h
    · exact absurd h (mul_pos hv0 hθ).ne'
    · exact h
  have w5 : S.B0 - S.v0 * (1 - S.θ) = 0 := by
    rcases mul_eq_zero.1 z5 with h | h
    · exact absurd h (mul_pos (mul_pos hp hd0) hθ).ne'
    · exact h
  have hκ0 : S.κ = 0 := by
    have h1 : 0 ≤ S.m * (1 - S.lam - S.h) := mul_nonneg hm.le (by linarith [a.hhη])
    have h2 : S.κ * (S.u - (1 - S.lam)) = 0 := by linarith only [mul_nonneg hκ (show 0 ≤ S.u - (1 - S.lam) by linarith), hηu, hκ, w3, h1]
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · linarith
  have hhη : S.h = 1 - S.lam := by
    have h2 : S.m * (1 - S.lam - S.h) = 0 := by
      rw [hκ0] at w3; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have hR : S.R = S.p + S.m := by
    have := a.eR; rw [hκ0] at w1 this; linarith
  have hv : S.v = S.p + S.m := by have := a.eR; rw [hκ0] at this; linarith
  have h3 : S.p * S.d0 * S.R0 = S.m * S.h := by
    linarith only [k.k3, g.c3, w4]
  have h4 : S.h ≤ S.d0 * S.θ := by
    have := k.k4
    rw [hR] at this
    have hle : S.p * S.h ≤ S.p * (S.d0 * S.θ) := by linarith only [this, h3]
    exact le_of_mul_le_mul_left hle hp
  have h5 : S.d0 * S.θ = S.h := by have := g.c2; linarith [mul_comm S.d0 S.θ]
  have hQe : S.Q = S.m * S.h + S.p * S.h * (1 - S.θ) := by
    rw [a.eQ, a.eP]; linear_combination h3 + S.p * (1 - S.θ) * h5
  have hB : S.B0 = (S.p + S.m) * (1 - S.θ) := by
    rw [a.eB0, hv, hκ0]; ring
  have := g.q2
  rw [hQe, hB, ← hhη] at this
  linarith only [this, mul_pos (mul_pos hm a.hh) hθ]

/-- (14) -/
private theorem gap14 {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) (k : Sc10 S) :
    S.d0 * S.L < S.Q := by
  have hp := a.hp
  have hk := key14 a b g k
  have hdL := sc_dL a
  have : S.p * (S.d0 * S.L) < S.p * S.Q := by nlinarith
  exact lt_of_mul_lt_mul_left this hp.le

/-- (15)-(17) on the three gaps, with `F5 = 1/(u + D5)`, `F4 = 1/(v + D4)` -/
private theorem depth_gaps {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S) (k : Sc10 S) (d : ScD S) :
    0 < (S.Q - S.D5 * S.L) / (S.u + S.D5) ∧ (S.Q - S.D5 * S.L) / (S.u + S.D5) < S.B0 ∧
      (S.Q - S.D5 * S.L) / (S.u + S.D5) <
        (S.Q - S.D4 * S.L + S.R * S.B0) / (S.v + S.D4) := by
  have hu := sc_u0 a b
  have hL := L_pos a b k
  have hB := sc_B0_pos a b
  have hg := gap14 a b g k
  have hd5 := d.d5
  have hd4 := d.d4
  have hv : 0 < S.v := by have := sc_vp b; have := a.hp; linarith
  have h5 : 0 < S.Q - S.D5 * S.L := by linarith only [mul_le_mul_of_nonneg_right d.d5d hL.le, hg, hL]
  refine ⟨div_pos h5 (by linarith), ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    have := g.q2
    have := b.hηu
    nlinarith [mul_pos hd5 hB, mul_lt_mul_of_pos_right b.hηu hB, mul_pos hd5 hL]
  · -- step a, b, c
    have sa : (S.Q - S.D5 * S.L) / (S.u + S.D5) < S.Q / S.u := by
      rw [div_lt_div_iff₀ (by linarith) hu]
      linarith only [mul_pos hd5 hL, mul_pos hu hd5, sc_Q_nn a, mul_pos hu (mul_pos hd5 hL),
        mul_nonneg (sc_Q_nn a) hd5.le, hu, hd5, hL]
    have sb : S.Q / S.u ≤ (S.Q - S.d0 * S.L + S.R * S.B0) / (S.v + S.d0) := by
      rw [div_le_div_iff₀ hu (by linarith [a.hd0])]
      linarith [gap17 a b g k]
    have sc : (S.Q - S.d0 * S.L + S.R * S.B0) / (S.v + S.d0) ≤
        (S.Q - S.D4 * S.L + S.R * S.B0) / (S.v + S.D4) := by
      rw [div_le_div_iff₀ (by linarith [a.hd0]) (by linarith)]
      have hR : 0 ≤ S.R * S.B0 := by
        have : 0 < S.R := by rw [a.eR]; linarith [a.hκ0]
        positivity
      linarith only [sc_Q_nn a, mul_nonneg (sub_nonneg.2 d.d4d) hL.le,
        mul_nonneg (sub_nonneg.2 d.d4d) hR, mul_nonneg (sub_nonneg.2 d.d4d) hv.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 d.d4d) hv.le) hL.le,
        mul_nonneg (sub_nonneg.2 d.d4d) (sc_Q_nn a),
        mul_nonneg (mul_nonneg (sub_nonneg.2 d.d4d) hv.le) hR, hR, hv, hL]
    linarith

/-! ## raw depth bridges -/

/-- Gram expansion in the frame `W, I = x0 - x2, E = x6 - x2` -/
theorem gI (F : S0xFac 9 s0x_S24 x) (a b c a' b' c' : ℝ) :
    ⟪a • WallEdges.Wv x + b • (x 0 - x 2) + c • (x 6 - x 2),
      a' • WallEdges.Wv x + b' • (x 0 - x 2) + c' • (x 6 - x 2)⟫ =
    a * a' * QQ x + (a * b' + b * a') * (-dlt x) + (b * b') * (PP x + th x * chi x) +
      (b * c' + c * b') * chi x + c * c' * DD x := by
  have h1 : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have h2 : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have h3 : ⟪x 0 - x 2, WallEdges.Wv x⟫ = -dlt x := WallEdges.haW x
  have h4 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = -dlt x := by rw [real_inner_comm]; exact h3
  have h5 : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := rfl
  have h6 : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; exact h5
  have h7 := en_AA F
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4,
    h5, h6, h7]
  unfold QQ DD
  ring

theorem vecM (c : Ctx x F s t) : x 4 - x 0 = WallEdges.F4 x • WallEdges.Wv x + (WallEdges.L4 x - 1) • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, this]
  module

theorem vec4 (c : Ctx x F s t) : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, this]
  module

theorem vec5 (c : Ctx x F s t) : x 5 - x 2 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) +
    (0:ℝ) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  rw [WallEdges.id3 F W.H.hhp W.H.hwall]; simp

theorem vec6 : x 6 - x 2 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) := by simp

/-- `z5 - z2 = F4 * DD * F5 (Q - D5 L)` at `M`; `z6 - z2 = F4 DD B0`; `z4 - z2 = F4 DD F4 (Q - D4 L + R B0)` -/
private theorem bridge52 (c : Ctx x F s t) :
    ⟪x 5 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hD := (DD_pos F).ne'
  rw [vec5 c, vecM c, gI F, dlt_zero c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D5, en_AA F, hc]
  field_simp
  ring

private theorem bridge62 (c : Ctx x F s t) :
    ⟪x 6 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (sdOf x).B0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec6, vecM c, gI F, dlt_zero c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, hc]
  field_simp
  ring

private theorem bridge42 (c : Ctx x F s t) :
    ⟪x 4 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x *
      (WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec4 c, vecM c, gI F, dlt_zero c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D4, enRR, en_AA F, hc]
  field_simp
  ring
private theorem F5_eq (c : Ctx x F s t) : WallEdges.F5 x = 1 / ((sdOf x).u + (sdOf x).D5) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F5_pos F W.H.hhp).ne'
  simp only [sdOf, enU, A54.D5]
  field_simp
  ring
theorem F4_eq (c : Ctx x F s t) : WallEdges.F4 x = 1 / ((sdOf x).v + (sdOf x).D4) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  simp only [sdOf, enV4, A54.D4]
  field_simp
  ring

theorem hrep4 (F : S0xFac 9 s0x_S24 x) : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
    oblX6 x 4 • (x 6 - x 1) := by
  have h := Minimality.Cell2LC.hrep x F 4
  rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, h]
  module

/-- `z2(T) > 0`: `<x2 - x1, M> > 0` (012 cap: `m - κ >= v - p + (h + R) μ`, `μ >= k / X`) -/
private theorem z21_pos (c : Ctx x F s t) : 0 < ⟪x 2 - x 1, x 4 - x 0⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hO := W.H.hO
  obtain ⟨hμ0, hμX, hcap⟩ := A57.en_capR c.N
  have core := A82.a82_core c.N c.hV c.R.1
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hX6 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by unfold pp at hp0 ⊢; linarith
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hF4Z : WallEdges.F4 x * (pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 pp; unfold pp at hZ; field_simp
  have hR4 : WallEdges.F4 x * enRR x = 1 - (oblX0 x 4 - pp x * WallEdges.F4 x) +
      (WallEdges.mm x * WallEdges.F4 x - oblX2 x 4) := by
    unfold enRR enV4 enKa WallEdges.L4 WallEdges.K4 pp; field_simp
  have capF : WallEdges.F4 x * (pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) =
      (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x) := by
    have : enRR x * (1 + mu012 x) - (pp x + WallEdges.mm x - WallEdges.hh x * mu012 x) =
        -(pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) := by ring
    linarith
  have hcap2 : 0 ≤ (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    rw [← capF]; exact mul_nonneg hF4.le hc0
  have e : ⟪x 2 - x 1, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪x 2 - x 1, x 0 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [e, real_inner_comm (x 0 - x 1) (x 2 - x 1)] at *
  have hμX' : -⟪x 2 - x 1, x 6 - x 1⟫ ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have := hμX; rw [g12, g11] at this; exact this
  have i1 : 0 ≤ -⟪x 0 - x 1, x 2 - x 1⟫ := by rw [g01] at i0; exact i0
  have hx0 := core.1
  nlinarith only [mul_nonneg (sub_nonneg.2 hx0.le) i1, mul_pos (sub_pos.2 hx0) hX,
    mul_nonneg hX6.le (sub_nonneg.2 hμX'),
    mul_nonneg hX6.le (show 0 ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ by linarith),
    mul_nonneg hX6.le hμ0, mul_nonneg (mul_nonneg hX6.le hμ0) hX.le, hx0, i1, hX, hX6, hμX', hcap2]
/-- `z0(T) < 0`: `<x0 - x1, M> < 0` (coordinate column `(p - v, m - κ, h + R)` and the Gram signs) -/
private theorem z01_neg (c : Ctx x F s t) : ⟪x 0 - x 1, x 4 - x 0⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hO := W.H.hO
  have core := A82.a82_core c.N c.hV c.R.1
  have hX2 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hX6 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have j0 : 0 ≤ -Gm x 0 2 := by rw [g02]; linarith [hO.2.1]
  rw [g01] at i0; rw [g02] at j0
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e : ⟪x 0 - x 1, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [e]
  linarith only [mul_pos (sub_pos.2 core.1) hg, mul_nonneg hX2.le i0, mul_nonneg hX6.le j0, hg,
    hX2, i0, hX6, j0]
/-- `s + t > 1` -/
private theorem st_gt (c : Ctx x F s t) : 1 < s + t := by
  have := Minimality.T24.TailHinge.s_add_t_gt_one F c.N.1.2.2.2.2.2.2.1
  linarith

/-- the three depth gaps in raw form -/
private theorem raw_gaps (c : Ctx x F s t) (ht : t < 1) (hs : s < 1) :
    0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 6 - x 2, x 4 - x 0⟫ ∧
      ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 4 - x 2, x 4 - x 0⟫ := by
  have a := scA_of c
  have b := sc6_of c
  have g := sc8_of c
  have k := sc10_of c
  have d := scD_of c ht hs
  obtain ⟨c1, c2, c3⟩ := depth_gaps a b g k d
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hDD := DD_pos F
  have e5 : WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) =
      ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) / ((sdOf x).u + (sdOf x).D5) := by
    rw [F5_eq c]; ring
  have e4 : WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) =
      ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) / ((sdOf x).v + (sdOf x).D4) := by
    rw [F4_eq c]; ring
  have hc : 0 < WallEdges.F4 x * DD x := mul_pos hF4 hDD
  rw [bridge52 c, bridge62 c, bridge42 c, e5, e4]
  exact ⟨mul_pos hc c1, mul_lt_mul_of_pos_left c2 hc, mul_lt_mul_of_pos_left c3 hc⟩

/-- **the wall split at `V > U` with `s, t < 1`**: the five depth rows at `M` -/
theorem wall_split_st' (c : Ctx x F s t) (ht : t < 1) (hs1 : s < 1) : Gen.SplitAny F := by
  obtain ⟨g1, g2, g3⟩ := raw_gaps c ht hs1
  have z21 := z21_pos c
  have z01 := z01_neg c
  have hst := st_gt c
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := c.N.1.2.2.2.2.2.2.1
  have hs : 0 < s := c.N.1.2.2.2.2.1
  have e5 : x 5 - x 0 = (x 5 - x 2) + (x 2 - x 1) - (x 0 - x 1) := by abel
  have p1 : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have p4 : ⟪x 4 - x 5, x 4 - x 0⟫ = ⟪x 4 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have p6 : ⟪x 6 - x 5, x 4 - x 0⟫ = ⟪x 6 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have pN : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ -
      ⟪x 0 - x 1, x 4 - x 0⟫ := by
    rw [← inner_add_left, ← inner_sub_left]; congr 1
  have p3 : ⟪x 3 - x 5, x 4 - x 0⟫ = s * ⟪x 4 - x 5, x 4 - x 0⟫ + (s + t - 1) * ⟪x 5 - x 0, x 4 - x 0⟫ := by
    have : x 3 - x 5 = s • (x 4 - x 5) + (s + t - 1) • (x 5 - x 0) := by
      have : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
        rw [add_assoc, ← hx3]; abel
      rw [this]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hN : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by rw [pN]; linarith
  have hz4 : 0 < ⟪x 4 - x 5, x 4 - x 0⟫ := by rw [p4]; linarith
  have hp : A54.pp x ≤ A54.ys F := c.R.1
  have z3 : 0 < ⟪x 3 - x 5, x 4 - x 0⟫ := by
    rw [p3]; linarith only [mul_pos hs hz4, mul_pos (sub_pos.2 hst) hN, hs, hz4, hst, hN]
  exact A82.wall_split_st c.N c.hV hp ht
    (Or.inl (by rw [p1]; linarith)) (Or.inl g1) (Or.inl z3) (Or.inl hz4) (Or.inl (by rw [p6]; linarith))

end Minimality.A83
