module

public import Minimality.A101
public import Minimality.A113b
public import Minimality.A113c
public import Minimality.A114c
public import Minimality.A114d
public import Minimality.A114h

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114j

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A91
open Minimality.A113b
open Minimality.A90 (hT5 Tw L0' nTw Tw_eq)
open Minimality.A101
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Part 1: `J6 <= 0` (A114 3a) and the n6 facts replacing `t >= 1` -/

private theorem n6C_nonpos_114j (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3) :
    ⟪F.N 6, x 6 - x 1⟫ ≤ 0 := by
  have hV' : ⟪F.N 3, x 6 - x 1⟫ = 0 := hV
  rcases he.lt_or_eq with hlt | heq
  · exact (A114c.J6_neg_114c c.c hV' c.hVU hlt).le
  · have hd5 := A114c.d5_eq_p_114c F hV' heq
    have hp0 : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hfr := A114c.hfr_114c c.c
    have rel := A114c.n6C_rel_114c F
    rw [hd5, heq] at rel
    have h0 : oblX0 x 3 * (oblX6 x 3 - oblX6 x 5) * ⟪F.N 6, x 6 - x 1⟫ = 0 := by
      linear_combination rel
    have hpos : 0 < oblX0 x 3 * (oblX6 x 3 - oblX6 x 5) := mul_pos hp0 (sub_pos.2 hfr)
    have := (mul_eq_zero.1 h0).resolve_left hpos.ne'
    exact this.le

private theorem n6_01_j (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) : ⟪F.N 6, Tp x (0, 1)⟫ < 0 := by
  have hA := (n6A_pos_101s c hQ hC).1
  rw [tp_inner]; simp only [zero_mul, one_mul]
  linarith

private theorem n6Tw_le_114j (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) : ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0 := by
  have a := scA_of_c c
  obtain ⟨hA0, hA⟩ := n6A_pos_101s c hQ hC
  have hB : 0 < ⟪F.N 6, x 2 - x 1⟫ := n6B_pos_101l F
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hL0 := L0_pos_g c hQ
  have hpL1 := hxs_pos96J c hQ
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have eq : ⟪F.N 6, Tw x (L0' (sdOf x))⟫ = -(1 - (sdOf x).p * L0' (sdOf x)) * ⟪F.N 6, x 0 - x 1⟫ +
      (((sdOf x).m - (sdOf x).κ) * L0' (sdOf x)) * ⟪F.N 6, x 2 - x 1⟫ +
      (1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x)) * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [Tw_frame_g F]
    simp only [inner_add_right, real_inner_smul_right]
  have hK : 0 ≤ (1 - (sdOf x).p * L0' (sdOf x)) * ((sdOf x).lam + (sdOf x).h) +
      (sdOf x).p * (1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x)) := by
    have h1 := mul_pos hpL1 (add_pos hl0 a.hh)
    have h2 : 0 ≤ 1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg a.hh.le a.hκ0) hL0.le)
    linarith only [mul_nonneg a.hp.le h2, h1, h2]
  have key : (sdOf x).p * ⟪F.N 6, Tw x (L0' (sdOf x))⟫ = ⟪F.N 6, x 6 - x 1⟫ *
      ((1 - (sdOf x).p * L0' (sdOf x)) * ((sdOf x).lam + (sdOf x).h) +
        (sdOf x).p * (1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x))) := by
    rw [eq]
    linear_combination (-(1 - (sdOf x).p * L0' (sdOf x))) * hA + ⟪F.N 6, x 2 - x 1⟫ * hLc
  have h2 : (sdOf x).p * ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0 := by
    rw [key]; exact mul_nonpos_of_nonpos_of_nonneg hC hK
  by_contra hn; push Not at hn
  linarith only [mul_pos a.hp hn, h2, hn]

/-- signs of facets 2,3,4 at `Tp (l, xs0)` (copy of `signs101u`, endpoint signs without `G4`) -/
private theorem signs_114j (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) :
    ⟪F.N 2, Tp x (l96J x, xs0)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96J x, xs0)⟫ < 0 ∧
    ⟪F.N 4, Tp x (l96J x, xs0)⟫ ≤ 0 := by
  have hLp := L0_pos_g c hQ
  have hLv := Lv_lt_g c
  have en3 := n3Tw_g c hLv
  have en4 := n4Tw_g c (L0' (sdOf x))
  have en2 := n2Tw_g c hLp.le
  have hpp := hxs_pos96J c hQ
  have V2 : ⟪F.N 2, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en2; exact neg_of_mul_neg_right en2 hpp.le
  have V3 : ⟪F.N 3, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en3; exact neg_of_mul_neg_right en3 hpp.le
  have V4 : ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96J c hQ] at en4
    have : (1 - (sdOf x).p * L0' (sdOf x)) * ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ = 0 := en4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpp.ne'
    · exact h.le
  exact ⟨(line_neg96J c hQ 2 (Or.inl rfl) h0 h1 V2.le).2 V2, (line_neg96J c hQ 3 (Or.inr (Or.inl rfl)) h0 h1 V3.le).2 V3,
    (line_neg96J c hQ 4 (Or.inr (Or.inr rfl)) h0 h1 V4).1⟩

/-- `n6 <= 0` along the whole line `y = l`, `xs > 0` (copy of `n6le_101u` with `n6(C) <= 0` as input) -/
private theorem n6le_114j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) {xs : ℝ} (h0 : 0 < xs) :
    ⟪F.N 6, Tp x (l96J x, xs)⟫ ≤ 0 := by
  have a := scA_of_c c
  have hrel : (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ + (1 - ((sdOf x).lam - (sdOf x).m)) * ⟪F.N 6, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 2 - x 1⟫ := by
    have e := congrArg (fun w => ⟪F.N 6, w⟫) (B17Bridge.hxY F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e
    have eB : ⟪F.N 6, x 2 - x 1⟫ = 0 - F.f 6 (x 1) := by rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]
    rw [hp3_96'J F, hq3_96'J F] at e
    linarith
  have hr : 0 < Yf x 3 2 := (O38Pencil.yf_pos' F 3 (Or.inl rfl)).2.2
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have key : (sdOf x).p * ⟪F.N 6, Tp x (l96J x, xs)⟫ = (Yf x 3 2 + (sdOf x).p * xs) * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [tp_inner]; simp only
    linear_combination (-1) * hrel + ⟪F.N 6, x 2 - x 1⟫ * hpl
  have hpos : 0 < Yf x 3 2 + (sdOf x).p * xs := by linarith only [mul_pos a.hp h0, hr, h0]
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos hpos.le hC, mul_pos a.hp hn, key, hpos, hC, hn]


/-! ## Part 2: `T*` estimates without `t >= 1` (the n6 input is `hC`); `hlt_g`, `d3x_113b`, `d4_113b` are reused -/

private theorem d3xa_j (c : WCtx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧
      (D96J x < l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) →
        (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫) := by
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
  have hch := hcDD_g F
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
    field_simp at eQ; linarith only [eQ]
  have hPP : PP x = ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [← eP, h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hth : th x = (sdOf x).θ := rfl
  rw [hdl, hθ, hth] at gB gG gE
  exact d3sJ (xs := xs0) (QQ := QQ x) (PP := PP x) (DD := DD x) _ _ _ _ _ _ _ _ _ _ a.hp a.hm a.hh a.hθ0 a.hd0 hl
    (by linarith only [hpl]) c8.c1 he hDb hQd hPP (by linear_combination gB) (by linear_combination gG)
    (by linear_combination gE)


/-- (17), `z4 > z2`: `(p + D4) w + p R - D4 h > 0`; from `w > -lam` (d3) and `D4 (h + lam) <= p (R - lam)` -/
private theorem d4a_j (c : WCtx x F s t) (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ := by
  have a := scA_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
  have hd3 := d3xa_j c hQ hDb hBC hz2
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
    by_cases hK : (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam) ≤ (sdOf x).p * ((sdOf x).R - (sdOf x).lam)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [a.hp]) hg3) (mul_nonneg he.le (by linarith))
    · push Not at hK
      have hlt := hlt_g c hQ hDb
      have hw := hd3.2 hlt
      have hDh := hD
      have e1 := mul_pos (show 0 < (sdOf x).p + (sdOf x).D4 by linarith [a.hp]) (sub_pos.2 hw)
      have e2 := mul_nonneg he.le (sub_nonneg.2 hDh)
      linarith only [e1, e2]
  exact d4sJ _ _ _ _ _ (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x) (sdOf x).p (sdOf x).h (sdOf x).lam
    (sdOf x).D4 (sdOf x).R hF4 hD4 hR hW hg4' a.hp hpos hg3'


/-- 2b starting point (needs `D > 0`, i.e. `k > i`): `(eps, 1)` has `f > 0`, `g3 > 0` and lies in `Om96J`. -/
private theorem start_j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    ∃ p0 ∈ Om96J F, 0 < f96J F p0 ∧ 0 < g96J x p0 := by
  have hl := l96_posJ c hQ
  have hγ : Continuous fun e : ℝ => ((e:ℝ), (1:ℝ)) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e - l96J x < 0 :=
    ev_lt91 (aff_fst_subJ _) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by show (0:ℝ) - l96J x < 0; linarith)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n2_01J c)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n3_01J c)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n6_01_j c hQ hC)
  have ez2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪x 2 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (z2_C_neg96J c hD)
  have ez6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 6 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 6 - x 1, Tp x (0, 1)⟫ < 0; linarith [z6_01J c])
  have ef : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪F.N 8, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪F.N 8, Tp x (0, 1)⟫ < 0; linarith [n8_01J c])
  have eg : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 3 - x 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 3 - x 2, Tp x (0, 1)⟫ < 0; linarith [g3_01J c])
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e:ℝ), (1:ℝ)) ∈ Om96J F ∧ 0 < f96J F (e, 1) ∧
      0 < g96J x (e, 1) := by
    filter_upwards [hpos, eL, e2, e3, e6, ez2, ez6, ef, eg] with e he hL h2 h3 h6 hz2 hz6 hf hg
    have he' : 0 < e := he
    have hn4 : ⟪F.N 4, Tp x (e, 1)⟫ < 0 := by
      have h0 := n4_01J c
      rw [tp_inner] at h0 ⊢
      show -⟪F.N 4, x 0 - x 1⟫ + e * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ < 0
      have h0' : -⟪F.N 4, x 0 - x 1⟫ + 0 * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ = 0 := h0
      linarith only [mul_neg_of_pos_of_neg he' (n4B_neg96J c), h0, he']
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, hn4⟩, h6⟩, hz2⟩, hz6⟩, ?_, ?_⟩
    · show -e < 0; linarith
    · show -(1:ℝ) < 0; norm_num
    · show 0 < ⟪F.N 8, Tp x (e, 1)⟫; linarith
    · show 0 < ⟪x 3 - x 2, Tp x (e, 1)⟫; linarith
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨(e, 1), he⟩


/-- the limit point `P0 = (0, i/k)` lies in `closure (Om96J F)` (curve `(eps^2, i/k + eps)`). -/
private theorem limit_mem_j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) ∈ closure (Om96J F) := by
  obtain ⟨-, -, hAB, hAC, hBC0, -, -, hCC⟩ := gm_pos83_c c
  have hl := l96_posJ c hQ
  have hz := z2_C_neg96J c hD
  rw [z2_gram] at hz
  dsimp only at hz
  have hBC : q83BC x < 0 := by linarith
  have hAB' : ⟪x 2 - x 1, x 0 - x 1⟫ = q83AB x := (real_inner_comm _ _).symm
  have hBC' : ⟪x 2 - x 1, x 6 - x 1⟫ = q83BC x := rfl
  rw [hAB', hBC']
  set X := q83AB x / q83BC x with hXdef
  have hX0 : 0 ≤ X := div_nonneg_of_nonpos hAB hBC.le
  have hX1 : X < 1 := (div_lt_one_of_neg hBC).2 (by linarith)
  have hXBC : X * q83BC x = q83AB x := div_mul_cancel₀ _ hBC.ne
  have s2 : ⟪F.N 2, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n2A_pos F) (n2_01J c).le
  have s3 : ⟪F.N 3, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n3A_pos91 F) (n3_01J c).le
  have s4 : ⟪F.N 4, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n4A_pos F) (n4_01J c).le
  have s6 : ⟪F.N 6, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 ((n6A_pos_101s c hQ hC).1) (n6_01_j c hQ hC).le
  have hγ : Continuous fun e : ℝ => ((e ^ 2 : ℝ), X + e) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ^ 2 - l96J x < 0 :=
    ev_lt0J (g := fun e : ℝ => e ^ 2 - l96J x) (by fun_prop) (by norm_num; exact hl)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s2)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s3)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s4)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s6)
  have g1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), q83B x * e + q83BC x < 0 :=
    ev_lt0J (g := fun e : ℝ => q83B x * e + q83BC x) (by fun_prop) (by simpa using hBC)
  have g2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < q83BC x * e + q83C x :=
    ev_gt96J (g := fun e : ℝ => q83BC x * e + q83C x) (by fun_prop) (by simpa using hCC)
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e ^ 2 : ℝ), X + e) ∈ Om96J F := by
    filter_upwards [hpos, eL, e2, e3, e4, e6, g1, g2] with e he hL h2 h3 h4 h6 hg1 hg2
    have he' : 0 < e := he
    have hz2 : ⟪x 2 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z2_gram]
      show -q83AB x + e ^ 2 * q83B x + (X + e) * q83BC x < 0
      linarith only [mul_neg_of_pos_of_neg he' hg1, hXBC, he', hg1]
    have hz6 : -⟪x 6 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z6_gram]
      show -(-q83AC x + e ^ 2 * q83BC x + (X + e) * q83C x) < 0
      linarith only [mul_pos he' hg2, mul_nonneg hX0 hCC.le, hAC, he', hg2, hX0, hCC]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, h4⟩, h6⟩, hz2⟩, hz6⟩
    · show -e ^ 2 < 0; linarith only [pow_pos he' 2, he']
    · show -(X + e) < 0; linarith
  refine mem_closure_of_tendsto (b := nhdsWithin (0:ℝ) (Set.Ioi 0)) (f := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) ?_ hev
  have := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this


/-- 2c finish: `g3(P0) >= 0` -/
private theorem limit_j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    0 ≤ g96J x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) := by
  obtain ⟨p0, hp0, hf0, hg0⟩ := start_j c hC hQ hD
  have hnn := g_nonneg (Om96_openJ F) (Om96_convexJ F) (inner_Tp_aff (F.N 8) x) (inner_Tp_aff (x 3 - x 2) x)
    (sign_prod96J c hL) hp0 hf0 hg0 (no_coincide96J F (neg_prod96J c hQ))
  have hcl : closure (Om96J F) ⊆ {q | 0 ≤ g96J x q} :=
    closure_minimal (fun q hq => hnn q hq) (isClosed_le continuous_const (inner_Tp_aff (x 3 - x 2) x).cont)
  exact hcl (limit_mem_j c hC hQ hD)


/-- (14): `D <= lam (m/d0 - sigma)` from `g3(P0) >= 0` (eliminate `J.T0` between `z2 = 0` and the zero B coordinate:
`(m - sigma d0) w0 + d0 D e0 = 0`, `e0 = z6(T0) > 0`, `w0 + lam e0 >= 0`, `m >= sigma d0`). -/
theorem D_bound_j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) := by
  have a := scA_of_c c
  have c8 := sc8_of_g c
  have hDD := DD_pos F
  have hO := (A54.wd_of A54.psiPos c.N).H.hO
  have hAB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hAC : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.1
  have hBC : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  -- k > 0
  have hz2C := z2_C96J c
  have hBCneg : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
    have h1 : 0 < DD x * D96J x := mul_pos hDD hD
    have h2 : ⟪x 2 - x 1, Tp x (0, 1)⟫ < 0 := z2_C_neg96J c hD
    have : ⟪x 2 - x 1, Tp x (0, 1)⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 0 - x 1⟫ := by
      simp only [Tp, inner_add_right, inner_neg_right, real_inner_smul_right]; ring
    have hc := real_inner_comm (x 2 - x 1) (x 0 - x 1)
    linarith
  set r := ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ with hr
  have hr0 : 0 ≤ r := div_nonneg_of_nonpos (by rw [real_inner_comm]; exact hAB) hBCneg.le
  have hg3 := limit_j c hC hL hQ hD
  rw [← hr] at hg3
  have hT : Tp x (0, r) = -(x 0 - x 1) + r • (x 6 - x 1) := by simp only [Tp]; module
  have hrb : r * ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 0 - x 1⟫ := by
    rw [hr]; exact div_mul_cancel₀ _ hBCneg.ne
  have hz2 : ⟪x 2 - x 1, Tp x (0, r)⟫ = 0 := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, hrb]
    ring
  have hAA' : ⟪x 0 - x 1, x 3 - x 2⟫ = (sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫ +
      ((sdOf x).m - (sdOf x).lam) * ⟪x 0 - x 1, x 2 - x 1⟫ + ((sdOf x).h + (sdOf x).lam) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have e : x 3 - x 2 = (sdOf x).p • (x 0 - x 1) + ((sdOf x).m - (sdOf x).lam) • (x 2 - x 1) +
        ((sdOf x).h + (sdOf x).lam) • (x 6 - x 1) := by
      rw [hT5, WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have he0 : 0 < ⟪x 6 - x 1, Tp x (0, r)⟫ := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (x 0 - x 1)]
    by_contra hn
    push Not at hn
    have hrY := mul_nonneg hr0 hY.le
    have h1 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h2 : r * ⟪x 6 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h3 : r = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hY.ne'
    have h4 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
      rw [real_inner_comm, ← hrb, h3]; ring
    have hg3' : ⟪x 3 - x 2, Tp x (0, r)⟫ = -(⟪x 0 - x 1, x 3 - x 2⟫) + r * ⟪x 3 - x 2, x 6 - x 1⟫ := by
      rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm]
    have : ⟪x 3 - x 2, Tp x (0, r)⟫ = -((sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫) := by
      rw [hg3', h3, hAA', h1, h4]; ring
    have := mul_pos a.hp hg
    simp only [g96J] at hg3
    linarith
  -- the frame computation
  have hrep := ZT_rep96J F r
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96J (x := x)
  have hdl := dlt_zero_c c
  have hch := hcDD_g F
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 1 - (x 2 - x 1) := by
    module
  rw [hEE, ← hrep, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hz2] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith only [eQ]
  have hPP : PP x = (sdOf x).P * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hDdef : D96J x * DD x = (sdOf x).h * (1 - (sdOf x).θ) * DD x -
      (sdOf x).p * (PP x - (sdOf x).θ * (1 - (sdOf x).θ) * DD x) := by
    unfold D96J
    have : (sdOf x).R0 = (sdOf x).P - (sdOf x).θ * (1 - (sdOf x).θ) := by linarith only [eP]
    rw [this, hPP]; ring
  have hth : th x = (sdOf x).θ := rfl
  have hg3' : 0 ≤ ⟪x 3 - x 2, Tp x (0, r)⟫ := hg3
  have hc1 := c8.c1
  have hd0 := a.hd0
  have hZp' := hZp
  rw [hdl, hθ, hth] at gB gG gE
  generalize (sdOf x).p = p at *
  generalize (sdOf x).m = m at *
  generalize (sdOf x).h = h at *
  generalize (sdOf x).θ = θ at *
  generalize (sdOf x).lam = lam at *
  generalize (sdOf x).d0 = d0 at *
  generalize QQ x = QQ at *
  generalize PP x = PP at *
  generalize DD x = DD at *
  generalize D96J x = D at *
  generalize ⟪x 6 - x 1, Tp x (0, r)⟫ = e0 at *
  generalize ⟪x 3 - x 2, Tp x (0, r)⟫ = g3 at *
  have R1 : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * ((h * (1 - θ) * DD - p * (PP - θ * (1 - θ) * DD)) *
      (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ)) = 0 := by
    linear_combination (d0 * (1 - θ)) * gB + (m * (r - 1)) * hQd
  have hE : (p + m + h) * e0 = DD * (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ) := by
    linear_combination gE
  have hK : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * D * ((p + m + h) * e0) = 0 := by
    linear_combination R1 + (d0 * D) * hE + (d0 * (((p + m + h) * r - (r - 1) * h) -
      (p + m + h + (r - 1) * p) * θ)) * hDdef
  have R2 : (p + m + h) * g3 = (r - 1) * QQ + lam * ((p + m + h) * e0) := by
    linear_combination gG - lam * gE
  have hu : 0 ≤ m - (1 - θ) * d0 := by linarith
  have hZe : 0 < (p + m + h) * e0 := mul_pos hZp' he0
  have h5 : 0 ≤ (m - (1 - θ) * d0) * ((p + m + h) * g3) := mul_nonneg hu (mul_nonneg hZp'.le hg3')
  have h6 : 0 ≤ ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) := by
    have : ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) =
        (m - (1 - θ) * d0) * ((p + m + h) * g3) := by
      rw [R2]; linear_combination (-1:ℝ) * hK
    rw [this]; exact h5
  have h7 : 0 ≤ lam * (m - (1 - θ) * d0) - d0 * D := by
    exact (mul_nonneg_iff_of_pos_left hZe).1 h6
  rw [show lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 by field_simp, le_div_iff₀ hd0]
  linarith



/-! ## Part 3: claim 4 -/

private theorem hDb_114j (c : WCtx x F s t) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) := by
  have a := scA_of_c c
  have c1 := (sc8_of_g c).c1
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  by_cases hD : 0 < D96J x
  · exact D_bound_j c hC hL hQ hD
  · push Not at hD
    have h0 : 0 ≤ (sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ) := by
      rw [sub_nonneg, le_div_iff₀ a.hd0]; linarith
    have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
    linarith only [mul_nonneg hl.le h0, hD, hl, h0]

/-- A114 sec. 3d-3f: the nonpositive endpoint `z2end <= 0` of claim 4 -/
theorem nonpos_114j (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hz : z2end (sdOf x) ≤ 0) : Gen.SplitAny F := by
  have cw := c.c
  have hQ := A114c.refl_guard_114c c hV he
  have hC := n6C_nonpos_114j c hV he
  have hz' := z2_nonpos_g cw hz
  have hBC := bc_neg96J cw hQ hz'
  obtain ⟨xs0, h0, h1, hzz⟩ := exists_xs0_96J cw hQ hz'
  have hA6 := (n6A_pos_101s cw hQ hC).1
  obtain ⟨n2, n3, n4⟩ := signs_114j cw hQ h0 h1
  have d6 := d6_96J cw hQ hBC hzz
  have hDb := hDb_114j cw hC hQ
  have d3 := (d3x_113b cw hQ hDb hBC hzz).1
  have d4 : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ := by
    by_cases hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R
    · exact d4a_j cw hD hQ hDb hBC hzz
    · exact d4_113b cw (not_le.1 hD) (A113c.h6_113c cw) (A114c.D4_le_d_114c c) hQ hDb hBC hzz
  exact split_of_tstar101t cw hQ h0 hBC hzz n2 n3 n4 (fun xs hxs => n6le_114j cw hC hxs) hA6 d3 d4 d6

/-- A114 sec. 3c + 3d-3f: the fourth `ResRefl7` conjunct -/
theorem claim4_114 (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3) :
    Gen.SplitAny F := by
  have cw := c.c
  have hQ := A114c.refl_guard_114c c hV he
  have hC := n6C_nonpos_114j c hV he
  by_cases hz : 0 < z2end (sdOf x)
  · have hG := A114h.pos_end_114h c hV he hz
    have hA6 := (n6A_pos_101s cw hQ hC).1
    have hA4 : 0 ≤ ⟪F.N 4, x 0 - x 1⟫ := by
      rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
    exact split_z2pos_101s cw (n6Tw_le_114j cw hQ hC) hA4 hA6 hQ hG (z2end_pos_g cw hz)
  · exact nonpos_114j c hV he (not_lt.1 hz)

end Minimality.A114j
