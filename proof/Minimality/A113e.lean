module

public import Minimality.A101

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113e

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `G = <N3, A>` (Astra's `n3(A)`) -/
noncomputable def G3 (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, x 0 - x 1⟫
/-- `n3(B)`; Astra's `U = nB3 / G3` -/
noncomputable def nB3 (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, x 2 - x 1⟫
/-- the lex view of 2c, negated (so that the facets `{0,2,3,5,6,7,8}` are the positive ones of `A49.cl0164`):
`G3 (B) - nB3 A = G3 (B - U A)` -/
noncomputable def bv (F : S0xFac 9 s0x_S24 x) : ℝ³ := G3 F • (x 2 - x 1) - nB3 F • (x 0 - x 1)
/-- secondary view `A - C` (negation of `C - A`) -/
noncomputable def dv (x : Fin 7 → ℝ³) : ℝ³ := x 0 - x 6


section
variable (F)
/-- `<N t, x a - x b>` -/
private theorem iv (t : Fin 9) (a b : Fin 7) : ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) := F.inner_sub t a b

theorem G3_eq : G3 F = - F.f 3 (x 1) := by
  unfold G3; rw [iv, F.zero 3 0 (by decide)]; ring

theorem G3_pos : 0 < G3 F := by rw [G3_eq]; linarith [F.neg 3 1 (by decide)]

theorem nB3_eq : nB3 F = F.f 3 (x 2) - F.f 3 (x 1) := by unfold nB3; rw [iv]

private theorem G3_sub_nB3 : 0 < G3 F - nB3 F := by
  rw [G3_eq, nB3_eq]; linarith [F.neg 3 2 (by decide)]

/-- general expansion of facet values at the view `bv` -/
private theorem nbv (t : Fin 9) :
    ⟪F.N t, bv F⟫ = G3 F * (F.f t (x 2) - F.f t (x 1)) - nB3 F * (F.f t (x 0) - F.f t (x 1)) := by
  unfold bv
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, iv, iv]
end

/-- `nB3 > 0` (Astra: `U > 0`), from `p < 1` and `V <= U` -/
private theorem nB3_pos (c : WCtx x F s t) (hp : pp x < 1 - lam x) : 0 < nB3 F := by
  have W := A54.wd_of A54.psiPos c.N
  have hl0 := W.H.lamp
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨p0, p1, p2⟩ := O38Pencil.yf_pos' F 3 (by decide)
  have e := congrArg (fun w => ⟪F.N 3, w⟫) (B17Bridge.hxY F 3)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [iv F 3 3 1, F.zero 3 3 (by decide)] at e
  have hV : ⟪F.N 3, x 6 - x 1⟫ ≤ nB3 F := by
    have := c.hV
    rw [iv F 3 6 2] at this
    rw [nB3_eq, iv F 3 6 1]; rw [iv F 3 2 1] at *; linarith
  have h2 : ⟪F.N 3, x 2 - x 1⟫ = nB3 F := rfl
  have h0 : ⟪F.N 3, x 0 - x 1⟫ = G3 F := rfl
  rw [h2, h0] at e
  have hY0 : Yf x 3 0 < 1 := by rw [y0]; show pp x < 1; linarith
  have hG := G3_pos F
  have hG3 : G3 F = -F.f 3 (x 1) := G3_eq F
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg p2.le (sub_nonneg.2 hV), mul_nonneg p1.le (neg_nonneg.2 hn), mul_pos (sub_pos.2 hY0) hG]

/-! ## facet signs at `bv` (rows of Astra 2c, sign-flipped) -/


section
variable (F)

private theorem nd (t : Fin 9) : ⟪F.N t, dv x⟫ = F.f t (x 0) - F.f t (x 6) := by unfold dv; rw [iv]

theorem sg0 : FU F (bv F) (dv x) (0 : ℝ³) 0 := by
  have h := nbv F 0
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h
  refine lp_tie (by rw [h]; ring) ?_
  rw [nd, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)]

theorem sg3 : FU F (bv F) (dv x) (0 : ℝ³) 3 := by
  have h := nbv F 3
  rw [F.zero 3 0 (by decide)] at h
  have e1 := G3_eq F; have e2 := nB3_eq F
  refine lp_tie (by rw [h, e2]; rw [e1]; ring) ?_
  rw [nd, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]

theorem sg1 : FD F (bv F) (dv x) (0 : ℝ³) 1 := by
  have h := nbv F 1
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide)] at h
  refine Or.inl ?_
  show 0 < -⟪F.N 1, bv F⟫
  rw [h]; nlinarith [G3_pos F, F.neg 1 2 (by decide)]

theorem sg2 : FU F (bv F) (dv x) (0 : ℝ³) 2 := by
  have h := nbv F 2
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h
  refine Or.inl ?_
  show 0 < ⟪F.N 2, bv F⟫
  rw [h]; nlinarith [G3_sub_nB3 F, F.neg 2 1 (by decide)]

theorem sg5 (hn : 0 < nB3 F) : FU F (bv F) (dv x) (0 : ℝ³) 5 := by
  have h := nbv F 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide)] at h
  refine Or.inl ?_
  show 0 < ⟪F.N 5, bv F⟫
  rw [h]; nlinarith [F.neg 5 0 (by decide)]

theorem sg6 (hn : 0 < nB3 F) : FU F (bv F) (dv x) (0 : ℝ³) 6 := by
  have h := nbv F 6
  rw [F.zero 6 2 (by decide)] at h
  refine Or.inl ?_
  show 0 < ⟪F.N 6, bv F⟫
  rw [h]; nlinarith [G3_sub_nB3 F, F.neg 6 1 (by decide), F.neg 6 0 (by decide)]

theorem sg7 (hn : 0 < nB3 F) : FU F (bv F) (dv x) (0 : ℝ³) 7 := by
  have h := nbv F 7
  rw [F.zero 7 2 (by decide)] at h
  refine Or.inl ?_
  show 0 < ⟪F.N 7, bv F⟫
  rw [h]; nlinarith [G3_sub_nB3 F, F.neg 7 1 (by decide), F.neg 7 0 (by decide)]

theorem sg4 (hl : 0 < omega4 x) (hn : 0 < nB3 F) : FD F (bv F) (dv x) (0 : ℝ³) 4 := by
  have h := nbv F 4
  have hB : ⟪F.N 4, x 2 - x 1⟫ < 0 := A49.n4B_neg F hl
  rw [iv] at hB
  rw [F.zero 4 0 (by decide)] at h
  refine Or.inl ?_
  show 0 < -⟪F.N 4, bv F⟫
  rw [h]; nlinarith [G3_pos F, F.neg 4 1 (by decide), mul_pos (G3_pos F) (neg_pos.2 hB)]
end

/-! ## depths -/

theorem dep (v w : Fin 7) : ⟪x v, bv F⟫ - ⟪x w, bv F⟫ = ⟪x v - x w, bv F⟫ := by rw [inner_sub_left]

private theorem bv_inner (a : Fin 7) :
    ⟪x a - x 1, bv F⟫ = G3 F * ⟪x a - x 1, x 2 - x 1⟫ - nB3 F * ⟪x a - x 1, x 0 - x 1⟫ := by
  unfold bv; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem l01 (c : WCtx x F s t) (hn : 0 < nB3 F) : ⟪x 0, bv F⟫ < ⟪x 1, bv F⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨-, hA, -, -, hAB, -⟩ := A585.slice_data F W.H.hO
  have h1 := bv_inner (F := F) 0
  have h2 := dep (F := F) 0 1
  nlinarith [G3_pos F, mul_nonneg (G3_pos F).le (neg_nonneg.2 hAB), mul_pos hn hA]

theorem l61 (c : WCtx x F s t) (hle : ⟪x 6 - x 1, bv F⟫ ≤ 0) :
    LL x (bv F) (dv x) (0 : ℝ³) 6 1 := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨-, -, -, hC, -, hAC⟩ := A585.slice_data F W.H.hO
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hne : x 6 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have hCC : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 hne
  refine ll_of_le_tie (by have := dep (F := F) 6 1; linarith) ?_
  unfold dv
  have e : ⟪x 6, x 0 - x 6⟫ - ⟪x 1, x 0 - x 6⟫ = ⟪x 6 - x 1, x 0 - x 6⟫ := by rw [inner_sub_left]
  have e2 : ⟪x 6 - x 1, x 0 - x 6⟫ = ⟪x 6 - x 1, x 0 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [real_inner_comm] at hAC
  linarith


theorem omega4_pos_c (c : WCtx x F s t) : 0 < omega4 x := (A54.wd_of A54.psiPos c.N).H.hC.2.1

/-- **2c LexAny** (A113 sec. 2c): rim 0164 at the lex view `UA - B` tilted toward `C - A` (here negated).
Inputs: `p < η`, the facet-8 sign at `UA - B` (2b) and the depth comparison `z4 > z6` there (2a). -/
theorem lex0164_113e (c : WCtx x F s t) (hp : pp x < 1 - lam x) (h8 : 0 < ⟪F.N 8, bv F⟫)
    (h46 : ⟪x 4, bv F⟫ < ⟪x 6, bv F⟫) : Gen.LexAny F := by
  have hn := nB3_pos c hp
  have hU : ∀ t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), FU F (bv F) (dv x) (0 : ℝ³) t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sg0 F, sg2 F, sg3 F, sg5 F hn, sg6 F hn, sg7 F hn, Or.inl h8]
  have hD : ∀ t ∈ ({1, 4} : Finset (Fin 9)), FD F (bv F) (dv x) (0 : ℝ³) t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [sg1 F, sg4 F (omega4_pos_c c) hn]
  by_cases hz : 0 < ⟪x 6 - x 1, bv F⟫
  · refine gen_closer F A49.c0164 (by norm_num) A49.c0164_inj _ _ A49.c0164_cyc (bv F) (dv x) 0 hU hD
      [(0, 1), (1, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ll_of_lt (l01 c hn)
    · exact ll_of_lt (by have := dep (F := F) 6 1; show ⟪x 1, bv F⟫ < ⟪x 6, bv F⟫; linarith)
  · push Not at hz
    refine gen_closer F A49.c0164 (by norm_num) A49.c0164_inj _ _ A49.c0164_cyc (bv F) (dv x) 0 hU hD
      [(0, 1), (2, 1), (3, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (l01 c hn)
    · exact l61 c hz
    · exact ll_of_lt h46

end Minimality.A113e
