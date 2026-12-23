module

public import Minimality.A101
public import Minimality.A113c

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114f

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A113c
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

private theorem n1W_114f (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, WallEdges.Wv x⟫ = -(mm x) * ⟪F.N 1, x 6 - x 2⟫ := by
  rw [WallEdges.Wv_rep F]
  simp only [inner_add_right, real_inner_smul_right]
  have h0 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have h6 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
  have h2 : ⟪F.N 1, x 2 - x 1⟫ = -⟪F.N 1, x 6 - x 2⟫ := by
    rw [F.inner_sub 1 2 1, F.inner_sub 1 6 2, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
  rw [h0, h6, h2]; ring

private theorem n6W_114f (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 6, WallEdges.Wv x⟫ = -(lam x) * ⟪F.N 6, x 6 - x 2⟫ := by
  rw [WallEdges.nW_eq, WallEdges.nU6]; ring

private theorem n4W_114f (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hC : CbarIn x) :
    ⟪F.N 4, WallEdges.Wv x⟫ = -(enKa x) * ⟪F.N 4, x 6 - x 2⟫ := by
  have hF4 := WallEdges.F4_pos F hO hR hC
  have e := congrArg (fun v => ⟪F.N 4, v⟫) (WallEdges.id4 F hO hR)
  simp only [inner_add_right, real_inner_smul_right] at e
  have l1 : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub 4 4 6, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have l2 : ⟪F.N 4, x 0 - x 6⟫ = 0 := by
    rw [F.inner_sub 4 0 6, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
  rw [l1, l2] at e
  unfold enKa
  field_simp
  linarith

private theorem n3W_114f (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
  rw [WallEdges.nW_eq]
  have : ⟪F.N 3, x 3 - x 2⟫ = ⟪F.N 3, x 0 - x 2⟫ := by
    rw [F.inner_sub 3 3 2, F.inner_sub 3 0 2, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]
  rw [this]

private theorem z0W_114f (c : Ctx2b101b x F s t) :
    (pp x + mm x + hh x) * ⟪x 0 - x 1, WallEdges.Wv x⟫ = ⟪WallEdges.Wv x, WallEdges.Wv x⟫ := by
  have hd := dlt_zero_2_101b c
  have t02 : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by unfold dlt at hd; linarith
  have t62 : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have a0 : ⟪x 0 - x 1, WallEdges.Wv x⟫ = ⟪x 2 - x 1, WallEdges.Wv x⟫ := by
    rw [show x 0 - x 1 = (x 0 - x 2) + (x 2 - x 1) by abel, inner_add_left, t02]; ring
  have a6 : ⟪x 6 - x 1, WallEdges.Wv x⟫ = ⟪x 2 - x 1, WallEdges.Wv x⟫ := by
    rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_left, t62]; ring
  have e := WallEdges.Wv_rep F
  have e2 : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ =
      ⟪oblX0 x 3 • (x 0 - x 1) + mm x • (x 2 - x 1) + hh x • (x 6 - x 1), WallEdges.Wv x⟫ := by
    rw [← e]
  rw [e2]
  simp only [inner_add_left, real_inner_smul_left]
  rw [a0, a6]
  unfold pp; ring

private theorem closerEy_114f (H : WallEdges.WallH x F) (y : ℝ) (hy : 0 ≤ y)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ + y * ⟪F.N 3, WallEdges.Wv x⟫ = 0)
    (hm : y * mm x < 1) (hk : y * enKa x < 1) (hl : y * lam x < 1)
    (z50 : ⟪x 5 - x 0, y • WallEdges.Wv x + (x 6 - x 2)⟫ < 0)
    (z01 : ⟪x 0 - x 1, y • WallEdges.Wv x + (x 6 - x 2)⟫ < 0) : Gen.LexAny F := by
  have hS := H.hS
  have f1 : ∀ t : Fin 9, ⟪F.N t, y • WallEdges.Wv x + (x 6 - x 2)⟫ =
      y * ⟪F.N t, WallEdges.Wv x⟫ + ⟪F.N t, x 6 - x 2⟫ := by
    intro t; simp only [inner_add_right, real_inner_smul_right]
  have hU2 : y • WallEdges.Wv x + (x 6 - x 2) =
      y • (x 3 - x 2) + (1 - lam x * y) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hU : ∀ t ∈ ({1, 3, 4, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, y • WallEdges.Wv x + (x 6 - x 2)⟫ ⟪F.N t, x 0 - x 1⟫ ⟪F.N t, WallEdges.Wv x⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine lp_pos ?_
      rw [f1, n1W_114f F]
      have := WallEdges.nE1 F
      nlinarith [mul_pos this (sub_pos.2 hm)]
    · exact lp_tie (by rw [f1]; exact h3 ▸ (by ring)) (nA3_113c F)
    · refine lp_pos ?_
      rw [f1, n4W_114f F H.hO H.hR H.hC]
      have := Tie236.n4_E F
      nlinarith [mul_pos this (sub_pos.2 hk)]
    · refine lp_pos ?_
      rw [f1]
      nlinarith [mul_nonneg hy (WallEdges.nW8 F hS).le, WallEdges.nE8 F]
  have hD : ∀ t ∈ ({0, 2, 5, 6, 7} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, y • WallEdges.Wv x + (x 6 - x 2)⟫) (-⟪F.N t, x 0 - x 1⟫)
        (-⟪F.N t, WallEdges.Wv x⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine lp_neg ?_
      rw [f1]
      nlinarith [mul_nonneg hy (neg_nonneg.2 (WallEdges.nW0 F hS).le), WallEdges.nE0 F]
    · refine lp_neg ?_
      rw [f1, WallEdges.nW2 F H.h2]; nlinarith [Tie236.n2_E F]
    · rcases hy.lt_or_eq with hpos | h0
      · refine lp_neg ?_
        rw [f1, WallEdges.nE5 F]
        nlinarith [mul_pos hpos (neg_pos.2 (WallEdges.nW5 F hS))]
      · refine lp_tie (by rw [f1, WallEdges.nE5 F, ← h0]; ring) (by linarith [nA5_113c F])
    · refine lp_neg ?_
      rw [f1, n6W_114f F]
      have := WallEdges.nE6 F
      nlinarith [mul_pos (neg_pos.2 this) (sub_pos.2 hl)]
    · exact lp_tie (by rw [f1, WallEdges.nW7 F, Tie236.n7_E F]; ring) (WallEdges.n7negA' H)
  have hz6 : 0 < ⟪x 6 - x 1, y • WallEdges.Wv x + (x 6 - x 2)⟫ := by
    rw [hU2]; simp only [inner_add_right, real_inner_smul_right]
    have hP : 0 < 1 - lam x * y := by linarith [mul_comm y (lam x)]
    nlinarith [mul_nonneg hy (WallU36.z6u_pos F H.hO H.hR H.hq).le,
      mul_pos hP (WallEdges.C6E_pos F H.hO)]
  have l50 : LL x (y • WallEdges.Wv x + (x 6 - x 2)) (x 0 - x 1) (WallEdges.Wv x) 5 0 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at z50; linarith
  have l01 : LL x (y • WallEdges.Wv x + (x 6 - x 2)) (x 0 - x 1) (WallEdges.Wv x) 0 1 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at z01; linarith
  have l16 : LL x (y • WallEdges.Wv x + (x 6 - x 2)) (x 0 - x 1) (WallEdges.Wv x) 1 6 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at hz6; linarith
  exact gen_closer F WallEdges.cT5 (by norm_num) WallEdges.cT5_inj _ _ WallEdges.hcycT5 _ _ _ hU hD
    [(4, 0), (0, 1), (1, 2)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact l50
        · exact l01
        · exact l16) (by decide)


set_option maxHeartbeats 1600000 in
/-- (7), upper bound: `h σ - m θ <= Q (1/v0 - 1/u)` (A114 1b), via LexAny at `(E + yW, A)` -/
theorem h7_114f (c : Ctx2b101b x F s t) :
    (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).m * (sdOf x).θ ≤
      (sdOf x).Q * (1 / (sdOf x).v0 - 1 / (sdOf x).u) := by
  by_contra hn
  push Not at hn
  have W := A54.wd_of A54.psiPos c.N
  have H := W.H
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  obtain ⟨q1, -, -⟩ := sc8q_2_101b c
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  apply hL
  set y : ℝ := 1 / (sdOf x).v0 - 1 / (sdOf x).u with hy_def
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have hu1 : 1 / (sdOf x).u * (sdOf x).u = 1 := by field_simp
  have hy0 : 0 ≤ y := by
    have h1 : 1 / (sdOf x).u ≤ 1 := by rw [div_le_one hu0]; exact b.hu1
    have h2 : 1 ≤ 1 / (sdOf x).v0 := by rw [le_div_iff₀ b.hv0]; linarith [b.hv01]
    rw [hy_def]; linarith
  have hyl : y * (sdOf x).lam = 1 - 1 / (sdOf x).u := by
    rw [hy_def]; linear_combination b.e1
  have hpos : 0 < 1 / (sdOf x).u := by positivity
  have hyl1 : y * lam x < 1 := by
    have : y * (sdOf x).lam < 1 := by linarith
    exact this
  have hm : y * mm x < 1 := by
    have h1 : y * (sdOf x).m ≤ y * (sdOf x).lam := mul_le_mul_of_nonneg_left a.hmL hy0
    have : y * (sdOf x).m < 1 := by linarith
    exact this
  have hk : y * enKa x < 1 := by
    have h1 : y * (sdOf x).κ ≤ y * (sdOf x).lam :=
      mul_le_mul_of_nonneg_left (by linarith [a.hκm, a.hmL]) hy0
    have : y * (sdOf x).κ < 1 := by linarith
    exact this
  -- the vanishing of n3 at the primary level
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have h3 : ⟪F.N 3, x 6 - x 2⟫ + y * ⟪F.N 3, WallEdges.Wv x⟫ = 0 := by
    have hua := en_ua W
    have hW3 := n3W_114f F
    have hu : (sdOf x).u * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, WallEdges.Wv x⟫ := hua
    have hlam : lam x * (⟪F.N 3, x 6 - x 2⟫ + y * ⟪F.N 3, WallEdges.Wv x⟫) = 0 := by
      have e1 : lam x * ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, WallEdges.Wv x⟫ := by
        linarith
      have e2 : y * lam x = 1 - 1 / (sdOf x).u := hyl
      rw [← hu] at e1 ⊢
      linear_combination e1 + ((sdOf x).u * ⟪F.N 3, x 0 - x 2⟫) * e2 - ⟪F.N 3, x 0 - x 2⟫ * hu1
    rcases mul_eq_zero.1 hlam with h | h
    · exact absurd h hl0.ne'
    · exact h
  have hF5 := WallEdges.F5_pos F H.hhp
  have hDD := DD_pos F
  have hZ : 0 < pp x + mm x + hh x := by
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h
    linarith [a.hp, a.hm, a.hh]
  -- z5 < z0
  have z50 : ⟪x 5 - x 0, y • WallEdges.Wv x + (x 6 - x 2)⟫ < 0 := by
    have hq := mul_le_mul_of_nonneg_left q1 hy0
    have ee : y * ((sdOf x).u * (sdOf x).lam * (sdOf x).θ) = (sdOf x).u * (sdOf x).θ - (sdOf x).θ := by
      linear_combination ((sdOf x).u * (sdOf x).θ) * hyl - (sdOf x).θ * hu1
    have key : y * (sdOf x).Q < (sdOf x).u * (sdOf x).θ := by linarith [a.hθ0]
    have key' : y * (QQ x / DD x) < (1 - L5 x) / F5 x * (chi x / DD x) := key
    have m1 := mul_lt_mul_of_pos_left key' (mul_pos hF5 hDD)
    have e1 : F5 x * DD x * (y * (QQ x / DD x)) = y * F5 x * QQ x := by field_simp
    have e2 : F5 x * DD x * ((1 - L5 x) / F5 x * (chi x / DD x)) = (1 - L5 x) * chi x := by field_simp
    have hA := WallEdges.A5_eq F H.hhp H.hwall
    have hν := WallEdges.nu_eq F H.hhp H.hwall
    rw [dlt_zero_2_101b c] at hA
    rw [inner_add_right, real_inner_smul_right, hA]
    have : ⟪x 5 - x 0, x 6 - x 2⟫ = -((1 - L5 x) * chi x) := by linarith
    rw [this]
    have hQ : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
    rw [hQ]; nlinarith
  -- z0 < z1
  have z01 : ⟪x 0 - x 1, y • WallEdges.Wv x + (x 6 - x 2)⟫ < 0 := by
    have h0E := z0E_113c F
    have h0W := z0W_114f c
    have hn' : (sdOf x).Q * y < (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).m * (sdOf x).θ := by
      linarith
    have hn'' : QQ x / DD x * y < hh x * (1 - th x) - mm x * th x := hn'
    have m2 : QQ x * y < DD x * (hh x * (1 - th x) - mm x * th x) := by
      have := mul_lt_mul_of_pos_left hn'' hDD
      have e : DD x * (QQ x / DD x * y) = QQ x * y := by field_simp
      linarith
    have : (pp x + mm x + hh x) * ⟪x 0 - x 1, y • WallEdges.Wv x + (x 6 - x 2)⟫ < 0 := by
      rw [inner_add_right, real_inner_smul_right]
      have eq : (pp x + mm x + hh x) * (y * ⟪x 0 - x 1, WallEdges.Wv x⟫ + ⟪x 0 - x 1, x 6 - x 2⟫) =
          y * ⟪WallEdges.Wv x, WallEdges.Wv x⟫ + DD x * (mm x * th x - hh x * (1 - th x)) := by
        linear_combination y * h0W + h0E
      rw [eq]
      have hQ : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
      rw [hQ]; nlinarith
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hZ.le hge]
  exact closerEy_114f H y hy0 h3 hm hk hyl1 z50 z01

end Minimality.A114f
