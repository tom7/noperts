module

public import Minimality.A101

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113c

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

/-- `Z <x0 - x1, E> = DD (m θ - h σ)` -/
theorem z0E_113c (F : S0xFac 9 s0x_S24 x) :
    (pp x + mm x + hh x) * ⟪x 0 - x 1, x 6 - x 2⟫ = DD x * (mm x * th x - hh x * (1 - th x)) := by
  have e := WallEdges.hWE F
  rw [WallEdges.Wv_rep F] at e
  simp only [inner_add_left, real_inner_smul_left] at e
  have hA : ⟪x 0 - x 1, x 6 - x 2⟫ = chi x + ⟪x 2 - x 1, x 6 - x 2⟫ := by
    rw [show x 0 - x 1 = (x 0 - x 2) + (x 2 - x 1) by abel, inner_add_left]
    have : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by unfold chi; exact real_inner_comm _ _
    rw [this]
  have hC : ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 2 - x 1, x 6 - x 2⟫ + DD x := by
    rw [show x 6 - x 1 = (x 2 - x 1) + (x 6 - x 2) by abel, inner_add_left]; rfl
  have hch : chi x = th x * DD x := by
    have := DD_pos F; unfold th; field_simp
  rw [hA]
  rw [hC] at e
  rw [hA] at e
  unfold pp
  linear_combination e + (mm x + hh x) * hch

private theorem z0pos_113c (c : WCtx x F s t)
    (hn : (sdOf x).h * (1 - (sdOf x).θ) < (sdOf x).m * (sdOf x).θ) : 0 < ⟪x 0 - x 1, x 6 - x 2⟫ := by
  have a := scA_of_c c
  have hZ : 0 < pp x + mm x + hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h
    linarith
  have e := z0E_113c F
  have hDD := DD_pos F
  have hn' : hh x * (1 - th x) < mm x * th x := hn
  have : 0 < DD x * (mm x * th x - hh x * (1 - th x)) := mul_pos hDD (by linarith)
  rw [← e] at this
  exact pos_of_mul_pos_right this hZ.le

theorem nA3_113c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem nA5_113c (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]

set_option maxHeartbeats 2000000 in
theorem h6_113c (c : WCtx x F s t) :
    (sdOf x).m * (sdOf x).θ ≤ (sdOf x).h * (1 - (sdOf x).θ) := by
  by_contra hn
  push Not at hn
  have z0 := z0pos_113c c hn
  have W := A54.wd_of A54.psiPos c.N
  have H := W.H
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  apply hL
  have hV := c.hV
  have A21 := WallEdges.C2E_neg F H.hO; rw [inner_sub_left] at A21
  have A40 := M_E_pos_c c; rw [inner_sub_left] at A40
  have A32 := eqb_a32 F; rw [inner_sub_left] at A32
  have p32 : 0 < lam x * DD x := mul_pos H.lamp (DD_pos F)
  rw [inner_sub_left] at z0
  have fac4 : ∀ t : Fin 9, LexPos3 (if patT4 t then ⟪F.N t, -(x 6 - x 2)⟫ else -⟪F.N t, -(x 6 - x 2)⟫)
      (if patT4 t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫)
      (if patT4 t then ⟪F.N t, WallEdges.Wv x⟫ else -⟪F.N t, WallEdges.Wv x⟫) := by
    intro t; fin_cases t
    · exact Or.inl (by simpa [patT4, -neg_sub] using WallEdges.nE0 F)
    · exact Or.inl (by simpa [patT4, -neg_sub] using WallEdges.nE1 F)
    · exact Or.inl (by simpa [patT4, -neg_sub] using Tie236.n2_E F)
    · rcases lt_or_eq_of_le hV with h | h
      · exact Or.inl (by simpa [patT4, -neg_sub] using h)
      · exact Or.inr ⟨by simpa [patT4, -neg_sub] using h, Or.inl (by simpa [patT4] using nA3_113c F)⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using Tie236.n4_E F)
    · exact Or.inr ⟨by simpa [patT4, -neg_sub] using WallEdges.nE5 F,
        Or.inl (by simpa [patT4] using nA5_113c F)⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using WallEdges.nE6 F)
    · exact Or.inr ⟨by simpa [patT4, -neg_sub] using Tie236.n7_E F,
        Or.inl (by simpa [patT4] using WallEdges.n7negA' H)⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using WallEdges.nE8 F)
  refine gen_closer F WallEdges.cT4 (by norm_num) WallEdges.cT4_inj _ _ WallEdges.hcycT4 (-(x 6 - x 2)) (x 0 - x 1) (WallEdges.Wv x)
    ?_ ?_ [(4, 0), (0, 1), (1, 2), (3, 2)] ?_ (by decide)
  · intro t ht
    exact up_of (pat := patT4) (a := fun t => ⟪F.N t, -(x 6 - x 2)⟫) (b := fun t => ⟪F.N t, x 0 - x 1⟫)
      (c := fun t => ⟪F.N t, WallEdges.Wv x⟫) fac4 (by revert t; decide)
  · intro t ht
    exact dn_of (pat := patT4) (a := fun t => ⟪F.N t, -(x 6 - x 2)⟫) (b := fun t => ⟪F.N t, x 0 - x 1⟫)
      (c := fun t => ⟪F.N t, WallEdges.Wv x⟫) fac4 (by revert t; decide)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (v := 4) (w := 0) (by rw [inner_neg_right, inner_neg_right]; linarith)
    · exact ll_of_lt (v := 0) (w := 1) (by rw [inner_neg_right, inner_neg_right]; linarith)
    · exact ll_of_lt (v := 1) (w := 2) (by rw [inner_neg_right, inner_neg_right]; linarith)
    · exact ll_of_lt (v := 3) (w := 2) (by rw [inner_neg_right, inner_neg_right]; linarith)

end Minimality.A113c
