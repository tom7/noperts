module

public import MathlibSubset
public import Minimality.A75
public import Minimality.A83

@[expose] public section

/-! # A87: the wall leaf after A83

`A83.wall_split_st'` closes the reduced wall stratum (`A75.ResRefl2`) when `V > U` (`0 < ⟪N3, x6 - x2⟫`) and `s, t < 1`.
`ResRefl3` is the remainder: `V <= U`, or `s >= 1`, or `t >= 1` (Astra A82: `s >= 1, t < 1, V > U` closes by split
12536/12/6; `t >= 1` forces `J6 < 0`; `V <= U` is compatible with the scalar rows). -/

namespace Minimality.A87

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
open Minimality.A54 Minimality.A57 Minimality.A47

/-- **The wall remainder** after A83. -/
def ResRefl3 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x) (1 - WallEdges.lam x) (e4 x) →
  ¬ StrictTan x F → ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ →
  WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ →
  (⟪F.N 3, x 6 - x 2⟫ ≤ 0 ∨ 1 ≤ s ∨ 1 ≤ t) → False

theorem resRefl2_of (h : ResRefl3) : A75.ResRefl2 := by
  intro x F s t hN hC h12 hS hd hχ
  by_cases hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  · by_cases hs : s < 1
    · by_cases ht : t < 1
      · exact A48b.noSplit_of_dom F hN.1 (A83.wall_split_st' ⟨hN, hC, h12, hd, hχ, hV⟩ ht hs)
      · exact h x F s t hN hC h12 hS hd hχ (Or.inr (Or.inr (not_lt.1 ht)))
    · exact h x F s t hN hC h12 hS hd hχ (Or.inr (Or.inl (not_lt.1 hs)))
  · exact h x F s t hN hC h12 hS hd hχ (Or.inl (not_lt.1 hV))

end Minimality.A87
