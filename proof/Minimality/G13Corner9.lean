module

public import Minimality.G13Corner8
public import Minimality.ChainTails9

@[expose] public section

/-!
# G13Corner9: the corner Props of `G13Corner8` by contradiction at the mirror

`G13TieB1L_open8` concludes `G13b1` at the mirror, i.e. `0 < N2.V016` (`g13b1_mirror_iff`).  If instead
`N2.V016 <= 0`, the point lies in `BoxR1` or `BoxR2`:
* `BoxL1 ∩ BoxR2` is the region of `ChainTailG12` (already an input of the open statement, via
  `ChainTailG12_12a_rem6 ∧ ChainTailG12_12b_rem4`), so this case costs nothing new;
* `BoxL1b ∩ BoxR1b` is the symmetric tie-tie corner: the right corner's own closures
  (`b1l_closed8` at the mirror) give `B1LCorner8` at both `x` and the mirror;
* `BoxL1b ∩ BoxR1a` is the mixed corner (isolated).
The right Prop is the same argument with the roles of `x` and the mirror exchanged.
-/

namespace Minimality.G13Corner9Proof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5 Minimality.ChainTails6
  Minimality.ChainTails7 Minimality.ChainTails8 Minimality.ChainTails9 Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner3Proof Minimality.G13Corner7Proof Minimality.G13Corner8Proof

variable {x : Fin 7 → ℝ³}

/-! ### 1. `ChainTailG12` from the open G12 pieces -/

/-- A facet cell of the mirror makes `x` Rupert. -/
theorem rupert_of_fc' (F : S0xFac 9 s0x_S24 x) (h : FacetCellF (sym24 F)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_comp_pi24 ?_
  obtain ⟨tf, uf, htf, hnb⟩ := h
  let fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ := fun i =>
    { toFun := fun v => (sym24 F).f i v
      linear := (innerSL ℝ ((sym24 F).N i)).toLinearMap
      map_vadd' := fun p v => by
        have h1 := (sym24 F).hN i (v +ᵥ p) p
        simp only [vadd_eq_add, add_sub_cancel_right] at h1
        change (sym24 F).f i (v + p) = ⟪(sym24 F).N i, v⟫ + (sym24 F).f i p
        linarith }
  exact isRupert_of_facetCell24 fs
    (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩) ⟨tf, uf, htf, hnb⟩

theorem g12a_rem_of_rem' (h : ChainTailG12_12a_rem') : ChainTailG12_12a_rem := by
  intro x F s t hCR h126 hd
  by_cases hFC : FacetCellF (sym24 F)
  · exact hCR.2.2.2.2.2.2.2 (Or.inl (rupert_of_fc' F hFC))
  · refine h x F s t hCR hFC h126 ?_
    rcases hd with ⟨a, b, c, d⟩ | hr
    · exact Or.inl ⟨a, b, c, d.resolve_left hFC⟩
    · exact Or.inr hr

theorem g12b_rem_of_rem' (h : ChainTailG12_12b_rem') : ChainTailG12_12b_rem := by
  intro x F s t hCR h126 hd
  by_cases hFC : FacetCellF (sym24 F)
  · exact hCR.2.2.2.2.2.2.2 (Or.inl (rupert_of_fc' F hFC))
  · refine h x F s t hCR hFC h126 ?_
    rcases hd with ⟨a, b, c, d | ⟨e, f⟩⟩ | hr
    · exact Or.inl ⟨a, b, c, Or.inl d⟩
    · exact Or.inl ⟨a, b, c, Or.inr ⟨e, f.resolve_left hFC⟩⟩
    · exact Or.inr hr

/-- **`ChainTailG12` from the two open G12 pieces of the open statement v57.** -/
theorem chainTailG12_of_rem64 (h12a : ChainTailG12_12a_rem6) (h12b : ChainTailG12_12b_rem4) :
    ChainTailG12 :=
  chainTailG12_of_split
    (chainTailG12_12a_of_rem (g12a_rem_of_rem' (chainTailG12_12a_rem'_of_rem2
      (chainTailG12_12a_rem2_of_rem3 (chainTailG12_12a_rem3_of_rem4
        (chainTailG12_12a_rem4_of_rem5 (chainTailG12_12a_rem5_of_rem6 h12a)))))))
    (chainTailG12_12b_of_rem (g12b_rem_of_rem' (chainTailG12_12b_rem'_of_rem2
      (chainTailG12_12b_rem2_of_rem3 (chainTailG12_12b_rem3_of_rem4 h12b)))))

/-! ### 2. The remaining corner Props -/

/-- **Mixed corner (left)**: the left corner inside the mirror box `BoxR1a`. -/
def G13MixL_open9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner8 x F →
    BoxR1a x F → False

/-- **Mixed corner (right, mirror)**: the right corner inside `BoxL1a`. -/
def G13MixR_open9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner8 (x ∘ pi24) (sym24 F) →
    BoxL1a x F → False

/-- **Tie-tie corner** (symmetric): `BoxL1b ∩ BoxR1b` with `B1LCorner8` on both sides, and the tie
hypotheses of the left or of the right corner. -/
def G13TieTie_open9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → BoxR1b x F → B1LCorner8 x F → B1LCorner8 (x ∘ pi24) (sym24 F) →
    (((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∧ LC012Tie x F) ∨
      ((H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) ∧ LC012Tie (x ∘ pi24) (sym24 F))) → False

/-! ### 3. The reductions -/

theorem open8L_of_open9 (hG12 : ChainTailG12) (hM : G13MixL_open9) (hT : G13TieTie_open9) :
    G13TieB1L_open8 := by
  intro x F s t hh hbox hH ht hc
  have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
  rw [g13b1_mirror_iff F hh.1 hR]
  by_contra hneg
  push Not at hneg
  have hN4' : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0 := by rw [sym24_N4]; exact hneg
  rcases le_or_gt ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ 0 with h7 | h7
  · have hR1 : BoxR1 x F := ⟨hN4', h7⟩
    by_cases ha : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧ 1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
    · exact hM x F s t hh hbox hH ht hc ⟨hR1, ha⟩
    · have hR1b : BoxR1b x F := ⟨hR1, ha⟩
      have hc' : B1LCorner8 (x ∘ pi24) (sym24 F) := by
        by_contra h
        exact hR (isRupert_of_comp_pi24 (b1l_closed8 (sym24 F) (coreRest_mirror hh.1 hR) hR1b h))
      exact hT x F s t hh hbox hR1b hc hc' (Or.inl ⟨hH, ht⟩)
  · exact hG12 x F s t hh.1 (Or.inl ⟨hbox.1, ⟨hN4', h7⟩⟩) hh.2.2.2.2.2.2.2.2.2.2.2

theorem open8R_of_open9 (hG12 : ChainTailG12) (hM : G13MixR_open9) (hT : G13TieTie_open9) :
    G13TieB1R_open8 := by
  intro x F s t hh hbox hH ht hc
  have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
  by_cases h4 : 0 < ⟪F.N 4, V012 x⟫
  · exact ⟨h4, n7_neg_of_n4_pos F (chamber24_of_hole hh.1) hh.1.1 h4⟩
  exfalso
  push Not at h4
  rcases le_or_gt ⟪F.N 7, V012 x⟫ 0 with h7 | h7
  · have hL1 : BoxL1 x F := ⟨h4, h7⟩
    by_cases ha : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
    · exact hM x F s t hh hbox hH ht hc ⟨hL1, ha⟩
    · have hL1b : BoxL1b x F := ⟨hL1, ha⟩
      have hcx : B1LCorner8 x F := by
        by_contra h
        exact hR (b1l_closed8 F hh.1 hL1b h)
      exact hT x F s t hh hL1b hbox hcx hc (Or.inr ⟨hH, ht⟩)
  · exact hG12 x F s t hh.1 (Or.inr ⟨⟨h4, h7⟩, hbox.1⟩) hh.2.2.2.2.2.2.2.2.2.2.2

/-- **Assembly 13.**  `ChainTailG13_leaf2` from `ChainTailG12` and the three corner Props of
section 2. -/
theorem chainTailG13_leaf2_of_props13 (hG12 : ChainTailG12) (hML : G13MixL_open9)
    (hMR : G13MixR_open9) (hT : G13TieTie_open9) : ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props12 (open8L_of_open9 hG12 hML hT) (open8R_of_open9 hG12 hMR hT)

/-- **Assembly 13'.**  The same with `ChainTailG12` replaced by the open G12 pieces of v57. -/
theorem chainTailG13_leaf2_of_props13' (h12a : ChainTailG12_12a_rem6) (h12b : ChainTailG12_12b_rem4)
    (hML : G13MixL_open9) (hMR : G13MixR_open9) (hT : G13TieTie_open9) : ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props13 (chainTailG12_of_rem64 h12a h12b) hML hMR hT

end Minimality.G13Corner9Proof
