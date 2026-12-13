/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailCornerAP4

@[expose] public section

/-!
# TailCornerAP5: the corner `p <= 1` residual with only the closed-form T3 multiplier

`TailCornerAP4.branch2_t3_clean_close` (Carbon A302, `r_clean`) closes the corner `a = p`, `c = r`,
`Dcls = 0`, `p <= 1` whenever the single closed-form multiplier passes `ObDualOK` (Hydrogen HT211: 25000 / 25000
sampled corner shapes).  This file states the residual with that multiplier only, so the fitted families of
`TailCornerAP2` / `TailCornerAP3` (`t3W1Zero`, `t3W1Half`, `t3W1Frac`) are no longer part of the open statement.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Matrix

namespace Minimality.TailCornerAP5

open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split
  Minimality.TailR0Cells Minimality.T24.Corner Minimality.TailCornerAP
  Minimality.TailCornerAP2 Minimality.TailCornerAP3 Minimality.TailQ45Loci2
  Minimality.TailCornerAP4

/-- Corner `p <= 1` residual: only the closed-form `r_clean` multiplier is assumed to fail. -/
def TailDclsZeroCornerCleanOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      Yf x 3 0 ≤ 1 →
      ¬ IsRupert (univ.image x) →
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3SClean x) (t3RClean x)
          ![1, max 0 (t3W1Clean x s t), t3W2Clean x (max 0 (t3W1Clean x s t))]) →
      False

theorem t3Resid_of_clean (h : TailDclsZeroCornerCleanOpen) :
    TailCornerAP2.TailDclsZeroCornerT3ResidOpen := by
  intro x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg _ _
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  by_cases hokC : OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3SClean x) (t3RClean x)
      ![1, max 0 (t3W1Clean x s t), t3W2Clean x (max 0 (t3W1Clean x s t))])
  · exact branch2_t3_clean_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
      (le_max_left _ _) (le_max_left _ _) hokC
  · exact h x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg hokC

/-- Piece 5 from its p > 1 part and the clean corner residual. -/
theorem cornerCore_of_clean (hQ45 : TailCornerAP2.TailDclsZeroCornerQ45Open)
    (h : TailDclsZeroCornerCleanOpen) : TailLam2Split.TailDclsZeroCornerCoreOpen :=
  TailCornerAP2.tailDclsZeroCornerCore_of_open hQ45 (t3Resid_of_clean h)

end Minimality.TailCornerAP5
