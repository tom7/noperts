/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailCornerAP2

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailCornerAP3

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split
  Minimality.TailR0Cells Minimality.T24.Corner Minimality.TailCornerAP
  Minimality.TailCornerAP2

/-! ### 1. Explicit T3 multiplier pairs `(t3W1Frac, t3W2Bal)` for `TailDclsZeroCornerT3ResidOpen` -/

noncomputable def t3W1Frac (x : Fin 7 → ℝ³) (s t α : ℝ) : ℝ :=
  let w_lo := (1 - s) * (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) / t
  max 0 (α * t3W1Zero x + (1 - α) * w_lo)

noncomputable def t3W2Bal (x : Fin 7 → ℝ³) (w1 cap : ℝ) : ℝ :=
  let v := v47_Y x
  let p := Yf x 3 0
  let r := Yf x 3 2
  let b := Yf x 4 1
  let W := Yf x 3 1 + Yf x 3 2 - 1
  let m0 := (1 - Yf x 5 0) * v 0 + w1 * (Yf x 4 0 - 1) * p
  let m1_0 := Yf x 5 1 * v 1 - w1 * b * W
  let m2 := -(Yf x 5 2 * v 2)
  let m3_a := (1 - Yf x 5 0) * v 1 - Yf x 5 1 * v 0 + w1 * ((Yf x 4 0 - 1) * W + b * p)
  let m5_a := -(Yf x 5 1 * v 2 + Yf x 5 2 * v 1) + w1 * Yf x 4 2 * W
  let s0 := Real.sqrt (-m0)
  let s2 := Real.sqrt (-m2)
  let w2_bal := (m5_a * s0 - m3_a * s2) / (p * s2 + (1 - r) * s0)
  max 0 (min (cap * m1_0 / b) w2_bal)

/-- Residual of `TailDclsZeroCornerT3ResidOpen` after 5 additional `(t3W1Frac, t3W2Bal)`
witnesses (`(0.998, 0.999)`, `(0.99, 0.999)`, `(0.95, 0.995)`, `(0.85, 0.99)`, `(0.70, 0.99)`),
leaving `1 / 20,000` (`0.005%`) of sampled `p ≤ 1` corner shapes (e.g.
`p=0.952484, q=1.05073, r=0.968548, b=0.00538246, s=0.051802, t=1.1257`). -/
def TailDclsZeroCornerT3Resid3Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      Yf x 3 0 ≤ 1 →
      ¬ IsRupert (univ.image x) →
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Zero x, t3W2Zero x]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Half x s t, t3W2Half x s t]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.998, t3W2Bal x (t3W1Frac x s t 0.998) 0.999]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.99, t3W2Bal x (t3W1Frac x s t 0.99) 0.999]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.95, t3W2Bal x (t3W1Frac x s t 0.95) 0.995]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.85, t3W2Bal x (t3W1Frac x s t 0.85) 0.99]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.70, t3W2Bal x (t3W1Frac x s t 0.70) 0.99]) →
      False

theorem tailDclsZeroCornerT3Resid_of_open
    (hRes3 : TailDclsZeroCornerT3Resid3Open) :
    TailDclsZeroCornerT3ResidOpen := by
  intro x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg hok1 hok2
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  by_cases hok3 : OffBandT2Cert.ObDualOK
      (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.998, t3W2Bal x (t3W1Frac x s t 0.998) 0.999])
  · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
      (le_max_left _ _) (le_max_left _ _) hok3
  · by_cases hok4 : OffBandT2Cert.ObDualOK
        (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.99, t3W2Bal x (t3W1Frac x s t 0.99) 0.999])
    · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
        (le_max_left _ _) (le_max_left _ _) hok4
    · by_cases hok5 : OffBandT2Cert.ObDualOK
          (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.95, t3W2Bal x (t3W1Frac x s t 0.95) 0.995])
      · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
          (le_max_left _ _) (le_max_left _ _) hok5
      · by_cases hok6 : OffBandT2Cert.ObDualOK
            (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.85, t3W2Bal x (t3W1Frac x s t 0.85) 0.99])
        · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
            (le_max_left _ _) (le_max_left _ _) hok6
        · by_cases hok7 : OffBandT2Cert.ObDualOK
              (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.70, t3W2Bal x (t3W1Frac x s t 0.70) 0.99])
          · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
              (le_max_left _ _) (le_max_left _ _) hok7
          · exact hRes3 x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg
              hok1 hok2 hok3 hok4 hok5 hok6 hok7

theorem tailDclsZeroCornerGap_of_open3
    (hQ45 : TailDclsZeroCornerQ45Open)
    (hRes3 : TailDclsZeroCornerT3Resid3Open) :
    TailCornerAP.TailDclsZeroCornerGapOpen :=
  tailDclsZeroCornerGap_of_open hQ45 (tailDclsZeroCornerT3Resid_of_open hRes3)

theorem tailDclsZeroCornerCore_of_open3
    (hQ45 : TailDclsZeroCornerQ45Open)
    (hRes3 : TailDclsZeroCornerT3Resid3Open) :
    TailLam2Split.TailDclsZeroCornerCoreOpen :=
  tailDclsZeroCornerCore_of_open hQ45 (tailDclsZeroCornerT3Resid_of_open hRes3)

end Minimality.TailCornerAP3
