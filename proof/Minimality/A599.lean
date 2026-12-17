module

public import Minimality.A593

/-!
# A599: `Rem593K` from a ring identity (Carbon A599, w727/A599.md)

`f D12 [(A + B) - o5 (mu A - B) - (mu + 1) dl] = A126 (-alpha) + B126 (-gamma)`; with `alpha < 0`, `gamma < 0`
this gives `Rem593K` strictly, hence `r13_false6` / `r14_false6` with no remainder hypothesis.
-/

@[expose] public section

namespace Minimality.A599

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly Minimality.A590
  Minimality.A591 Minimality.A593

variable {x : Fin 7 → ℝ³}

/-- The pure ring identity, with `α`, `γ` as in `alpha_eq`, `gamma_eq`. -/
theorem a599_pure {G00 G01 G02 G11 G12 G22 f o5 mu : ℝ}
    (hmu : mu * (G11 * G22 - G12 ^ 2) = (G22 - G12) * (-G01) + (G11 - G12) * (-G02)) :
    f * (G11 * G22 - G12 ^ 2) *
        (((G11 - G01) + (G00 - G01)) -
          (o5 * (mu * (G11 - G01) - (G00 - G01)) + (mu + 1) * ((-G02) - (-G12)))) =
      (G22 - G12) * -((-(f * ((G11 - G01) * o5 + ((-G02) - (-G12))))) * G00 +
          (-(f * ((G00 - G01) * o5 - ((-G02) - (-G12))))) * G01 +
          (-(f * ((G11 - G01) + (G00 - G01)))) * G02) +
        (G11 - G12) * -((-(f * ((G11 - G01) * o5 + ((-G02) - (-G12))))) * G02 +
          (-(f * ((G00 - G01) * o5 - ((-G02) - (-G12))))) * G12 +
          (-(f * ((G11 - G01) + (G00 - G01)))) * G22) := by
  linear_combination (-f * ((G11 - G01) * o5 + ((-G02) - (-G12)))) * hmu

/-- Positivity form. -/
theorem a599_pos {D12 A126 B126 f al ga K : ℝ} (hD : 0 < D12) (hf : 0 < f) (hA : 0 < A126) (hB : 0 < B126)
    (hal : al < 0) (hga : ga < 0) (hid : f * D12 * K = A126 * -al + B126 * -ga) : 0 < K := by
  have h1 : 0 < A126 * -al + B126 * -ga := by
    have := mul_pos hA (neg_pos.2 hal); have := mul_pos hB (neg_pos.2 hga); linarith
  rw [← hid] at h1
  exact pos_of_mul_pos_right h1 (mul_pos hf hD).le

theorem mu126_mul (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    mu126 x * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) =
      (Gm x 2 2 - Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 - Gm x 1 2) * (-Gm x 0 2) := by
  have hM := (v126_pos_of_ob1 F hO).2.2.1
  have : mu126 x * M00_126 x = A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2) := by
    unfold mu126; exact div_mul_cancel₀ _ hM.ne'
  simpa [M00_126, A126, B126] using this

/-- `Rem593K` on `CoreRestDomain`, from `y₃₂ ≤ 1` alone (strict, no `c < 1`, `1 < e`). -/
theorem rem593K {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    Rem593K x := by
  intro _ hg _
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hv := v126_pos_of_ob1 F hCR.1
  have hal := alpha_neg hCR hr
  have hid := a599_pure (G00 := Gm x 0 0) (G01 := Gm x 0 1) (G02 := Gm x 0 2) (G11 := Gm x 1 1) (G12 := Gm x 1 2) (G22 := Gm x 2 2) (f := Yf x 5 2) (o5 := o5_of x) (mu := mu126 x) (mu126_mul F hCR.1)
  have hK := a599_pos (D12 := Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) (A126 := Gm x 2 2 - Gm x 1 2)
    (B126 := Gm x 1 1 - Gm x 1 2) (K := ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) -
          (o5_of x * (mu126 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1)) +
            (mu126 x + 1) * ((-Gm x 0 2) - (-Gm x 1 2))))
    (by simpa [M00_126] using hv.2.2.1) H.p52 (by simpa [A126] using hv.1) (by simpa [B126] using hv.2.1)
    hal hg (by rw [alpha_eq x, gamma_eq x]; unfold A025 B025 delta012; linear_combination hid)
  unfold A025 B025 delta012
  linarith

theorem r13_false6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  r13_false5 hCR ha hd hR hG (rem593K hCR hG.2.1) hR13

theorem r14_false6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  exact r14_false5 hCR ha hd hR hG (rem593K hCR' hG.2.1) hR14

end Minimality.A599
