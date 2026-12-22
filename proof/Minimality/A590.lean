module

public import Minimality.A586
public import Minimality.A8
public import Minimality.FootView012

/-!
# A590: `A8.pkg2` discharges most of `A586.OpenA583Rest` (Carbon A590, w727/A590.md)

Pure algebra: `pdM`, `thm1`, `thm1b`, `thm2`.  Geometry: `core_facts`, `alpha_neg`, `h4_lt_one`, `h4_lt_h6`,
`bd_pos`.  Remainder `Rem590` (SAMPLED).
-/

@[expose] public section

namespace Minimality.A590

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

/-! ### Geometry -/

theorem gram_facts (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 0 0 ∧ 0 < Gm x 1 1 ∧ 0 < Gm x 2 2 ∧ Gm x 0 1 ≤ 0 ∧ Gm x 0 2 ≤ 0 ∧ Gm x 1 2 ≤ 0 ∧
      0 < Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  refine ⟨by simpa [Gm, frameGram] using real_inner_self_pos.mpr h01,
    by simpa [Gm, frameGram] using real_inner_self_pos.mpr h21,
    by simpa [Gm, frameGram] using real_inner_self_pos.mpr h61,
    by simpa [Gm, frameGram] using hO.1, by simpa [Gm, frameGram] using hO.2.1,
    by simpa [Gm, frameGram] using hO.2.2, ?_⟩
  have := (v126_pos_of_ob1 F hO).2.2.1
  unfold M00_126 at this; exact this

theorem core_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ mu012 x ∧ Yf x 4 2 * mu012 x ≤ Yf x 4 0 + Yf x 4 1 - 1 ∧ mu012 x < o5_of x ∧ BoxL1 x F := by
  obtain ⟨hbox, h4, -, h5⟩ := Minimality.A8.pkg2 hCR hr
  have hv := v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hv.2.2.1.ne'
  have hM0 : 0 ≤ mu012 x := by rw [mu012_eq]; exact hv.2.2.2
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hf := H.p52
  rw [h012_eq F hM22] at h4 h5
  refine ⟨hM0, by nlinarith, ?_, hbox⟩
  have ho := o5f F
  have : Yf x 5 2 * mu012 x < Yf x 5 2 * o5_of x := by rw [ho]; linarith
  exact lt_of_mul_lt_mul_left this hf.le

/-! ### Assembly -/

end Minimality.A590
