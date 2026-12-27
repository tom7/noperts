module

public import Minimality.TailWire
public import Minimality.FootView012c
public import Minimality.Type24CornerOpen
public import Minimality.G10DUWire
public import Minimality.G10Core3
public import Minimality.Type24ROff
public import Minimality.Type24SAT.K24.OnOB1

@[expose] public section

/-!
# Type 24 on `OB1`: vertex 3 beyond the facet `012` or `016`

In the frame with origin `1` and axes to `0`, `2`, `6`, vertex `3` is `(p, q, r)`.  If `r > 1`, one SAT core
(`H24.Obt.hasInwardMotion_of_region`) gives an inward motion, unless `q ≤ 1`, `0 < gdet x` and `gdet (x ∘ pi24) < 0`; if `q > 1`, the
mirror image does.
-/

set_option autoImplicit false

namespace Minimality.Cell3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.MidAssembly
  Minimality.T24.Sym Minimality.T24.Corner Minimality.TailK2Close

variable {x : Fin 7 → ℝ³}

/-- The signs of the three facets `A`, `E`, `C` in the mirror image are those of `B`, `C`, `E`; so `r > 1` and the signs of `gdet` are facet
signs. -/
private theorem region_signs (F : S0xFac 9 s0x_S24 x) :
    (1 < Yf x 3 2 → ⟪F.N 0, x 3 - x 6⟫ < 0) ∧ (0 ≤ gdet (x ∘ pi24) → 0 ≤ ⟪F.N 2, x 3 - x 6⟫) := by
  have n : ∀ t, ⟪F.N t, x 3 - x 6⟫ = -⟪F.N t, x 6 - x 3⟫ := fun t => by rw [← neg_sub, inner_neg_right]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (TailWire.facB_iff (sym24 F)).2 (by rw [← FootView012c.b3_pi24_eq_yf32 F] at h; exact h)
    rw [n]; exact neg_neg_of_pos this
  · have := mt (TailWire.facE_iff (sym24 F)).1 (not_lt.2 h)
    rw [n]; exact neg_nonneg.2 (not_lt.1 this)

/-- `r > 1` and one of `q > 1`, `gdet x ≤ 0`, `gdet (x ∘ pi24) ≥ 0`: an inward motion. -/
theorem rupert_of_r (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hr : 1 < Yf x 3 2)
    (h : 1 < Yf x 3 1 ∨ gdet x ≤ 0 ∨ 0 ≤ gdet (x ∘ pi24)) : HasInwardMotion (univ.image x) := by
  refine H24.Obt.hasInwardMotion_of_region F hO ((region_signs F).1 hr) ?_
  rcases h with h | h | h
  · exact Or.inl ((TailWire.facB_iff F).2 h)
  · refine Or.inr (Or.inl ?_)
    rcases h.lt_or_eq with h | h
    · exact ((TailWire.facE_iff F).2 h).le
    · exact ((TailWire.facE_eq_zero_iff F).2 h).ge
  · exact Or.inr (Or.inr ((region_signs F).2 h))

/-- `r > 1` and `0 ≤ gdet (x ∘ pi24)`: an inward motion. -/
theorem piece2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hT' : 0 ≤ gdet (x ∘ pi24)) : HasInwardMotion (univ.image x) :=
  rupert_of_r F hCR.1 hr (Or.inr (Or.inr hT'))

/-- `q > 1` and `0 ≤ gdet x`: an inward motion (the mirror image of `piece2`). -/
theorem piece1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : 1 < Yf x 3 1)
    (hT : 0 ≤ gdet x) : HasInwardMotion (univ.image x) := by
  have e := G10Core3.comp_pi24_pi24 x
  refine hasInwardMotion_of_comp_pi24 (rupert_of_r (sym24 F) ((T24.A19.ob1_comp_pi24 x).2 hCR.1) ?_ (Or.inr (Or.inr (by rw [e]; exact hT))))
  rw [← FootView012c.b3_pi24_eq_yf32 (sym24 F), e]; exact hq

/-- **Cell 3**: `q > 1` and `r > 1`: an inward motion. -/
theorem cell3_rupert {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : 1 < Yf x 3 1)
    (hr : 1 < Yf x 3 2) : HasInwardMotion (univ.image x) :=
  rupert_of_r F hCR.1 hr (Or.inl hq)

/-- `q > 1` is used only on `0 ≤ gdet x`, `r > 1` only on `gdet x < 0`. -/
theorem cell3_rupert_gen {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h : (0 ≤ gdet x ∧ 1 < Yf x 3 1) ∨ (gdet x < 0 ∧ 1 < Yf x 3 2)) : HasInwardMotion (univ.image x) := by
  rcases h with ⟨hT, hq⟩ | ⟨hT, hr⟩
  · exact piece1 hCR hq hT
  · exact rupert_of_r F hCR.1 hr (Or.inr (Or.inl hT.le))

/-- `CoreRestDomain` forces `q ≤ 1 ∨ r ≤ 1`. -/
theorem coreRest_q_le_or_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    Yf x 3 1 ≤ 1 ∨ Yf x 3 2 ≤ 1 := by
  by_contra h
  push Not at h
  exact G10DUWire.notRupert_of_coreRest hCR (cell3_rupert hCR h.1 h.2)

end Minimality.Cell3
