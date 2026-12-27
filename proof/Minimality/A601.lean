module
public import Minimality.A590

/-!
# Type 24: `1 ≤ d + f` for vertex `5` on `CoreRestDomain` with `q ≤ 1`
-/

@[expose] public section

namespace Minimality.A601

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly
  Minimality.A590

variable {x : Fin 7 → ℝ³}

/-- **`1 ≤ d + f`** on `CoreRestDomain` with `q ≤ 1`: the mirror's `pkg2` row `1 ≤ h012 4 = d + f - e μ'`. -/
theorem df_ge_one {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1) :
    1 ≤ Yf x 5 0 + Yf x 5 2 := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨y40, y41, y42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR' (by rw [y32]; exact hq)
  rw [y40, y41, y42] at hP2
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  linarith only [mul_nonneg H.p51.le hM0, hP2, hM0]

end Minimality.A601
