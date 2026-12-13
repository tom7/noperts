module

public import Minimality.HeadSelf2
public import Minimality.Type24Kenobi
public import Minimality.TailK2Close

namespace Minimality.HeadCE1

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.HeadSelf2 Minimality.TailK2Close
open Minimality.MidAssembly

/-- `LC012_02` from the 4-cycle `0 - 2 - 6 - 4`. -/
public theorem lc012_02_of_0264 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (r : ZMod 4 → Fin 7) (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hr0 : r 0 = 0) (hr1 : r 1 = 2)
    (hdir : 0 < σ * det3 (F.N 0) (x 2 - x 0) (footVec (x 0) (x 2) (x 1)))
    (hF : ∀ q ∈ s0x_S24 0, x q ≠ x 0 → x q ≠ x 2 → 0 < s * det3 (x 2 - x 0) (x q - x 0) (F.N 0))
    (hR : ∀ i : ZMod 4, i ≠ 0 → ∀ q : Fin 7, x q ≠ x (r i) → x q ≠ x (r (i + 1)) →
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (footVec (x 0) (x 2) (x 1)))
    (hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (r i), footVec (x 0) (x 2) (x 1)⟫) 0)) :
    LC012_02 F :=
  lcRows_of_four F r σ s hσ hr0 hr1 hdir hF hR hdist

/-- `LCTriAny` from `(f, a, b, c) = (1, 0, 6, 1)`. -/
public theorem lcTriAny_of_016_06 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : LCRows F 1 0 6 1) : LCTriAny F :=
  ⟨1, 0, 6, 1, by decide, by decide, by decide, h⟩

/-- Every `c ≥ 1 ∧ e ≥ 1` point in `HeadSelfOpen2` satisfies `LCTriAny F`. -/
public def HeadCE1LCTri : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LCTriAny F

/-- Narrowed residual of `HeadSelfOpen2` after discharging `c ≥ 1 ∧ e ≥ 1`. -/
public def HeadSelfOpen3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    (Yf x 4 2 < 1 ∨ Yf x 5 1 < 1) → IsRupert (univ.image x)

/-- Narrowing `HeadSelfOpen2` to `HeadSelfOpen3` via `HeadCE1LCTri`. -/
public theorem headSelf2_of_3 (hL : HeadCE1LCTri) (h3 : HeadSelfOpen3) :
    HeadSelfOpen2 := by
  intro x F s t hCR hb hb24 hts
  by_cases hc : Yf x 4 2 < 1
  · exact h3 x F s t hCR hb hb24 hts (Or.inl hc)
  · by_cases he : Yf x 5 1 < 1
    · exact h3 x F s t hCR hb hb24 hts (Or.inr he)
    · have hc1 : 1 ≤ Yf x 4 2 := le_of_not_gt hc
      have he1 : 1 ≤ Yf x 5 1 := le_of_not_gt he
      exact isRupert_of_LCTriAny F (hL x F s t hCR hb hb24 hts hc1 he1)

/-- Unfold `HeadSelfOpen3` (for other modules). -/
public theorem headSelfOpen3_apply (h : HeadSelfOpen3) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      (Yf x 4 2 < 1 ∨ Yf x 5 1 < 1) → IsRupert (univ.image x) := h

end Minimality.HeadCE1
