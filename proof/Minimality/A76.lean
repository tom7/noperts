module

public import MathlibSubset
public import Minimality.A70

/-!
# A76: leaf b p < 1 -- the A65 `tau > 0` closer needs no `p >= 1` (pnear1, 12-17)

`A65.tau_pos_closed` (CoreRestDomain, q, r <= 1, Residue236, s, t < 1, tau > 0, p <= max(a, d) -> SplitAny ∨ LexAny) has no
`p >= 1` hypothesis, so the p < 1 remainder `A66.LeafBRestP1` reduces to `tau <= 0`.
-/

@[expose] public section

namespace Minimality.A76

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
open Minimality.A65 Minimality.A66 Minimality.A70

/-- The p < 1 remainder of leaf b with `tau <= 0` (the `tau > 0` side is closed by `A65.tau_pos_closed`). -/
def LeafBRestP1T : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T24.Corner.CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → Res236K.P4 x ≤ 0 → Res236K.P5 x ≤ 0 →
    0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) → oblX0 x 3 < 1 → A65.tau x ≤ 0 → False

theorem leafBRestP1_of (h : LeafBRestP1T) : A66.LeafBRestP1 := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp
  by_cases hτ : 0 < A65.tau x
  · rcases A65.tau_pos_closed F hCR hq hr hR hs1 ht1 hτ hm with hs | hl
    · exact A48b.noSplit_of_dom F hCR hs
    · exact hCR.2.1.1.2.2.2.1 hl
  · exact h x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp (not_lt.1 hτ)

end Minimality.A76

