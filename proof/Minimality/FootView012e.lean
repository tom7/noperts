module

public import Minimality.FootView012d

/-!
# FootView012e: the unfolding obligations of `FootView012d`

`V012EqProp`, `H012EqProp`, `LC012TieIffProp` and `LC012FailIffProp` only restate the definitions of
`V012`, `h012`, `LC012Tie`, `LC012Fail` (they were named because those definitions were not exposed;
they are restated by unfolding theorems in the defining modules).
-/

namespace Minimality.FootView012e

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Corner Minimality.T24.Sym
open Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly Minimality.FootView012
open Minimality.FootView012b Minimality.FootView012c Minimality.FootView012d Minimality.FootView012

public theorem v012Eq : V012EqProp := fun x => V012_eq x

public theorem h012Eq : H012EqProp := fun x i => h012_eq_def x i

public theorem lc012TieIff : LC012TieIffProp := fun x F => lc012Tie_iff x F

public theorem lc012FailIff : LC012FailIffProp := fun x F => lc012Fail_iff x F

/-- `HeadSelfOpen2` from the three remaining geometric obligations of `FootView012d`
(`V012UnrealizableContra`, `M31TriRupert`, `LexAnyLen6Prop`), the narrowed `c, e ≥ 1` residual and the
`c < 1 ∨ e < 1` part. -/
public theorem headSelf2_of_6 (hUnr : V012UnrealizableContra) (hM31 : M31TriRupert) (hLen6 : LexAnyLen6Prop)
    (hR5 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      (HeadCE1Exc2 x F ∨ LC012Tie x F) →
      (HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      IsRupert (univ.image x))
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      (Yf x 4 2 < 1 ∨ Yf x 5 1 < 1) → IsRupert (univ.image x)) :
    HeadSelfOpen2 :=
  headSelf2_of_5' v012Eq h012Eq lc012TieIff lc012FailIff hUnr hM31 hLen6 hR5 h3

end Minimality.FootView012e
