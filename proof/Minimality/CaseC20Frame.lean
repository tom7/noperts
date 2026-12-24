module

public import Minimality.CaseC09Frame
public import Minimality.CaseC20Alg

@[expose] public section

/-!
# Type 20, acute case (c): the normal-form frame (`FEWER-FACES-PROOFS.md` §27, continued (2) §0)

Labels `(v, xa, m1+, m1-, xb, m2+, m2-) = (5, 1, 0, 3, 6, 2, 4)` of the faces
`0135, 016, 025, 026, 134, 146, 2456, 345`.  `TriGenPar ∧ ¬TriGenTieO` at the quadrilaterals
`0135`, `2456` (vertex `5`) give the frame `Frame20 x`: the basis `u₁ = x 1 - x 5`,
`u₂ = x 6 - x 5`, `e` in which the points are `x 5 = 0`, `x 1 = (1, 0, 0)`, `x 6 = (0, 1, 0)`,
`x 0 = (t+, 0, h+)`, `x 3 = (t-, 0, -h-)`, `x 2 = (0, s+, k+)`, `x 4 = (0, s-, -k-)`, and the
Euclidean metric is `diag(A, g)`.  The roofs are `d+ < b+` (face `016`) and `b- < d-` (face `146`).
-/

namespace Minimality.CaseC20

open Finset Minimality.CaseC09
open scoped RealInnerProductSpace

/-- **The normal-form frame of type 20's case (c).** -/
structure Frame20 (x : Fin 7 → ℝ³) where
  e : ℝ³
  S : Shape20
  e_ne : e ≠ 0
  indep : LinearIndependent ℝ ![x 1 - x 5, x 6 - x 5, e]
  x0_eq : x 0 = x 5 + S.tp • (x 1 - x 5) + S.hp • e
  x3_eq : x 3 = x 5 + S.tm • (x 1 - x 5) - S.hm • e
  x2_eq : x 2 = x 5 + S.sp • (x 6 - x 5) + S.kp • e
  x4_eq : x 4 = x 5 + S.sm • (x 6 - x 5) - S.km • e
  inner_u1_e : ⟪x 1 - x 5, e⟫ = 0
  inner_u2_e : ⟪x 6 - x 5, e⟫ = 0
  A12_pos : 0 < ⟪x 1 - x 5, x 6 - x 5⟫
  A12_le_A11 : ⟪x 1 - x 5, x 6 - x 5⟫ ≤ ⟪x 1 - x 5, x 1 - x 5⟫
  A12_le_A22 : ⟪x 1 - x 5, x 6 - x 5⟫ ≤ ⟪x 6 - x 5, x 6 - x 5⟫

end Minimality.CaseC20

end
