module

public import Minimality.CaseC09Frame
public import Minimality.CaseC18Alg

@[expose] public section

/-!
# Type 18, acute case (c): the normal-form frame (`FEWER-FACES-PROOFS.md` §27, continued (2) §0)

Labels `(v, xa, m1+, m1-, xb, m2+, m2-) = (5, 3, 0, 6, 4, 1, 2)` of the faces
`014, 015, 034, 0356, 1245, 246, 256, 346`.  `TriGenPar ∧ ¬TriGenTieO` at the quadrilaterals
`0356`, `1245` (vertex `5`) give the frame `Frame18 x`: the basis `u₁ = x 3 - x 5`,
`u₂ = x 4 - x 5`, `e` in which the points are `x 5 = 0`, `x 3 = (1, 0, 0)`, `x 4 = (0, 1, 0)`,
`x 0 = (t+, 0, h+)`, `x 6 = (t-, 0, -h-)`, `x 1 = (0, s+, k+)`, `x 2 = (0, s-, -k-)`, and the
Euclidean metric is `diag(A, g)`.
-/

namespace Minimality.CaseC18

open Finset Minimality.CaseC09
open scoped RealInnerProductSpace

/-- **The normal-form frame of type 18's case (c).** -/
structure Frame18 (x : Fin 7 → ℝ³) where
  e : ℝ³
  S : Shape18
  e_ne : e ≠ 0
  indep : LinearIndependent ℝ ![x 3 - x 5, x 4 - x 5, e]
  x0_eq : x 0 = x 5 + S.tp • (x 3 - x 5) + S.hp • e
  x6_eq : x 6 = x 5 + S.tm • (x 3 - x 5) - S.hm • e
  x1_eq : x 1 = x 5 + S.sp • (x 4 - x 5) + S.kp • e
  x2_eq : x 2 = x 5 + S.sm • (x 4 - x 5) - S.km • e
  inner_u1_e : ⟪x 3 - x 5, e⟫ = 0
  inner_u2_e : ⟪x 4 - x 5, e⟫ = 0
  A12_pos : 0 < ⟪x 3 - x 5, x 4 - x 5⟫
  A12_le_A11 : ⟪x 3 - x 5, x 4 - x 5⟫ ≤ ⟪x 3 - x 5, x 3 - x 5⟫
  A12_le_A22 : ⟪x 3 - x 5, x 4 - x 5⟫ ≤ ⟪x 4 - x 5, x 4 - x 5⟫

section Alg
variable {t u s h z4 z2 : ℝ}

end Alg

end Minimality.CaseC18

end
