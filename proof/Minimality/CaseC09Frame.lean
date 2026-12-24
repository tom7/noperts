module

public import Minimality.TripleTieObtuse
public import Minimality.SevenTypes
public import Minimality.TriBridge
public import Minimality.CaseC09Alg

@[expose] public section

namespace Minimality.CaseC09

open Finset
open scoped RealInnerProductSpace

/-! ### The frame: coordinates along `p - v`, `q - v`, `e` -/

/-! ### The sign and range constraints of `Shape09` from the facets (real algebra) -/

section Alg
variable {t u s r h z4 z2 z6 : ℝ}

end Alg

/-! ### The frame -/

/-- **The normal-form frame of type 09's case (c)** (labels `(v, xa, m1+, m1-, xb, m2+, m2-) = (0, 3, 1, 4,
5, 2, 6)`): the basis
`u₁ = x 3 - x 0`, `u₂ = x 5 - x 0`, `e` (the direction of the line of the planes of the faces
`0134`, `0256`) of `ℝ³`, in which the seven points are `x 0 = 0`, `x 3 = (1, 0, 0)`,
`x 5 = (0, 1, 0)`, `x 1 = (t+, 0, h+)`, `x 4 = (t-, 0, -h-)`, `x 2 = (0, s+, k+)`,
`x 6 = (0, s-, -k-)` with `S : Shape09` (the constraints of `Shape09` included, `k-` the
determined one), and the Euclidean metric is the Gram matrix of `(u₁, u₂, e)`:
`G = diag(A, g)`, `A = [[A11, A12], [A12, A22]]` with `0 < A12 ≤ min (A11, A22)`
(`CaseC18.Frame7.inner_frame` for `toFrame7`).  The strict `A12 < A11`, `A12 < A22` (acute far angles) is *not* given by
`¬TriGenTieO`: a right far angle is allowed by `TieHT` (a codimension-3 case). -/
structure Frame09 (x : Fin 7 → ℝ³) where
  e : ℝ³
  S : Shape09
  e_ne : e ≠ 0
  indep : LinearIndependent ℝ ![x 3 - x 0, x 5 - x 0, e]
  x1_eq : x 1 = x 0 + S.tp • (x 3 - x 0) + S.hp • e
  x4_eq : x 4 = x 0 + S.tm • (x 3 - x 0) - S.hm • e
  x2_eq : x 2 = x 0 + S.sp • (x 5 - x 0) + S.kp • e
  x6_eq : x 6 = x 0 + S.sm • (x 5 - x 0) - S.km • e
  inner_u1_e : ⟪x 3 - x 0, e⟫ = 0
  inner_u2_e : ⟪x 5 - x 0, e⟫ = 0
  A12_pos : 0 < ⟪x 3 - x 0, x 5 - x 0⟫
  A12_le_A11 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 3 - x 0⟫
  A12_le_A22 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫

namespace Frame09

variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

/-! ### From `TriGenPar ∧ ¬TriGenTieO` to the frame -/

end Minimality.CaseC09
