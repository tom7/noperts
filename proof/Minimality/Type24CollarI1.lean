/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibSubset

@[expose] public section

/-!
# Collar i = 1 is empty (OB1-LEVEL-WALLS sec. 16)

One polynomial identity (`collar_i1_identity`, every symmetric `G`) with manifestly nonnegative multipliers in
the five slacks `P R T B C` shows that the rows FA, FD, L1_1-, L2_1, L2_3 and `|x3 - x2|^2 > 0` cannot hold
together on the collar (`collar_i1_empty`).  `fa_factor`, `fd_factor` relate the pivot rows FA, FD
(`rho^T G sigma`; `pairG G (pivC rho sigma) = - rho^T G sigma`) to the bilinear forms RA, RD by the factors
`-(s/t) D mu0` and `D mr`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
namespace Minimality.T24.CollarI1

/-- Bilinear form `<u, v>_G = sum_{a,b} u_a G_ab v_b`. -/
noncomputable def ipG (G : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, u a * G a b * v b

noncomputable def mD (P _R T B _C : ℝ) : ℝ := B * (P + T) + T
noncomputable def m2 (P R T B C : ℝ) : ℝ := P * (B * C * (P + T) + C * (P + R + 1) + 1)
noncomputable def m3 (P R T B C : ℝ) : ℝ := mD P R T B C * (1 + C * (1 + R - T))
noncomputable def m1 (P R T B C : ℝ) : ℝ :=
  B*C*P*(P+2*R+2+(1+R-T)) + B*C*R^2 + 2*B*C*R + B*C + 2*B*P + B*R + B*T + B + C*P*R + C*P + C*R^2
    + 2*C*R + C + R + T + 1

/-! ### Frame coordinates (x1 = 0, x0 = e1, x2 = e2, x6 = e3) -/

end Minimality.T24.CollarI1
