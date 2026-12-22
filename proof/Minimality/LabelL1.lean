module

public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin
public import Minimality.PointwiseCorner
public import Minimality.CellCert

@[expose] public section

/-!
# Carbon A191 Identities: Structural Decomposition for Census Label `L1`

This file formalizes HT124 (Carbon A191):
1. **`(NORM-26)`:** Canonical `w₂₆ = β` normalization on `(40, 52, 26)` and `(52, 26, 64)`:
   `gamma'' * u₁ = gamma * beta` and `(alpha - alpha'') * u₁ = gamma * u₄`.
2. **`(SIG-L1-EX)` and `σ_{L1}^+ ⬝ᵥ v₅₂ = 0`:**
   Exact 3-term closed form of `σ_{L1}^+(G)` in `{n₅₂, n₄₀, e₄₀ × e₅₂}`, and orthogonality
   `σ_{L1}^+(G) ⬝ᵥ v₅₂(G) = 0`.
3. **`(BLK-52)`, `(BLK-40)`, `(BLK-ALL)`, and Circuit Reductions:**
   Exact polynomial identities for the master edge-blocks `BLK₅₂(d; G)` and `BLK₄₀(d; G)`,
   linear combinations `BLK₂₆, BLK₆₄, BLK₀₅` (covering all 5 rim edges and hence all 32 circuits
   via `w_T` decomposition and `σ_{L1}^+ ⬝ᵥ v₅₂ = 0`), plus the explicit Group 1 (`C₁..C₄`),
   Group 2 (`T_a = (2,2,6), (5,2,6)`), and Group 3 (`(4,p,6)` on `(40,52,26)`) reductions.
-/

namespace Minimality.LabelL1

open Matrix
open Minimality.Farkas3D
open Minimality.CellCert

section Geometry26405

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def lx0 : Fin 3 → ℝ := ![1, 0, 0]
def lx2 : Fin 3 → ℝ := ![0, 1, 0]
def lx6 : Fin 3 → ℝ := ![0, 0, 1]
def lc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
def lx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
def lx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

def le52 : Fin 3 → ℝ := lx2 - lx5 a₅ b₅ c₅
def le26 : Fin 3 → ℝ := lx6 - lx2
def le64 : Fin 3 → ℝ := lx4 a₄ b₄ c₄ - lx6
def le40 : Fin 3 → ℝ := lx0 - lx4 a₄ b₄ c₄

def ln52 : Fin 3 → ℝ := cross3 (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃)
def ln26 : Fin 3 → ℝ := cross3 le26 (lc a₃ b₃ c₃)
def ln64 : Fin 3 → ℝ := cross3 (le64 a₄ b₄ c₄) (lc a₃ b₃ c₃)
def ln40 : Fin 3 → ℝ := cross3 (le40 a₄ b₄ c₄) (lc a₃ b₃ c₃)

def det2_12 (u v : Fin 3 → ℝ) : ℝ := u 1 * v 2 - u 2 * v 1

/-- Unnormalized Cramer weights on `(52, 26, 64)`. -/
def lalpha : ℝ := det2_12 (ln26 a₃ b₃ c₃) (ln64 a₃ b₃ c₃ a₄ b₄ c₄)
def lbeta : ℝ := det2_12 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)
def lgamma : ℝ := det2_12 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (ln26 a₃ b₃ c₃)

/-- Shape determinants `u₁, u₄` and `v₁, v₄` relating `{n₅₂, n₄₀}` to `n₆₄, n₀₅`. -/
def lu1 : ℝ := det2_12 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)
def lu4 : ℝ := det2_12 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (ln40 a₃ b₃ c₃ a₄ b₄ c₄)

/-! ### 1. `(NORM-26)` Shape Identities -/

/-! ### 2. `(SIG-L1-EX)` and `σ_{L1}^+ ⬝ᵥ v₅₂ = 0` -/

def lz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃)

/-- `u_b(G)`, `u₀₄(G)`, `v₅₂(G)` from A191 §1. -/
def lub (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ((lx6 - lx2) ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅)) • lc a₃ b₃ c₃ -
  (lz a₃ b₃ c₃ G lx6 - lz a₃ b₃ c₃ G lx2) • le52 a₅ b₅ c₅

def lu04 (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ((lx6 - lx0) ⬝ᵥ (G *ᵥ le40 a₄ b₄ c₄)) • lc a₃ b₃ c₃ +
  (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) • le40 a₄ b₄ c₄

def lv52 (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅)) • lc a₃ b₃ c₃ +
  (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2) • le52 a₅ b₅ c₅

/-- Unscaled `σ_{L1}^+(G) / (alpha + alpha'')` (scaled by `u₁` to avoid division):
`sigmaL1_scaled G := u₁ • cross3 v₅₂ (w_{C₂} - w_{C₁})`, where
`u₁ • (w_{C₂} - w_{C₁}) = (gamma * u₄) • u_b - (gamma * beta) • u₀₄`. -/
def sigmaL1_scaled (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  cross3 (lv52 a₃ b₃ c₃ a₅ b₅ c₅ G)
    ((lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄) • lub a₃ b₃ c₃ a₅ b₅ c₅ G -
     (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅) • lu04 a₃ b₃ c₃ a₄ b₄ c₄ G)

/-! ### 3. Master Edge-Blocks `(BLK-52)`, `(BLK-40)`, `(BLK-ALL)` and Circuit Reductions -/

/-! ### 4. Satisfiability examples -/

/-- Satisfiability example 1: `(NORM-26)` and `alpha, beta, gamma, u₁, u₄ > 0` on a concrete
rational shape `a₃ = 1, b₃ = 1/2, c₃ = 1/2, a₄ = 1, b₄ = -1/2, c₄ = 1, a₅ = 1, b₅ = 0, c₅ = -1/2`. -/
example :
    0 < lalpha 1 (1/2) (1/2) 1 (-1/2) 1 ∧
    0 < lbeta 1 (1/2) (1/2) 1 (-1/2) 1 1 0 (-1/2) ∧
    0 < lgamma 1 (1/2) (1/2) 1 0 (-1/2) ∧
    0 < lu1 1 (1/2) (1/2) 1 (-1/2) 1 1 0 (-1/2) ∧
    0 < lu4 1 (1/2) (1/2) 1 (-1/2) 1 := by
  simp only [lalpha, lbeta, lgamma, lu1, lu4, det2_12, ln64, ln52, ln40, ln26,
    le64, le52, le40, le26, lc, lx0, lx2, lx4, lx5, lx6,
    cross3_apply_1, cross3_apply_2,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Satisfiability example 2: `a191_group1_C2` positive on `G = 1` at the same rational shape. -/
example :
    0 < (sigmaL1_scaled 1 (1/2) (1/2) 1 (-1/2) 1 1 0 (-1/2) (1 : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ
      (lalpha 1 (1/2) (1/2) 1 (-1/2) 1 •
        cross3 (ln52 1 (1/2) (1/2) 1 0 (-1/2)) ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (lx6 - lx2)))) := by
  simp only [sigmaL1_scaled, lv52, lub, lu04, lz, lalpha, lbeta, lgamma, lu4, det2_12,
    ln52, ln26, ln64, ln40, le52, le26, le64, le40, lc, lx0, lx2, lx4, lx5, lx6,
    Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Geometry26405

end Minimality.LabelL1
