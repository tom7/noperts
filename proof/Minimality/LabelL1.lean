import Minimality.Farkas3D
import Minimality.PlaneNormalSpin
import Minimality.PointwiseCorner
import Minimality.CellCert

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

private def lx0 : Fin 3 → ℝ := ![1, 0, 0]
private def lx2 : Fin 3 → ℝ := ![0, 1, 0]
private def lx6 : Fin 3 → ℝ := ![0, 0, 1]
private def lc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def lx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def lx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def le52 : Fin 3 → ℝ := lx2 - lx5 a₅ b₅ c₅
private def le26 : Fin 3 → ℝ := lx6 - lx2
private def le64 : Fin 3 → ℝ := lx4 a₄ b₄ c₄ - lx6
private def le40 : Fin 3 → ℝ := lx0 - lx4 a₄ b₄ c₄
private def le05 : Fin 3 → ℝ := lx5 a₅ b₅ c₅ - lx0

private def ln52 : Fin 3 → ℝ := cross3 (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃)
private def ln26 : Fin 3 → ℝ := cross3 le26 (lc a₃ b₃ c₃)
private def ln64 : Fin 3 → ℝ := cross3 (le64 a₄ b₄ c₄) (lc a₃ b₃ c₃)
private def ln40 : Fin 3 → ℝ := cross3 (le40 a₄ b₄ c₄) (lc a₃ b₃ c₃)
private def ln05 : Fin 3 → ℝ := cross3 (le05 a₅ b₅ c₅) (lc a₃ b₃ c₃)

private def det2_12 (u v : Fin 3 → ℝ) : ℝ := u 1 * v 2 - u 2 * v 1

/-- Unnormalized Cramer weights on `(52, 26, 64)`. -/
def lalpha : ℝ := det2_12 (ln26 a₃ b₃ c₃) (ln64 a₃ b₃ c₃ a₄ b₄ c₄)
def lbeta : ℝ := det2_12 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)
def lgamma : ℝ := det2_12 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (ln26 a₃ b₃ c₃)

/-- Shape determinants `u₁, u₄` and `v₁, v₄` relating `{n₅₂, n₄₀}` to `n₆₄, n₀₅`. -/
def lu1 : ℝ := det2_12 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)
def lu4 : ℝ := det2_12 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (ln40 a₃ b₃ c₃ a₄ b₄ c₄)
def lv1 : ℝ := det2_12 (ln05 a₃ b₃ c₃ a₅ b₅ c₅) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)
def lv4 : ℝ := det2_12 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (ln05 a₃ b₃ c₃ a₅ b₅ c₅)

/-- Unnormalized `n₅₂`-weight in `(40, 52, 26)`: `det2_12 n₂₆ n₄₀`. -/
def lalpha_raw : ℝ := det2_12 (ln26 a₃ b₃ c₃) (ln40 a₃ b₃ c₃ a₄ b₄ c₄)

/-! ### 1. `(NORM-26)` Shape Identities -/

/-- `(NORM-26)` identity 1 (cleared of `/ u₁`):
with `gamma'' := gamma * beta / u₁`, `gamma'' * u₁ = gamma * beta`.
More fundamentally, the `(40, 52, 26)` Cramer relation scaled by `beta / u₁` has
`n₂₆`-weight `beta`, `n₄₀`-weight `gamma * beta / u₁`, and `n₅₂`-weight `alpha_raw * beta / u₁`,
satisfying `(alpha * u₁ - alpha_raw * beta) = gamma * u₄` (`(alpha - alpha'') * u₁ = gamma * u₄`). -/
theorem a191_norm26_cramer_52_26_64 :
    lalpha a₃ b₃ c₃ a₄ b₄ c₄ • ln52 a₃ b₃ c₃ a₅ b₅ c₅ +
    lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln26 a₃ b₃ c₃ +
    lgamma a₃ b₃ c₃ a₅ b₅ c₅ • ln64 a₃ b₃ c₃ a₄ b₄ c₄ = 0 := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [lalpha, lbeta, lgamma, det2_12, ln52, ln26, ln64, le52, le26, le64,
      lc, lx2, lx4, lx5, lx6, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

theorem a191_norm26_n40_decomp :
    lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln40 a₃ b₃ c₃ a₄ b₄ c₄ =
      lu4 a₃ b₃ c₃ a₄ b₄ c₄ • ln52 a₃ b₃ c₃ a₅ b₅ c₅ +
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln64 a₃ b₃ c₃ a₄ b₄ c₄ := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [lbeta, lu4, lu1, det2_12, ln40, ln52, ln64, le40, le52, le64,
      lc, lx0, lx2, lx4, lx5, lx6, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

theorem a191_norm26_cramer_40_52_26 :
    lalpha_raw a₃ b₃ c₃ a₄ b₄ c₄ • ln52 a₃ b₃ c₃ a₅ b₅ c₅ +
    lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln26 a₃ b₃ c₃ +
    lgamma a₃ b₃ c₃ a₅ b₅ c₅ • ln40 a₃ b₃ c₃ a₄ b₄ c₄ = 0 := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [lalpha_raw, lu1, lgamma, det2_12, ln52, ln26, ln40, le52, le26, le40,
      lc, lx0, lx2, lx4, lx5, lx6, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- `(NORM-26)` identity: `(alpha - alpha'') * u₁ = gamma * u₄`, where `alpha'' = alpha_raw * beta / u₁`,
i.e., `alpha * u₁ - alpha_raw * beta = gamma * u₄`. -/
theorem a191_norm26_alpha_sub_alpha'' :
    lalpha a₃ b₃ c₃ a₄ b₄ c₄ * lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ -
    lalpha_raw a₃ b₃ c₃ a₄ b₄ c₄ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ := by
  simp only [lalpha, lalpha_raw, lbeta, lgamma, lu1, lu4, det2_12,
    ln26, ln40, ln52, ln64, le26, le40, le52, le64, lc, lx0, lx2, lx4, lx5, lx6,
    cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- With `alpha'' = alpha_raw * beta / u₁` and `gamma'' = gamma * beta / u₁` (when `u₁ ≠ 0`),
`(NORM-26)` holds in division form. -/
theorem a191_norm26_div (hu1 : lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ ≠ 0) :
    let u1 := lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
    let alpha'' := lalpha_raw a₃ b₃ c₃ a₄ b₄ c₄ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ / u1
    let gamma'' := lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ / u1
    gamma'' = lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ / u1 ∧
    lalpha a₃ b₃ c₃ a₄ b₄ c₄ - alpha'' =
      lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ / u1 := by
  refine ⟨rfl, ?_⟩
  have h := a191_norm26_alpha_sub_alpha'' a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  field_simp [hu1]
  linarith

/-! ### 2. `(SIG-L1-EX)` and `σ_{L1}^+ ⬝ᵥ v₅₂ = 0` -/

private def lz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃)

/-- `B_{52}(G) = (e_{52}ᵀ G e_{52})(z_6 - z_2) + ((x_6 - x_2)ᵀ G e_{52})(z_5 - z_2)`. -/
def lB52 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅)) *
    (lz a₃ b₃ c₃ G lx6 - lz a₃ b₃ c₃ G lx2) +
  ((lx6 - lx2) ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅)) *
    (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2)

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

/-- `σ_{L1}^+(G) ⬝ᵥ v₅₂(G) = 0` identically. -/
theorem a191_sigmaL1_dot_v52 (G : Matrix (Fin 3) (Fin 3) ℝ) :
    sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ lv52 a₃ b₃ c₃ a₅ b₅ c₅ G = 0 := by
  simp only [sigmaL1_scaled, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
  ring

/-- `(SIG-L1-EX)` (in polynomial form, scaled by `u₁ / (alpha + alpha'')`):
`sigmaL1_scaled(G)` equals the 3-term closed form in `{n₅₂, n₄₀, e₄₀ × e₅₂}`. -/
theorem a191_sig_l1_ex (G : Matrix (Fin 3) (Fin 3) ℝ) :
    sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      ((lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄) *
          lB52 a₃ b₃ c₃ a₅ b₅ c₅ G -
        (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅) *
          ((lx6 - lx0) ⬝ᵥ (G *ᵥ le40 a₄ b₄ c₄)) *
          (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2)) • ln52 a₃ b₃ c₃ a₅ b₅ c₅ +
      ((lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅) *
          (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
          (le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅))) • ln40 a₃ b₃ c₃ a₄ b₄ c₄ +
      ((lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅) *
          (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
          (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2)) •
        cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [sigmaL1_scaled, lv52, lub, lu04, lB52, lz, ln52, ln40,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3] <;>
    ring

/-! ### 3. Master Edge-Blocks `(BLK-52)`, `(BLK-40)`, `(BLK-ALL)` and Circuit Reductions -/

private lemma a191_det3_e40_e52_c :
    Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ := by
  simp only [lu1, det2_12, ln40, ln52, le40, le52, lc, lx0, lx2, lx4, lx5,
    Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma cauchy_binet_3d {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (u v w z : Fin 3 → ℝ) :
    (u ⬝ᵥ (G *ᵥ v)) * (w ⬝ᵥ (G *ᵥ z)) - (w ⬝ᵥ (G *ᵥ v)) * (u ⬝ᵥ (G *ᵥ z)) =
      cross3 u w ⬝ᵥ (G.adjugate *ᵥ cross3 v z) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

private lemma cross3_n40_n52 :
    cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) • lc a₃ b₃ c₃ := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [ln40, ln52, Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma cross3_e4052_n52 :
    cross3 (cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅)) (ln52 a₃ b₃ c₃ a₅ b₅ c₅) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) • le52 a₅ b₅ c₅ := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [ln52, Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma cross3_e4052_n40 :
    cross3 (cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅)) (ln40 a₃ b₃ c₃ a₄ b₄ c₄) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) • le40 a₄ b₄ c₄ := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [ln40, Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

/-- Master edge-52 block `(BLK-52)` (for any chord `d : Fin 3 → ℝ`, symmetric `G`):
`(sigmaL1_scaled G ⬝ᵥ cross3 n₅₂ (G *ᵥ d)) * a₃`
`= (u₁ * beta * gamma) * (z₀ - z₆) * ((e₅₂ × d) ⬝ᵥ (G.adjugate *ᵥ n₅₂))`.
(Dividing by `u₁ * a₃` gives `(beta * gamma / a₃)(z₀ - z₆) ((e₅₂ × d)^T (adj G) n₅₂)`.) -/
theorem a191_blk52 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (d : Fin 3 → ℝ) :
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d)) * a₃ =
      (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       lgamma a₃ b₃ c₃ a₅ b₅ c₅) *
      (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
      (cross3 (le52 a₅ b₅ c₅) d ⬝ᵥ (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  rw [a191_sig_l1_ex]
  have hn52_perp : ln52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ
      cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d) = 0 := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn40_pair : ln40 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ
      cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) *
        (d ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃)) := by
    have hswap : ln40 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d) =
        (G *ᵥ d) ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅) := by
      simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
    rw [hswap, cross3_n40_n52, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  have he_pair : cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
      cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) *
        (le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ d)) := by
    have hswap : cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
          cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d) =
        (G *ᵥ d) ⬝ᵥ cross3 (cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅))
          (ln52 a₃ b₃ c₃ a₅ b₅ c₅) := by
      simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
    rw [hswap, cross3_e4052_n52, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
    hn52_perp, hn40_pair, he_pair, mul_zero, zero_add]
  have hcb := cauchy_binet_3d hG (le52 a₅ b₅ c₅) (le52 a₅ b₅ c₅) d (lc a₃ b₃ c₃)
  have hz52 : lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2 =
      -(le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃)) := by
    simp only [lz, le52, lx2, lx5, dotProduct_fin3, Pi.sub_apply]; ring
  have hed : le52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ d) = d ⬝ᵥ (G *ᵥ le52 a₅ b₅ c₅) := by
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  rw [hz52, hed]
  have hgoal : cross3 (le52 a₅ b₅ c₅) d ⬝ᵥ (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅) =
      cross3 (le52 a₅ b₅ c₅) d ⬝ᵥ (G.adjugate *ᵥ cross3 (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃)) := rfl
  rw [hgoal, ← hcb, ← a191_det3_e40_e52_c a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅]
  ring

/-- Master edge-40 block `(BLK-40)` (for any chord `d : Fin 3 → ℝ`, symmetric `G`):
`(sigmaL1_scaled G ⬝ᵥ cross3 n₄₀ (G *ᵥ d)) * a₃`
`= u₁ * (gamma * u₄ * (-(d ⬝ᵥ (G *ᵥ c))) * B₅₂(G)`
`+ gamma * beta * (z₅ - z₂) * ((d × (x₀ - x₆)) ⬝ᵥ (G.adjugate *ᵥ n₄₀)))`. -/
theorem a191_blk40 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (d : Fin 3 → ℝ) :
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d)) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
          (-(d ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃))) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
         lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
          (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2) *
          (cross3 d (lx0 - lx6) ⬝ᵥ (G.adjugate *ᵥ ln40 a₃ b₃ c₃ a₄ b₄ c₄))) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  rw [a191_sig_l1_ex]
  have hn40_perp : ln40 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ
      cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d) = 0 := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn52_pair : ln52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ
      cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d) =
      -(Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) *
        (d ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃))) := by
    have hswap : ln52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d) =
        -((G *ᵥ d) ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (ln52 a₃ b₃ c₃ a₅ b₅ c₅)) := by
      simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
    rw [hswap, cross3_n40_n52, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  have he_pair : cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
      cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d) =
      Farkas3D.det3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) (lc a₃ b₃ c₃) *
        (le40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ d)) := by
    have hswap : cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
          cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ d) =
        (G *ᵥ d) ⬝ᵥ cross3 (cross3 (le40 a₄ b₄ c₄) (le52 a₅ b₅ c₅))
          (ln40 a₃ b₃ c₃ a₄ b₄ c₄) := by
      simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
    rw [hswap, cross3_e4052_n40, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
    hn40_perp, hn52_pair, he_pair, mul_zero, add_zero]
  have hcb := cauchy_binet_3d hG d (le40 a₄ b₄ c₄) (lx0 - lx6) (lc a₃ b₃ c₃)
  have he40d : le40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ d) = d ⬝ᵥ (G *ᵥ le40 a₄ b₄ c₄) := by
    simp only [dotProduct_fin3, Matrix.mulVec]
    rw [hG10, hG20, hG21]; ring
  have hx60 : (lx6 - lx0) ⬝ᵥ (G *ᵥ le40 a₄ b₄ c₄) =
      -((lx0 - lx6) ⬝ᵥ (G *ᵥ le40 a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Pi.sub_apply]; ring
  have hz06 : lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6 =
      (lx0 - lx6) ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃) := by
    simp only [lz, dotProduct_fin3, Pi.sub_apply]; ring
  rw [he40d, hx60, hz06]
  have hgoal : cross3 d (lx0 - lx6) ⬝ᵥ (G.adjugate *ᵥ ln40 a₃ b₃ c₃ a₄ b₄ c₄) =
      cross3 d (lx0 - lx6) ⬝ᵥ (G.adjugate *ᵥ cross3 (le40 a₄ b₄ c₄) (lc a₃ b₃ c₃)) := rfl
  rw [hgoal, ← hcb, ← a191_det3_e40_e52_c a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅]
  ring

/-- `(BLK-ALL)`: `n₂₆, n₆₄, n₀₅` are exact linear combinations of `{n₅₂, n₄₀}`, so
`BLK₂₆, BLK₆₄, BLK₀₅` reduce to `BLK₅₂` and `BLK₄₀` for any chord `d` and vector `σ`. -/
theorem a191_blk_all (σ G_d : Fin 3 → ℝ) :
    (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (σ ⬝ᵥ cross3 (ln26 a₃ b₃ c₃) G_d) =
      -lalpha_raw a₃ b₃ c₃ a₄ b₄ c₄ * (σ ⬝ᵥ cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) G_d) -
       lgamma a₃ b₃ c₃ a₅ b₅ c₅ * (σ ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) G_d)) ∧
    (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (σ ⬝ᵥ cross3 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) G_d) =
      -lu4 a₃ b₃ c₃ a₄ b₄ c₄ * (σ ⬝ᵥ cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) G_d) +
       lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * (σ ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) G_d)) ∧
    (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (σ ⬝ᵥ cross3 (ln05 a₃ b₃ c₃ a₅ b₅ c₅) G_d) =
      (lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ -
       lv1 a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄) *
        (σ ⬝ᵥ cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) G_d) +
      (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lv1 a₃ b₃ c₃ a₅ b₅ c₅) *
        (σ ⬝ᵥ cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) G_d)) := by
  have h26 := a191_norm26_cramer_40_52_26 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  have h40 := a191_norm26_n40_decomp a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  have h05 : lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln05 a₃ b₃ c₃ a₅ b₅ c₅ =
      lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • ln52 a₃ b₃ c₃ a₅ b₅ c₅ +
      lv1 a₃ b₃ c₃ a₅ b₅ c₅ • ln64 a₃ b₃ c₃ a₄ b₄ c₄ := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [lbeta, lv4, lv1, det2_12, ln05, ln52, ln64, ln40, le05, le52, le64, le40,
        lc, lx0, lx2, lx4, lx5, lx6, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  refine ⟨?_, ?_, ?_⟩
  · have h26_0 := congrFun h26 0; have h26_1 := congrFun h26 1; have h26_2 := congrFun h26 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h26_0 h26_1 h26_2
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    linear_combination
      -(σ 1 * G_d 2 - σ 2 * G_d 1) * h26_0 -
      (σ 2 * G_d 0 - σ 0 * G_d 2) * h26_1 -
      (σ 0 * G_d 1 - σ 1 * G_d 0) * h26_2
  · have h40_0 := congrFun h40 0; have h40_1 := congrFun h40 1; have h40_2 := congrFun h40 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h40_0 h40_1 h40_2
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    linear_combination
      (σ 1 * G_d 2 - σ 2 * G_d 1) * h40_0 +
      (σ 2 * G_d 0 - σ 0 * G_d 2) * h40_1 +
      (σ 0 * G_d 1 - σ 1 * G_d 0) * h40_2
  · have h05_0 := congrFun h05 0; have h05_1 := congrFun h05 1; have h05_2 := congrFun h05 2
    have h40_0 := congrFun h40 0; have h40_1 := congrFun h40 1; have h40_2 := congrFun h40 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h05_0 h05_1 h05_2 h40_0 h40_1 h40_2
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    linear_combination
      -(lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * (σ 1 * G_d 2 - σ 2 * G_d 1)) * h05_0 -
      (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * (σ 2 * G_d 0 - σ 0 * G_d 2)) * h05_1 -
      (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * (σ 0 * G_d 1 - σ 1 * G_d 0)) * h05_2 +
      (lv1 a₃ b₃ c₃ a₅ b₅ c₅ * (σ 1 * G_d 2 - σ 2 * G_d 1)) * h40_0 +
      (lv1 a₃ b₃ c₃ a₅ b₅ c₅ * (σ 2 * G_d 0 - σ 0 * G_d 2)) * h40_1 +
      (lv1 a₃ b₃ c₃ a₅ b₅ c₅ * (σ 0 * G_d 1 - σ 1 * G_d 0)) * h40_2

/-- **Endpoint-52 invariance (`p₅₂ = 2` vs `p₅₂ = 5`):**
Because `sigma_{L1}^+ ⬝ᵥ v₅₂ = 0` and `cross3 n₅₂ (G *ᵥ (x₅ - x₂)) = v₅₂(G)`, changing endpoint
`x₂` to `x₅` on edge `52` leaves `sigma_{L1}^+ ⬝ᵥ w_T` unchanged (cutting all 32 circuits in half). -/
theorem a191_p52_invariance {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx5 a₅ b₅ c₅ - lx2)) = 0 := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hv : cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx5 a₅ b₅ c₅ - lx2)) =
      -lv52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [lv52, lz, ln52, le52, lc, lx2, lx5,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
        Matrix.mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      rw [hG10, hG20, hG21] <;>
      ring
  rw [hv, dotProduct_neg, a191_sigmaL1_dot_v52, neg_zero]

/-- **Group 1 (`C₁..C₄`) reduction:**
For `T_b = (2, 6, 6)` on `(52, 26, 64)`, `sigmaL1_scaled ⬝ᵥ (alpha • (n₅₂ × G (x₆ - x₂))) * a₃`
equals `(u₁ * alpha * beta * gamma) * (z₀ - z₆) * B₅₂(G)`. -/
theorem a191_group1_C2 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      (lalpha a₃ b₃ c₃ a₄ b₄ c₄ • cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx6 - lx2)))) * a₃ =
      (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       lalpha a₃ b₃ c₃ a₄ b₄ c₄ *
       lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       lgamma a₃ b₃ c₃ a₅ b₅ c₅) *
      (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
      lB52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
  rw [dotProduct_smul, smul_eq_mul]
  have hblk := a191_blk52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (lx6 - lx2)
  have hB : cross3 (le52 a₅ b₅ c₅) (lx6 - lx2) ⬝ᵥ
      (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅) = lB52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    simp only [lB52, lz, ln52, le52, lc, lx2, lx5, lx6,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]
    ring
  rw [hB] at hblk
  linear_combination lalpha a₃ b₃ c₃ a₄ b₄ c₄ * hblk

/-- **Group 2 (`T_a = (2, 2, 6)` and `(5, 2, 6)`) reduction `(PSI-L1-TA)` (corrected `beta` factor!):**
Carbon A191 dropped a factor of `beta` in `(PSI-L1-TA)` when substituting `w_{T_a} - w_{T_b} = beta (n₂₆ × G e₂₆)`
into `BLK₂₆(e₂₆)`. The exact polynomial identity (assuming `u₁ ≠ 0`) is:
`sigmaL1_scaled ⬝ᵥ (alpha • (n₅₂ × G (x₆ - x₂)) + beta • (n₂₆ × G e₂₆)) * a₃`
`= beta * gamma² * u₄ * (z₀ - z₂) * B₅₂(G) + beta² * gamma² * (z₅ - z₂) * ((1,1,1)^T (adj G) (-n₄₀))`. -/
theorem a191_group2_Ta {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (hu1 : lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ ≠ 0) :
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      (lalpha a₃ b₃ c₃ a₄ b₄ c₄ • cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx6 - lx2)) +
       lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • cross3 (ln26 a₃ b₃ c₃) (G *ᵥ le26))) * a₃ =
      lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅ ^ 2 * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
        (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx2) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
      lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ ^ 2 * lgamma a₃ b₃ c₃ a₅ b₅ c₅ ^ 2 *
        (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2) *
        (![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-ln40 a₃ b₃ c₃ a₄ b₄ c₄))) := by
  have hall := (a191_blk_all a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) (G *ᵥ le26)).1
  have hblk52_b := a191_blk52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (lx6 - lx2)
  have hblk40_e := a191_blk40 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG le26
  have hnorm := a191_norm26_alpha_sub_alpha'' a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  have hB : cross3 (le52 a₅ b₅ c₅) (lx6 - lx2) ⬝ᵥ
      (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅) = lB52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    simp only [lB52, lz, ln52, le52, lc, lx2, lx5, lx6,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]; ring
  have hface : cross3 le26 (lx0 - lx6) = ![(1 : ℝ), 1, 1] := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [le26, lx0, lx2, lx6, Pi.sub_apply,
        cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hneg_adj : ![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-ln40 a₃ b₃ c₃ a₄ b₄ c₄)) =
      -(![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ ln40 a₃ b₃ c₃ a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Matrix.mulVec, Pi.neg_apply]; ring
  have he26_c : le26 ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃) =
      lz a₃ b₃ c₃ G lx6 - lz a₃ b₃ c₃ G lx2 := by
    simp only [lz, le26, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hB] at hblk52_b
  rw [hface, he26_c] at hblk40_e
  rw [show le26 = lx6 - lx2 from rfl] at hall hblk40_e ⊢
  rw [hneg_adj]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  apply mul_right_cancel₀ hu1
  linear_combination
    (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lalpha a₃ b₃ c₃ a₄ b₄ c₄ -
      lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lalpha_raw a₃ b₃ c₃ a₄ b₄ c₄) * hblk52_b +
    (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * a₃) * hall -
    (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅) * hblk40_e +
    (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      lgamma a₃ b₃ c₃ a₅ b₅ c₅ * (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
      lB52 a₃ b₃ c₃ a₅ b₅ c₅ G) * hnorm

/-- Counterexample to Carbon A191's `(PSI-L1-TA)` as written (missing a factor of `beta`):
at `G = 1`, `a₃ = 1, b₃ = 1/2, c₃ = 1/2, a₄ = 1, b₄ = -1/2, c₄ = 1, a₅ = 1, b₅ = 0, c₅ = -1/2`
(`beta = 1/4 ≠ 1`, `u₁ = 1 ≠ 0`), the LHS and Carbon's formula without the extra `beta` differ! -/
theorem a191_psi_l1_ta_beta_counterexample :
    let a₃ : ℝ := 1; let b₃ : ℝ := 1/2; let c₃ : ℝ := 1/2
    let a₄ : ℝ := 1; let b₄ : ℝ := -1/2; let c₄ : ℝ := 1
    let a₅ : ℝ := 1; let b₅ : ℝ := 0; let c₅ : ℝ := -1/2
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      (lalpha a₃ b₃ c₃ a₄ b₄ c₄ • cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx6 - lx2)) +
       lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • cross3 (ln26 a₃ b₃ c₃) (G *ᵥ le26))) * a₃ ≠
      lgamma a₃ b₃ c₃ a₅ b₅ c₅ ^ 2 * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
        (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx2) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
      lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅ ^ 2 *
        (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2) *
        (![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-ln40 a₃ b₃ c₃ a₄ b₄ c₄))) := by
  simp only [sigmaL1_scaled, lv52, lub, lu04, lB52, lz,
    lalpha, lbeta, lgamma, lu4, det2_12, ln52, ln26, ln64, ln40,
    le52, le26, le64, le40, lc, lx0, lx2, lx4, lx5, lx6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- **HT124 NOTE (ii):** On `(40, 52, 26)`, circuit `(0, 2, 2)` (with `w_{(0,2,2)} = gamma • (n₄₀ × G (x₂ - x₀))`
under `(NORM-26)` normalization `beta / u₁`) equals `Psi_{L1, T_a}` identically (no `(z₀ - z₆) B₅₂` difference),
and `(0, 5, 2)` equals `(0, 2, 2)` by `a191_p52_invariance`. -/
theorem a191_group2_022_eq_Ta {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (hu1 : lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ ≠ 0) :
    lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
        (lgamma a₃ b₃ c₃ a₅ b₅ c₅ • cross3 (ln40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (lx2 - lx0)))) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
          (lalpha a₃ b₃ c₃ a₄ b₄ c₄ • cross3 (ln52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (lx6 - lx2)) +
           lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • cross3 (ln26 a₃ b₃ c₃) (G *ᵥ le26))) * a₃ := by
  have hTa := a191_group2_Ta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG hu1
  have hblk40 := a191_blk40 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (lx2 - lx0)
  have hface : cross3 (lx2 - lx0) (lx0 - lx6) = -![(1 : ℝ), 1, 1] := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [lx0, lx2, lx6, Pi.sub_apply, Pi.neg_apply,
        cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hc20 : -((lx2 - lx0) ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃)) =
      lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx2 := by
    simp only [lz, dotProduct_fin3, Pi.sub_apply]; ring
  have hadj : (-![(1 : ℝ), 1, 1]) ⬝ᵥ (G.adjugate *ᵥ ln40 a₃ b₃ c₃ a₄ b₄ c₄) =
      ![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-ln40 a₃ b₃ c₃ a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Matrix.mulVec, Pi.neg_apply]; ring
  rw [hface, hc20, hadj] at hblk40
  rw [dotProduct_smul, smul_eq_mul]
  linear_combination
    -(lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * hTa) +
    (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅) * hblk40

/-- **HT124 NOTE (iii):** In Group 3 `T_{64}` (`BLK₆₄(-e₆₄)`), with `n = e × c`, the `e₆₄ × e₅₂` term
has a **minus** sign `-(u₄ * beta * gamma) * (z₀ - z₆) * ((e₆₄ × e₅₂)^T (adj G) n₅₂)`
(opposite to Carbon A191's `+`). -/
theorem a191_group3_T64 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
        cross3 (ln64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (-le64 a₄ b₄ c₄))) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (-(lu4 a₃ b₃ c₃ a₄ b₄ c₄ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
            lgamma a₃ b₃ c₃ a₅ b₅ c₅ * (lz a₃ b₃ c₃ G lx0 - lz a₃ b₃ c₃ G lx6) *
            (cross3 (le64 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
              (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅))) +
         lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
           (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
             (-((-le64 a₄ b₄ c₄) ⬝ᵥ (G *ᵥ lc a₃ b₃ c₃))) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
            lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
             (lz a₃ b₃ c₃ G (lx5 a₅ b₅ c₅) - lz a₃ b₃ c₃ G lx2) *
             (cross3 (-le64 a₄ b₄ c₄) (lx0 - lx6) ⬝ᵥ
               (G.adjugate *ᵥ ln40 a₃ b₃ c₃ a₄ b₄ c₄)))) := by
  have hall := (a191_blk_all a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) (G *ᵥ (-le64 a₄ b₄ c₄))).2.1
  have hblk52 := a191_blk52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (-le64 a₄ b₄ c₄)
  have hblk40 := a191_blk40 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (-le64 a₄ b₄ c₄)
  have hcross : cross3 (le52 a₅ b₅ c₅) (-le64 a₄ b₄ c₄) ⬝ᵥ
      (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅) =
      cross3 (le64 a₄ b₄ c₄) (le52 a₅ b₅ c₅) ⬝ᵥ
        (G.adjugate *ᵥ ln52 a₃ b₃ c₃ a₅ b₅ c₅) := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3, Pi.neg_apply]
    ring
  rw [hcross] at hblk52
  linear_combination a₃ * hall - lu4 a₃ b₃ c₃ a₄ b₄ c₄ * hblk52 +
    lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * hblk40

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

#print axioms Minimality.LabelL1.a191_norm26_cramer_52_26_64
#print axioms Minimality.LabelL1.a191_norm26_n40_decomp
#print axioms Minimality.LabelL1.a191_norm26_cramer_40_52_26
#print axioms Minimality.LabelL1.a191_norm26_alpha_sub_alpha''
#print axioms Minimality.LabelL1.a191_norm26_div
#print axioms Minimality.LabelL1.a191_sigmaL1_dot_v52
#print axioms Minimality.LabelL1.a191_sig_l1_ex
#print axioms Minimality.LabelL1.a191_blk52
#print axioms Minimality.LabelL1.a191_blk40
#print axioms Minimality.LabelL1.a191_blk_all
#print axioms Minimality.LabelL1.a191_p52_invariance
#print axioms Minimality.LabelL1.a191_group1_C2
#print axioms Minimality.LabelL1.a191_group2_Ta
#print axioms Minimality.LabelL1.a191_psi_l1_ta_beta_counterexample
#print axioms Minimality.LabelL1.a191_group2_022_eq_Ta
#print axioms Minimality.LabelL1.a191_group3_T64
