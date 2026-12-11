module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# PhiBShort: Short Certificate of `Φ_b` & `23`/`36` Complementarity (Carbon A185 + A186 Addendum)

Formalizes Carbon A185 (`CARBON-RESPONSES.md`, `== A185 to Q185`) with the corrected base
system (`HT118`), plus Carbon A186 Addendum (`== A186 ADDENDUM`):

1. **Vector Identities `(ID-1)`, `(ID-2)`, `(ID-3)`:**
   - `id_1`: `e₁ × n₅₂ = a₅ (x₃ - x₅) + (a₃ - a₅)(x₂ - x₅)` where `n₅₂ := (x₂ - x₅) × (x₃ - x₂)`.
   - `id_2`: `N₂₃₆ × N₀₃₄₅ = -C₀ (x₆ - x₂) + (N₃ - N₂) (a₃ e₁ + (B/2)(x₂ + x₆))`.
   - `id_3`: `e₁ × N₀₃₄₅ = ![0, -N₃, N₂]`.
2. **Primitive Forms & `O(ε)` Residual `(RES)`:**
   - `T_form`, `P1_form`, `P3_form`, `PA_form`, and `res_identity` (exact for `Gᵀ = G`, `C₀ ≠ 0`).
3. **Corrected `3×3` System (tight `G₀₀, G₁₁, G₀₁`) & `4×4` Upper-Delta Vertex (`μ₂ = 0`):**
   - Base terms `μ₂ G₂₂ + m₂ (-G₀₂) + m₄ (-G₁₂) + δ tr G` (`g₃₃ ≥ 0, -g₁₃ ≥ 0, -g₂₃ ≥ 0`,
     no `-g₁₂` term, no PD cut). Note: HT118's prompt text wrote `mu2 G 1 1` in one place
     while specifying tight `G00, G11, G01` (`mu0 = mu1 = m1 = 0`) and `mu2 = 0` adding `G22`,
     which corresponds to `μ₂ G₂₂` (`g₃₃` in 1-based indexing).
   - `det_corr_factor`: `det_corr = a₃ * N₃ * Q_corr` (28-term factor `Q_corr`).
   - `id_all_corr_poly`, `id_all_corr`: affine-in-`δ` solution `(l₁, l₃, l_A)`.
   - `deltaStar`, `mu2_corr_at_deltaStar`, `id_upper_delta`: `4×4` upper-delta vertex (`μ₂ = 0`).
4. **Complementarity Identities `(COMP-1)`, `(COMP-2)` & Finite-`a` Version:**
   - `comp_1`, `comp_2`, `comp_pos_or`, `phi36_on_phi32_tie` (S1 / `a = 1`).
   - `comp_1_exact`, `comp_2_exact`, `comp_exact_pos_or` (finite `a`).
-/

namespace Minimality.PhiBShort

open Matrix

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dotProduct_fin3 (a b : Fin 3 → ℝ) :
    a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma symm_bilin_fin3 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (G *ᵥ v) =
      u 0 * v 0 * G 0 0 + u 1 * v 1 * G 1 1 + u 2 * v 2 * G 2 2 +
      (u 0 * v 1 + u 1 * v 0) * G 0 1 +
      (u 0 * v 2 + u 2 * v 0) * G 0 2 +
      (u 1 * v 2 + u 2 * v 1) * G 1 2 := by
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
  rw [h10, h20, h21]
  ring

/-! ### Frame Y vertices and facet normals -/

def x0 : Fin 3 → ℝ := ![1, 0, 0]
def x2 : Fin 3 → ℝ := ![0, 1, 0]
def x6 : Fin 3 → ℝ := ![0, 0, 1]

def pt (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

/-- Facet `0345` normal `N₀₃₄₅ := (x₃ - x₀) × (x₄ - x₀)`. -/
def N0345 (a3 b3 c3 a4 b4 c4 : ℝ) : Fin 3 → ℝ :=
  cross3 (pt a3 b3 c3 - x0) (pt a4 b4 c4 - x0)

def N1 (b3 c3 b4 c4 : ℝ) : ℝ := b3 * c4 - c3 * b4
def N2 (a3 c3 a4 c4 : ℝ) : ℝ := c3 * (a4 - 1) - (a3 - 1) * c4
def N3 (a3 b3 a4 b4 : ℝ) : ℝ := (a3 - 1) * b4 - b3 * (a4 - 1)

lemma N0345_eq (a3 b3 c3 a4 b4 c4 : ℝ) :
    N0345 a3 b3 c3 a4 b4 c4 = ![N1 b3 c3 b4 c4, N2 a3 c3 a4 c4, N3 a3 b3 a4 b4] := by
  ext k; fin_cases k <;> simp [N0345, cross3, pt, x0, N1, N2, N3]

/-- Facet `236` normal `N₂₃₆ := (x₆ - x₂) × (x₃ - x₂)`. -/
def N236 (a3 b3 c3 : ℝ) : Fin 3 → ℝ :=
  cross3 (x6 - x2) (pt a3 b3 c3 - x2)

def Bval (b3 c3 : ℝ) : ℝ := b3 + c3 - 1

lemma N236_eq (a3 b3 c3 : ℝ) :
    N236 a3 b3 c3 = ![-Bval b3 c3, a3, a3] := by
  ext k; fin_cases k <;> (simp [N236, cross3, pt, x2, x6, Bval]; try ring)

/-- Rim edge normal `n₅₂ := (x₂ - x₅) × (x₃ - x₂)` for view `c = x₃ - x₂`. -/
def n52 (a3 b3 c3 a5 b5 c5 : ℝ) : Fin 3 → ℝ :=
  cross3 (x2 - pt a5 b5 c5) (pt a3 b3 c3 - x2)

def w2 (a3 b3 a5 b5 : ℝ) : ℝ := a3 * (1 - b5) + a5 * (b3 - 1)
def w3 (a3 c3 a5 c5 : ℝ) : ℝ := a5 * c3 - a3 * c5

/-! ### 1. Exact vector identities `(ID-1)`, `(ID-2)`, `(ID-3)` -/

/-- **`(ID-1)`:** `e₁ × n₅₂ = a₅ (x₃ - x₅) + (a₃ - a₅)(x₂ - x₅) = ![0, w₂, w₃]`. -/
theorem id_1 (a3 b3 c3 a5 b5 c5 : ℝ) :
    cross3 x0 (n52 a3 b3 c3 a5 b5 c5) =
      a5 • (pt a3 b3 c3 - pt a5 b5 c5) + (a3 - a5) • (x2 - pt a5 b5 c5) := by
  ext k; fin_cases k <;> simp [cross3, n52, pt, x0, x2] <;> ring

lemma cross3_x0_n52_eq (a3 b3 c3 a5 b5 c5 : ℝ) :
    cross3 x0 (n52 a3 b3 c3 a5 b5 c5) = ![0, w2 a3 b3 a5 b5, w3 a3 c3 a5 c5] := by
  ext k; fin_cases k <;> simp [cross3, n52, pt, x0, x2, w2, w3] <;> ring

noncomputable def C0 (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  a3 * N1 b3 c3 b4 c4 + (Bval b3 c3 / 2) * (N2 a3 c3 a4 c4 + N3 a3 b3 a4 b4)

def D0 (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  N3 a3 b3 a4 b4 - N2 a3 c3 a4 c4

/-- **`(ID-2)`:** `N₂₃₆ × N₀₃₄₅ = -C₀ (x₆ - x₂) + D₀ (a₃ e₁ + (B/2)(x₂ + x₆))`. -/
theorem id_2 (a3 b3 c3 a4 b4 c4 : ℝ) :
    cross3 (N236 a3 b3 c3) (N0345 a3 b3 c3 a4 b4 c4) =
      -(C0 a3 b3 c3 a4 b4 c4) • (x6 - x2) +
        D0 a3 b3 c3 a4 b4 c4 • (a3 • x0 + (Bval b3 c3 / 2) • (x2 + x6)) := by
  rw [N236_eq, N0345_eq]
  ext k; fin_cases k <;>
    simp [cross3, x0, x2, x6, C0, D0] <;> ring

/-- **`(ID-3)`:** `e₁ × N₀₃₄₅ = ![0, -N₃, N₂]`. -/
theorem id_3 (a3 b3 c3 a4 b4 c4 : ℝ) :
    cross3 x0 (N0345 a3 b3 c3 a4 b4 c4) = ![0, -N3 a3 b3 a4 b4, N2 a3 c3 a4 c4] := by
  rw [N0345_eq]
  ext k; fin_cases k <;> simp [cross3, x0]

/-! ### 2. Primitive bilinear forms and `(RES)` -/

def T_form (a3 b3 c3 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 x0 (n52 a3 b3 c3 a5 b5 c5) ⬝ᵥ (G *ᵥ (x6 - x2))

def P1_form (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 (N236 a3 b3 c3) (N0345 a3 b3 c3 a4 b4 c4) ⬝ᵥ (G *ᵥ (pt a5 b5 c5 - pt a3 b3 c3))

def P3_form (a3 b3 c3 a4 b4 c4 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 x0 (N0345 a3 b3 c3 a4 b4 c4) ⬝ᵥ (G *ᵥ (x6 - pt a4 b4 c4))

def PA_form (a3 b3 c3 a4 b4 c4 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (pt a3 b3 c3 - x6) ⬝ᵥ (G *ᵥ (pt a4 b4 c4 - x0))

/-- **`(RES)`:** Exact `O(ε)` residual after subtracting `(a₅ / C₀) P₁(G)` from `T(G)`. -/
theorem res_identity (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (hC0 : C0 a3 b3 c3 a4 b4 c4 ≠ 0) :
    T_form a3 b3 c3 a5 b5 c5 G - (a5 / C0 a3 b3 c3 a4 b4 c4) * P1_form a3 b3 c3 a4 b4 c4 a5 b5 c5 G =
      (a3 - a5) * ((x2 - pt a5 b5 c5) ⬝ᵥ (G *ᵥ (x6 - x2))) -
      (a5 * D0 a3 b3 c3 a4 b4 c4 / C0 a3 b3 c3 a4 b4 c4) *
        ((a3 • x0 + (Bval b3 c3 / 2) • (x2 + x6)) ⬝ᵥ (G *ᵥ (pt a5 b5 c5 - pt a3 b3 c3))) := by
  simp only [T_form, P1_form]
  rw [id_1, id_2]
  simp only [add_dotProduct, smul_dotProduct, neg_smul, neg_dotProduct, smul_eq_mul]
  have hsymm : (pt a3 b3 c3 - pt a5 b5 c5) ⬝ᵥ (G *ᵥ (x6 - x2)) =
      -((x6 - x2) ⬝ᵥ (G *ᵥ (pt a5 b5 c5 - pt a3 b3 c3))) := by
    rw [symm_bilin_fin3 hG, symm_bilin_fin3 hG]
    simp [pt, x2, x6]; ring
  rw [hsymm]
  field_simp [hC0]
  ring

/-! ### 3. Corrected `3×3` system (tight `G₀₀, G₁₁, G₀₁`) & `4×4` upper-delta vertex -/

def det3Vals (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℝ) : ℝ :=
  m00 * (m11 * m22 - m12 * m21) -
  m01 * (m10 * m22 - m12 * m20) +
  m02 * (m10 * m21 - m11 * m20)

lemma cramer_3x3_vals (m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 : ℝ) :
    let d := det3Vals m00 m01 m02 m10 m11 m12 m20 m21 m22
    let c0 := det3Vals r0 m01 m02 r1 m11 m12 r2 m21 m22
    let c1 := det3Vals m00 r0 m02 m10 r1 m12 m20 r2 m22
    let c2 := det3Vals m00 m01 r0 m10 m11 r1 m20 m21 r2
    m00 * c0 + m01 * c1 + m02 * c2 = d * r0 ∧
    m10 * c0 + m11 * c1 + m12 * c2 = d * r1 ∧
    m20 * c0 + m21 * c1 + m22 * c2 = d * r2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [det3Vals] <;> ring

-- Componentwise coefficients of P₁, P₃, P_A
def P1_00 (a3 b3 c3 a4 b4 c4 a5 : ℝ) : ℝ :=
  a3 * (N3 a3 b3 a4 b4 - N2 a3 c3 a4 c4) * (a5 - a3)
def P1_11 (a3 b3 c3 a4 b4 c4 b5 : ℝ) : ℝ :=
  (a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N3 a3 b3 a4 b4) * (b5 - b3)
def P1_22 (a3 b3 c3 a4 b4 c4 c5 : ℝ) : ℝ :=
  -(a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N2 a3 c3 a4 c4) * (c5 - c3)
def P1_01 (a3 b3 c3 a4 b4 c4 a5 b5 : ℝ) : ℝ :=
  a3 * (N3 a3 b3 a4 b4 - N2 a3 c3 a4 c4) * (b5 - b3) +
  (a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N3 a3 b3 a4 b4) * (a5 - a3)
def P1_02 (a3 b3 c3 a4 b4 c4 a5 c5 : ℝ) : ℝ :=
  a3 * (N3 a3 b3 a4 b4 - N2 a3 c3 a4 c4) * (c5 - c3) -
  (a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N2 a3 c3 a4 c4) * (a5 - a3)
def P1_12 (a3 b3 c3 a4 b4 c4 b5 c5 : ℝ) : ℝ :=
  (a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N3 a3 b3 a4 b4) * (c5 - c3) -
  (a3 * N1 b3 c3 b4 c4 + Bval b3 c3 * N2 a3 c3 a4 c4) * (b5 - b3)

def P3_11 (a3 b3 a4 b4 : ℝ) : ℝ := b4 * N3 a3 b3 a4 b4
def P3_22 (a3 c3 a4 c4 : ℝ) : ℝ := (1 - c4) * N2 a3 c3 a4 c4
def P3_01 (a3 b3 a4 b4 : ℝ) : ℝ := a4 * N3 a3 b3 a4 b4
def P3_02 (a3 c3 a4 c4 : ℝ) : ℝ := -(a4 * N2 a3 c3 a4 c4)
def P3_12 (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  -(1 - c4) * N3 a3 b3 a4 b4 - b4 * N2 a3 c3 a4 c4

def PA_00 (a3 a4 : ℝ) : ℝ := a3 * (a4 - 1)
def PA_11 (b3 b4 : ℝ) : ℝ := b3 * b4
def PA_22 (c3 c4 : ℝ) : ℝ := (c3 - 1) * c4
def PA_01 (a3 b3 a4 b4 : ℝ) : ℝ := a3 * b4 + b3 * (a4 - 1)
def PA_02 (a3 c3 a4 c4 : ℝ) : ℝ := a3 * c4 + (c3 - 1) * (a4 - 1)
def PA_12 (b3 c3 b4 c4 : ℝ) : ℝ := b3 * c4 + (c3 - 1) * b4

/-- Determinant of the corrected `3×3` system on `(G₀₀, G₁₁, G₀₁)`. -/
def det_corr (a3 b3 c3 a4 b4 c4 a5 b5 : ℝ) : ℝ :=
  det3Vals
    (P1_00 a3 b3 c3 a4 b4 c4 a5) 0 (PA_00 a3 a4)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (P3_11 a3 b3 a4 b4) (PA_11 b3 b4)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) (P3_01 a3 b3 a4 b4) (PA_01 a3 b3 a4 b4)

/-- The 28-term polynomial factor `Q` in `det_corr = a₃ * N₃ * Q`. -/
def Q_corr (a3 b3 c3 a4 b4 c4 a5 b5 : ℝ) : ℝ :=
  let n1 := N1 b3 c3 b4 c4
  let n2 := N2 a3 c3 a4 c4
  let n3 := N3 a3 b3 a4 b4
  let B := Bval b3 c3
  B * n3 * (a3 * a4 * b4 - a3 * b4 - a4^2 * b3 + a4^2 * b5 - a4 * a5 * b4 +
    a4 * b3 - a4 * b5 + a5 * b4) +
  n1 * (a3^2 * a4 * b4 - a3^2 * b4 - a3 * a4^2 * b3 + a3 * a4^2 * b5 -
    a3 * a4 * a5 * b4 + a3 * a4 * b3 - a3 * a4 * b5 + a3 * a5 * b4) +
  (n2 - n3) * (a3^2 * b4^2 - a3 * a4 * b3 * b4 + a3 * a4 * b4 * b5 -
    a3 * a5 * b4^2 - a3 * b4 * b5 + a5 * b3 * b4)

/-- Exact factorization `det_corr = a₃ * N₃ * Q_corr`. -/
theorem det_corr_factor (a3 b3 c3 a4 b4 c4 a5 b5 : ℝ) :
    det_corr a3 b3 c3 a4 b4 c4 a5 b5 =
      a3 * N3 a3 b3 a4 b4 * Q_corr a3 b3 c3 a4 b4 c4 a5 b5 := by
  simp only [det_corr, det3Vals, Q_corr, P1_00, P1_11, P1_01, P3_11, P3_01, PA_00, PA_11, PA_01]
  ring

def num1_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  det3Vals
    (-delta) 0 (PA_00 a3 a4)
    (-w2 a3 b3 a5 b5 - delta) (P3_11 a3 b3 a4 b4) (PA_11 b3 b4)
    0 (P3_01 a3 b3 a4 b4) (PA_01 a3 b3 a4 b4)

def num3_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  det3Vals
    (P1_00 a3 b3 c3 a4 b4 c4 a5) (-delta) (PA_00 a3 a4)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (-w2 a3 b3 a5 b5 - delta) (PA_11 b3 b4)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) 0 (PA_01 a3 b3 a4 b4)

def numA_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  det3Vals
    (P1_00 a3 b3 c3 a4 b4 c4 a5) 0 (-delta)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (P3_11 a3 b3 a4 b4) (-w2 a3 b3 a5 b5 - delta)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) (P3_01 a3 b3 a4 b4) 0

noncomputable def l1_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  num1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta / det_corr a3 b3 c3 a4 b4 c4 a5 b5

noncomputable def l3_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  num3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta / det_corr a3 b3 c3 a4 b4 c4 a5 b5

noncomputable def lA_corr (a3 b3 c3 a4 b4 c4 a5 b5 delta : ℝ) : ℝ :=
  numA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta / det_corr a3 b3 c3 a4 b4 c4 a5 b5

noncomputable def mu2_corr (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ) : ℝ :=
  w3 a3 c3 a5 c5 -
    (l1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P1_22 a3 b3 c3 a4 b4 c4 c5 +
     l3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P3_22 a3 c3 a4 c4 +
     lA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * PA_22 c3 c4 + delta)

noncomputable def m2_corr (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ) : ℝ :=
  l1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P1_02 a3 b3 c3 a4 b4 c4 a5 c5 +
  l3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P3_02 a3 c3 a4 c4 +
  lA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * PA_02 a3 c3 a4 c4

noncomputable def m4_corr (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ) : ℝ :=
  l1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P1_12 a3 b3 c3 a4 b4 c4 b5 c5 +
  l3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P3_12 a3 b3 c3 a4 b4 c4 +
  lA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * PA_12 b3 c3 b4 c4 -
  (w2 a3 b3 a5 b5 - w3 a3 c3 a5 c5)

/-- Denominator-free corrected identity for arbitrary `δ`. -/
theorem id_all_corr_poly (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    let d := det_corr a3 b3 c3 a4 b4 c4 a5 b5
    let n1 := num1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta
    let n3 := num3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta
    let nA := numA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta
    let mu2n := d * w3 a3 c3 a5 c5 -
      (n1 * P1_22 a3 b3 c3 a4 b4 c4 c5 + n3 * P3_22 a3 c3 a4 c4 + nA * PA_22 c3 c4 + d * delta)
    let m2n := n1 * P1_02 a3 b3 c3 a4 b4 c4 a5 c5 +
      n3 * P3_02 a3 c3 a4 c4 + nA * PA_02 a3 c3 a4 c4
    let m4n := n1 * P1_12 a3 b3 c3 a4 b4 c4 b5 c5 +
      n3 * P3_12 a3 b3 c3 a4 b4 c4 + nA * PA_12 b3 c3 b4 c4 - d * (w2 a3 b3 a5 b5 - w3 a3 c3 a5 c5)
    d * T_form a3 b3 c3 a5 b5 c5 G =
      n1 * P1_form a3 b3 c3 a4 b4 c4 a5 b5 c5 G +
      n3 * P3_form a3 b3 c3 a4 b4 c4 G +
      nA * PA_form a3 b3 c3 a4 b4 c4 G +
      mu2n * G 2 2 + m2n * (-G 0 2) + m4n * (-G 1 2) +
      (d * delta) * (G 0 0 + G 1 1 + G 2 2) := by
  dsimp only
  have hcr := cramer_3x3_vals
    (P1_00 a3 b3 c3 a4 b4 c4 a5) 0 (PA_00 a3 a4)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (P3_11 a3 b3 a4 b4) (PA_11 b3 b4)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) (P3_01 a3 b3 a4 b4) (PA_01 a3 b3 a4 b4)
    (-delta) (-w2 a3 b3 a5 b5 - delta) 0
  rcases hcr with ⟨hr0, hr1, hr2⟩
  have hT : T_form a3 b3 c3 a5 b5 c5 G =
      (-w2 a3 b3 a5 b5) * G 1 1 + w3 a3 c3 a5 c5 * G 2 2 +
      (w2 a3 b3 a5 b5 - w3 a3 c3 a5 c5) * G 1 2 := by
    rw [T_form, cross3_x0_n52_eq, symm_bilin_fin3 hG]
    simp [x2, x6]; exact Or.inl (by ring)
  have hP1 : P1_form a3 b3 c3 a4 b4 c4 a5 b5 c5 G =
      P1_00 a3 b3 c3 a4 b4 c4 a5 * G 0 0 + P1_11 a3 b3 c3 a4 b4 c4 b5 * G 1 1 +
      P1_22 a3 b3 c3 a4 b4 c4 c5 * G 2 2 + P1_01 a3 b3 c3 a4 b4 c4 a5 b5 * G 0 1 +
      P1_02 a3 b3 c3 a4 b4 c4 a5 c5 * G 0 2 + P1_12 a3 b3 c3 a4 b4 c4 b5 c5 * G 1 2 := by
    rw [P1_form, N236_eq, N0345_eq, symm_bilin_fin3 hG]
    simp [cross3, pt, P1_00, P1_11, P1_22, P1_01, P1_02, P1_12]; ring
  have hP3 : P3_form a3 b3 c3 a4 b4 c4 G =
      P3_11 a3 b3 a4 b4 * G 1 1 + P3_22 a3 c3 a4 c4 * G 2 2 +
      P3_01 a3 b3 a4 b4 * G 0 1 + P3_02 a3 c3 a4 c4 * G 0 2 +
      P3_12 a3 b3 c3 a4 b4 c4 * G 1 2 := by
    rw [P3_form, N0345_eq, symm_bilin_fin3 hG]
    simp [cross3, x0, x6, pt, P3_11, P3_22, P3_01, P3_02, P3_12]; ring
  have hPA : PA_form a3 b3 c3 a4 b4 c4 G =
      PA_00 a3 a4 * G 0 0 + PA_11 b3 b4 * G 1 1 + PA_22 c3 c4 * G 2 2 +
      PA_01 a3 b3 a4 b4 * G 0 1 + PA_02 a3 c3 a4 c4 * G 0 2 +
      PA_12 b3 c3 b4 c4 * G 1 2 := by
    rw [PA_form, symm_bilin_fin3 hG]
    simp [pt, x0, x6, PA_00, PA_11, PA_22, PA_01, PA_02, PA_12]
  rw [hT, hP1, hP3, hPA]
  simp only [det_corr, num1_corr, num3_corr, numA_corr] at ⊢
  linear_combination -(G 0 0) * hr0 - (G 1 1) * hr1 - (G 0 1) * hr2

/-- Corrected `3×3` affine-in-`δ` decomposition of `T(G)` under `det_corr ≠ 0` and `Gᵀ = G`. -/
theorem id_all_corr (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ)
    (hdet : det_corr a3 b3 c3 a4 b4 c4 a5 b5 ≠ 0)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    T_form a3 b3 c3 a5 b5 c5 G =
      l1_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P1_form a3 b3 c3 a4 b4 c4 a5 b5 c5 G +
      l3_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * P3_form a3 b3 c3 a4 b4 c4 G +
      lA_corr a3 b3 c3 a4 b4 c4 a5 b5 delta * PA_form a3 b3 c3 a4 b4 c4 G +
      mu2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 delta * G 2 2 +
      m2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 delta * (-G 0 2) +
      m4_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 delta * (-G 1 2) +
      delta * (G 0 0 + G 1 1 + G 2 2) := by
  have hpoly := id_all_corr_poly a3 b3 c3 a4 b4 c4 a5 b5 c5 delta hG
  dsimp only at hpoly
  simp only [l1_corr, l3_corr, lA_corr, mu2_corr, m2_corr, m4_corr]
  field_simp [hdet]
  linarith [hpoly]

/-- `4×4` upper-delta vertex (`μ₂ = 0`) numerator & denominator (`det₄` up to sign). -/
def deltaStar_num (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : ℝ :=
  det_corr a3 b3 c3 a4 b4 c4 a5 b5 * w3 a3 c3 a5 c5 -
  (num1_corr a3 b3 c3 a4 b4 c4 a5 b5 0 * P1_22 a3 b3 c3 a4 b4 c4 c5 +
   num3_corr a3 b3 c3 a4 b4 c4 a5 b5 0 * P3_22 a3 c3 a4 c4 +
   numA_corr a3 b3 c3 a4 b4 c4 a5 b5 0 * PA_22 c3 c4)

def deltaStar_den (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : ℝ :=
  let d := det_corr a3 b3 c3 a4 b4 c4 a5 b5
  let n1d := det3Vals (-1) 0 (PA_00 a3 a4) (-1) (P3_11 a3 b3 a4 b4) (PA_11 b3 b4)
    0 (P3_01 a3 b3 a4 b4) (PA_01 a3 b3 a4 b4)
  let n3d := det3Vals (P1_00 a3 b3 c3 a4 b4 c4 a5) (-1) (PA_00 a3 a4)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (-1) (PA_11 b3 b4)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) 0 (PA_01 a3 b3 a4 b4)
  let nAd := det3Vals (P1_00 a3 b3 c3 a4 b4 c4 a5) 0 (-1)
    (P1_11 a3 b3 c3 a4 b4 c4 b5) (P3_11 a3 b3 a4 b4) (-1)
    (P1_01 a3 b3 c3 a4 b4 c4 a5 b5) (P3_01 a3 b3 a4 b4) 0
  d + (n1d * P1_22 a3 b3 c3 a4 b4 c4 c5 + n3d * P3_22 a3 c3 a4 c4 + nAd * PA_22 c3 c4)

noncomputable def deltaStar (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : ℝ :=
  deltaStar_num a3 b3 c3 a4 b4 c4 a5 b5 c5 / deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5

lemma det_corr_mul_mu2_eq (a3 b3 c3 a4 b4 c4 a5 b5 c5 delta : ℝ)
    (hdet : det_corr a3 b3 c3 a4 b4 c4 a5 b5 ≠ 0) :
    det_corr a3 b3 c3 a4 b4 c4 a5 b5 * mu2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 delta =
      deltaStar_num a3 b3 c3 a4 b4 c4 a5 b5 c5 -
        deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5 * delta := by
  simp only [mu2_corr, l1_corr, l3_corr, lA_corr]
  field_simp [hdet]
  simp only [deltaStar_num, deltaStar_den, num1_corr, num3_corr, numA_corr, det3Vals]
  ring

/-- At `δ = deltaStar`, `μ₂` vanishes identically (`4×4` upper-delta vertex). -/
theorem mu2_corr_at_deltaStar (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    (hdet : det_corr a3 b3 c3 a4 b4 c4 a5 b5 ≠ 0)
    (hden : deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5 ≠ 0) :
    mu2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 (deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5) = 0 := by
  have h := det_corr_mul_mu2_eq a3 b3 c3 a4 b4 c4 a5 b5 c5
    (deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5) hdet
  have hrhs : deltaStar_num a3 b3 c3 a4 b4 c4 a5 b5 c5 -
      deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5 *
        deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5 = 0 := by
    simp only [deltaStar]
    field_simp [hden]
    ring
  rw [hrhs] at h
  exact (mul_eq_zero.mp h).resolve_left hdet

/-- **`4×4` upper-delta vertex identity (`μ₂ = 0`):** equations `G₀₀, G₁₁, G₂₂, G₀₁` tight. -/
theorem id_upper_delta (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    (hdet : det_corr a3 b3 c3 a4 b4 c4 a5 b5 ≠ 0)
    (hden : deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5 ≠ 0)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    let dlt := deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5
    T_form a3 b3 c3 a5 b5 c5 G =
      l1_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt * P1_form a3 b3 c3 a4 b4 c4 a5 b5 c5 G +
      l3_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt * P3_form a3 b3 c3 a4 b4 c4 G +
      lA_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt * PA_form a3 b3 c3 a4 b4 c4 G +
      m2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dlt * (-G 0 2) +
      m4_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dlt * (-G 1 2) +
      dlt * (G 0 0 + G 1 1 + G 2 2) := by
  have h := id_all_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 (deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5) hdet hG
  rw [mu2_corr_at_deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5 hdet hden, zero_mul, add_zero] at h
  exact h

/-! ### 4. `23` / `36` complementarity identities (Carbon A186 Addendum) -/

def Phi_32_S1 (b3 c3 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(b3 - b5) * (G 1 1 - G 1 2) + (c3 - c5) * (G 2 2 - G 1 2)

def Phi_36_S1 (b3 c3 b4 c4 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (b3 - b4) * (G 1 1 - G 1 2) - (c3 - c4) * (G 2 2 - G 1 2)

def twoArea345 (b3 c3 b4 c4 b5 c5 : ℝ) : ℝ :=
  (b3 - b4) * (c3 - c5) - (b3 - b5) * (c3 - c4)

/-- **`(COMP-1)`:** `(c₃ - c₅) Φ₃₆ + (c₃ - c₄) Φ₃₂ = 2 Area(345) (g₂₂ - g₂₃)`. -/
theorem comp_1 (b3 c3 b4 c4 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (c3 - c5) * Phi_36_S1 b3 c3 b4 c4 G + (c3 - c4) * Phi_32_S1 b3 c3 b5 c5 G =
      twoArea345 b3 c3 b4 c4 b5 c5 * (G 1 1 - G 1 2) := by
  simp only [Phi_36_S1, Phi_32_S1, twoArea345]; ring

/-- **`(COMP-2)`:** `(b₃ - b₅) Φ₃₆ + (b₃ - b₄) Φ₃₂ = 2 Area(345) (g₃₃ - g₂₃)`. -/
theorem comp_2 (b3 c3 b4 c4 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (b3 - b5) * Phi_36_S1 b3 c3 b4 c4 G + (b3 - b4) * Phi_32_S1 b3 c3 b5 c5 G =
      twoArea345 b3 c3 b4 c4 b5 c5 * (G 2 2 - G 1 2) := by
  simp only [Phi_36_S1, Phi_32_S1, twoArea345]; ring

/-- Complementarity corollary (S1): if `2 Area(345) > 0`, `g₂₂ - g₂₃ > 0`, and `c₃ - c₅, c₃ - c₄ ≥ 0`,
then at least one of `Φ₃₂` or `Φ₃₆` is strictly positive. -/
theorem comp_pos_or (b3 c3 b4 c4 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (harea : 0 < twoArea345 b3 c3 b4 c4 b5 c5) (hdiff : 0 < G 1 1 - G 1 2)
    (hc5 : 0 ≤ c3 - c5) (hc4 : 0 ≤ c3 - c4) :
    0 < Phi_32_S1 b3 c3 b5 c5 G ∨ 0 < Phi_36_S1 b3 c3 b4 c4 G := by
  by_contra h
  push Not at h
  rcases h with ⟨h32, h36⟩
  have h1 := comp_1 b3 c3 b4 c4 b5 c5 G
  have hrhs : 0 < twoArea345 b3 c3 b4 c4 b5 c5 * (G 1 1 - G 1 2) := mul_pos harea hdiff
  nlinarith

/-- On the tie face `Φ₃₂ = 0`, `Φ₃₆ = (2 Area(345) / (c₃ - c₅)) * (g₂₂ - g₂₃) > 0`. -/
theorem phi36_on_phi32_tie (b3 c3 b4 c4 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hc5 : c3 - c5 ≠ 0) (htie : Phi_32_S1 b3 c3 b5 c5 G = 0) :
    Phi_36_S1 b3 c3 b4 c4 G =
      (twoArea345 b3 c3 b4 c4 b5 c5 / (c3 - c5)) * (G 1 1 - G 1 2) := by
  have h1 := comp_1 b3 c3 b4 c4 b5 c5 G
  rw [htie, mul_zero, add_zero] at h1
  field_simp [hc5]
  linarith

-- Finite-a complementarity
def w2_partner (a3 b3 a4 b4 : ℝ) : ℝ := a4 * b3 - a3 * b4
def w3_partner (a3 c3 a4 c4 : ℝ) : ℝ := a3 * (1 - c4) + a4 * (c3 - 1)

def Phi_32_ex (a3 b3 c3 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -w2 a3 b3 a5 b5 * (G 1 1 - G 1 2) + w3 a3 c3 a5 c5 * (G 2 2 - G 1 2)

def Phi_36_ex (a3 b3 c3 a4 b4 c4 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  w2_partner a3 b3 a4 b4 * (G 1 1 - G 1 2) - w3_partner a3 c3 a4 c4 * (G 2 2 - G 1 2)

/-- Finite-`a` `(COMP-1)`: `w₃ Φ₃₆^ex + w₃' Φ₃₂^ex = (w₂' w₃ - w₂ w₃')(g₂₂ - g₂₃)`. -/
theorem comp_1_exact (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    w3 a3 c3 a5 c5 * Phi_36_ex a3 b3 c3 a4 b4 c4 G +
      w3_partner a3 c3 a4 c4 * Phi_32_ex a3 b3 c3 a5 b5 c5 G =
      (w2_partner a3 b3 a4 b4 * w3 a3 c3 a5 c5 - w2 a3 b3 a5 b5 * w3_partner a3 c3 a4 c4) *
        (G 1 1 - G 1 2) := by
  simp only [Phi_36_ex, Phi_32_ex]; ring

/-- Finite-`a` `(COMP-2)`: `w₂ Φ₃₆^ex + w₂' Φ₃₂^ex = (w₂' w₃ - w₂ w₃')(g₃₃ - g₂₃)`. -/
theorem comp_2_exact (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    w2 a3 b3 a5 b5 * Phi_36_ex a3 b3 c3 a4 b4 c4 G +
      w2_partner a3 b3 a4 b4 * Phi_32_ex a3 b3 c3 a5 b5 c5 G =
      (w2_partner a3 b3 a4 b4 * w3 a3 c3 a5 c5 - w2 a3 b3 a5 b5 * w3_partner a3 c3 a4 c4) *
        (G 2 2 - G 1 2) := by
  simp only [Phi_36_ex, Phi_32_ex]; ring

/-- Finite-`a` complementarity corollary. -/
theorem comp_exact_pos_or (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (harea : 0 < w2_partner a3 b3 a4 b4 * w3 a3 c3 a5 c5 -
                 w2 a3 b3 a5 b5 * w3_partner a3 c3 a4 c4)
    (hdiff : 0 < G 1 1 - G 1 2)
    (hw3 : 0 ≤ w3 a3 c3 a5 c5) (hw3p : 0 ≤ w3_partner a3 c3 a4 c4) :
    0 < Phi_32_ex a3 b3 c3 a5 b5 c5 G ∨ 0 < Phi_36_ex a3 b3 c3 a4 b4 c4 G := by
  by_contra h
  push Not at h
  rcases h with ⟨h32, h36⟩
  have h1 := comp_1_exact a3 b3 c3 a4 b4 c4 a5 b5 c5 G
  have hrhs := mul_pos harea hdiff
  nlinarith

/-! ### 5. Satisfiability examples -/

/-- Satisfiability example 1: real near-S1 `thin1` shape (`b₄ = 0, b₅ = 6/10, c₅ = 1/10`)
for both `δ = 2/100000` (with `μ₂ > 0`) and the `4×4` upper-delta vertex `deltaStar` (`μ₂ = 0`). -/
example :
    let a3 : ℝ := 100145 / 100000
    let b3 : ℝ := 16685 / 10000
    let c3 : ℝ := 23570 / 10000
    let a4 : ℝ := 998105 / 1000000
    let b4 : ℝ := 0
    let c4 : ℝ := 1287 / 1000
    let a5 : ℝ := 100162 / 100000
    let b5 : ℝ := 6 / 10
    let c5 : ℝ := 1 / 10
    let dlt0 : ℝ := 2 / 100000
    let dltS := deltaStar a3 b3 c3 a4 b4 c4 a5 b5 c5
    det_corr a3 b3 c3 a4 b4 c4 a5 b5 ≠ 0 ∧
      deltaStar_den a3 b3 c3 a4 b4 c4 a5 b5 c5 ≠ 0 ∧
      0 < l1_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt0 ∧
      0 < l3_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt0 ∧
      0 < lA_corr a3 b3 c3 a4 b4 c4 a5 b5 dlt0 ∧
      0 < mu2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dlt0 ∧
      0 < m2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dlt0 ∧
      0 < m4_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dlt0 ∧
      0 < dltS ∧
      0 < l1_corr a3 b3 c3 a4 b4 c4 a5 b5 dltS ∧
      0 < l3_corr a3 b3 c3 a4 b4 c4 a5 b5 dltS ∧
      0 < lA_corr a3 b3 c3 a4 b4 c4 a5 b5 dltS ∧
      0 < m2_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dltS ∧
      0 < m4_corr a3 b3 c3 a4 b4 c4 a5 b5 c5 dltS := by
  dsimp only
  have hdet : det_corr (100145/100000) (16685/10000) (23570/10000)
      (998105/1000000) 0 (1287/1000) (100162/100000) (6/10) ≠ 0 := by
    simp [det_corr, det3Vals, P1_00, P1_11, P1_01, P3_11, P3_01, PA_00, PA_11, PA_01,
      N1, N2, N3, Bval]; norm_num
  have hden : deltaStar_den (100145/100000) (16685/10000) (23570/10000)
      (998105/1000000) 0 (1287/1000) (100162/100000) (6/10) (1/10) ≠ 0 := by
    simp [deltaStar_den, det_corr, det3Vals, P1_00, P1_11, P1_22, P1_01,
      P3_11, P3_22, P3_01, PA_00, PA_11, PA_22, PA_01, N1, N2, N3, Bval]; norm_num
  refine ⟨hdet, hden, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [deltaStar, deltaStar_num, deltaStar_den, l1_corr, l3_corr, lA_corr,
      mu2_corr, m2_corr, m4_corr, num1_corr, num3_corr, numA_corr, det_corr, det3Vals,
      P1_00, P1_11, P1_22, P1_01, P1_02, P1_12, P3_11, P3_22, P3_01, P3_02, P3_12,
      PA_00, PA_11, PA_22, PA_01, PA_02, PA_12, w2, w3, N1, N2, N3, Bval]
    norm_num

/-- Satisfiability example 2: `23` / `36` complementarity on `thin1` and tie face `Φ₃₂ = 0`. -/
example :
    let b3 : ℝ := 16685 / 10000
    let c3 : ℝ := 23570 / 10000
    let b4 : ℝ := 0
    let c4 : ℝ := 1287 / 1000
    let b5 : ℝ := 6 / 10
    let c5 : ℝ := 1 / 10
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, (b3 - b5) / (c3 - c5)]
    0 < twoArea345 b3 c3 b4 c4 b5 c5 ∧
      0 < c3 - c5 ∧
      0 < c3 - c4 ∧
      Phi_32_S1 b3 c3 b5 c5 G = 0 ∧
      0 < Phi_36_S1 b3 c3 b4 c4 G := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [twoArea345]; norm_num
  · norm_num
  · norm_num
  · simp [Phi_32_S1]; ring
  · simp [Phi_36_S1]; norm_num

end Minimality.PhiBShort

#print axioms Minimality.PhiBShort.id_1
#print axioms Minimality.PhiBShort.id_2
#print axioms Minimality.PhiBShort.id_3
#print axioms Minimality.PhiBShort.res_identity
#print axioms Minimality.PhiBShort.det_corr_factor
#print axioms Minimality.PhiBShort.id_all_corr_poly
#print axioms Minimality.PhiBShort.id_all_corr
#print axioms Minimality.PhiBShort.mu2_corr_at_deltaStar
#print axioms Minimality.PhiBShort.id_upper_delta
#print axioms Minimality.PhiBShort.comp_1
#print axioms Minimality.PhiBShort.comp_2
#print axioms Minimality.PhiBShort.comp_pos_or
#print axioms Minimality.PhiBShort.phi36_on_phi32_tie
#print axioms Minimality.PhiBShort.comp_1_exact
#print axioms Minimality.PhiBShort.comp_2_exact
#print axioms Minimality.PhiBShort.comp_exact_pos_or
