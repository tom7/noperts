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

/-! ### Frame Y vertices and facet normals -/

def x0 : Fin 3 → ℝ := ![1, 0, 0]
def x2 : Fin 3 → ℝ := ![0, 1, 0]
def x6 : Fin 3 → ℝ := ![0, 0, 1]

def pt (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

def N1 (b3 c3 b4 c4 : ℝ) : ℝ := b3 * c4 - c3 * b4
def N2 (a3 c3 a4 c4 : ℝ) : ℝ := c3 * (a4 - 1) - (a3 - 1) * c4
def N3 (a3 b3 a4 b4 : ℝ) : ℝ := (a3 - 1) * b4 - b3 * (a4 - 1)

def Bval (b3 c3 : ℝ) : ℝ := b3 + c3 - 1

/-- Rim edge normal `n₅₂ := (x₂ - x₅) × (x₃ - x₂)` for view `c = x₃ - x₂`. -/
def n52 (a3 b3 c3 a5 b5 c5 : ℝ) : Fin 3 → ℝ :=
  cross3 (x2 - pt a5 b5 c5) (pt a3 b3 c3 - x2)

def w2 (a3 b3 a5 b5 : ℝ) : ℝ := a3 * (1 - b5) + a5 * (b3 - 1)
def w3 (a3 c3 a5 c5 : ℝ) : ℝ := a5 * c3 - a3 * c5

/-! ### 1. Exact vector identities `(ID-1)`, `(ID-2)`, `(ID-3)` -/

noncomputable def C0 (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  a3 * N1 b3 c3 b4 c4 + (Bval b3 c3 / 2) * (N2 a3 c3 a4 c4 + N3 a3 b3 a4 b4)

def D0 (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  N3 a3 b3 a4 b4 - N2 a3 c3 a4 c4

/-! ### 2. Primitive bilinear forms and `(RES)` -/

/-! ### 3. Corrected `3×3` system (tight `G₀₀, G₁₁, G₀₁`) & `4×4` upper-delta vertex -/

def det3Vals (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℝ) : ℝ :=
  m00 * (m11 * m22 - m12 * m21) -
  m01 * (m10 * m22 - m12 * m20) +
  m02 * (m10 * m21 - m11 * m20)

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

def num1_corr (a3 b3 a4 b4 a5 b5 delta : ℝ) : ℝ :=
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
  num1_corr a3 b3 a4 b4 a5 b5 delta / det_corr a3 b3 c3 a4 b4 c4 a5 b5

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

/-- `4×4` upper-delta vertex (`μ₂ = 0`) numerator & denominator (`det₄` up to sign). -/
def deltaStar_num (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : ℝ :=
  det_corr a3 b3 c3 a4 b4 c4 a5 b5 * w3 a3 c3 a5 c5 -
  (num1_corr a3 b3 a4 b4 a5 b5 0 * P1_22 a3 b3 c3 a4 b4 c4 c5 +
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

/-! ### 4. `23` / `36` complementarity identities (Carbon A186 Addendum) -/

def Phi_32_S1 (b3 c3 b5 c5 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(b3 - b5) * (G 1 1 - G 1 2) + (c3 - c5) * (G 2 2 - G 1 2)

def Phi_36_S1 (b3 c3 b4 c4 : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (b3 - b4) * (G 1 1 - G 1 2) - (c3 - c4) * (G 2 2 - G 1 2)

def twoArea345 (b3 c3 b4 c4 b5 c5 : ℝ) : ℝ :=
  (b3 - b4) * (c3 - c5) - (b3 - b5) * (c3 - c4)

-- Finite-a complementarity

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
  · norm_num [twoArea345]
  · norm_num
  · norm_num
  · simp [Phi_32_S1]; ring
  · norm_num [Phi_36_S1]

end Minimality.PhiBShort
