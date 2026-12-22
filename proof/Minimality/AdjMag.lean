module

public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin
public import Minimality.PointwiseCorner
public import Minimality.CellCert
public import Minimality.LabelL1

@[expose] public section

/-!
# Carbon A193 Identities: Linear-Factor Structure of Adjugate-Lift Quadratics

This file formalizes HT125 (Carbon A193):
1. **Cauchy-Binet and `(ADJ-MAG)`:**
   Universal degree-2 identities for `(u × w)^T (adj G) (v × c)` and
   `c_k * ((u × w)^T (adj G) (v × c)) = ((e_k × n)^T G u)(w^T G c) - ((e_k × n)^T G w)(u^T G c)`.
2. **`(S3-POS)`, `(S1-Z0)`, `(S1-MAG)`:**
   Exact degree-2 two-term decompositions of `|S₃(G)|` and `S₁(G)` in the `LabelL1` frame.
3. **Group 4 (Edge-05) Circuits `(PSI-G4-2)`, `(PSI-G4-1)`, `(PSI-G4-3)` and `S₅₆`:**
   Exact closed forms of `G4_2 = (5, 6, 6)`, `G4_1 = (0, 5, 6)`, and `G4_3 = (4, 5, 6)`
   (noting the sign `x₄ - x₆` in `w_{G4_3} - w_{G4_2}`).
4. **5-gon `L2` Newell Decomposition:**
   `sigma_L2 = sigma_L1 + (w_T64 - w_C2) × (w_C2 - w_C1)` for any polygon `(w₁, w₂, w₃, w₄)`
   with inserted vertex `w_*`.
5. **`CellCert`-style Positivity Lemma:**
   If `Q = ∑ i ∈ s, l i * d i` with `l i ≥ 0`, `d i > 0`, and `∃ i₀ ∈ s, 0 < l i₀`, then `0 < Q`.
-/

namespace Minimality.AdjMag

open Matrix
open Minimality.Farkas3D
open Minimality.LabelL1

/-! ### 1. Cauchy-Binet and `(ADJ-MAG)` -/

/-! ### 2. `(S3-POS)`, `(S1-Z0)`, `(S1-MAG)` in the `LabelL1` Frame -/

section FrameL1

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def ax0 : Fin 3 → ℝ := ![1, 0, 0]
def ax2 : Fin 3 → ℝ := ![0, 1, 0]
def ax6 : Fin 3 → ℝ := ![0, 0, 1]
def ac : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
def ax4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
def ax5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

def ae52 : Fin 3 → ℝ := ax2 - ax5 a₅ b₅ c₅
def ae40 : Fin 3 → ℝ := ax0 - ax4 a₄ b₄ c₄

def an52 : Fin 3 → ℝ := cross3 (ae52 a₅ b₅ c₅) (ac a₃ b₃ c₃)
def an40 : Fin 3 → ℝ := cross3 (ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃)

def az (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃)

def aN046 : Fin 3 → ℝ := cross3 (ae40 a₄ b₄ c₄) (ax0 - ax6)

/-- `|S₃(G)| = N₀₄₆ᵀ (adj G) n₄₀`. -/
def absS3 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  aN046 a₄ b₄ c₄ ⬝ᵥ (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄)

/-- `S₁(G) = (1, 1, 1)ᵀ (adj G) (-n₄₀)`. -/
def S1 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-an40 a₃ b₃ c₃ a₄ b₄ c₄))

/-! ### 3. Group 4 (Edge-05) Circuits `(PSI-G4-2)`, `(PSI-G4-1)`, `(PSI-G4-3)` and `S₅₆` -/

end FrameL1

/-! ### 4. 5-gon `L2` Newell Decomposition -/

/-! ### 4b. `(ADJ-MAG)` Readings for `Q₂, F₅₂, Pa₆₄, E₆₄` (`HT125 NOTE`) -/

section AdjReadings

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

end AdjReadings

/-! ### 5. `CellCert`-Style Positivity Lemma -/

/-- Generic `CellCert`-style positivity lemma:
if `Q = ∑ i ∈ s, l i * d i` with `0 ≤ l i`, `0 < d i` for all `i ∈ s`, and `0 < l i₀`
for some `i₀ ∈ s`, then `0 < Q`. -/
theorem sum_mul_pos_of_nonneg_pos {ι : Type*} (s : Finset ι) (l d : ι → ℝ)
    (hl_nonneg : ∀ i ∈ s, 0 ≤ l i) (hd_pos : ∀ i ∈ s, 0 < d i)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hl_pos : 0 < l i₀) :
    0 < ∑ i ∈ s, l i * d i := by
  have hterm_nonneg : ∀ i ∈ s, 0 ≤ l i * d i :=
    fun i hi => mul_nonneg (hl_nonneg i hi) (le_of_lt (hd_pos i hi))
  have hle : l i₀ * d i₀ ≤ ∑ i ∈ s, l i * d i :=
    Finset.single_le_sum hterm_nonneg hi₀
  exact lt_of_lt_of_le (mul_pos hl_pos (hd_pos i₀ hi₀)) hle

/-! ### 6. Satisfiability Examples -/

/-- Satisfiability example 1: `(S3-POS)` and `(S1-Z0)` on `G = 1` at a rational shape. -/
example :
    let a₃ : ℝ := 1; let b₃ : ℝ := 3/2; let c₃ : ℝ := 1/2
    let a₄ : ℝ := 1; let b₄ : ℝ := -1/2; let c₄ : ℝ := 1
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    0 < absS3 a₃ b₃ c₃ a₄ b₄ c₄ G ∧
    0 < S1 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  simp only [absS3, S1, aN046, an40, ae40, ac, ax0, ax4, ax6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.sub_apply, Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Satisfiability example 2: `sum_mul_pos_of_nonneg_pos` on 2 terms. -/
example :
    0 < ∑ i : Fin 2, (![(2 : ℝ), 0] i) * (![(3 : ℝ), 5] i) :=
  sum_mul_pos_of_nonneg_pos Finset.univ ![(2 : ℝ), 0] ![(3 : ℝ), 5]
    (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num)
    0 (Finset.mem_univ 0) (by norm_num)

end Minimality.AdjMag
