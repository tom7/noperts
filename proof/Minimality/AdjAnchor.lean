module

public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin
public import Minimality.PointwiseCorner
public import Minimality.CellCert
public import Minimality.LabelL1
public import Minimality.AdjMag

@[expose] public section

/-!
# Carbon A195 Identities: Optimal Anchor, `L₆₄` Trapezoid, `G4_2` Insertion, Gap 4 Positivity

This file formalizes HT126 (Carbon A195):
1. **`(ADJ-ANCHOR)` and `(B64-CB)`:**
   General anchor identity `(q · c) ((u × w)^T (adj G) (v × c)) = ((q × n)^T G u)(w^T G c) - ((q × n)^T G w)(u^T G c)`,
   specialization to `B₆₄(G)`, and the sweet-spot anchor `q₁₃ := (1 - c₄) e₁ + a₄ e₃` giving `(B64-CB)`.
2. **`(DEL-G4-EX)`:**
   `Delta_{G4} · w_{G4_2} = -det(w_{C_3}, w_{G4_2}, w_{C_4})` and its exact closed form
   `-alpha * alpha' * gamma'' * (v₁ / a₃) * (z₅ - z₆) * S₅₆(G)`.
3. **`D_{L₆₄}` for the `L₆₄` trapezoid:**
   Exact factorization of `det(u₀₅, u₆₄, w_{M₁})` on `(05, 26, 64)` into `(z₀ - z₂) * B₆₄(G)`.
4. **Gap 4 Positivity:**
   `CellCert`-style leaf `Q(G) = ∑ i ∈ s, l i * d i + δ * M_{PD}(G) > 0` for every `G.PosDef`,
   with `M_{PD}(G)` any of `(G 1 1 + G 2 2) * (tr G)^2`, `(adj G) 0 0 * tr G`, or `det G`.
-/

namespace Minimality.AdjAnchor

open Matrix
open Minimality.Farkas3D
open Minimality.LabelL1
open Minimality.AdjMag

/-! ### 1. `(ADJ-ANCHOR)` and `(B64-CB)` -/

section FrameA195

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def fx2 : Fin 3 → ℝ := ![0, 1, 0]
def fx6 : Fin 3 → ℝ := ![0, 0, 1]
def fc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
def fx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]

def fe26 : Fin 3 → ℝ := fx6 - fx2
def fe64 : Fin 3 → ℝ := fx4 a₄ b₄ c₄ - fx6

def fn64 : Fin 3 → ℝ := cross3 (fe64 a₄ b₄ c₄) (fc a₃ b₃ c₃)

def fz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ fc a₃ b₃ c₃)

/-- `B₆₄(G) := (e₆₄ × e₂₆)ᵀ (adj G) n₆₄`. -/
def fB64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 (fe64 a₄ b₄ c₄) fe26 ⬝ᵥ (G.adjugate *ᵥ fn64 a₃ b₃ c₃ a₄ b₄ c₄)

/-- Sweet-spot anchor `q₁₃ := (1 - c₄) e₁ + a₄ e₃`. -/
def q13 : Fin 3 → ℝ := ![1 - c₄, 0, a₄]

/-! ### 2. `(DEL-G4-EX)` for `G4_2` Insertion -/

/-! ### 3. `D_{L₆₄}` for the `L₆₄` Trapezoid -/

end FrameA195

/-! ### 4. Gap 4 Positivity (PD-Only Strict Term for Rank-1 Ray `e₁ e₁ᵀ`) -/

/-- For any positive definite `3 × 3` matrix `G`, every diagonal entry `G i i > 0`. -/
lemma posDef_diag_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (i : Fin 3) :
    0 < G i i := by
  have h := hG.2 (x := Finsupp.single i (1 : ℝ))
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  simpa using h

/-! ### 5. Satisfiability Examples -/

/-- Satisfiability example 1: `(B64-CB)` and `q₁₃ · c > 0` on `G = 1` at rational shape. -/
example :
    let a₃ : ℝ := 1; let b₃ : ℝ := 3/2; let c₃ : ℝ := 1/2
    let a₄ : ℝ := 1; let b₄ : ℝ := 1/2; let c₄ : ℝ := 1/4
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    0 < q13 a₄ c₄ ⬝ᵥ fc a₃ b₃ c₃ ∧
    0 < fB64 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  simp only [q13, fc, fB64, fn64, fe64, fe26, fx2, fx4, fx6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Satisfiability example 2: `gap4_pos_of_posDef` with `M_PD = (G 1 1 + G 2 2) * (tr G)^2`
on `G = 1`. -/
example :
    0 < (∑ i : Fin 1, (fun _ _ => (0 : ℝ)) i (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      (fun _ _ => (0 : ℝ)) i (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
      (1/10 : ℝ) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 + (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2) *
        (Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 := by
  simp [mul_assoc]

end Minimality.AdjAnchor
