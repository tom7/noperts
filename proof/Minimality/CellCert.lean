import Minimality.Farkas3D
import Minimality.PlaneNormalSpin
import Minimality.PointwiseCorner
import Minimality.GLTLeaf

/-!
# Stieltjes Adjugate Signs, A190 Identities, and Generic Cell-Certificate Leaf

This file formalizes HT123:
1. **Stieltjes / `G.adjugate` positivity (`adjugate_nonneg_of_stieltjes`, `adjugate_diag_pos_of_stieltjes`):**
   For a symmetric `3 × 3` positive definite matrix `G` (`G.PosDef`) with non-positive off-diagonal
   entries `G 0 1 ≤ 0`, `G 0 2 ≤ 0`, `G 1 2 ≤ 0`, all entries of `G.adjugate` are `≥ 0` and all
   diagonal entries are `> 0`, with explicit entry formulas in `h_{ij} := -G i j ≥ 0`.
2. **Carbon A190 Part (A) identities:**
   - `(B52-MAG)` (`a190_B52_mag`) and `(B64-MAG)` (`a190_B64_mag`), proved as exact polynomial
     identities.
   - `(B52-ADJ)`: **factor-of-`1/alpha` typo caught in Carbon A190!** Carbon wrote
     `(a_5 / alpha) * g_{11} * Q2(G) + ...`, which mixes up `Phi_b` and `Q2 = Phi_b / alpha`.
     The exact polynomial identity (`a190_B52_adj`) has `a_5 * g_{11} * Q2(G)` (with no `/ alpha`);
     `a190_B52_adj_alpha_counterexample` gives an explicit rational counterexample when `alpha ≠ 1`.
3. **Generic cell-certificate leaf (`cellCert_pos`) + concrete degree-1 instance:**
   Abstract template for generated per-cell Lean files using multi-index products of nonnegative
   forms `rho j t G`, simplex-Bernstein nonnegative coefficients, and a `delta * (tr G)^3` remainder.
-/

namespace Minimality.CellCert

open Matrix Finset BigOperators
open Minimality.Farkas3D
open Minimality.PointwiseCorner

/-! ### 1. Stieltjes / `G.adjugate` positivity under OB1 + PD -/

/-- Explicit entry formulas for `G.adjugate` of a symmetric `3 × 3` matrix `G` in terms of
`h₁₂ = -G 0 1`, `h₁₃ = -G 0 2`, `h₂₃ = -G 1 2`. -/
theorem adjugate_entries_of_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    let h₁₂ := -G 0 1
    let h₁₃ := -G 0 2
    let h₂₃ := -G 1 2
    G.adjugate 0 0 = G 1 1 * G 2 2 - h₂₃ ^ 2 ∧
    G.adjugate 1 1 = G 0 0 * G 2 2 - h₁₃ ^ 2 ∧
    G.adjugate 2 2 = G 0 0 * G 1 1 - h₁₂ ^ 2 ∧
    G.adjugate 0 1 = h₁₃ * h₂₃ + h₁₂ * G 2 2 ∧
    G.adjugate 1 0 = h₁₃ * h₂₃ + h₁₂ * G 2 2 ∧
    G.adjugate 0 2 = h₁₂ * h₂₃ + h₁₃ * G 1 1 ∧
    G.adjugate 2 0 = h₁₂ * h₂₃ + h₁₃ * G 1 1 ∧
    G.adjugate 1 2 = h₁₂ * h₁₃ + G 0 0 * h₂₃ ∧
    G.adjugate 2 1 = h₁₂ * h₁₃ + G 0 0 * h₂₃ := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    try rw [hG10]
    try rw [hG20]
    try rw [hG21]
    ring

private lemma z3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma posDef_diag_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (i : Fin 3) :
    0 < G i i := by
  have hq := hG.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) (by
    intro h
    have := congrFun h i
    simp at this)
  rcases z3 i with rfl | rfl | rfl <;>
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hq

private lemma posDef_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) : Gᵀ = G := by
  ext i j
  have hH := hG.isHermitian
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j

/-- Under `G.PosDef` and OB1 (`G 0 1 ≤ 0`, `G 0 2 ≤ 0`, `G 1 2 ≤ 0`), all diagonal entries of
`G.adjugate` are strictly positive. -/
theorem adjugate_diag_pos_of_stieltjes {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    ∀ i : Fin 3, 0 < G.adjugate i i := by
  have hsymm : Gᵀ = G := posDef_symm hG
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hsymm 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hsymm 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hsymm 1) 2
  have hg0 : 0 < G 0 0 := posDef_diag_pos hG 0
  have hg1 : 0 < G 1 1 := posDef_diag_pos hG 1
  have hg2 : 0 < G 2 2 := posDef_diag_pos hG 2
  intro i
  rcases z3 i with rfl | rfl | rfl
  · have hq := hG.dotProduct_mulVec_pos (x := ![0, G 2 2, -G 1 2]) (by
      intro h; have := congrFun h 1; simp at this; linarith)
    have hquad : star ![0, G 2 2, -G 1 2] ⬝ᵥ G *ᵥ ![0, G 2 2, -G 1 2] =
        G 2 2 * G.adjugate 0 0 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hG10, hG20, hG21]; ring
    rw [hquad] at hq
    nlinarith
  · have hq := hG.dotProduct_mulVec_pos (x := ![G 2 2, 0, -G 0 2]) (by
      intro h; have := congrFun h 0; simp at this; linarith)
    have hquad : star ![G 2 2, 0, -G 0 2] ⬝ᵥ G *ᵥ ![G 2 2, 0, -G 0 2] =
        G 2 2 * G.adjugate 1 1 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hG10, hG20, hG21]; ring
    rw [hquad] at hq
    nlinarith
  · have hq := hG.dotProduct_mulVec_pos (x := ![G 1 1, -G 0 1, 0]) (by
      intro h; have := congrFun h 0; simp at this; linarith)
    have hquad : star ![G 1 1, -G 0 1, 0] ⬝ᵥ G *ᵥ ![G 1 1, -G 0 1, 0] =
        G 1 1 * G.adjugate 2 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hG10, hG20, hG21]; ring
    rw [hquad] at hq
    nlinarith

/-- Under `G.PosDef` and OB1 (`G 0 1 ≤ 0`, `G 0 2 ≤ 0`, `G 1 2 ≤ 0`), every entry of `G.adjugate`
is nonnegative. -/
theorem adjugate_nonneg_of_stieltjes {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) :
    ∀ i j : Fin 3, 0 ≤ G.adjugate i j := by
  have hsymm : Gᵀ = G := posDef_symm hG
  have hdiag := adjugate_diag_pos_of_stieltjes hG
  obtain ⟨_, _, _, e01, e10, e02, e20, e12, e21⟩ := adjugate_entries_of_symm hsymm
  have hg0 : 0 ≤ G 0 0 := (posDef_diag_pos hG 0).le
  have hg1 : 0 ≤ G 1 1 := (posDef_diag_pos hG 1).le
  have hg2 : 0 ≤ G 2 2 := (posDef_diag_pos hG 2).le
  have hh01 : 0 ≤ -G 0 1 := neg_nonneg.mpr h01
  have hh02 : 0 ≤ -G 0 2 := neg_nonneg.mpr h02
  have hh12 : 0 ≤ -G 1 2 := neg_nonneg.mpr h12
  intro i j
  rcases z3 i with rfl | rfl | rfl <;> rcases z3 j with rfl | rfl | rfl
  · exact (hdiag 0).le
  · rw [e01]; positivity
  · rw [e02]; positivity
  · rw [e10]; positivity
  · exact (hdiag 1).le
  · rw [e12]; positivity
  · rw [e20]; positivity
  · rw [e21]; positivity
  · exact (hdiag 2).le

/-! ### 2. Carbon A190 Part (A) Identities: `(B52-MAG)`, `(B64-MAG)`, `(B52-ADJ)` -/

section A190Identities

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

private def ax2 : Fin 3 → ℝ := ![0, 1, 0]
private def ax6 : Fin 3 → ℝ := ![0, 0, 1]
private def ac : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def ax4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def ax5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def ae52 : Fin 3 → ℝ := ax2 - ax5 a₅ b₅ c₅
private def ae64 : Fin 3 → ℝ := ax4 a₄ b₄ c₄ - ax6
private def an52 : Fin 3 → ℝ := cross3 (ae52 a₅ b₅ c₅) (ac a₃ b₃ c₃)
private def an64 : Fin 3 → ℝ := cross3 (ae64 a₄ b₄ c₄) (ac a₃ b₃ c₃)

private def az (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃)

/-- `B_{52}(G) = (e_{52}ᵀ G e_{52})(z_6 - z_2) + ((x_6 - x_2)ᵀ G e_{52})(z_5 - z_2)`. -/
def aB52 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ae52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
    (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) +
  ((ax6 - ax2) ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
    (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2)

/-- `B_{64}(G) = (e_{64}ᵀ G e_{64})(z_6 - z_2) - ((x_6 - x_2)ᵀ G e_{64})(z_4 - z_6)`. -/
def aB64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ae64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ae64 a₄ b₄ c₄)) *
    (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) -
  ((ax6 - ax2) ⬝ᵥ (G *ᵥ ae64 a₄ b₄ c₄)) *
    (az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax6)

/-- `Q2(G) = Phi_b(e_1; G) / alpha = (e_1 × n_{52}) ⬝ᵥ (G *ᵥ (x_6 - x_2))`. -/
def Q2 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 ![1, 0, 0] (an52 a₃ b₃ c₃ a₅ b₅ c₅) ⬝ᵥ (G *ᵥ (ax6 - ax2))

/-- `F_{52}(e_1; 5; G) = (e_1 × n_{52}) ⬝ᵥ (G *ᵥ e_{52})`. -/
def F52_e1_5 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 ![1, 0, 0] (an52 a₃ b₃ c₃ a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)

/-- `Phi_a(e_1; G) / gamma = -(e_1 × n_{64}) ⬝ᵥ (G *ᵥ (x_6 - x_2))`. -/
def PhiA_div_gamma (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(cross3 ![1, 0, 0] (an64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ (ax6 - ax2)))

/-- `E_{64}(G) = -F_{64}(e_1; 4; G) = (e_1 × n_{64}) ⬝ᵥ (G *ᵥ e_{64})`. -/
def E64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 ![1, 0, 0] (an64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ ae64 a₄ b₄ c₄)

/-- Exact identity `(B52-MAG)`:
`a₃ * B₅₂(G) = (z₅ - z₂) * Q2(G) + F_{52}(e_1; 5; G) * (z₆ - z₂)`. -/
theorem a190_B52_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    a₃ * aB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) * Q2 a₃ b₃ c₃ a₅ b₅ c₅ G +
      F52_e1_5 a₃ b₃ c₃ a₅ b₅ c₅ G * (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [aB52, Q2, F52_e1_5, az, an52, ae52, ac, ax2, ax5, ax6,
    cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
    Matrix.mulVec, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

/-- Exact identity `(B64-MAG)`:
`a₃ * B₆₄(G) = (z₄ - z₆) * (Phi_a(e_1; G) / gamma) + E₆₄(G) * (z₆ - z₂)`. -/
theorem a190_B64_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    a₃ * aB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax6) * PhiA_div_gamma a₃ b₃ c₃ a₄ b₄ c₄ G +
      E64 a₃ b₃ c₃ a₄ b₄ c₄ G * (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [aB64, PhiA_div_gamma, E64, az, an64, ae64, ac, ax2, ax4, ax6,
    cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
    Matrix.mulVec, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

/-- Exact Stieltjes / adjugate expansion `(B52-ADJ)` (corrected `a₅ * G 0 0 * Q2 G`, without
the spurious `/ alpha` from Carbon A190):
`B₅₂(G) = a₅ * G 0 0 * Q2(G) + a₅ * (h₁₂ - h₁₃) * (m_{52,3} * h₁₂ + n_{52,2} * h₁₃)`
`+ a₅ * n_{52,1} * (adj G 0 1 + adj G 0 2)`
`+ (1 - b₅ - c₅) * (n_{52,1} * adj G 0 0 + n_{52,2} * adj G 0 1 - m_{52,3} * adj G 0 2)`. -/
theorem a190_B52_adj {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    let h₁₂ := -G 0 1
    let h₁₃ := -G 0 2
    let n52_1 := an52 a₃ b₃ c₃ a₅ b₅ c₅ 0
    let n52_2 := an52 a₃ b₃ c₃ a₅ b₅ c₅ 1
    let m52_3 := -an52 a₃ b₃ c₃ a₅ b₅ c₅ 2
    aB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      a₅ * G 0 0 * Q2 a₃ b₃ c₃ a₅ b₅ c₅ G +
      a₅ * (h₁₂ - h₁₃) * (m52_3 * h₁₂ + n52_2 * h₁₃) +
      a₅ * n52_1 * (G.adjugate 0 1 + G.adjugate 0 2) +
      (1 - b₅ - c₅) * (n52_1 * G.adjugate 0 0 + n52_2 * G.adjugate 0 1 - m52_3 * G.adjugate 0 2) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [aB52, Q2, az, an52, ae52, ac, ax2, ax5, ax6,
    Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

/-- Counterexample to Carbon A190's `(B52-ADJ)` as written with `(a₅ / alpha) * g₁₁ * Q2(G)`:
at `G = 1`, `a₃ = 1, b₃ = 1, c₃ = 0, a₄ = 1, b₄ = 0, c₄ = 1, a₅ = 1, b₅ = 0, c₅ = 0` (`alpha = 2 ≠ 1`),
`B₅₂(G) = 2` while the `(a₅ / alpha)` version gives `3/2 ≠ 2`. -/
theorem a190_B52_adj_alpha_counterexample :
    let a₃ : ℝ := 1; let b₃ : ℝ := 1; let c₃ : ℝ := 0
    let a₄ : ℝ := 1; let b₄ : ℝ := 0; let c₄ : ℝ := 1
    let a₅ : ℝ := 1; let b₅ : ℝ := 0; let c₅ : ℝ := 0
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let n26 := cross3 (ax6 - ax2) (ac a₃ b₃ c₃)
    let n64 := an64 a₃ b₃ c₃ a₄ b₄ c₄
    let alpha := n26 1 * n64 2 - n26 2 * n64 1
    let h₁₂ := -G 0 1
    let h₁₃ := -G 0 2
    let n52_1 := an52 a₃ b₃ c₃ a₅ b₅ c₅ 0
    let n52_2 := an52 a₃ b₃ c₃ a₅ b₅ c₅ 1
    let m52_3 := -an52 a₃ b₃ c₃ a₅ b₅ c₅ 2
    aB52 a₃ b₃ c₃ a₅ b₅ c₅ G ≠
      (a₅ / alpha) * G 0 0 * Q2 a₃ b₃ c₃ a₅ b₅ c₅ G +
      a₅ * (h₁₂ - h₁₃) * (m52_3 * h₁₂ + n52_2 * h₁₃) +
      a₅ * n52_1 * (G.adjugate 0 1 + G.adjugate 0 2) +
      (1 - b₅ - c₅) * (n52_1 * G.adjugate 0 0 + n52_2 * G.adjugate 0 1 - m52_3 * G.adjugate 0 2) := by
  simp only [aB52, Q2, az, an52, an64, ae52, ae64, ac, ax2, ax4, ax5, ax6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end A190Identities

/-! ### 3. Generic Cell-Certificate Leaf -/

/-- A Bernstein monomial `w * ∏ i, (t i) ^ (beta i)` is nonnegative when `0 ≤ w` and `∀ i, 0 ≤ t i`. -/
theorem bernsteinTerm_nonneg {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i)
    (w : ℝ) (hw : 0 ≤ w) (beta : Fin k → ℕ) :
    0 ≤ w * ∏ i : Fin k, (t i) ^ (beta i) :=
  mul_nonneg hw (Finset.prod_nonneg fun i _ => pow_nonneg (ht i) _)

/-- **Generic Cell-Certificate Leaf:**
Given simplex/Bernstein basis functions `B : Fin nBeta → (Fin k → ℝ) → ℝ` with `∀ b, 0 ≤ B b t`
and `∑ b, B b t = 1`, nonnegative forms `rho : Fin m → (Fin k → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ`,
multi-indices `alpha : Fin nAlpha → Fin m → ℕ`, nonnegative coefficients `c a b ≥ 0`, strictly
positive remainder weights `d b > 0`, and `0 < Matrix.trace G`, any `Psi` satisfying the identity
`Psi t G = (∑ a, (∑ b, c a b * B b t) * ∏ j, (rho j t G) ^ (alpha a j)) + (∑ b, d b * B b t) * (Matrix.trace G) ^ 3`
satisfies `0 < Psi t G`. -/
theorem cellCert_pos {k m nAlpha nBeta : ℕ}
    (Psi : (Fin k → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (B : Fin nBeta → (Fin k → ℝ) → ℝ)
    (rho : Fin m → (Fin k → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (alpha : Fin nAlpha → Fin m → ℕ)
    (c : Fin nAlpha → Fin nBeta → ℝ)
    (d : Fin nBeta → ℝ)
    (t : Fin k → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hB_nonneg : ∀ b : Fin nBeta, 0 ≤ B b t)
    (hB_sum : ∑ b : Fin nBeta, B b t = 1)
    (hc : ∀ a : Fin nAlpha, ∀ b : Fin nBeta, 0 ≤ c a b)
    (hd : ∀ b : Fin nBeta, 0 < d b)
    (hrho : ∀ j : Fin m, 0 ≤ rho j t G)
    (htr : 0 < Matrix.trace G)
    (hid : Psi t G =
      (∑ a : Fin nAlpha, (∑ b : Fin nBeta, c a b * B b t) *
        ∏ j : Fin m, (rho j t G) ^ (alpha a j)) +
      (∑ b : Fin nBeta, d b * B b t) * (Matrix.trace G) ^ 3) :
    0 < Psi t G := by
  rw [hid]
  have hmain : 0 ≤ ∑ a : Fin nAlpha, (∑ b : Fin nBeta, c a b * B b t) *
      ∏ j : Fin m, (rho j t G) ^ (alpha a j) := by
    refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hc a b) (hB_nonneg b)
    · exact Finset.prod_nonneg fun j _ => pow_nonneg (hrho j) _
  have hrem_pos : 0 < ∑ b : Fin nBeta, d b * B b t := by
    by_cases hne : ∃ b : Fin nBeta, 0 < B b t
    · obtain ⟨b0, hb0⟩ := hne
      have hle : d b0 * B b0 t ≤ ∑ b : Fin nBeta, d b * B b t :=
        Finset.single_le_sum (fun b _ => mul_nonneg (hd b).le (hB_nonneg b)) (Finset.mem_univ b0)
      exact lt_of_lt_of_le (mul_pos (hd b0) hb0) hle
    · push Not at hne
      have hzero : ∀ b : Fin nBeta, B b t = 0 := fun b => le_antisymm (hne b) (hB_nonneg b)
      have hsum0 : ∑ b : Fin nBeta, B b t = 0 := Finset.sum_eq_zero fun b _ => hzero b
      linarith
  have htr3 : 0 < (Matrix.trace G) ^ 3 := pow_pos htr 3
  linarith [mul_pos hrem_pos htr3]

/-- Concrete degree-1-in-`t` instance of `cellCert_pos` with 2 forms `rho₀, rho₁` on the
1-simplex `t 0 + t 1 = 1`, `0 ≤ t 0`, `0 ≤ t 1`, closed by `ring`. -/
theorem concrete_cellCert_example
    (rho₀ rho₁ : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (t : Fin 2 → ℝ) (ht0 : 0 ≤ t 0) (ht1 : 0 ≤ t 1) (htsum : t 0 + t 1 = 1)
    (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hrho0 : 0 ≤ rho₀ t G) (hrho1 : 0 ≤ rho₁ t G) (htr : 0 < Matrix.trace G) :
    0 < (2 * t 0 + 3 * t 1) * rho₀ t G + (t 0 + 4 * t 1) * rho₁ t G ^ 2 +
        (t 0 / 2 + t 1) * (Matrix.trace G) ^ 3 := by
  let Psi : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun t G =>
    (2 * t 0 + 3 * t 1) * rho₀ t G + (t 0 + 4 * t 1) * rho₁ t G ^ 2 +
      (t 0 / 2 + t 1) * (Matrix.trace G) ^ 3
  let B : Fin 2 → (Fin 2 → ℝ) → ℝ := fun b t => t b
  let rho : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ := ![rho₀, rho₁]
  let alpha : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 2]]
  let c : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 4]]
  let d : Fin 2 → ℝ := ![1 / 2, 1]
  refine cellCert_pos Psi B rho alpha c d t G ?_ ?_ ?_ ?_ ?_ htr ?_
  · intro b; fin_cases b <;> assumption
  · simp [B, Fin.sum_univ_two, htsum]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [c]
  · intro b; fin_cases b <;> norm_num [d]
  · intro j; fin_cases j <;> simpa [rho] using ‹_›
  · simp only [Psi, B, rho, alpha, c, d, Fin.sum_univ_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-! ### 4. Satisfiability examples -/

/-- Satisfiability example 1: Stieltjes `G` with negative off-diagonals and positive definite,
satisfying `0 ≤ G.adjugate i j` and `0 < G.adjugate i i`. -/
example :
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1/2, 0; -1/2, 2, -1/2; 0, -1/2, 2]
    ∀ i : Fin 3, 0 < G.adjugate i i := by
  intro G i
  have hG : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;> simp [G]
    · intro v hv
      have hsos : star v ⬝ᵥ G *ᵥ v =
          v 0 ^ 2 + (v 0 - v 1 / 2) ^ 2 + 3 / 4 * v 1 ^ 2 +
            (v 1 - v 2 / 2) ^ 2 + 7 / 4 * v 2 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, G,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hsos]
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 1), sq_nonneg (v 1 - v 2 / 2), sq_nonneg (v 2)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 0), sq_nonneg (v 1 - v 2 / 2), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 1 - v 2 / 2)]
      apply hv; ext k; fin_cases k <;> simp [hv0, hv1, hv2]
  exact adjugate_diag_pos_of_stieltjes hG i

/-- Satisfiability example 2: `concrete_cellCert_example` at `t = ![1/3, 2/3]` and `G = 1`. -/
example :
    let t : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let rho₀ : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun t G => t 0 * G 0 0
    let rho₁ : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun t G => t 1 * G 1 1
    0 < (2 * t 0 + 3 * t 1) * rho₀ t G + (t 0 + 4 * t 1) * rho₁ t G ^ 2 +
        (t 0 / 2 + t 1) * (Matrix.trace G) ^ 3 := by
  refine concrete_cellCert_example (fun t G => t 0 * G 0 0) (fun t G => t 1 * G 1 1)
    ![1 / 3, 2 / 3] (by norm_num) (by norm_num) (by norm_num) 1 ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num [Matrix.trace]

end Minimality.CellCert

#print axioms Minimality.CellCert.adjugate_entries_of_symm
#print axioms Minimality.CellCert.adjugate_diag_pos_of_stieltjes
#print axioms Minimality.CellCert.adjugate_nonneg_of_stieltjes
#print axioms Minimality.CellCert.a190_B52_mag
#print axioms Minimality.CellCert.a190_B64_mag
#print axioms Minimality.CellCert.a190_B52_adj
#print axioms Minimality.CellCert.a190_B52_adj_alpha_counterexample
#print axioms Minimality.CellCert.bernsteinTerm_nonneg
#print axioms Minimality.CellCert.cellCert_pos
#print axioms Minimality.CellCert.concrete_cellCert_example
