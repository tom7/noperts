module

public import Minimality.ChordVolume

@[expose] public section

/-!
# HT130: Shape Literals of `depthZ40'` in Coordinates

Coordinate formulas and sign corollaries for the shape literals `hc3`, `hc2`, `hg1`
under `Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)` and in the normalized frame
`Y 1 = 0, Y 0 = e₀, Y 2 = e₁, Y 6 = e₂`.
-/

namespace Minimality.ResidueLiterals

open Matrix
open Minimality.Farkas3D

/-! ### 1. `(HC3-T)` -/

/-- `(HC3-T)`: assuming `Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)`,
`det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 0) = (1 - t) * det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0)`. -/
theorem hc3_t (Y : Fin 7 → (Fin 3 → ℝ)) {s t : ℝ}
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) :
    Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 0) =
      (1 - t) * Farkas3D.det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0) := by
  have h3 : ∀ k : Fin 3,
      Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k
    have hk := congrFun hcopl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk
    linarith
  simp only [Farkas3D.det3_eq, Pi.sub_apply, h3 0, h3 1, h3 2]
  ring

/-- `(HC3-T)` corollary: if `0 < det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0)`, then
`hc3 ≤ 0 ↔ 1 ≤ t` and `0 < hc3 ↔ t < 1`. -/
theorem hc3_t_iff (Y : Fin 7 → (Fin 3 → ℝ)) {s t : ℝ}
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0))
    (hpos : 0 < Farkas3D.det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0)) :
    (Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 0) ≤ 0 ↔ 1 ≤ t) ∧
    (0 < Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 0) ↔ t < 1) := by
  rw [hc3_t Y hcopl]
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h1 : 1 - t ≤ 0 := nonpos_of_mul_nonpos_left h hpos
      linarith
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  · constructor
    · intro h
      have h1 : 0 < 1 - t := pos_of_mul_pos_left h hpos.le
      linarith
    · intro h
      exact mul_pos (by linarith) hpos

/-! ### 2. `(HC2-NORM)` -/

/-- `(HC2-NORM)`: in the frame `Y 0 = e₀`, `Y 2 = e₁`, `Y 6 = e₂`,
`Y 4 = ![a4, b4, c4]`, `Y 3 = ![a3, b3, c3]`:
`det3 (Y 2 - Y 6) (Y 3 - Y 6) (Y 4 - Y 0) = (b3 + c3 - 1) * (a4 - 1) - a3 * (b4 + c4)`. -/
theorem hc2_norm (a3 b3 c3 a4 b4 c4 : ℝ) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![a3, b3, c3]
    let y4 : Fin 3 → ℝ := ![a4, b4, c4]
    Farkas3D.det3 (y2 - y6) (y3 - y6) (y4 - y0) =
      (b3 + c3 - 1) * (a4 - 1) - a3 * (b4 + c4) := by
  simp [Farkas3D.det3_eq]
  ring

/-- `(HC2-NORM)` corollary (clean non-strict hypotheses):
if `0 ≤ a3`, `0 ≤ b4 + c4`, `a4 ≤ 1`, and `1 ≤ b3 + c3`, then `hc2 ≤ 0`. -/
theorem hc2_norm_nonpos {a3 b3 c3 a4 b4 c4 : ℝ}
    (ha3 : 0 ≤ a3) (hbc4 : 0 ≤ b4 + c4) (ha4 : a4 ≤ 1) (hbc3 : 1 ≤ b3 + c3) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![a3, b3, c3]
    let y4 : Fin 3 → ℝ := ![a4, b4, c4]
    Farkas3D.det3 (y2 - y6) (y3 - y6) (y4 - y0) ≤ 0 := by
  dsimp only
  rw [hc2_norm]
  have h1 : (b3 + c3 - 1) * (a4 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 ≤ a3 * (b4 + c4) := mul_nonneg ha3 hbc4
  linarith

/-! ### 3. `(HG1-NORM)` -/

/-- `(HG1-NORM)`: in the frame `Y 0 = e₀`, `Y 6 = e₂`, `Y 4 = ![a4, b4, c4]`:
`det3 (Y 4 - Y 0) (Y 6 - Y 0) (Y 3 - Y 2) = N ⬝ᵥ (Y 3 - Y 2)` with
`N = cross3 (Y 4 - Y 0) (Y 6 - Y 0) = ![b4, 1 - a4 - c4, b4]`. -/
theorem hg1_norm (a4 b4 c4 : ℝ) (y2 y3 : Fin 3 → ℝ) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y4 : Fin 3 → ℝ := ![a4, b4, c4]
    let N : Fin 3 → ℝ := ![b4, 1 - a4 - c4, b4]
    cross3 (y4 - y0) (y6 - y0) = N ∧
    Farkas3D.det3 (y4 - y0) (y6 - y0) (y3 - y2) = N ⬝ᵥ (y3 - y2) := by
  refine ⟨?_, ?_⟩
  · ext k; fin_cases k <;>
      simp [cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp [Farkas3D.det3_eq, dotProduct, Fin.sum_univ_three]
    ring

/-! ### 4. Satisfiability Examples (Strict Hypotheses) -/

/-- Concrete rational satisfiability example for both corollaries with strict hypotheses:
- `(HC3-T)` with `s = 1`, `t = 2` (`1 < t`) and `0 < det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0)`, giving `hc3 < 0` (and `hc3 ≤ 0`);
- `(HC2-NORM)` with `a3 = 1/2 > 0`, `b3 = 1`, `c3 = 1/2` (`b3 + c3 = 3/2 > 1`), `a4 = 1/2 < 1`, `b4 = 1/2`, `c4 = 1/2` (`b4 + c4 = 1 > 0`), giving `hc2 < 0` (and `hc2 ≤ 0`). -/
theorem residue_literals_satisfiability :
    (let Y : Fin 7 → (Fin 3 → ℝ) :=
      ![ ![0, 0, 0],
         ![0, 0, 0],
         ![0, 0, 1],
         ![1, 2, 0],
         ![1, 0, 0],
         ![0, 1, 0],
         ![0, 0, 0] ]
     (Y 3 - Y 0 = (1 : ℝ) • (Y 4 - Y 0) + (2 : ℝ) • (Y 5 - Y 0)) ∧
     0 < Farkas3D.det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0) ∧
     Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 0) ≤ 0) ∧
    ((0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < (1 / 2 : ℝ) + 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 1 + 1 / 2 ∧
     Farkas3D.det3 ((![0, 1, 0] : Fin 3 → ℝ) - ![0, 0, 1])
       (![1 / 2, 1, 1 / 2] - ![0, 0, 1]) (![1 / 2, 1 / 2, 1 / 2] - ![1, 0, 0]) ≤ 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp [Farkas3D.det3_eq]
    · simp [Farkas3D.det3_eq]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact hc2_norm_nonpos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.ResidueLiterals

#print axioms Minimality.ResidueLiterals.hc3_t
#print axioms Minimality.ResidueLiterals.hc3_t_iff
#print axioms Minimality.ResidueLiterals.hc2_norm
#print axioms Minimality.ResidueLiterals.hc2_norm_nonpos
#print axioms Minimality.ResidueLiterals.hg1_norm
#print axioms Minimality.ResidueLiterals.residue_literals_satisfiability
