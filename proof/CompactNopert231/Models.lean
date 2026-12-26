module

public import Compact.Fivefold
public import Nopert231.SolidModel

@[expose] public section

/-!
# Nopert #231 and the checker

A `C5Model` has 20 vertices: four seeds, and their images under the rotations around the `z`-axis by multiples of 72 degrees. It is a nopert, if its root boxes are covered.
-/

namespace CompactNopert231

open Compact Noperts Noperts.Pipeline Nopert231 Real
open scoped Matrix

local notation "φ" => golden
local notation "τ" => tan36

theorem axisTurn_eq : axisTurn = fivefoldRotation 1 := by
  have hpos := axisTurn_pos
  have hτ := tan36_pos
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : φ = (1 + √5) / 2 := rfl
  have hc : cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination h5 / 8
  have ec : (1 - τ ^ 2) / (1 + τ ^ 2) = cos (2 * π / 5) := by
    rw [hc, div_eq_iff hpos.ne', tan36_sq, hφ]
    linear_combination h5 / 2
  have es : 2 * τ / (1 + τ ^ 2) = sin (2 * π / 5) := by
    have h0 : 0 < sin (2 * π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    refine (pow_left_inj₀ (by positivity) h0.le two_ne_zero).mp ?_
    rw [Real.sin_sq, ← ec]
    field_simp
    ring
  rw [axisTurn, axisTurn_qsq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fivefoldRotation, Rz_mat, turnMat, ← ec, ← es] <;> field_simp

/-- The coordinates of the vertices. -/
noncomputable def coords (P : C5Model) (j : Fin 20) : Fin 3 → ℝ := (P.vertex j).ofLp

theorem verts_coords (P : C5Model) : Compact.verts (coords P) = P.verts := rfl

theorem coords_eq (P : C5Model) (i : Fin 20) : coords P i = fivefoldRotation (orbitIndex i) *ᵥ (P.seed (seedIndex i)).ofLp := by
  rw [← symmetryMatrix_eq_fivefoldRotation]; rfl

/-- The rotation by 72 degrees maps vertices to vertices. -/
theorem turn_coords (P : C5Model) (j : Fin 20) : ∃ j', axisTurn *ᵥ coords P j = coords P j' := by
  refine ⟨vertexIndex (1 + orbitIndex j) (seedIndex j), ?_⟩
  rw [coords_eq, coords_eq, Matrix.mulVec_mulVec, axisTurn_eq, fivefoldRotation_mul, orbitIndex_vertexIndex, seedIndex_vertexIndex]

theorem coords_close (P : C5Model) (j : Fin 20) (i : Fin 3) : |coords P j i - rationalVertices j i| ≤ 6 / 10 ^ 16 := by
  have h := (PiLp.norm_apply_le (P.vertex j - toR3 (Pipeline.rationalVertex j)) i).trans (P.vertex_close_model j)
  rw [modelErrorQ_value] at h
  push_cast at h
  exact h

/-- **A `C5Model` is a nopert**, if its root boxes are covered in all view charts. -/
theorem isNopert_of_covered (P : C5Model) (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => coords P j ∘ shift i) (.c5 i) [] c root) : IsNopert P.verts := by
  have h1 := abs_le.mp (coords_close P 1 0)
  have h0 := abs_le.mp (coords_close P 0 2)
  have h3 := abs_le.mp (coords_close P 3 2)
  simp only [rationalVertices, Matrix.cons_val] at h0 h1 h3
  push_cast at h0 h1 h3
  rw [← verts_coords]
  refine isNopert_of_covered_c5 (turn_coords P) (j := 1) (j₁ := 0) (j₂ := 3) (fun h => ?_) (fun h => ?_) H
  · rw [h] at h1; norm_num at h1
  · rw [h] at h0; linarith [h0.1, h3.2]

end CompactNopert231

end
