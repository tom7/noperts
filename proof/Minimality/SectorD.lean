module

public import Mathlib

@[expose] public section

namespace Minimality.SectorD

open Matrix
open scoped Matrix

/-- Triple product: the determinant with rows u, v, w. -/
theorem det_rows (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det = (u ⨯₃ v) ⬝ᵥ w := by
  rw [Matrix.det_fin_three]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- Columns version. -/
theorem det_cols (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w])ᵀ.det = (u ⨯₃ v) ⬝ᵥ w := by
  rw [Matrix.det_transpose, det_rows]

/-- (1) -/
theorem cross_cross_cross (a b N : Fin 3 → ℝ) :
    (a ⨯₃ N) ⨯₃ (b ⨯₃ N) = (Matrix.of ![a, b, N]).det • N := by
  rw [det_rows]
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- (2), general form: cofactor matrix = transpose of the adjugate. -/
theorem cross_mulVec (G : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (G *ᵥ a) ⨯₃ (G *ᵥ b) = (G.adjugate)ᵀ *ᵥ (a ⨯₃ b) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three] <;> ring

/-- (2), symmetric G. -/
theorem cross_mulVec_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (a b : Fin 3 → ℝ) :
    (G *ᵥ a) ⨯₃ (G *ᵥ b) = G.adjugate *ᵥ (a ⨯₃ b) := by
  have h : G.adjugateᵀ = G.adjugate := by rw [Matrix.adjugate_transpose, hG]
  rw [cross_mulVec, h]

/-- Triple product of Gp, Gq, N (general G). -/
theorem det_G_N (G : Matrix (Fin 3) (Fin 3) ℝ) (p q N : Fin 3 → ℝ) :
    (Matrix.of ![G *ᵥ p, G *ᵥ q, N]).det = N ⬝ᵥ ((G.adjugate)ᵀ *ᵥ (p ⨯₃ q)) := by
  rw [det_rows, cross_mulVec, dotProduct_comm]

/-- (3), SECTOR-D, general G: the determinant of the three rows (or columns)
`(G p) × N`, `(G q) × N`, `w3` is `(w3 · N) * (N · (adj G)ᵀ (p × q))`. -/
theorem sectorD (G : Matrix (Fin 3) (Fin 3) ℝ) (p q N w3 : Fin 3 → ℝ) :
    (Matrix.of ![(G *ᵥ p) ⨯₃ N, (G *ᵥ q) ⨯₃ N, w3]).det
      = (w3 ⬝ᵥ N) * (N ⬝ᵥ ((G.adjugate)ᵀ *ᵥ (p ⨯₃ q))) := by
  rw [det_rows, cross_cross_cross, smul_dotProduct, det_G_N, smul_eq_mul, dotProduct_comm N w3]
  ring

/-- columns version -/
theorem sectorD_cols (G : Matrix (Fin 3) (Fin 3) ℝ) (p q N w3 : Fin 3 → ℝ) :
    (Matrix.of ![(G *ᵥ p) ⨯₃ N, (G *ᵥ q) ⨯₃ N, w3])ᵀ.det
      = (w3 ⬝ᵥ N) * (N ⬝ᵥ ((G.adjugate)ᵀ *ᵥ (p ⨯₃ q))) := by
  rw [Matrix.det_transpose, sectorD]

/-- symmetric form: D = (w3 . N) * (N^T adj(G) (p x q)). -/
theorem sectorD_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (p q N w3 : Fin 3 → ℝ) :
    (Matrix.of ![(G *ᵥ p) ⨯₃ N, (G *ᵥ q) ⨯₃ N, w3]).det
      = (w3 ⬝ᵥ N) * (N ⬝ᵥ (G.adjugate *ᵥ (p ⨯₃ q))) := by
  have h : G.adjugateᵀ = G.adjugate := by rw [Matrix.adjugate_transpose, hG]
  rw [sectorD, h]

/-- w3 = (G y) × M gives w3 . N = (G y) . (M × N) = y . (Gᵀ (M × N)). -/
theorem dot_N (G : Matrix (Fin 3) (Fin 3) ℝ) (y M N : Fin 3 → ℝ) :
    ((G *ᵥ y) ⨯₃ M) ⬝ᵥ N = y ⬝ᵥ (Gᵀ *ᵥ (M ⨯₃ N)) := by
  have : ((G *ᵥ y) ⨯₃ M) ⬝ᵥ N = (G *ᵥ y) ⬝ᵥ (M ⨯₃ N) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  rw [this, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- symmetric: w3 . N = yᵀ G (M × N). -/
theorem dot_N_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (y M N : Fin 3 → ℝ) :
    ((G *ᵥ y) ⨯₃ M) ⬝ᵥ N = y ⬝ᵥ (G *ᵥ (M ⨯₃ N)) := by
  rw [dot_N, hG]

/-- Combined. -/
theorem sectorD_full {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (p q y M N : Fin 3 → ℝ) :
    (Matrix.of ![(G *ᵥ p) ⨯₃ N, (G *ᵥ q) ⨯₃ N, (G *ᵥ y) ⨯₃ M]).det
      = (y ⬝ᵥ (G *ᵥ (M ⨯₃ N))) * (N ⬝ᵥ (G.adjugate *ᵥ (p ⨯₃ q))) := by
  rw [sectorD_symm hG, dot_N_symm hG]

/-- Exact rational check: G = [[2,1,0],[1,3,1],[0,1,1]], p=e1, q=e2, N=(1,2,3),
y=(1,0,2), M=(0,1,1). -/
example :
    (Matrix.of ![(!![2,1,0;1,3,1;0,1,1] *ᵥ ![1,0,0]) ⨯₃ ![1,2,3],
      (!![2,1,0;1,3,1;0,1,1] *ᵥ ![0,1,0]) ⨯₃ ![1,2,3],
      (!![2,1,0;1,3,1;0,1,1] *ᵥ ![1,0,2]) ⨯₃ ![0,1,1]] : Matrix (Fin 3) (Fin 3) ℝ).det
    = ((![1,0,2] : Fin 3 → ℝ) ⬝ᵥ (!![2,1,0;1,3,1;0,1,1] *ᵥ (![0,1,1] ⨯₃ ![1,2,3]))) *
      ((![1,2,3] : Fin 3 → ℝ) ⬝ᵥ ((!![2,1,0;1,3,1;0,1,1] : Matrix (Fin 3) (Fin 3) ℝ).adjugate
        *ᵥ (![1,0,0] ⨯₃ ![0,1,0]))) := by
  simp [Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three,
    Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  norm_num

end Minimality.SectorD
