module

public import Minimality.O38Pencil

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.B17Bridge
open Minimality.O38Pencil

namespace Minimality.O38SubC

variable {x : Fin 7 → ℝ³}

/-! ## linear algebra in `ℝ³` -/

/-- three pairwise orthogonal nonzero vectors give an orthogonal expansion of the inner product. -/
theorem orth3_inner (e w n m q : ℝ³) (he : e ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (hew : ⟪e, w⟫ = 0) (hen : ⟪e, n⟫ = 0) (hwn : ⟪w, n⟫ = 0) :
    ⟪m, q⟫ = ⟪m, e⟫ * ⟪q, e⟫ / ⟪e, e⟫ + ⟪m, w⟫ * ⟪q, w⟫ / ⟪w, w⟫ + ⟪m, n⟫ * ⟪q, n⟫ / ⟪n, n⟫ := by
  have ne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have nn : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn
  let v : Fin 3 → ℝ³ := ![‖e‖⁻¹ • e, ‖w‖⁻¹ • w, ‖n‖⁻¹ • n]
  have hn1 : ∀ z : ℝ³, z ≠ 0 → ⟪‖z‖⁻¹ • z, ‖z‖⁻¹ • z⟫ = 1 := fun z hz => by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [v] using hn1 e he
    · simp [v, real_inner_smul_left, real_inner_smul_right, hew]
    · simp [v, real_inner_smul_left, real_inner_smul_right, hen]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm e w, hew]
    · simpa [v] using hn1 w hw
    · simp [v, real_inner_smul_left, real_inner_smul_right, hwn]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm e n, hen]
    · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm w n, hwn]
    · simpa [v] using hn1 n hn
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let bs : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hb : ∀ i, bs i = v i := fun i => by simp [bs]
  have h := bs.sum_inner_mul_inner m q
  rw [← h]
  simp only [Fin.sum_univ_three, hb, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm e q, real_inner_comm w q, real_inner_comm n q]
  field_simp

end Minimality.O38SubC
