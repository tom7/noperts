/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.FrameMotionRows

@[expose] public section

/-!
# Axis-Spin & `S1` Blow-Up Identities (Carbon A180) (`AxisSpin`)

Formalizes the four exact algebraic identities from Carbon A180:

1. **Row Identity `(ROW)` (`rimRow_neg_eq_bacCab`, `row_identity`):**
   For `G = Lᵀ * L` (`L.det ≠ 0`), `σ := Lᵀ *ᵥ ω`, `τ := -(L.det) • (L⁻¹ *ᵥ t)`,
   `det3 (L e) (ω × (L x) + t) (L c) = ((c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c) ⬝ᵥ (G *ᵥ x) + (e ×₃ c) ⬝ᵥ τ`.
   This is equivalent to `FrameMotionRows.det3_frame_velocity_eq` at `xv = 0` with `τ_FMR = -τ`
   and BAC-CAB rewriting `σ ×₃ (e ×₃ c) = (c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c`.

2. **Axis-Spin Identity `(ID-AX)` (`id_ax`):**
   For every symmetric `3 × 3` matrix `G` and vectors `n, x : Fin 3 → ℝ`,
   `((G *ᵥ e₀) ×₃ n) ⬝ᵥ (G *ᵥ x) = -(n ⬝ᵥ (G.adjugate *ᵥ (e₀ ×₃ x)))`.

3. **Identity 1 of `Lemma S1-Corner-05` (`s1_corner05_id1`):**
   With `c = ![a5 - 1, b5, c5]`, `norm2 = b5^2 + c5^2 ≠ 0`, `z_p(G) = x_p ⬝ᵥ (G *ᵥ c)`, and
   `σ(G) = -G 0 0 • e₀ + (((a5 - 1) * G 0 0 + z2 - z5) / norm2) • ![0, b5, c5] + k • ![0, -c5, b5]`,
   we have `c ⬝ᵥ σ(G) = z2 - z5`.

4. **PD Leading-Order Decoupling (`det_e1e1T_add`, `det_e1e1T_add_smul`):**
   For symmetric `M` with `M 0 0 = 0`,
   `(e₀e₀ᵀ + M).det = (M 1 1 * M 2 2 - M 1 2 ^ 2) - (M 0 1 ^ 2 * M 2 2 - 2 * M 0 1 * M 0 2 * M 1 2 + M 0 2 ^ 2 * M 1 1)`,
   and under `M = ε • M_hat` (`M_hat 0 0 = 0`),
   `(e₀e₀ᵀ + ε • M_hat).det = ε ^ 2 * (M_hat 1 1 * M_hat 2 2 - M_hat 1 2 ^ 2) - ε ^ 3 * (...)`.

5. **Satisfiability (`example`):**
   Concrete non-trivial rational examples verifying `(2)` and `(3)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.AxisSpin

open scoped RealInnerProductSpace Matrix
open Matrix Minimality Minimality.Split Minimality.FrameMotionRows

def e0 : Fin 3 → ℝ := ![1, 0, 0]

/-! ### 1. `(ROW)`: Equivalence with `FrameMotionRows.det3_frame_velocity_eq` -/

/-- For any symmetric `G` (`∀ a b, G b a = G a b`), `rimRow G σ (-τ) x (cross3 e c)` equals
`((c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c) ⬝ᵥ (G *ᵥ x) + cross3 e c ⬝ᵥ τ` (BAC-CAB). -/
theorem rimRow_neg_eq_bacCab {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (σ τ x e c : Fin 3 → ℝ) :
    rimRow (fun a b => G a b) σ (-τ) x (cross3 e c) =
      ((c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c) ⬝ᵥ (G *ᵥ x) + cross3 e c ⬝ᵥ τ := by
  have h10 : G 1 0 = G 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 1) 2
  simp only [rimRow, cross3, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h10, h20, h21]
  ring

/-- **Identity `(ROW)` (Carbon A180):**
For `G = Lᵀ * L` (`L.det ≠ 0`), `σ := Lᵀ *ᵥ ω`, and `τ := -(L.det) • (L⁻¹ *ᵥ t)`,
`det3 (L e) (ω × (L x) + t) (L c) = ((c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c) ⬝ᵥ (G *ᵥ x) + (e ×₃ c) ⬝ᵥ τ`.
Obtained directly from `FrameMotionRows.det3_frame_velocity_eq` at `xv = 0` with
`τ_FMR = -τ` and `rimRow_neg_eq_bacCab`. -/
theorem row_identity {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L.det ≠ 0)
    (ω t x e c : Fin 3 → ℝ) :
    let G : Matrix (Fin 3) (Fin 3) ℝ := Lᵀ * L
    let σ : Fin 3 → ℝ := Lᵀ *ᵥ ω
    let τ : Fin 3 → ℝ := -(L.det) • (L⁻¹ *ᵥ t)
    Split.det3 (RimCell.emb L e) (cross (WithLp.toLp 2 ω) (RimCell.emb L x) + WithLp.toLp 2 t)
        (RimCell.emb L c) =
      ((c ⬝ᵥ σ) • e - (e ⬝ᵥ σ) • c) ⬝ᵥ (G *ᵥ x) + cross3 e c ⬝ᵥ τ := by
  intro G σ τ
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.2 hL
  have hω : WithLp.toLp 2 (L⁻¹ᵀ *ᵥ σ) = WithLp.toLp 2 ω := by
    congr 1
    dsimp only [σ]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hunit,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hτ : L.det⁻¹ • WithLp.toLp 2 (L *ᵥ (-τ)) - cross (WithLp.toLp 2 (L⁻¹ᵀ *ᵥ σ)) 0 =
      WithLp.toLp 2 t := by
    have hc0 : cross (WithLp.toLp 2 (L⁻¹ᵀ *ᵥ σ)) (0 : ℝ³) = 0 := by
      ext i; fin_cases i <;> simp [cross]
    rw [hc0, sub_zero]
    ext i
    have hmul : L *ᵥ (-τ) = L.det • t := by
      have : -τ = L.det • (L⁻¹ *ᵥ t) := by simp [τ]
      rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hmul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
  have hzero : (0 : ℝ³) + RimCell.emb L x = RimCell.emb L x := zero_add _
  have hdet := det3_frame_velocity_eq hL 0 σ (-τ) x e c
  dsimp only at hdet
  rw [hτ, hω, hzero] at hdet
  rw [hdet]
  have hGs : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  exact rimRow_neg_eq_bacCab hGs σ τ x e c

/-! ### 2. `(ID-AX)`: Exact Quadratic Identity for Pure Needle-Axis Spin -/

/-- **Identity `(ID-AX)` (Carbon A180):**
For every symmetric `3 × 3` matrix `G` (`Gᵀ = G`) and vectors `n, x : Fin 3 → ℝ`,
`((G *ᵥ e₀) ×₃ n) ⬝ᵥ (G *ᵥ x) = -(n ⬝ᵥ (G.adjugate *ᵥ (e₀ ×₃ x)))`. -/
theorem id_ax {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (n x : Fin 3 → ℝ) :
    cross3 (G *ᵥ e0) n ⬝ᵥ (G *ᵥ x) = -(n ⬝ᵥ (G.adjugate *ᵥ cross3 e0 x)) := by
  have h10 : G 1 0 = G 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG 1) 2
  simp only [e0, cross3, dotProduct, Matrix.mulVec, Matrix.adjugate_fin_three,
    Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [h10, h20, h21]
  ring

/-! ### 3. Identity 1 of `Lemma S1-Corner-05` -/

/-- **Identity 1 of `Lemma S1-Corner-05` (Carbon A180):**
With `c = x5 - x0 = ![a5 - 1, b5, c5]` in Frame `Y`, `c_perp = ![0, b5, c5]`,
`norm2 = b5 ^ 2 + c5 ^ 2 ≠ 0`, `z_p(G) = x_p ⬝ᵥ (G *ᵥ c)`, and
`σ(G) = -(G 0 0) • e0 + (((a5 - 1) * G 0 0 + z2 - z5) / norm2) • ![0, b5, c5] + k • ![0, -c5, b5]`,
we have `c ⬝ᵥ σ(G) = z2 - z5` for every `G` (and in particular every symmetric `G`). -/
theorem s1_corner05_id1 (G : Matrix (Fin 3) (Fin 3) ℝ) (a5 b5 c5 k : ℝ)
    (hnorm : b5 ^ 2 + c5 ^ 2 ≠ 0) :
    let x2 : Fin 3 → ℝ := ![0, 1, 0]
    let x5 : Fin 3 → ℝ := ![a5, b5, c5]
    let c : Fin 3 → ℝ := ![a5 - 1, b5, c5]
    let norm2 : ℝ := b5 ^ 2 + c5 ^ 2
    let z2 : ℝ := x2 ⬝ᵥ (G *ᵥ c)
    let z5 : ℝ := x5 ⬝ᵥ (G *ᵥ c)
    let σ : Fin 3 → ℝ :=
      -(G 0 0) • e0 + (((a5 - 1) * G 0 0 + z2 - z5) / norm2) • ![0, b5, c5] + k • ![0, -c5, b5]
    c ⬝ᵥ σ = z2 - z5 := by
  intro x2 x5 c norm2 z2 z5 σ
  simp only [σ, c, e0, norm2, dotProduct, Fin.sum_univ_three,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hnorm]
  ring

/-! ### 4. PD Leading-Order Decoupling -/

/-- Matrix `e₀ e₀ᵀ` with `(0, 0)` entry `1` and all other entries `0`. -/
def e0e0T : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- **PD leading-order decoupling (unscaled):**
For any symmetric `3 × 3` matrix `M` (`Mᵀ = M`) with `M 0 0 = 0`,
`(e0e0T + M).det = (M 1 1 * M 2 2 - M 1 2 ^ 2) - (M 0 1 ^ 2 * M 2 2 - 2 * M 0 1 * M 0 2 * M 1 2 + M 0 2 ^ 2 * M 1 1)`. -/
theorem det_e1e1T_add {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M) (hM00 : M 0 0 = 0) :
    (e0e0T + M).det =
      (M 1 1 * M 2 2 - M 1 2 ^ 2) -
        (M 0 1 ^ 2 * M 2 2 - 2 * M 0 1 * M 0 2 * M 1 2 + M 0 2 ^ 2 * M 1 1) := by
  have h10 : M 1 0 = M 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM 0) 1
  have h20 : M 2 0 = M 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM 0) 2
  have h21 : M 2 1 = M 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM 1) 2
  simp only [Matrix.det_fin_three, Matrix.add_apply, e0e0T, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hM00, h10, h20, h21]
  ring

/-- **PD leading-order decoupling (`ε`-rescaled):**
For symmetric `M_hat` with `M_hat 0 0 = 0` and scalar `ε : ℝ`,
`(e0e0T + ε • M_hat).det = ε ^ 2 * (M_hat 1 1 * M_hat 2 2 - M_hat 1 2 ^ 2) - ε ^ 3 * (M_hat 0 1 ^ 2 * M_hat 2 2 - 2 * M_hat 0 1 * M_hat 0 2 * M_hat 1 2 + M_hat 0 2 ^ 2 * M_hat 1 1)`. -/
theorem det_e1e1T_add_smul {M_hat : Matrix (Fin 3) (Fin 3) ℝ} (hM : M_hatᵀ = M_hat)
    (hM00 : M_hat 0 0 = 0) (ε : ℝ) :
    (e0e0T + ε • M_hat).det =
      ε ^ 2 * (M_hat 1 1 * M_hat 2 2 - M_hat 1 2 ^ 2) -
        ε ^ 3 * (M_hat 0 1 ^ 2 * M_hat 2 2 - 2 * M_hat 0 1 * M_hat 0 2 * M_hat 1 2 +
          M_hat 0 2 ^ 2 * M_hat 1 1) := by
  have hMs : (ε • M_hat)ᵀ = ε • M_hat := by
    rw [Matrix.transpose_smul, hM]
  have hM00s : (ε • M_hat) 0 0 = 0 := by simp [hM00]
  rw [det_e1e1T_add hMs hM00s]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 5. Concrete Satisfiability Checks -/

/-- Satisfiability of `(2) id_ax` and `(3) s1_corner05_id1` on explicit non-trivial rational data. -/
example :
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -1/4, -1/8], ![-1/4, 2, -1/2], ![-1/8, -1/2, 3]]
    let n : Fin 3 → ℝ := ![2, -3, 5]
    let x : Fin 3 → ℝ := ![7, 11, 13]
    let a5 : ℝ := 1 + 1 / 100
    let b5 : ℝ := 3 / 5
    let c5 : ℝ := 1 / 10
    let k : ℝ := 7 / 2
    let x2 : Fin 3 → ℝ := ![0, 1, 0]
    let x5 : Fin 3 → ℝ := ![a5, b5, c5]
    let c : Fin 3 → ℝ := ![a5 - 1, b5, c5]
    let norm2 : ℝ := b5 ^ 2 + c5 ^ 2
    let z2 : ℝ := x2 ⬝ᵥ (G *ᵥ c)
    let z5 : ℝ := x5 ⬝ᵥ (G *ᵥ c)
    let σ : Fin 3 → ℝ :=
      -(G 0 0) • e0 + (((a5 - 1) * G 0 0 + z2 - z5) / norm2) • ![0, b5, c5] + k • ![0, -c5, b5]
    (cross3 (G *ᵥ e0) n ⬝ᵥ (G *ᵥ x) = -(n ⬝ᵥ (G.adjugate *ᵥ cross3 e0 x))) ∧
    (b5 ^ 2 + c5 ^ 2 ≠ 0 ∧ c ⬝ᵥ σ = z2 - z5) := by
  intro G n x a5 b5 c5 k x2 x5 c norm2 z2 z5 σ
  have hG : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  have hnorm : b5 ^ 2 + c5 ^ 2 ≠ 0 := by norm_num [b5, c5]
  refine ⟨id_ax hG n x, hnorm, s1_corner05_id1 G a5 b5 c5 k hnorm⟩

end Minimality.AxisSpin

#print axioms Minimality.AxisSpin.rimRow_neg_eq_bacCab
#print axioms Minimality.AxisSpin.row_identity
#print axioms Minimality.AxisSpin.id_ax
#print axioms Minimality.AxisSpin.s1_corner05_id1
#print axioms Minimality.AxisSpin.det_e1e1T_add
#print axioms Minimality.AxisSpin.det_e1e1T_add_smul
