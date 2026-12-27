module

public import Minimality.GenQuad
public import Minimality.TailR0Cells
public import Minimality.HeadMirrorMid
public import Minimality.Type24Kenobi
public import Minimality.TailK2Close
public import Minimality.L8T3

namespace Minimality.FootView012

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.TailK2Close Minimality.MidAssembly
open Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame

/-! ### 1. A307 normalized `V012`, `λ_012`, `μ_012`, and heights `h012` -/

/-- `A = g11 - g01` in `frameGram`. -/
public noncomputable def A012 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1

/-- `B = g00 - g01` in `frameGram`. -/
public noncomputable def B012 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 1

/-- `M22 = g00 * g11 - g01^2`. -/
public noncomputable def M22_012 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2

/-- `μ = (A * (-g02) + B * (-g12)) / M22`. -/
public noncomputable def mu012 (x : Fin 7 → ℝ³) : ℝ :=
  (A012 x * (-Gm x 0 2) + B012 x * (-Gm x 1 2)) / M22_012 x

/-- Unfolding `M22_012` (for other modules: the def is not exposed). -/
public theorem M22_012_eq (x : Fin 7 → ℝ³) : M22_012 x = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
  unfold M22_012; rfl

/-- Unfolding `mu012` (for other modules: the def is not exposed). -/
public theorem mu012_eq (x : Fin 7 → ℝ³) : mu012 x =
    ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  unfold mu012 A012 B012 M22_012; rfl

/-- `V012 = A • (x 0 - x 1) + B • (x 2 - x 1)` in `ℝ³`. -/
public noncomputable def V012 (x : Fin 7 → ℝ³) : ℝ³ :=
  A012 x • (x 0 - x 1) + B012 x • (x 2 - x 1)

/-- Normalized height `h_i = ⟪x i - x 1, V012 x⟫ / M22_012 x`. -/
public noncomputable def h012 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  ⟪x i - x 1, V012 x⟫ / M22_012 x

/-- Exact height formula `h_i = (Y_i 0 + Y_i 1) - Y_i 2 * μ` when `M22 ≠ 0` and `frameE` is invertible. -/
public theorem h012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : M22_012 x ≠ 0) (i : Fin 7) :
    h012 x i = (Yf x i 0 + Yf x i 1) - Yf x i 2 * mu012 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact Minimality.Frame.frame_eq x 1 0 2 6 hE i
  have hV : V012 x = emb (frameE x 1 0 2 6) ![A012 x, B012 x, 0] := by
    rw [V012, emb_frameE_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, Minimality.CoverOB1.frameGram, Matrix.mul_apply, Fin.sum_univ_three,
      frameE, PiLp.inner_apply]
    ring
  rw [h012, hi, hV, inner_emb, hG]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  rw [hs01, hs02, hs12]
  unfold mu012 A012 B012 M22_012 at *
  field_simp [hM]
  ring

/-! ### 2. All 15 cycles through `0-2` avoiding `1` and their `S0xCycUD` certificates -/

-- Key S0xCycUD rim certificates for the 9 length-5/6 patterns (masks 1, 3, 7, 12, 13, 17, 19, 21, 28)

-- Sample length-4 S0xCycUD certificates (masks 5, 4, 23, 25)

/-- Unfolding `V012`. -/
public theorem V012_eq (x : Fin 7 → ℝ³) :
    V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) := by
  unfold V012 A012 B012; rfl

/-- Unfolding `h012`. -/
public theorem h012_eq_def (x : Fin 7 → ℝ³) (i : Fin 7) : h012 x i = ⟪x i - x 1, V012 x⟫ / M22_012 x := by
  unfold h012; rfl

end Minimality.FootView012
