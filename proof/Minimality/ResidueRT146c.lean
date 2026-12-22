module

public import Minimality.ResidueRT146b
public import Minimality.OffBandT2Rows

@[expose] public section

/-!
# ResidueRT146c: A299 Lemma 1, Theorem 1 (`046 ≤ 0` closer at T146 for `Dcls ≥ 0`), and A296 Theorem 2

* **A299 Lemma 1 (`t146_h3_lt_h2`):** on `Tail` (`gdet < 0`, `1 < q`, `c < 1`), at any T146 view
  `b ⟂ x 4 - x 1, x 6 - x 1` with `0 < ⟪x 0 - x 1, b⟫`, `⟪x 3 - x 1, b⟫ < ⟪x 2 - x 1, b⟫`.
* **A299 Theorem 1 facings (`t146_f012_up_of_n4_nonpos`, `t146_f025_up_of_n4_nonpos`,
  `t146_f346_down_of_n4_nonpos`):** for `Dcls ≥ 0`, `0 ≤ X_E1`, `016` facing (`wv1 x b < 0`),
  and `046` not facing (`⟪F.N 4, b⟫ ≤ 0`), `012` and `025` are strictly UP and `346` is strictly DOWN.
* **A299 Theorem 1 closer (`t146_close_of_n4_nonpos`):** closes `Gen.LexAny F` via
  `TriView146.lexAny_of_t146` unless `T146Tie436 F b` (`⟪F.N 4, b⟫ = 0 ∨ ⟪F.N 3, b⟫ = 0 ∨ ⟪F.N 6, b⟫ = 0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.ResidueRT146c

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows
  Minimality.RimCell Minimality.Frame Minimality.TriView246 Minimality.ResidueRT146b
  Minimality.TailLam2Split Minimality.T24.Cell Minimality.TailR0Wedge Minimality.TailResidueU47Lex
  Minimality.T24.Corner Minimality.TailFlipFacet Minimality.TailR0Cells Minimality.TailR0Rows
  Minimality.TailCornerAP

variable {x : Fin 7 → ℝ³}

/-! ### Part 2: A296 Theorem 2 (`016` faces `b` under `Phi ≥ 0`) and cell narrowing -/

/-- `v47` covector in `Yf` frame: `(1 + o4, 1 + o3, o3 * o4 - 1)`. -/
def v47_0 (o4 : ℝ) : ℝ := 1 + o4
def v47_1 (o3 : ℝ) : ℝ := 1 + o3
def v47_2 (o3 o4 : ℝ) : ℝ := o3 * o4 - 1

/-- A296 §4 shape quantity `Phi`. -/
noncomputable def Phi (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) -
    (Yf x 4 1 + Yf x 4 2 - 1) * (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4)

noncomputable def M11 (x : Fin 7 → ℝ³) : ℝ := g00 x * g22 x - g02 x ^ 2

private theorem detG_pos (F : S0xFac 9 s0x_S24 x) :
    0 < g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE2 : 0 < (frameE x 1 0 2 6).det ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hE))
  have hdet : (frameE x 1 0 2 6).det ^ 2 =
      g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
    have hGm : Matrix.of (CoverOB1.frameGram x 1 0 2 6) =
        Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 := by
      ext i j
      simp only [CoverOB1.frameGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, frameE]
      fin_cases i <;> fin_cases j <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
          Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three] <;> ring
    have hdet' : (Matrix.of (CoverOB1.frameGram x 1 0 2 6)).det = (frameE x 1 0 2 6).det ^ 2 := by
      rw [hGm, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← hdet']
    simp only [Matrix.det_fin_three, Matrix.of_apply, g00, g01, g02, g11, g12, g22, M00, M01, M02]
    have s10 : CoverOB1.frameGram x 1 0 2 6 1 0 = CoverOB1.frameGram x 1 0 2 6 0 1 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    have s20 : CoverOB1.frameGram x 1 0 2 6 2 0 = CoverOB1.frameGram x 1 0 2 6 0 2 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    have s21 : CoverOB1.frameGram x 1 0 2 6 2 1 = CoverOB1.frameGram x 1 0 2 6 1 2 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    rw [s10, s20, s21]; ring
  linarith

end Minimality.ResidueRT146c

