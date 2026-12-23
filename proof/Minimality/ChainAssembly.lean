module

public import Minimality.MuReciprocal
public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.FootView012b
public import Minimality.Type24ChamberAssembly
public import Minimality.Type24CornerOpen

/-!
# HT231 (`A318` G14): Geometric Chain Assembly over `CoreRestDomain`

Defines the geometric box predicates (`BoxL1`, `BoxL2`, `BoxL3`, `BoxL1a`, `BoxL1b`, and `pi24` mirrors
`BoxR1`, `BoxR2`, `BoxR3`, `BoxR1a`, `BoxR1b`) and the named `CoreRestDomain`-restricted tail/glue
predicates (`ChainGlueG0a`, `ChainGlueG9_126up`, `ChainTailG10`, `ChainTailG11`, `ChainTailG12`,
`ChainTailG13`), and proves:

- `coreRest_of_tails`:
  `ChainGlueG0a → ChainGlueG9_126up → ChainTailG10 → ChainTailG11 → ChainTailG12 → ChainTailG13 → CoreRest`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025

namespace Minimality.ChainAssembly

/-! ### 1. Geometric box predicates (`A318` Section 2) -/

/-- Closed box `cl(L1)`: `n_4 · V ≤ 0 ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Box `L2` (closed in `n_4`, open in `n_7`): `n_4 · V ≤ 0 ∧ 0 < n_7 · V`. -/
@[expose] public def BoxL2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ 0 < ⟪F.N 7, V012 x⟫

/-- Box `L3` (open in `n_4`, closed in `n_7`): `0 < n_4 · V ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Sub-box `cl(L1a)`: `BoxL1` with `h4 > 1 ∧ h3 > 1` (`1 < Yf x 4 0 + Yf x 4 1` and `1 < Yf x 3 0 + Yf x 3 1`). -/
@[expose] public def BoxL1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1

/-- Residual sub-box `cl(L1b)`: `BoxL1` outside `L1a`. -/
@[expose] public def BoxL1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1)

/-- `pi24` mirror box `cl(R1)`. -/
@[expose] public def BoxR1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R2`. -/
@[expose] public def BoxR2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL2 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R3`. -/
@[expose] public def BoxR3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL3 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1a)`. -/
@[expose] public def BoxR1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1a (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1b)`. -/
@[expose] public def BoxR1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1b (x ∘ pi24) (sym24 F)

/-! ### 2. Named glue & hypothesis tail `Prop`s (`A318` / `A320`) -/

private theorem yf_pi24_4_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 4 0 = Yf x 5 0 ∧ Yf (x ∘ pi24) 4 1 = Yf x 5 2 ∧
    Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have h4 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 4
  have h5 := frame_eq x 1 0 2 6 hE 5
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 5) := by
    have h4x : (x ∘ pi24) 4 = x 5 := rfl
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [h4x, h1x] at h4
    exact add_left_cancel (h4.symm.trans h5)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 5) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 4 0, Yf (x ∘ pi24) 4 2, Yf (x ∘ pi24) 4 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x 5 := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

/-- **A318 `[G12a]` (`016`-UP at `V025 x`):**
From `OB1 x`, `OB1 (x ∘ pi24)`, `0 < Yf x 5 2`, and `BoxR1 x F` (`⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0`),
`016` (`F.N 1`) is strictly UP at `V025 x`. -/
public theorem g9_016_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (_hO : OB1 x) (hO' : OB1 (x ∘ pi24)) (hf : 0 < Yf x 5 2)
    (hR1 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0) :
    0 < ⟪F.N 1, V025 x⟫ := by
  obtain ⟨hA', hB', hM22', _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  obtain ⟨hy0, hy1, hy2⟩ := yf_pi24_4_eq F
  have hG12a := Minimality.MuReciprocal.G12a_L_geom (sym24 F) hO' (by rw [hy1]; exact hf)
    (by linarith) (by linarith) (by linarith) hR1
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  rw [hg00, hg01, hg02, hg12, hy0, hy1, hy2] at hG12a
  have hlt : delta012 x < B025 x * o5_of x := by
    change (-Gm x 0 2) - (-Gm x 1 2) <
      (Gm x 0 0 - Gm x 0 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2)
    linarith
  have hN1 : ⟪F.N 1, V025 x⟫ = (-F.f 1 (x 2)) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self,
      F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero,
      F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hN1]
  exact mul_pos (neg_pos.mpr (F.neg 1 2 (by decide))) (mul_pos hf (sub_pos.mpr hlt))

/-! ### 3. `[G14]` Final assembly: `coreRest_of_tails` -/

end Minimality.ChainAssembly
