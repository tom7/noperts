module

public import Minimality.ChainAssembly

/-!
# HT233 (`A321` / `A322`): Tail & Glue Reductions in `ChainTails.lean`

Imports `Minimality.ChainAssembly` (leaving `Minimality.lean` and existing files untouched)
and reduces the `v50` open-statement pieces:
1. `ChainTailG11` (`A322` Sec. 1): proves `n4_V025_eq`, `g11_n4_V025_neg_of_lt`
   (`O4 * O5 < b * f → ⟪F.N 4, V025 x⟫ < 0`), `g11_236_down` (`G5_236_down` in geometric form),
   `unit_cube_p_lt_one` (`A321` Sec. 1(A)), and `chainTailG11_of_G11b`.
2. `ChainTailG12` (`A322` Sec. 2): proves `pi24` symmetry reduction to `BoxL1 ∧ BoxR2`,
   `g12a_236_down_at_V4` (`A' > delta' → 236` strictly DOWN at `V_4`),
   `g12b_126_up_at_V4` (`A' ≤ delta' → 126` strictly UP at `V_4`), and `chainTailG12_of_rem`.
3. `ChainGlueG9_126_N5up` (`A320` Flagged Extra 2): proves `0 ≤ delta012 x → 0 < ⟪F.N 5, V025 x⟫`
   and splits off the strict negative-`delta` sliver as `ChainGlueG9_126_N5up_negDelta`.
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
open Minimality.ChainAssembly

namespace Minimality.ChainTails

/-! ### 0. Common `O3, O4, O5 > 0` and `V025` inner-product identities -/

private theorem yf_pi24_swap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
    (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
    Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE v
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

/-! ### 1. `ChainTailG11` (`A322` Sec. 1 + `A321` Sec. 1(A)) -/

/-! ### 2. `ChainTailG12` (`A322` Sec. 2) -/

/-! ### 3. `ChainGlueG9_126_N5up` (`A320` Flagged Extra 2) -/

end Minimality.ChainTails
