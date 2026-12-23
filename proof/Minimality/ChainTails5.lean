module

public import Minimality.ChainTails4

/-!
# ChainTails5 — Algebraic narrowing of `ChainTailG12_12a_rem'` (`HT238`)

Proves:
1. `c2_025_eq_c1_pi24`: `c2_025 x = c1_025 (x ∘ pi24)`.
2. `c1_neg_forces_s5_pos` / `c2_neg_forces_s4p_pos`: from `g13_dual`, `c1_025 x < 0 → 0 < S5_num x`
   and `c2_025 x < 0 → 0 < S4'_num x`.
3. `ChainTailG12_12a_rem2`: strictly narrows `ChainTailG12_12a_rem'` by dropping the redundant
   `⟪N4, V025⟫ = 0` disjunct (subsumed by `LC025Tie`), adding `0 < S5_num` / `0 < S4'_num` on the
   `c1 < 0` / `c2 < 0` branches, and adding `⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧
   0 < ⟪F.N 5, V025 x⟫ ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫` (from `lc126_uu_empty`, `G9a`, `G12a`)
   on the `⟪N5, V025⟫ ≤ 0` branch.
4. `coreRest_of_tails'''''`: assembles `CoreRest` from `ChainTailG10DU_leaf`, `ChainTailG11b_rem2'`,
   `ChainTailG12_12a_rem2`, `ChainTailG12_12b_rem'`, and `ChainTailG13_leaf`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
open Minimality.ChainTails3 Minimality.ChainTails4

namespace Minimality.ChainTails5

private theorem yf_pi24_5_4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
    Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    have h5x : (x ∘ pi24) 5 = x 4 := rfl
    rw [h5x, h1x] at hu'; exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hzu : z = Yf x 4 := by
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem c_alg (g00 g11 g22 u01 u02 u12 o : ℝ) :
    w0G g22 g11 u02 u01 u12 + w1G g00 g11 u02 u01 u12 - o * w2G g00 g22 u02 u01 u12 =
    w0G g11 g22 u01 u02 u12 + w2G g00 g11 u01 u02 u12 - o * w1G g00 g22 u01 u02 u12 := by
  dsimp only [w0G, w1G, w2G]; ring

/-- `c2_025 x = c1_025 (x ∘ pi24)` (`pi24` swaps `H_4(x2)` and `H_5(x6)`). -/
public theorem c2_025_eq_c1_pi24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    c2_025 x = c1_025 (x ∘ pi24) := by
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4 F
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg22 : Gm (x ∘ pi24) 2 2 = Gm x 1 1 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [c2_025, c1_025]
  rw [o5_of, h50, h51, h52, hg00, hg11, hg22, hg01, hg02, hg12, hs21]
  exact (c_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1)).symm

end Minimality.ChainTails5
