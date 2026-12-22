module

public import Minimality.G13Tie

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Q: A366 Section 1, `q > 1` on `BoxR3 /\ LC012Fail(mirror)` (and `r > 1`, C2, C3)

Pure real lemmas first (`hX_pos`, `id_q`, `r_gt_one_pure`, `h3_lt_one_pure`), then frame forms.
Everything is proved at the point `y` (the mirror side of A366); `q_gt_one_of_boxR3_fail` is `y = x ∘ pi24`.
-/

namespace Minimality.G13Q

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie

/-! ### Pure real lemmas -/

/-! ### Frame forms -/

theorem hfr_of_core {x : Fin 7 → ℝ³} {s t : ℝ}
    (hch : Chamber24 x s t) : Yf x 5 2 ≤ Yf x 3 2 := by
  have := hch.noCell.1.2.2.2.2.1
  have hq := hch.cham.qc
  simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
  simp only [Yf]; linarith

/-- Mirror coordinates (copy of the private `ChainTails.yf_pi24_swapQ`). -/
theorem yf_pi24_swapQ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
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

end Minimality.G13Q
