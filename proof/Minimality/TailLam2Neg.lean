module

public import Minimality.TailLamNeg
public import Minimality.Sym24Transport

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailLam2Neg

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.T24.Sym
  Minimality.TailFlipFacet Minimality.Frame Minimality.TailLamNeg Minimality.RimCell

/-- the permutation of frame coordinates `(1 2)` -/
def sg : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem frameY_pi24 {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    frameY (x ∘ pi24) 1 0 2 6 i = frameY x 1 0 2 6 (pi24 i) ∘ sg := by
  have hE : frameE (x ∘ pi24) 1 0 2 6 = (frameE x 1 0 2 6).submatrix id sg := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp [frameE, sg, pi24, Equiv.swap_apply_def, Function.comp]
  have hdet' : (frameE (x ∘ pi24) 1 0 2 6).det ≠ 0 := by
    rw [hE, Matrix.det_permute']
    simpa [sg] using hdet
  have hu : IsUnit (frameE (x ∘ pi24) 1 0 2 6).det := isUnit_iff_ne_zero.2 hdet'
  have hw : WithLp.ofLp ((x ∘ pi24) i - (x ∘ pi24) 1) = WithLp.ofLp (x (pi24 i) - x 1) := by
    simp [pi24]
  have hY : frameE (x ∘ pi24) 1 0 2 6 *ᵥ (frameY x 1 0 2 6 (pi24 i) ∘ sg)
      = WithLp.ofLp (x (pi24 i) - x 1) := by
    rw [hE]
    have h := Matrix.submatrix_mulVec_equiv (frameE x 1 0 2 6)
      (frameY x 1 0 2 6 (pi24 i) ∘ sg) id sg
    have hs : (frameY x 1 0 2 6 (pi24 i) ∘ sg) ∘ (sg : Equiv.Perm (Fin 3)).symm
        = frameY x 1 0 2 6 (pi24 i) := by
      funext c; simp [sg]
    rw [h, hs, Function.comp_id]
    have hu0 : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hdet
    unfold frameY
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu0, Matrix.one_mulVec]
  show (frameE (x ∘ pi24) 1 0 2 6)⁻¹ *ᵥ WithLp.ofLp ((x ∘ pi24) i - (x ∘ pi24) 1) = _
  rw [hw]
  have h2 : (frameE (x ∘ pi24) 1 0 2 6)⁻¹ *ᵥ (frameE (x ∘ pi24) 1 0 2 6 *ᵥ
      (frameY x 1 0 2 6 (pi24 i) ∘ sg)) = frameY x 1 0 2 6 (pi24 i) ∘ sg := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [hY] at h2
  exact h2

/-- `tail_lam_neg_rupert` in the same conclusion shape. -/
theorem tail_lam_neg_rupert' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hdet : (frameE x 1 0 2 6).det ≠ 0)
    (hLam : LamD (frameY x 1 0 2 6) < 0)
    (hno : ¬ FacetCellF F) :
    HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_frame _ 1 0 2 6 hdet fun E hE _ => tail_lam_neg_rupert F hs ht hx3 hLam hno E hE

end Minimality.TailLam2Neg
