module

public import MathlibSubset
public import Minimality.CornerFrame
public import Minimality.PivotSpinOB1
public import Minimality.Type24HoleStatement
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.MonoCorner
public import Minimality.Q4Lex

/-!
# The Gram matrix of a corner frame

`frameGram x v p q r` has the inner products of the edges from `v` to `p`, `q`, `r`; it is positive definite if they are independent.
-/

set_option autoImplicit false

namespace Minimality.CoverOB1

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace
open Minimality.RimCell Minimality.Frame Minimality.CornerEQ

variable {n : ℕ}

/-- the Gram matrix of the corner frame `(x p - x v, x q - x v, x r - x v)` -/
noncomputable def frameGram (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) : ℝ :=
  ⟪x (![p, q, r] a) - x v, x (![p, q, r] b) - x v⟫

theorem frameGram_eq (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) :
    frameGram x v p q r a b = ((frameE x v p q r)ᵀ * frameE x v p q r) a b :=
  (frame_gram x v p q r a b).symm

theorem frameGram_symm (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) :
    frameGram x v p q r a b = frameGram x v p q r b a := real_inner_comm _ _

private theorem quad_eq (E : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    ∑ a, ∑ b, r a * (Eᵀ * E) a b * r b = ((Eᵀ * E) *ᵥ r) ⬝ᵥ r := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- a nondegenerate frame has a positive definite Gram matrix -/
theorem frameGram_quad (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < ∑ a, ∑ b, w a * frameGram x v p q r a b * w b := by
  simp only [frameGram_eq]
  rw [quad_eq]
  rcases lt_or_gt_of_ne hE with hneg | hpos
  · have hd : 0 < (-(frameE x v p q r)).det := by
      rw [Matrix.det_neg]; norm_num; linarith
    have := gram_pos _ hd hw
    simpa using this
  · exact gram_pos _ hpos hw

end

end Minimality.CoverOB1
