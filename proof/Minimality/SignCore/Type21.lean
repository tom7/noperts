module

public import Minimality.SignCore.Core21
public import Minimality.Type29SAT.Nf

@[expose] public section

/-!
# Type 21: the exception of the core

A solid of type 21 is a prism with the triangles `046` and `523`, with a pyramid of apex `1` on the side `0435`. The core proves the theorem for the
solids with one of the two signs of `[0345]`, the volume that tells on which side of the plane `034` the vertex `5` is. This is enough: the reflection
`(0 4)(3 5)` of the type changes this sign relative to the orientation.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.SignCore

namespace Minimality.H21.SAT
variable {x : Fin 7 → ℝ³}

/-- The bracket `[a b c d]`. -/
noncomputable def bracket (y : Fin 7 → ℝ³) (a b c d : Fin 7) : ℝ := det3 (y a - y b) (y a - y c) (y a - y d)

/-- The reflection of the type. -/
def reflection : Equiv.Perm (Fin 7) := Equiv.swap 0 4 * Equiv.swap 3 5

private theorem bracket_mir (y : Fin 7 → ℝ³) (a b c d : Fin 7) : bracket (fun i => H29.SAT.mir (y i)) a b c d = -bracket y a b c d := by
  simp only [bracket, ← H29.SAT.mir_sub, H29.SAT.mir_det3]

/-- The orientation is the sign of `[2356]`. The reflection changes it, but not `[0345]`. -/
private theorem bracket_reflection (y : Fin 7 → ℝ³) :
    bracket (y ∘ reflection) 0 3 4 5 = bracket y 0 3 4 5 ∧ bracket (y ∘ reflection) 2 3 5 6 = -bracket y 2 3 5 6 := by
  have h : (reflection 0 = 4 ∧ reflection 2 = 2 ∧ reflection 3 = 5) ∧ reflection 4 = 0 ∧ reflection 5 = 3 ∧ reflection 6 = 6 := by decide
  simp only [bracket, Function.comp, h, det3_expand, PiLp.sub_apply]
  constructor <;> ring

private theorem orientation {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) : 0 < bracket x 2 3 5 6 := by
  have h := detNames_sound hS (8 * 2 + 3) (8 * 2 + 5) (8 * 2 + 6) (1, .one)
    (by rw [show detNames faces (8 * 2 + 3) (8 * 2 + 5) (8 * 2 + 6) = [(1, .one)] from rfl]; exact List.mem_singleton_self _)
  have e (a b : Fin 7) := vec_extend (y := x) (N := N) a b
  rw [Named, show vec (extend x) N (8 * 2 + 3) = _ from e 2 3, show vec (extend x) N (8 * 2 + 5) = _ from e 2 5,
    show vec (extend x) N (8 * 2 + 6) = _ from e 2 6] at h
  exact sign_eq_one_iff.1 (h.trans (by simp [Key.val]))

private theorem hasInwardMotion_half (hR : RealizesFaces x (sevenTypeFaces 20)) (h0 : bracket x 2 3 5 6 * bracket x 0 3 4 5 ≤ 0) :
    HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_exceptions (fun {z N} hz hS => ?_) hR
  have h1 : bracket z 2 3 5 6 * bracket z 0 3 4 5 ≤ 0 := by
    rcases hz with rfl | rfl
    · exact h0
    · rwa [bracket_mir, bracket_mir, neg_mul_neg]
  simp only [exceptions, List.forall_mem_singleton]
  intro h
  have h : 0 < bracket z 0 3 4 5 := isPos_iff.1 (h _ List.mem_cons_self)
  exact absurd h1 (mul_pos (orientation hS) h).not_ge

/-- **Type 21: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem type21_hasInwardMotion (x : Fin 7 → ℝ³) (hR : RealizesFaces x (sevenTypeFaces 20)) : HasInwardMotion (univ.image x) := by
  rcases le_total (bracket x 2 3 5 6 * bracket x 0 3 4 5) 0 with h | h
  · exact hasInwardMotion_half hR h
  · have := hasInwardMotion_half (hR.comp reflection (by decide +kernel)) (by rw [(bracket_reflection x).1, (bracket_reflection x).2]; linarith)
    rwa [← image_image, image_univ_of_surjective reflection.surjective] at this

end Minimality.H21.SAT
