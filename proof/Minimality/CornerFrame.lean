module

public import Minimality.Type24SAT.K24.CornerOB1
public import Mathlib
public import Minimality.CornerEQCert
public import Minimality.PivotOB1

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality.RimCell

namespace Minimality.Frame

/-- A reflection preserves `IsRupert` (point reflection = scaling by `-1`). -/
theorem isRupert_neg (V : Finset ℝ³) (h : IsRupert (V.image Neg.neg)) : IsRupert V := by
  have := Noperts.Pipeline.isRupert_image_smul (-1) (by norm_num) _ h
  rwa [Finset.image_image, show ((fun x : ℝ³ => (-1 : ℝ) • x) ∘ Neg.neg) = id by
    funext x; simp, Finset.image_id] at this

variable {n : ℕ}

/-- The corner frame at vertex `v` with edge vectors to `p q r` as columns. -/
noncomputable def frameE (x : Fin n → ℝ³) (v p q r : Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i c => (x (![p, q, r] c) - x v) i

/-- Frame coordinates of the vertex `i`. -/
noncomputable def frameY (x : Fin n → ℝ³) (v p q r : Fin n) (i : Fin n) : Fin 3 → ℝ :=
  (frameE x v p q r)⁻¹ *ᵥ (WithLp.ofLp (x i - x v))

theorem frame_eq (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) (i : Fin n) :
    x i = x v + emb (frameE x v p q r) (frameY x v p q r i) := by
  have hu : IsUnit (frameE x v p q r).det := isUnit_iff_ne_zero.2 hE
  have : emb (frameE x v p q r) (frameY x v p q r i) = x i - x v := by
    unfold emb frameY
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [this]; abel

theorem frame_gram (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) :
    ((frameE x v p q r)ᵀ * frameE x v p q r) a b =
      ⟪x (![p, q, r] a) - x v, x (![p, q, r] b) - x v⟫ := by
  simp [Matrix.mul_apply, frameE, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem frame_det (x : Fin n → ℝ³) (v p q r : Fin n) :
    (frameE x v p q r).det = Minimality.Split.det3 (x p - x v) (x q - x v) (x r - x v) := by
  simp only [Matrix.det_fin_three, frameE, Minimality.Split.det3]
  simp
  ring

theorem frame_image (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) :
    (univ.image x) = ((univ.image (frameY x v p q r)).image (emb (frameE x v p q r))).image
      (fun z => x v + z) := by
  rw [Finset.image_image, Finset.image_image]
  exact (Finset.image_congr fun i _ => frame_eq x v p q r hE i)

/-- **Frame reduction.**  A solid with a nondegenerate corner frame is Rupert as soon as every positively
oriented frame map `E'` with the same Gram matrix makes the frame-coordinate polytope Rupert (a negative
orientation is handled by the reflection `x ↦ -x`, which replaces `E` by `-E`). -/
theorem isRupert_of_frame (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (h : ∀ E' : Matrix (Fin 3) (Fin 3) ℝ, 0 < E'.det →
      E'ᵀ * E' = (frameE x v p q r)ᵀ * frameE x v p q r →
      IsRupert ((univ.image (frameY x v p q r)).image (emb E'))) :
    IsRupert (univ.image x) := by
  rcases lt_or_gt_of_ne hE with hneg | hpos
  · have hd : 0 < (-(frameE x v p q r)).det := by
      rw [Matrix.det_neg]; norm_num; linarith
    have h1 := h _ hd (by simp)
    have h2 := Noperts.Pipeline.isRupert_image_add (-x v) _ h1
    refine isRupert_neg _ ?_
    convert h2 using 1
    simp only [Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    have e := frame_eq x v p q r hE i
    have : emb (-(frameE x v p q r)) (frameY x v p q r i) = -emb (frameE x v p q r) (frameY x v p q r i) := by
      unfold emb; rw [Matrix.neg_mulVec]; rfl
    simp only [Function.comp, this]
    rw [e]; abel
  · have h2 := Noperts.Pipeline.isRupert_image_add (x v) _ (h _ hpos rfl)
    rwa [← frame_image x v p q r hE] at h2

/-- Corner `OB1` gives nonpositive off-diagonal Gram entries of the frame at vertex `1` of type 24. -/
theorem ob1_frame_offdiag {x : Fin 7 → ℝ³} (hO : Minimality.H24K.SAT.OB1 x) :
    ∀ a b, a ≠ b → ((frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6) a b ≤ 0 := by
  obtain ⟨h02, h06, h26⟩ := hO
  intro a b hab
  rw [frame_gram]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact h02 | exact h06 | exact h26 | (rw [real_inner_comm]; exact h02) |
      (rw [real_inner_comm]; exact h06) | (rw [real_inner_comm]; exact h26)

end Minimality.Frame
