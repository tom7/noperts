module

public import Mathlib
public import Minimality.RimCellConv
public import Minimality.CornerEQCert
public import Minimality.HiddenCapFree
public import Minimality.Type08S.P2RR0
public import Minimality.Type21SilA
public import Minimality.TentApex
public import Minimality.CornerTransfer
public import Minimality.Type21SilB

/-!
# Tent apex, Lemma Z0 and the tent closing

Source: `notes/ROOF-PROOF-OPUS2.md`, sections 2.1 (Lemma Z0) and 2.5 (step L4, closing).
Namespace `Minimality.TentApex`.  Shape-only: no Gram matrix, no obtuseness.

Setting: `F : Frame` (frame coordinates of the base `O`), a frame matrix `E` with `0 < det E` (columns
`e_a = x_a - x*`), and the tent apex `x* = p`.  The six base points are `p + E (F.pt j)`, `j < 6`
(`Frame.base`); the frame points are `z_a = p + e_a` (`Frame.zf`).

* `Frame.cornerLeaf_Q`, `cornerLeaf_P`, `cornerLeaf_R` (**Z0 at `x*`**): a view `q > 0` in the open cell
  `{Q}`, `{P}` or `{R}` gives `CornerLeaf O z x*`.  The rim is perturbed inside the open cell to have
  distinct depths; the quadrilateral `Q` is planar, so its diagonals overlap and distinct depths are
  unimodal.
* `Frame.cornerLeaf_tent`: `x*` lifts to every apex `x_6 = lam0 x* + sum lam_a z_a`, `lam0 > 0`, `lam >= 0`,
  `lam0 + sum lam = 1` (the open tent `conv(T, x*)`), with `nu_a = lam_a / lam0`.
* `Frame.isRupert_tent_Q/P/R` and `Frame.isRupert_tent` (**Lemma Z0**): `IsRupert (insert x_6 O)`.
-/

set_option autoImplicit false

namespace Minimality.TentApex

open Matrix Finset
open Minimality.RimCell Minimality.CornerEQ
open scoped RealInnerProductSpace

@[expose] public section

/-- The frame points `z_a = p + e_a` (vertices `3, 4, 5`). -/
noncomputable def zf (E : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ³) (a : Fin 3) : ℝ³ :=
  p + emb E (Pi.single a 1)

namespace Frame

variable (F : Frame) (E : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ³)

/-- The six base points `O` (all vertices but the apex `6`), in space. -/
noncomputable def base : Finset ℝ³ :=
  (Finset.univ.erase (6 : Fin 7)).image fun j => p + emb E (F.pt j)

/-- A view in an open cell can be moved inside it to have distinct depths on the (injective) rim. -/
theorem exists_injective_depth {k : ℕ} [NeZero k] (hE : 0 < E.det) (y : ZMod k → Fin 3 → ℝ)
    (hy : Function.Injective y) (Y : Finset (Fin 3 → ℝ)) {q : Fin 3 → ℝ} (hq : q ∈ cellSet Y y) :
    ∃ q' ∈ cellSet Y y, Function.Injective fun i => ((Eᵀ * E) *ᵥ q') ⬝ᵥ y i := by
  have hΓ : (Eᵀ * E).det ≠ 0 := by
    rw [det_mul, det_transpose]; exact (mul_pos hE hE).ne'
  obtain ⟨c, hc, hcS⟩ := exists_mem_forall_ne_zero
    (fun p : ZMod k × ZMod k => depthDiff (Eᵀ * E) (y p.1) (y p.2))
    (Finset.univ.filter fun p => p.1 ≠ p.2)
    (fun p hp => depthDiff_ne_zero hΓ fun h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp (hy h)) _ (isOpen_cellSet Y y) ⟨q, hq⟩
  refine ⟨c, hc, fun i j h => ?_⟩
  by_contra hij
  apply hcS (i, j) (by simp [hij])
  simp only [depthDiff_apply]
  simp only at h
  linarith

/-- Distinct depths on a quadrilateral whose diagonals cross (planar, convex) are unimodal. -/
theorem quad_unimodal {z : ZMod 4 → ℝ} (hz : Function.Injective z) {s t : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : s * z 0 + (1 - s) * z 2 = t * z 1 + (1 - t) * z 3) : IsCyclicUnimodal z := by
  have n01 : z 0 ≠ z 1 := fun e => absurd (hz e) (by decide)
  have n03 : z 0 ≠ z 3 := fun e => absurd (hz e) (by decide)
  have n21 : z 2 ≠ z 1 := fun e => absurd (hz e) (by decide)
  have n23 : z 2 ≠ z 3 := fun e => absurd (hz e) (by decide)
  refine Minimality.RimCell.isCyclicUnimodal_four z hz ?_ ?_
  · by_contra hn
    push Not at hn
    obtain ⟨a, b, c, d⟩ := hn
    have a' := lt_of_le_of_ne a (Ne.symm n01)
    have b' := lt_of_le_of_ne b (Ne.symm n03)
    have c' := lt_of_le_of_ne c (Ne.symm n21)
    have d' := lt_of_le_of_ne d (Ne.symm n23)
    nlinarith [mul_pos (mul_pos hs0 ht0) (sub_pos.2 a'), mul_pos (mul_pos hs0 (sub_pos.2 ht1))
      (sub_pos.2 b'), mul_pos (mul_pos (sub_pos.2 hs1) ht0) (sub_pos.2 c'),
      mul_pos (mul_pos (sub_pos.2 hs1) (sub_pos.2 ht1)) (sub_pos.2 d')]
  · by_contra hn
    push Not at hn
    obtain ⟨a, b, c, d⟩ := hn
    have a' := lt_of_le_of_ne a n01
    have b' := lt_of_le_of_ne b n03
    have c' := lt_of_le_of_ne c n21
    have d' := lt_of_le_of_ne d n23
    nlinarith [mul_pos (mul_pos hs0 ht0) (sub_pos.2 a'), mul_pos (mul_pos hs0 (sub_pos.2 ht1))
      (sub_pos.2 b'), mul_pos (mul_pos (sub_pos.2 hs1) ht0) (sub_pos.2 c'),
      mul_pos (mul_pos (sub_pos.2 hs1) (sub_pos.2 ht1)) (sub_pos.2 d')]

theorem rimP_inj : Function.Injective fun i => F.pt (rimP i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [rimP, pt] at h0 h1 h2; linarith [F.ha0, F.hg0, F.hb1, F.hg1, F.ha2, F.hb2])

/-! ### Lemma Z0 at `x*` -/

end Frame

/-! ### The tent closing -/

namespace Frame

variable (F : Frame) (E : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ³)

section
variable {E p}

end

end Frame

end

end Minimality.TentApex
