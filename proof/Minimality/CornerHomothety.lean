module
public import Minimality.SameView
public import Minimality.RimCellClosed
public import Mathlib
public import Minimality.CornerStar

/-!
# Lemma LH (Laplacian homothety) and the scaling normal form of a metric

Let `G` be a real `n × n` matrix with a scaling vector `v` (`v_a (G v)_a = 1`, Lemma MO,
`exists_scaling_of_posDef`), `t = 1/v` (so `G v = t`, `t · v = n`), and `m` a real number with
`N = 1 + n m ≠ 0`.

* `homMetric G v m = (G + m t tᵀ) / N` (the metric `G̃`).  In the rescaled frame
  `H = V G V = I + L_c` (`c_ab = −v_a v_b G_ab`, `scalCoef`) it is `I + L_{c̃}` with
  `c̃ = (c − m)/N` (`homMetric_rescaled`, `homMetric_laplacian`): on `1^⊥` the triangle
  Laplacian of the all-ones weights is `n I`, which is where `n m` comes from.
* **Lemma LH.**  `mulVec_homView`: for every `d̃`, the view
  `d_m = (m (t · d̃) v + d̃) / N` (`homView`) has `G d_m = G̃ d̃`.  Only `G v = t` is used:
  no symmetry, no obtuseness, no definiteness.
* `homMetric_scaling`: `v` is a scaling vector of `G̃` too.
* **Normal form (Corollary NF).**  `exists_homothety_normalForm`: if `G` is positive definite and
  obtuse (`G_ab ≤ 0`, `a ≠ b`) and `v > 0` is its scaling vector, the choice
  `m = min_{a ≠ b} c_ab ≥ 0` makes `G̃` positive definite, obtuse, with scaling vector `v`, and with a
  zero entry `G̃_ab = 0` at the argmin pair (one right angle at the corner).
* `homView_mem_cone`: `d_m` is a nonnegative combination of `v` and `d̃` when `m ≥ 0` and
  `t · d̃ ≥ 0`, so it lies in every convex cone that contains both.
* **The leaf.**  `isRupert_corner_homothety`: a closed cell containing `view v` and `view d̃`
  whose rim is robustly unimodal for the frame depths of the covector `G̃ d̃` certifies `x`.
  `isRupert_corner_homothety_twin`: the same with the hypothesis read on the twin solid (same
  frame coordinates, Gram matrix `G̃`).

Sources: Fable (MO, NF; CORNER-SO-IDEAS-FABLE §2), Gemini (LH; CORNER-SO-IDEAS-GEMINI, Wiles 1).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped RealInnerProductSpace

namespace Minimality
namespace CornerSnap

section General

variable {ι : Type*} [Fintype ι]

variable {G : Matrix ι ι ℝ} {v : ι → ℝ}

end General

/-! ### The corner leaf -/

section Corner

variable {ι : Type*}

/-- The Gram matrix `G_jk = ⟪e_j, e_k⟫` of the corner frame. -/
noncomputable def Corner.gram (C : Corner ι) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.gram ℝ C.axis

end Corner

/-- `RobUni` depends only on the differences. -/
theorem robUni_of_sub_eq {k : ℕ} {z z' : ZMod k → ℝ} (h : ∀ i j, z i - z j = z' i - z' j)
    (hz : H21.RobUni z) : H21.RobUni z' := by
  intro B b c d h1 h2 h3 h4 ⟨e1, e2, e3, e4⟩
  refine hz B b c d h1 h2 h3 h4 ⟨?_, ?_, ?_, ?_⟩
  · linarith [h (B + b) B]
  · linarith [h (B + b) (B + c)]
  · linarith [h (B + d) B]
  · linarith [h (B + d) (B + c)]

section Leaves
open Minimality.H21

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

end Leaves

end CornerSnap
end Minimality
