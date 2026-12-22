module

public import Minimality.CornerSnap
public import Minimality.RimCellClosed

/-!
# Obtuse Farkas lemma (OBF) and the corner closed-cell leaf

For a corner frame `e_a, e_b, e_c` with non-positive pairwise inner products (the obtuse cone `OB`
of Gram matrices), a family of depth-difference rows `⟨G, sym(W_i D_iᵀ)⟩ ≥ 0` is infeasible as soon
as a nonnegative combination plus a finite sum `Σ_j u_j u_jᵀ` of rank-1 terms with some
`view u_j ≠ 0` has non-positive diagonal and non-negative off-diagonal (`obtuse_farkas`).  Only
`view u_j ≠ 0` for one `j` is used, not positive definiteness of the whole Gram matrix.  `isRupert_corner_cell` composes it with `isRupert_of_closedCell`.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality
namespace CornerSnap

/-- Frame coordinate difference of two vertices (the `W` of a depth row). -/
def Corner.xdiff {ι : Type*} (C : Corner ι) (v w : ι) : Fin 3 → ℝ :=
  ![C.Xa v - C.Xa w, C.Xb v - C.Xb w, C.Xc v - C.Xc w]

end CornerSnap

namespace CornerSnap
open Minimality.H21

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- The four rows `z p − z q ≥ 0` of a `RobUni` failure pattern `(B; b₁ < b₂ < b₃)`
(`z (B+b₁), z (B+b₃) ≤ z B, z (B+b₂)`), as pairs of cycle positions. -/
def patternPairs {k : ℕ} (B : ZMod k) (b₁ b₂ b₃ : ℕ) : Fin 4 → ZMod k × ZMod k :=
  ![(B, B + b₁), (B + b₂, B + b₁), (B, B + b₃), (B + b₂, B + b₃)]

end CornerSnap
end Minimality
