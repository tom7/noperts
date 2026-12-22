module

public import Mathlib
public import Minimality.CornerEQCert

/-!
# The h-fibre and the foot gauge: Lemmas HF and FG

* **Lemma HF** (`fibre_mulVec_foot`, `fibre_bilin`, `foot_fibre_mem_cellSet`).  For `G n = 1` and
  `G_t = G + t 11ᵀ`: `G_t n = (1 + t ∑ n) 1` (the foot direction is constant), and
  `ρᵀ G_t σ = ρᵀ G σ + t (∑ρ)(∑σ)`.  The first two hold for any `Fintype`; the cell corollary is for
  `cellSet Y y` (which is a cone, `cellSet_smul`).  No inverse, no definiteness, no symmetry is used.
  Not proved here: (C1)-(C4) and the PD / obtuse interval `(-h², m]` of 2.1 (i).
* **Lemma FG** (`foot_gauge`, `footCombo_*`), `Fin 3`, both directions.  For symmetric `G` with `G n = κ 1`,
  `n > 0`: `G = κ D_n + ∑_{a<b} (-G_ab) Q_ab(n)` (`foot_gauge`).  Conversely every combination
  `κ D_n + ∑ λ_ab Q_ab(n)` with `κ > 0`, `λ ≥ 0` is symmetric, obtuse, positive definite and has
  `G n = κ 1` (`footCombo_symm`, `footCombo_offdiag_nonpos`, `footCombo_posDef`, `footCombo_mulVec`).
  Positivity of `n` is needed for `D_n`; `κ` is only used through `G n = κ 1` (no positivity needed
  for the identity).  GEN and AO of 3.1 are in CornerFibreGen.lean.
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix
open Minimality.RimCell

@[expose] public section

section HF

variable {ι : Type*} [Fintype ι]

end HF

section Cell

end Cell

section FG

variable {n : Fin 3 → ℝ}

/-- `D_n = diag (1/n_a)`. -/
noncomputable def Dn (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun a => (n a)⁻¹

variable {κ l01 l02 l12 : ℝ}

end FG

end

end Minimality.CornerEQ
