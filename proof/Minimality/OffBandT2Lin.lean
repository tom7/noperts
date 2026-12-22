module

public import Minimality.OffBandT2Cert

@[expose] public section

/-!
# s599: linear basis cells of the T2 certificate (Cramer multipliers)

A *linear* T2 certificate is a nonnegative row combination whose Gram coefficients satisfy
`m00, m11, m22 ≤ 0` (one `< 0`) and `m01, m02, m12 ≥ 0` (all three Theorem-D pairs on their linear
side).  At a vertex of that cone, `n + 1` rows `cols` are used and `n` coefficients `tight` vanish;
the multipliers are the signed maximal minors (`cofv`), and `cof_sum` (Laplace expansion of a matrix
with a repeated row) gives the vanishing for every shape, with no shape facts.

* `cof_sum` : generic Cramer identity.
* `LinCell`, `linCell_false` : any basis cell contradicts OB1 + PD (rows as in `t2_close`).
* `CellL`, `linCell_of_cellL` : the basis `(D4, M4, L2, L5, P4)`, tight `(m00, m11, m02, m12)`,
  sign `-1` (s599: 128 of the 363 T2 shapes, 17 of the 22 A291 residue shapes).
* `t2_certificate_lin` : `CellA5 ∨ CellA8 ∨ LinCell ∨ CertOK → False`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Lin

open Minimality.OffBandDepths Minimality.OffBandT2Cert

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Signed maximal minor (column `j` deleted) of an `n × (n+1)` array. -/
def cofv {n : ℕ} (e : Fin n → Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (Matrix.of fun i c => e i (j.succAbove c)).det

/-- The tight-coefficient array of a basis: entry `(i, j)` = Gram coefficient `tight i` of row `cols j`. -/
def eC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) :
    Fin n → Fin (n + 1) → ℝ :=
  fun i j => cfG (t2S x (cols j)) (t2R x (cols j)) (tight i)

/-- Cramer multipliers of a basis, times a global sign `σ`. -/
def lamC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ) :
    Fin (n + 1) → ℝ :=
  fun j => σ * cofv (eC x cols tight) j

/-- Gram coefficients of the basis combination. -/
def mC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ) :
    Fin 6 → ℝ :=
  mOf (fun j => t2S x (cols j)) (fun j => t2R x (cols j)) (lamC x cols tight σ)

/-! ### The residue basis `(D4, M4, L2, L5, P4)`, tight `(m00, m11, m02, m12)` -/

end Minimality.OffBandT2Lin
