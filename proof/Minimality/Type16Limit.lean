module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Minimality.Type16NF

@[expose] public section

/-!
# Type 16 outside the HDN set and codimension 2 (`FEWER-FACES-PROOFS.md` §18.6 step 2, §19.8)

Every type-16 shape `K` is a limit of shapes `K_n` off the affine special positions of the cover
(the sign conditions `Gen`, `R1`, `R2`; all polynomials in the seven normal-form parameters),
with the same ties as `K` at the named views.  The cover (`NF16.cert_nf`) gives each `K_n` a
certificate `Cert16` (a rim certificate at a named view); a subsequence carries one labelled
certificate, and the limit lemma (`isRupert_of_tendsto_rimCert`) makes `K` Rupert unless the
limit view has a horizontal double normal.

* `nfShape`, `ineq16`, `NF16.ofParams`: normal-form shapes from parameters.
* `genPoly16`: the product of the sign conditions of the route (`Gen`, its `σ`-image, `R1`,
  `R2`), a nonzero polynomial (`genPoly16_ne_zero`); `exists_seq_eval_ne_zero_fin`: the shapes off
  its zero set are dense (`MvPolynomial.funext_set` on small boxes).
* `restore`: a unimodular shear `y ↦ y + s ⟪e, y⟫ b` (`e ⊥ b`) that restores one tie.
* `TieInst16`, `SameTie16`, `OneTie16`: ties at the named views; **at most one tie** (counting
  the tie of `s, t` along `ij` and the tie of `i, j` along `st` as one) is the codimension-2
  condition.
* **`isRupert_type16_limit`**: a type-16 shape with at most one tie at its named views and no
  horizontal double normal at them is Rupert.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Shapes from parameters -/

/-! ### The sign conditions of the route as one polynomial -/

/-! ### A shear that restores one tie -/

/-! ### Named views in the limit -/

/-! ### Ties at named views (generic over the vertex-line index type) -/

theorem inner_coords (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-! ### Ties at the named views of type 16 -/

/-! ### The limit certificate -/

end Minimality

end
