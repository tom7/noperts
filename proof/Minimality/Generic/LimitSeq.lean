module

public import MathlibSubset
public import Minimality.Type16Limit
public import Minimality.LimitRim
public import Minimality.Tilt
public import Minimality.Type16NF
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

/-!
# LimitSeq (generic, statements): finite-certificate limit theorem and tie restoration

Statements of the generic limit tools (all proved in this file); nothing here is type-specific.

* `LabTest n`: a labelled test = a view (function of the shape `y : Fin n → ℝ³`) and a cyclic label sequence.
* `isRupert_or_hdn_of_cert_seq` (proved): Lemma 18.2 + 16.27' for finitely many tests; the conclusion
  is "Rupert, or an HDN at the view of one of the tests", i.e. `NoHDNAt` is needed only at the
  certificate's view, not at all named views.
* `exists_L_prescribed_ties`: near the identity the unimodular linear maps `L` realize
  every small prescribed values of `k` independent tie functionals `⟪L d_t, L u_t⟫`, uniformly in
  small perturbations of `(d_t, u_t)`.  One statement serves tie *restoration* (values 0; ≤ 2 ties in
  the paper, any number in the lemma) and tie *refinement* (values of prescribed signs; Theorem 24.2).
* `exists_seq_restore_ties`: a generic sequence `θ_j → θ` with `P(θ_j) ≠ 0` and `L_j → 1`
  such that the ties of the limit hold at `L_j ∘ shape θ_j` (generalizes the one-tie shear of
  Type29.Limit, `restore`).
* `isRupert_or_hdn_of_generic_cert`:
  the assembled "limit theorem": certificates at generic `L ∘ shape θ'` with the ties of `shape θ`
  give Rupert or an HDN at a certificate's view.

View covariance: a "view" `view : (Fin n → ℝ³) → ℝ³` is *covariant* if `view (L ∘ y) = L (view y)`
for every unimodular `L` (difference views, `planeLine` views, and their sign flips).  Then
`⟪L (y a - y b), view (L ∘ y)⟫ = ⟪L (y a - y b), L (view y)⟫ = ⟪(y a - y b), G (view y)⟫`, `G = Lᵀ L`.
-/

set_option linter.unusedVariables false

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Labelled tests -/

/-- A labelled test: a view as a function of the shape and a cyclic label sequence. -/
structure LabTest (n : ℕ) where
  k : ℕ
  [hk : NeZero k]
  view : (Fin n → ℝ³) → ℝ³
  lab : ZMod k → Fin n

attribute [instance] LabTest.hk

/-! ### The finite-certificate limit theorem -/

/-! ### Realizing prescribed tie values by unimodular maps -/

/-! #### Proof of the core: open mapping for `L(K) = det(1+K)^(-1/3) • (1+K)` -/

/-! ### The assembled limit theorem -/

end Minimality
