module

public import Minimality.Type29.RimCert12
public import Minimality.Type29.Exchange

/-!
# Type 29: rim certificates with extra rows, and the exchange of 3 and 4

`RimCertL12` (Type29/RimCert12.lean) is a nonnegative combination of the failure rows of the twelve quadrilateral rims.  `RimCertE` adds finitely many further rows `z_i ≤ z_j` at given views, each with a
nonnegative multiplier; `rim_certE_false` closes every solid on which these rows are known to hold.

`exchange` (Type29/Exchange.lean) gives such rows, in two cases, at the view along the edge 34: either `z5 ≤ z6` and `z5 ≤ z0`, or `z6 ≤ z5` and `z0 ≤ z2` (depths at `Y N (-1) 0 1`).  `RimCertX` asks for a
certificate in each case.  The metric does not occur in it.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.RimCerts12

namespace Minimality.H29.RimCertsX

/-- A row `z_i ≤ z_j` at the view `Y N (v 0) (v 1) (v 2)`: the pair `(i, j)` and the coefficients `v`. -/
abbrev Row := (Fin 7 × Fin 7) × (Fin 3 → ℝ)

/-- The total coefficient `j` of the twelve rims and of the extra rows `E` with multipliers `μ`. -/
def rimSumE (a b h c e k s t : ℝ) (V : Fin 12 → Fin 4 → Fin 3 → ℝ) {n : ℕ} (E : Fin n → Row) (μ : Fin n → ℝ) (j : Fin 6) : ℝ :=
  rimSum12 a b h c e k s t V j + ∑ r, μ r * rimRowC a b h c e k s t (E r).1 (E r).2 j

/-- **The certificate with extra rows.** -/
def RimCertE (a b h c e k s t : ℝ) {n : ℕ} (E : Fin n → Row) : Prop :=
  ∃ (V : Fin 12 → Fin 4 → Fin 3 → ℝ) (I : Fin 12 → Fin 3 → ℝ) (μ : Fin n → ℝ),
    (∀ m i, ConeW (rimSgn12 m) a b h c e k s t (V m i)) ∧
    (∀ m, ConeS (rimSgn12 m) a b h c e k s t (I m) ∨ ∀ i, V m i = 0) ∧ (∀ r, 0 ≤ μ r) ∧
    0 ≤ rimSumE a b h c e k s t V E μ 0 ∧ 0 ≤ rimSumE a b h c e k s t V E μ 1 ∧ 0 ≤ rimSumE a b h c e k s t V E μ 2 ∧
    (0 < rimSumE a b h c e k s t V E μ 0 ∨ 0 < rimSumE a b h c e k s t V E μ 1 ∨ 0 < rimSumE a b h c e k s t V E μ 2) ∧
    rimSumE a b h c e k s t V E μ 3 ≤ 0 ∧ rimSumE a b h c e k s t V E μ 4 ≤ 0 ∧ rimSumE a b h c e k s t V E μ 5 ≤ 0

variable {x : Fin 7 → ℝ³}

/-! ### The two cases of the exchange lemma -/

/-- The view along the edge 34. -/
def v34 : Fin 3 → ℝ := ![-1, 0, 1]

end Minimality.H29.RimCertsX
