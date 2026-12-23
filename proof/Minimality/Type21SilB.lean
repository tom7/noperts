module

public import Minimality.Type21SilA

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality
namespace H21

/-- The facet data along a cycle `c` (indices into the points `x`) at the view `u₀`:
edge `i` is `c i → c (i+1)`, lying in the facets `fA i` (faces up) and `fB i` (faces down). -/
structure SilData {n : ℕ} (k : ℕ) (x : Fin n → ℝ³) (c : ZMod k → Fin n) (u₀ : ℝ³) where
  A : ZMod k → ℝ³
  B : ZMod k → ℝ³
  fA : ZMod k → ℝ³ → ℝ
  fB : ZMod k → ℝ³ → ℝ
  hA : ∀ i y z, fA i y - fA i z = ⟪A i, y - z⟫
  hB : ∀ i y z, fB i y - fB i z = ⟪B i, y - z⟫
  zA0 : ∀ i, fA i (x (c i)) = 0
  zA1 : ∀ i, fA i (x (c (i + 1))) = 0
  zB0 : ∀ i, fB i (x (c i)) = 0
  zB1 : ∀ i, fB i (x (c (i + 1))) = 0
  nA : ∀ i m, fA i (x m) ≤ 0
  nB : ∀ i m, fB i (x m) ≤ 0
  strict : ∀ i m, m ≠ c i → m ≠ c (i + 1) → fA i (x m) < 0 ∨ fB i (x m) < 0
  up : ∀ i, 0 < ⟪A i, u₀⟫
  dn : ∀ i, ⟪B i, u₀⟫ < 0

end H21
end Minimality
