module

public import Minimality.Type29.Hole
public import Minimality.Type29.Single
public import Minimality.RimOrder
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Algebra.Affine
public import Basic
public import Minimality.GenericAffineFeas

@[expose] public section

/-! Residual metric bounds on the complementary type 29 shape regions. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

export Minimality.GenericAffineFeas (PositiveAffineInterval positiveAffineInterval_iff StrictAffinePlane
  strictAffinePlane_iff affine_pos_of_weak_lower)

variable {x : Fin 7 → ℝ³}

private theorem sigma_V (N : NF29 x) : N.sigma.V = -N.V := by
  unfold NF29.V
  change N.h2 * (1 - N.b0 - N.a0) - N.h0 * (1 - N.b2 - N.a2) = _
  ring

end Minimality.H29
