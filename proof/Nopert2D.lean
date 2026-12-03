module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct
public import MainTheorem
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Finset

/-- Projects a 2D vector onto the line at angle `θ`. -/
noncomputable def proj_angle (θ : ℝ) (v : ℝ²) : ℝ :=
  v 0 * Real.cos θ - v 1 * Real.sin θ

/-- The Rupert Property for a convex polygon given as a finite set of
    vertices. -/
noncomputable def IsRupert2D (vertices : Finset ℝ²) : Prop :=
   ∃ (θ_inner dy θ_outer : ℝ),
   let hull := convexHull ℝ vertices
   let inner_shadow := { dy + proj_angle θ_inner p | p ∈ hull }
   let outer_shadow := { proj_angle θ_outer p | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

def IsNopert2D (V : Finset ℝ²) : Prop :=
  ¬ Collinear ℝ (V : Set ℝ²) ∧ ¬ IsRupert2D V

def No2DNoperts : Prop := ¬ ∃ vs : Finset ℝ², IsNopert2D vs
