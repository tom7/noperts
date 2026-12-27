module

public import Mathlib.LinearAlgebra.AffineSpace.Dimension
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
This file states the main theorem using only Mathlib imports,
following the conventions proposed on Zulip here:
https://leanprover.zulipchat.com/#narrow/channel/219941-Machine-Learning-for-Theorem-Proving/topic/Discussion.3A.20AI-written.20mathematical.20proofs/near/556956066

See also the Formal Conjectures version of the theorem statement:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/Rupert.lean
-/

@[expose] public section

/- Definitions used in the main theorem statements. -/

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E" k => EuclideanSpace ℝ (Fin k)

/-- Projects a vector from 3-space to 2-space by dropping the third coordinate. -/
def proj_xy {k : Type} (v : EuclideanSpace k (Fin 3)) : EuclideanSpace k (Fin 2) :=
  !₂[v 0, v 1]

/-- The Rupert Property for a convex polyhedron given as a finite set of vertices. -/
def IsRupert (vertices : Finset ℝ³) : Prop :=
   ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
   ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
   ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
   let hull := convexHull ℝ vertices
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ hull }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

/-- A *nopert*: a finite set of points that do not all lie in one plane (so
their convex hull is a genuine solid) and whose convex hull is not Rupert. -/
def IsNopert (V : Finset ℝ³) : Prop :=
  ¬ Coplanar ℝ (V : Set ℝ³) ∧ ¬ IsRupert V

namespace NopertND

/-- Drop the last coordinate, projecting ℝⁿ to ℝⁿ⁻¹. -/
def proj {n : ℕ} : (E n) →ₗ[ℝ] (E (n - 1)) where
  toFun v := WithLp.toLp 2 fun i => v (i.castLE (Nat.sub_le n 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Rupert property for the convex hull of `V ⊆ ℝⁿ`, whose shadows are in
ℝⁿ⁻¹. For `n = 3` this is the shape of `IsRupert` in `MainTheorem.lean`.
(For `n ≤ 1` the shadows are in ℝ⁰, so the property holds trivially.) -/
def IsRupertND {n : ℕ} (V : Finset (E n)) : Prop :=
  ∃ inner ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
  ∃ offset : E (n - 1),
  ∃ outer ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
    {x | ∃ p ∈ convexHull ℝ (V : Set (E n)),
        offset + proj (inner.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E n)),
        proj (outer.toEuclideanLin p) = x}

/-- An N-dimensional nopert (sometimes "nypert" for "not-hyper-rupert"
    when 4+ dimensional) is a convex polytope which is a proper
    N-dimensional solid, and is not N-dimensional Rupert. --/
def IsNopertND {n : ℕ} (V : Finset (E n)) : Prop :=
   affineSpan ℝ (V : Set (E n)) = ⊤ ∧ ¬IsRupertND V

end NopertND

/- Main theorems proved in this repository. -/

/-- There exists a nontrivial convex polyhedron with seven vertices
that does not have the Rupert property. -/
def ExistsNonRupertPolyhedronSizeSeven : Prop :=
  ∃ vs : Finset ℝ³,
    vs.card ≤ 7 ∧
    (interior (convexHull ℝ vs : Set ℝ³)).Nonempty ∧
    ¬IsRupert vs

/-- There does not exist a nontrivial convex polyhedron with fewer
than seven vertices that does not have the Rupert Property. -/
def NotExistsNonRupertPolyhedronBelowSizeSeven : Prop :=
  ¬∃ vs : Finset ℝ³,
    vs.card < 7 ∧
    (interior (convexHull ℝ vs : Set ℝ³)).Nonempty ∧
    ¬IsRupert vs

/-- Seven vertices is the smallest Nopert. -/
def MinimalNopert : Prop :=
  ExistsNonRupertPolyhedronSizeSeven ∧
  NotExistsNonRupertPolyhedronBelowSizeSeven

/-- Every 7-vertex nopert is simplicial (all triangular faces). -/
def AnySevenVertexNopertIsSimplicial : Prop :=
   ∀ vs : Finset ℝ³,
     vs.card ≤ 7 →
     (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
     ¬ IsRupert vs →
     ∀ face : Set ℝ³,
       IsExtreme ℝ (convexHull ℝ (vs : Set ℝ³)) face ∧ (affineSpan ℝ face).finDim = 2 ∧ Convex ℝ face →
       (face.extremePoints ℝ).ncard = 3

/-- The n-dimensional generalization of nopert (nypert)
    exists for n >= 3. -/
def NypertsIn3DPlus : Prop :=
    ∀ n : ℕ,
    3 ≤ n → ∃ V : Finset (E n), NopertND.IsNopertND V 

/-- And for n >= 5, there exists an n-dimensional nypert with
    n + 1 vertices. --/
def ExistsNypertSimplex : Prop :=
    ∀ n : ℕ,
    5 ≤ n →
    ∃ V : Finset (E n), V.card = n + 1 ∧ NopertND.IsNopertND V

end
