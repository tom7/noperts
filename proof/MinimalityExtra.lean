module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct
public import MainTheorem
public import Rupert.LocallyRupert
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.MetricSpace.Similarity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MinimalityExtra.Statements.Basics
public import MinimalityExtra.Statements.FreeViews
public import MinimalityExtra.Statements.Metrics
public import MinimalityExtra.Statements.Combinatorics
public import MinimalityExtra.Statements.Outlines
public import MinimalityExtra.Statements.Faces
public import MinimalityExtra.Statements.Passages
public import MinimalityExtra.Statements.Sections
public import MinimalityExtra.Statements.Solids
public import MinimalityExtra.Statements.Noperts
public import MinimalityExtra.Statements.Septopert
public import MinimalityExtra.Statements.SevenVertices

/-!
# Side results of the work on 7-vertex Noperts

`MainTheorem.lean` defines the Rupert property and states the target
`AnySevenVertexNopertIsSimplicial`: Every 7-vertex Nopert has only triangular faces. This file
collects results found along the way that are of interest on their own. Each is a `def ... : Prop`
in the style of `MainTheorem.lean`, using only Mathlib, that file and the definition of
locally Rupert solids (`Rupert/LocallyRupert.lean`). The proofs are in
`MinimalityExtra/`, tied together in the files of `ProofOfMinimalityExtra/`.

## Terms

A polytope is *Rupert* if one copy can pass through a straight hole in another: Some shadow of it
fits, after a rotation and a translation, into the interior of another of its shadows. A *Nopert* is
a polytope that is not Rupert.

A *view* is a direction `u`. Along it the polytope casts a *shadow* (or silhouette), a convex
polygon. The *rim* is the cycle of vertices over the corners of the shadow, and the *depth* of a
point is its coordinate along `u`. A view is *unimodal* if the depths, read around the rim, have one
local maximum. It is *two-peaked* if they have two.

A *first-order passage* starts from two coincident copies at a view and moves one of them by an
infinitesimal rotation and translation so that every rim corner goes strictly into the shadow. A
small finite motion then gives a real passage. A view with such a motion is *free*, and otherwise
*rigid*. The obstruction to freedom at an otherwise good view is a *horizontal double normal* (HDN):
a chord of constant depth between two points of the rim, perpendicular to parallel support lines of
the shadow at both ends.

A *metric* is a positive definite matrix `G`. The Rupert property is not invariant under linear
maps, and applying `A` to a shape amounts to keeping the shape and measuring with `G = AᵀA`. The
depth of `x` along `v` is then `⟪G v, x⟫`. A claim made "at every metric" covers all linear images
of a shape at once.

A *type* is one of the combinatorial types of 7-vertex polytopes, in the numbering of the proof.

## Contents

The statements are in one file for each subject, in `MinimalityExtra/`:

* `Statements/Basics.lean`: Basic notions: views, unimodality and shared predicates.
* `Statements/FreeViews.lean`: When a view is free or rigid.
* `Statements/Metrics.lean`: What holds at every metric.
* `Statements/Combinatorics.lean`: Facts from combinatorics and linear algebra, and counterexamples.
* `Statements/Outlines.lean`: Local passages read off the outline.
* `Statements/Faces.lean`: Local passages from faces and edges.
* `Statements/Passages.lean`: Passages in general.
* `Statements/Sections.lean`: Global passages by sections, widths and contacts.
* `Statements/Solids.lean`: Special, flat and thin solids.
* `Statements/Noperts.lean`: Locally Rupert solids, isolated and robust Noperts.
* `Statements/Septopert.lean`: The Septopert and its family.
* `Statements/SevenVertices.lean`: Solids with seven vertices.

Results appear in short sections by topic, and each definition comes before its first use. Tags in parentheses,
such as (Theorem U), are mere labels for cross-reference. This file has the statements of the most general interest.

For the solids with seven vertices of the types 30, 33 and 34 (tetrahedra with three caps, pentagonal bipyramids and
octahedra with one cap) only results of independent interest are here. The statements about narrower cases are in the
files `Statements*.lean` of `MinimalityExtra/TricappedInequalities/`, `MinimalityExtra/PentagonalBipyramid/` and
`MinimalityExtra/CappedOctahedron/`.

Is the family of the Septopert the only family of Noperts with seven vertices? This is open. The theorem `septopertFamily_is_unique` in
`MinimalityExtra/TenOpenCases/Uniqueness.lean` reduces it to ten cases, which are stated in `MinimalityExtra/CappedOctahedron/Statements15.lean`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

section Stable

/-- **A Rupert passage has positive clearance.** The inner shadow is compact and lies in the open
interior of the outer shadow. -/
def RupertHasClearance : Prop :=
  ∀ W : Finset ℝ³, IsRupert W → ∃ δ > 0, HasClearance W δ

end Stable

section Core

/-- **Unimodal view criterion (Theorem 7.3).** Seven points with a unimodal view are Rupert. There
is no condition on horizontal double normals: One can make that view rigid, but the points are still
Rupert. `FirstOrderPassageNoUnimodalView` shows that the converse fails. -/
def UnimodalViewIsRupert : Prop :=
  ∀ x : Fin 7 → ℝ³, HasUnimodalView x → IsRupert (Finset.univ.image x)

end Core

section ConstantWidth

/-- **A body of constant width is not Rupert.** Let `K` be a nonempty compact set whose width is the same
in every direction (the width in the direction `u` is the length of the projection of `K` to a line along
`u`). Then no shadow of `K`, turned and shifted in any way, lies in the interior of a shadow of `K`. The
ball is an example, and there are many others. The condition on the shadows is the one of `IsRupert`, which
has the convex hull of a finite set in place of `K`. `K` need not be convex.

For convex bodies this is implied by Theorem 2 of I. F. D. de Oliveira, T. Khovanova and Y. Shpilman,
"Lonely Solids", arXiv:2606.26135 (2026). -/
def ConstantWidthIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ), K.Nonempty → IsCompact K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

end ConstantWidth

section Margin

/-- **Robust Noperts exist.** For every large number `n` there is a solid with `n` vertices that is not
Rupert and stays so under all small moves of its vertices: Any points `w i` at distance less than `ε` from the
points `v i` are again the `n` vertices of a solid, and this solid is not Rupert. The proof gives no explicit
number `N` and no explicit solid. -/
def RobustNopertsExist : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, ∃ ε : ℝ, 0 < ε ∧
    ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range w))).Nonempty ∧ ¬ IsRupert (Finset.univ.image w)

end Margin

/-- **The Septopert needs its symmetry.** The Septopert has the symmetry of a triangular pyramid (the
permutations of the three coordinates). A small move of one vertex keeps the symmetry only if it moves
the apex along the axis; every other small move of one vertex gives a Rupert solid. -/
def SeptopertNeedsItsSymmetry : Prop :=
  OneVertexMovesAreRupert ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
    !₂[-4, -4, 3], !₂[7, 7, 7]]

/-- **Near the Septopert, only solids with its symmetry can be Noperts.** Move the seven vertices of the
Septopert, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid: a copy of it (its image under an isometry `g` of space) is
mapped to itself by all six permutations `π` of the coordinates. Up to similarity these symmetric solids near
the Septopert form a family with three parameters: The points are the permutations of `(a, b, b)` and of
`(c, d, d)`, and `(h, h, h)`. Not every member of the family is claimed to be a Nopert, and no value of `ε`
is given. See `SeptopertNeedsItsSymmetry` for moves of one vertex. -/
def SeptopertIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

section LocallyRupert

/-- **Non-simplicial solids with seven vertices are locally Rupert.** A solid spanned by at most seven
points that has a face with more than three corners has passages arbitrarily close to the trivial position.
An example is the pyramid over a hexagon. The faces are described as in
`AnySevenVertexNopertIsSimplicial`, which this strengthens. -/
def NonSimplicialSevenVerticesLocallyRupert : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ∀ face : Set ℝ³,
      IsExtreme ℝ (convexHull ℝ (vs : Set ℝ³)) face ∧ (affineSpan ℝ face).finDim = 2 ∧
        Convex ℝ face →
      (face.extremePoints ℝ).ncard ≠ 3 →
      IsLocallyRupert vs

end LocallyRupert

section FewFaces

/-- **Solids with at most six faces are locally Rupert.** Let six or fewer linear inequalities cut out a bounded set
with interior points. Then it is the convex hull of finitely many points, and it has passages arbitrarily close to the
trivial position.

Why: A solid with at most six vertices is locally Rupert (`AtMostSixVerticesLocallyRupert`). With seven vertices some
face has four corners (`NonSimplicialSevenVerticesLocallyRupert`). There are never more than eight vertices, and with
eight either two neighboring faces contain all of them (`TwoFacesWithAllVerticesLocally`) or the solid has the
type of the cube (`CombinatorialCubeLocally`). -/
def SolidsWithAtMostSixFacesLocally : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∀ (N : Fin n → ℝ³) (c : Fin n → ℝ),
    let K : Set ℝ³ := {x | ∀ f, ⟪N f, x⟫ ≤ c f}
    Bornology.IsBounded K → (interior K).Nonempty → ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ IsLocallyRupert vs

end FewFaces

section FlatSolids

/-- **Solids of revolution that are not Rupert.** Let `K` be a nonempty compact set whose width in the direction `u`
depends only on `|u 2|`, as for a solid of revolution about the third axis: It is `F |u 2|`. Suppose that `F` is
largest at `s₀`, and is not less than `F 0` between `0` and `s₀`. Then no shadow of `K`, turned and shifted in any
way, lies in the interior of a shadow of `K`. -/
def RevolutionIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (F : ℝ → ℝ) (s₀ : ℝ), K.Nonempty → IsCompact K → 0 ≤ s₀ →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = F |u 2|) →
    (∀ s, 0 ≤ s → s ≤ 1 → F s ≤ F s₀) → (∀ s, 0 ≤ s → s ≤ s₀ → F 0 ≤ F s) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

end FlatSolids

section IsolatedNoperts

/-- **There are only finitely many isolated noperts with `n` vertices, up to similarity.** It is not known whether there
are any.

Why: "`p` is an isolated nopert" can be written with polynomial inequalities and quantifiers over real numbers. By the
theorem of Tarski and Seidenberg, the values of each ratio of distances of such noperts are a finite union of points and
intervals. There are only countably many, so they are finitely many, and the ratios determine `p` up to similarity. -/
def FinitelyManyIsolatedNoperts : Prop :=
  ∀ n : ℕ, ∃ C : Set (Fin n → ℝ³), C.Finite ∧ (∀ c ∈ C, IsIsolatedNopert c) ∧
    ∀ p, IsIsolatedNopert p → ∃ c ∈ C, Similar p c

end IsolatedNoperts

section ByWayOfAFourthDimension

/-- **A solid is Rupert if and only if there are interior points, one for each vertex, whose distances differ from those of the vertices
by a difference of two squares.** The point for the vertex `x` is `y x`, and `h` and `k` are two numbers for each vertex. The condition
says that the points `(x, k x)` and `(y x, h x)` of `ℝ⁴` have the same distances. It names no rotation and no projection.

Why: This is `RupertIffSomeLiftMovesInside`, because two finite families of points with the same distances differ by an isometry. -/
def RupertIffInteriorPointsMatchDistances : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (IsRupert V ↔ ∃ (y : ℝ³ → ℝ³) (h k : ℝ³ → ℝ), (∀ x ∈ V, y x ∈ interior (convexHull ℝ (V : Set ℝ³))) ∧
      ∀ x ∈ V, ∀ x' ∈ V, dist x x' ^ 2 - dist (y x) (y x') ^ 2 = (h x - h x') ^ 2 - (k x - k x') ^ 2)

end ByWayOfAFourthDimension

section EveryBipyramidOverAPentagonIsRupert

/-- **Every bipyramid over a pentagon is Rupert.** The pentagon does not have to be flat, and all lengths and angles are allowed. So a Nopert with seven vertices
is an octahedron with one cap (`SevenVertexNopertIsACappedOctahedron`).

Why: If no numbering gives numbers as in `HasBipyramidNumbers`, there is a passage near the trivial position. Otherwise some such numbering also has a view with the
outline `3 5 0 6`, and `BipyramidNumbersOutsideOneRegionLocally` applies outside of one region. In this region, outside of some parts with a passage near the
trivial position, the heights of the vertices in five views give inequalities between nine numbers of the shape and two of the metric. They have no solution: for
`b < 1` this is short, and for `1 ≤ b` a cover by boxes, with certificates that the kernel checks, excludes one. A smaller case (`J m > k`) has thin solids with a
passage that turns by a right angle. -/
def PentagonalBipyramidIsRupert : Prop :=
  ∀ W : Finset ℝ³, IsPentagonalBipyramid W → IsRupert W

end EveryBipyramidOverAPentagonIsRupert

section EveryTricappedTetrahedronLocally

/-- **Every tetrahedron with three caps is locally Rupert.** These are the solids of `IsTricappedTetrahedron`: A tetrahedron with a cap on three of its
four faces. All lengths and angles are allowed. So the solid can be passed through a copy of itself after an arbitrarily small turn and shift.

Example: The tetrahedron with the corners `0`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and the caps `(3/5, 1/2, -1/5)`, `(-11/16, 5/8, 7/16)`, `(14/19,
-11/19, 6/19)`.

Why: The hub is the corner at which the three capped faces meet, and `w` is an edge at the hub. The cases come from the shapes of the caps. In the
main case one looks at the corner view `M + y w`, where `M` is the direction from the hub to a cap and `y > 0` is chosen such that two sides of the
shadow are parallel. Then the solid is locally Rupert if a cap or a corner is higher in this view than another one. If the solid is not locally
Rupert, then other views give linear inequalities for the four numbers through which the metric enters. So lengths and angles disappear, and what is
left are inequalities between 6 to 9 numbers of the shape. Most of them are proved by covers of boxes with certificates that the kernel checks. -/
def TricappedTetrahedronLocally : Prop :=
  ∀ W : Finset ℝ³, IsTricappedTetrahedron W → IsLocallyRupert W

/-- **A Nopert with seven vertices is an octahedron with one cap.** This is the type of the Septopert. A solid spanned by at most seven points that is not
Rupert has this type.

Example: The Septopert.

Why: `SevenVertexNopertHasOneOfTwoTypes` leaves two types, and `TricappedTetrahedronLocally` excludes the tetrahedron with three caps. -/
def SevenVertexNopertIsACappedOctahedron : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → IsNopert vs → IsCappedOctahedron vs

end EveryTricappedTetrahedronLocally

end MinimalityExtra
