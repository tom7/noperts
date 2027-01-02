module

public import MinimalityExtra.Statements.Basics

/-!
# Solids with seven vertices

Statements about solids with seven vertices that do not belong to one combinatorial type. Start with
`SevenVertexNopertSymmetries` and `SevenVertexLocalNopertTypes`. The statements about one type are in the
`Statements*.lean` files of the directories named after the types.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

section SevenVertexTypes

/-! There are five types of solids with seven vertices and only triangular faces. Two of them are
chains of tetrahedra, so these solids are locally Rupert. The other three are defined here. The ten
listed triangles are all the faces, since each of their edges belongs to two of them. -/

/-- `vs` is the set of vertices of a tetrahedron `0123` with a cap on three of its faces: `4` on
`012`, `5` on `023` and `6` on `013`. The degrees of the vertices are 6, 5, 5, 5, 3, 3, 3. -/
def IsTricappedTetrahedron (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3},
    {1, 2, 4}, {1, 3, 6}, {2, 3, 5}]

/-- `vs` is the set of vertices of a bipyramid over a pentagon `01234` with the apexes `5` and `6`.
The pentagon does not have to be flat. The degrees of the vertices are 4, 4, 4, 4, 4, 5, 5. -/
def IsPentagonalBipyramid (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6},
    {2, 3, 6}, {3, 4, 6}, {0, 4, 6}]

/-- `vs` is the set of vertices of an octahedron with a cap `6` on its face `012`. The opposite pairs
of the octahedron are `03`, `14` and `25`. The degrees of the vertices are 5, 5, 5, 4, 4, 4, 3. The
Septopert has this type. -/
def IsCappedOctahedron (vs : Finset ℝ³) : Prop :=
  HasFaces vs [{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5},
    {1, 3, 5}, {2, 3, 4}, {3, 4, 5}]

/-- **A solid with at most seven vertices that is not locally Rupert has one of three types**:
the types of `SevenVertexNopertTypes`, which this strengthens. -/
def SevenVertexLocalNopertTypes : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs →
    IsTricappedTetrahedron vs ∨ IsPentagonalBipyramid vs ∨ IsCappedOctahedron vs

end SevenVertexTypes

/-- **A mirror with three vertices in it.** Three vertices of a solid with 7 vertices lie in the plane
`⟪n, ·⟫ = h`, and the reflection in this plane swaps the other four in two pairs. If one of the pairs
is joined by a segment through the interior of the solid, then the solid is locally Rupert. This
applies to every mirror of a tetrahedron with three capped faces, and to the mirrors of a pentagonal
bipyramid through its two apexes. In an octahedron with a capped face both pairs are edges, and the
Septopert is an example, so the condition on the pair cannot be dropped. -/
def MirrorWithThreeVerticesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ), ConvexIndependent ℝ x → ‖n‖ = 1 →
    ⟪n, x 0⟫ = h → ⟪n, x 1⟫ = h → ⟪n, x 2⟫ = h →
    x 4 = x 3 - (2 * (⟪n, x 3⟫ - h)) • n → x 6 = x 5 - (2 * (⟪n, x 5⟫ - h)) • n →
    midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A third-turn symmetry.** An isometry fixes one vertex of a solid with 7 vertices and permutes the
others in two cycles of three. If the segment between two points of one cycle runs through the interior of the
solid, then the solid is locally Rupert. In an octahedron with a capped face, the sides of both triangles are
edges, and the Septopert is an example, so the condition on the segment cannot be dropped.

Why: Look along the segment from `x 5` to `x 6`. It is perpendicular to the axis, so `x 0` and `x 4` have the same
depth, and `x 5` and `x 6` are hidden behind the middle of the segment. The shadow has a side of the other
triangle at the bottom, and after a small tilt both ends of this side are deeper than `x 0` and `x 4`. So the
view is unimodal. -/
def ThirdTurnLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), ConvexIndependent ℝ x → g (x 0) = x 0 →
    g (x 1) = x 2 → g (x 2) = x 3 → g (x 3) = x 1 → g (x 4) = x 5 → g (x 5) = x 6 → g (x 6) = x 4 →
    midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x)) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A pentagonal bipyramid with a half-turn is locally Rupert.** The half-turn about the line through `c` in the
direction `n` maps the vertices to each other. The two apexes are not required to have a special position, and the pentagon need not be
flat. Reflections are a different case; see `MirrorWithThreeVerticesLocally`.

Why: The axis goes through one vertex `v` of the pentagon and the midpoint of the opposite edge. The other vertices form three
pairs. Project them along the axis. If one point of each pair can be chosen such that the three directions form acute angles, then a small turn
about the axis moves all pairs inward in some view perpendicular to the axis, and a much smaller tilt lowers `v`. Otherwise,
one of four views perpendicular to the axis is unimodal, or the lengths and angles satisfy four inequalities. In that case one of
these views is unimodal: the view in which `v` and a vertex of the upper pair are both over the axis, the view along an edge from the
lowest pair to the middle one, or the view perpendicular to a plane through this edge and a vertex of the upper pair. -/
def BipyramidWithHalfTurnLocally : Prop :=
  ∀ (V : Finset ℝ³) (c n : ℝ³), IsPentagonalBipyramid V → ‖n‖ = 1 →
    (∀ v ∈ V, (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v ∈ V) → IsLocallyRupert V

/-- **A symmetric pentagonal bipyramid is locally Rupert.** The solid has a symmetry `g` that moves some vertex. The
combinatorial structure has 20 symmetries, and `g` can be a rotation or a reflection. So a nopert of this type has no symmetry at all.

Why: Suppose first that `g` turns the pentagon, or fixes all its vertices and exchanges the apexes `5` and `6`. Then the pentagon
is flat and perpendicular to the line `56`, and the shadow along this line is the pentagon with both apexes inside. This is
the case of `CoplanarSilhouetteIsRupert`. Otherwise `g` fixes one vertex of the pentagon and exchanges the others in pairs. If it fixes
the apexes, it is a mirror with three vertices in it (`MirrorWithThreeVerticesLocally`). If it exchanges the
apexes, it is a half-turn (`BipyramidWithHalfTurnLocally`): In a mirror, the edge of the pentagon opposite to
the fixed vertex and the segment `56` would be parallel, but no face contains four vertices. -/
def SymmetricBipyramidLocally : Prop :=
  ∀ (V : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), IsPentagonalBipyramid V → (∀ v ∈ V, g v ∈ V) →
    (∃ v ∈ V, g v ≠ v) → IsLocallyRupert V

/-- **A nopert with seven vertices has at most six symmetries.** Take a solid spanned by at most
seven points that is not Rupert, or, more generally, not locally Rupert. At most six isometries of space map
the set of these points to itself. They have a common fixed point among the points. Each of them is the identity, a
third of a turn (three times the same is the identity), or the reflection in a plane `⟪n, y⟫ = c`. The Septopert has six
symmetries (`SeptopertHasSixSymmetries`), so the bound is sharp.

Why: Suppose that some symmetry moves a vertex. Then the solid is an octahedron with one cap
(`SymmSevenVertexNopertIsCappedOctahedron`). The tip of the cap is the only vertex with three edges, so every symmetry
fixes it and permutes the three vertices around it. These four points do not lie in a plane, so the
permutation determines the symmetry. -/
def SevenVertexNopertSymmetries : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty → ¬ IsLocallyRupert vs →
    {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ vs, g v ∈ vs}.encard ≤ 6 ∧
    ∃ v ∈ vs, ∀ g : ℝ³ → ℝ³, Isometry g → (∀ w ∈ vs, g w ∈ vs) → g v = v ∧
      ((∀ y, g (g (g y)) = y) ∨ ∃ (n : ℝ³) (c : ℝ), ‖n‖ = 1 ∧ ∀ y, g y = y - (2 * (⟪n, y⟫ - c)) • n)

section TricappedNoperts

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

/-- **The corner opposite to a level side of the base.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. Along a direction `u`, let
the corners `1` and `2` of the base have the same height, and let the corner `3` be lower than they are and not higher than the hub `0`. Then one of its two caps `5`, `6` is
higher than `3`. So `3` is not a peak of the outline between these caps.

Why: Write `x 5 = A x 0 - D x 1 + B x 2 + C x 3` and `x 6 = A' x 0 + B' x 1 - D' x 2 + C' x 3`, where the coefficients in each row have the sum 1. The faces show that `A, B, D, A', B', D'` are
positive and that `B B' > D D'`. So `B > D` or `B' > D'`. In the first case `5` is higher than `3`, in the second case `6` is. -/
def OneOfTwoCapsIsHigher : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ∀ u, ⟪x 1, u⟫ = ⟪x 2, u⟫ → ⟪x 3, u⟫ < ⟪x 1, u⟫ → ⟪x 3, u⟫ ≤ ⟪x 0, u⟫ → ⟪x 3, u⟫ < ⟪x 5, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫

end TricappedNoperts

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of `IsTricappedTetrahedron`: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

section SectionOfABipyramid

open scoped RealInnerProductSpace

/-- **The regular pentagonal bipyramid.** The pentagon is regular, and the apexes are on its axis, on both sides of it, at any two heights `h` and `k`. This solid is locally Rupert, and so is every image of it under a linear bijection.

For example, `h = k = (√5 - 1) / 2` is the pentagonal bipyramid with ten equilateral triangles.

Why: The vertices `2` and `3` are mirror images in the plane of `0` and the axis. In the view along the side `23`, the two faces at the side `01` are visible and the two faces at `04` are hidden. So this is a case of `BipyramidWithSideAcrossPlaneLocally`. -/
def RegularPentagonalBipyramidLocally : Prop :=
  ∀ h k : ℝ, 0 < h → 0 < k →
    let p := fun i : Fin 5 => (!₂[Real.cos (2 * Real.pi * i / 5), Real.sin (2 * Real.pi * i / 5), 0] : ℝ³)
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A ((![p 0, p 1, p 2, p 3, p 4, !₂[0, 0, h], !₂[0, 0, -k]] : Fin 7 → ℝ³) i))

end SectionOfABipyramid

section CappedOctahedraWithOnlyGlobalPassages

/-! ## Octahedra with one cap: locally Rupert, or in the family of the Septopert? -/

/-- `V` is similar to a solid with the threefold symmetry of the Septopert: the seven points `(a, b, b)`, `(b, a, b)`, `(b, b, a)`, `(c, d, d)`, `(d, c, d)`,
`(d, d, c)` and `(e, e, e)`, for some real numbers `a`, `b`, `c`, `d`, `e`. These points are moved by an isometry. A scaling needs no extra number, since it
scales the five numbers. No conditions on the five numbers are imposed, so the family also contains solids with other faces than the Septopert. -/
def IsSimilarToAThreefoldSolid (V : Finset ℝ³) : Prop :=
  ∃ (a b c d e : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³),
    V = Finset.univ.image fun i => g ((![!₂[a, b, b], !₂[b, a, b], !₂[b, b, a], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[e, e, e]] : Fin 7 → ℝ³) i)

/-- **Octahedra with one cap that are Rupert only by global passages, away from the threefold family.** Take the seven points of `Strict7SeptIsRupert`. Every solid
whose vertices are close enough to these points is an octahedron with one cap, is not similar to a solid with the threefold symmetry
(`IsSimilarToAThreefoldSolid`), is Rupert, and is not locally Rupert: It has passages, but none close to the position where both copies are turned the same
way. This is `Strict7SeptHasOnlyGlobalPassages` with the type of the solid and its distance from the family added. -/
def OnlyGlobalCappedOctahedraNotThreefold : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]] : Fin 7 → ℝ³) i‖ < ε) →
    IsCappedOctahedron (Finset.univ.image w) ∧ ¬ IsSimilarToAThreefoldSolid (Finset.univ.image w) ∧
      IsRupert (Finset.univ.image w) ∧ ¬ IsLocallyRupert (Finset.univ.image w)

/-- **"Locally Rupert, or in the threefold family" is false for octahedra with one cap.** The Septopert has this type. One could hope that every other solid of
the type has a passage close to the trivial position, unless it has the symmetry of the Septopert. This is not so
(`OnlyGlobalCappedOctahedraNotThreefold`). So a proof that every Nopert of this type is in the family cannot use local passages
only. It is open whether there is such a Nopert outside the family: The solids here are Rupert. -/
def NotAllCappedLocallyOrThreefold : Prop :=
  ¬ ∀ V : Finset ℝ³, IsCappedOctahedron V → IsLocallyRupert V ∨ IsSimilarToAThreefoldSolid V

end CappedOctahedraWithOnlyGlobalPassages

section TricappedThreeCapRows

/-! ## Tetrahedra with three caps: a test of six ratios -/

/-- The test on the six ratios `s = d₂ / b₂₁`, `p = b₁₂ / d₁`, `q = b₁₃ / d₁`, `r = b₂₃ / d₂`, `t = d₃ / b₃₁`, `h = d₃ / b₃₂` of the numbers of the caps.
For the edges `l, m` from the hub to the corners `1, 2` and `w` to the corner `3`, and `a = l - w`, `b = m - w`, the number `f` is one with `f (l·a) ≤ l·b`.
The test holds, for each `f` allowed there, if the solid of
`TricappedThatFailsRowsTestLocally` is not locally Rupert. -/
def _root_.Minimality.CapRows.Test (f s p q r t h : ℝ) : Prop :=
  let τ := t / h
  let b0 := (p - s) / (1 - f * s)
  let R0 := q + s * r + b0 * (1 - f * s * r)
  let A0 := p + q + τ - t
  let j := p * (1 - t) + τ * (1 - q)
  let M := 1 + (1 - r) * τ
  b0 / s ≤ R0 ∧ (A0 ≤ j * R0 / b0 ∨ A0 ≤ M * (R0 - b0 / s) + j / s)

end TricappedThreeCapRows

end MinimalityExtra
