module

public import MinimalityExtra.Statements.Basics

/-!
# Special, flat and thin solids

Rupert and Nopert results for particular classes of solids. Start with `NopertsAreCompact`, `FlatSolidIsRupert`,
`DifferenceBodyIsRupert` and `ConstantWidthShadowsFitOnlyIfEqual`. Then follow combinatorial types, thin solids, and
solids made of two triangles or of a tripod and three points.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-! ## Two explicit shapes -/

section ExplicitShapes

/-- **All face-pair views of an explicit type 24 polytope are rigid.** A *face-pair view* looks
along the line where two facet planes meet, so that both facets are edge-on. There are seven points
(a rationalized shape, with an exactly planar quadrilateral and integer coordinates) with nine
listed facets, every face-pair view of which is first-order rigid. So are the 50 reduced tests `T`,
which keep only part of the points: They drop the middle vertices of the two edge-on faces and, for
a shared edge, one end of it, with one test per facet pair sharing at most a vertex and two per pair
sharing an edge.

This is rigidity at these exact views, in the Euclidean metric, and no more. It says nothing about
nearby tilted views, and it does not say that the shape fails to be Rupert: Numerically it has a
finite passage. The statement also does not say that the nine facets are all the facets, which is
what would make the polytope type 24. -/
def Type24FacePairViewsRigid : Prop :=
  ∃ (x : Fin 7 → ℝ³) (N : Fin 9 → ℝ³) (c : Fin 9 → ℝ) (T : Fin 50 → Fin 9 × Fin 9 × Finset (Fin 7)),
    (∀ j i, ⟪N j, x i⟫ ≤ c j) ∧
    (∀ j, ∃ a b d : Fin 7, ⟪N j, x a⟫ = c j ∧ ⟪N j, x b⟫ = c j ∧ ⟪N j, x d⟫ = c j ∧
      det3 (x b - x a) (x d - x a) (N j) ≠ 0) ∧
    (∀ j k, j < k → cross (N j) (N k) ≠ 0 ∧ ¬ FreeAt (Finset.univ.image x) (cross (N j) (N k))) ∧
    (∀ j k, j < k → ∃ t, (T t).1 = j ∧ (T t).2.1 = k) ∧
    (∀ t, (T t).1 < (T t).2.1 ∧
      ¬ FreeAt ((T t).2.2.image x) (cross (N (T t).1) (N (T t).2.1)))

/-- **A neighbor of Septopert Classic is Rupert, by an explicit pose.** Septopert Classic is a
simplicial polytope with no generic unimodal view. These seven points are the simplicial shape
near Septopert Classic but without its symmetry, rounded to three
decimals. The passage is tight, with clearance `0.0036`, about `0.4` percent of the diameter.
Nothing is claimed about first-order rigidity or about other views. -/
def Strict7SeptIsRupert : Prop :=
  IsRupert (Finset.univ.image (![!₂[(-112/125 : ℝ), (157/500 : ℝ), (311/1000 : ℝ)], !₂[(157/500 : ℝ), (-179/200 : ℝ), (39/125 : ℝ)], !₂[(63/200 : ℝ), (31/100 : ℝ), (-897/1000 : ℝ)], !₂[(331/500 : ℝ), (47/1000 : ℝ), (11/200 : ℝ)], !₂[(1/25 : ℝ), (329/500 : ℝ), (29/500 : ℝ)], !₂[(11/250 : ℝ), (53/1000 : ℝ), (327/500 : ℝ)], !₂[(-477/1000 : ℝ), (-487/1000 : ℝ), (-123/250 : ℝ)]] : Fin 7 → ℝ³))

end ExplicitShapes

section DifferenceBody

/-- **The difference body of a Rupert solid is Rupert.** The *difference body* of a solid is the set of all
differences `a - b` of two of its points, a classical notion of convex geometry. If the solid `V` is Rupert, so is
every solid `D` with the same hull as the differences of the points of `V`; and the same holds for locally Rupert.
So a solid is a nopert if its difference body is one. Many solids have the same difference body.

Why: `-V` has a passage with the same two rotations as `V`, and passages with the same rotations can be added. -/
def DifferenceBodyIsRupert : Prop :=
  ∀ V D : Finset ℝ³,
    convexHull ℝ (D : Set ℝ³) = convexHull ℝ {x | ∃ a ∈ V, ∃ b ∈ V, x = a - b} →
    (IsRupert V → IsRupert D) ∧ (IsLocallyRupert V → IsLocallyRupert D)

end DifferenceBody

section MinkowskiSum

open scoped Pointwise in
/-- **Sums of solids that fit at the same rotations are Rupert.** Let the solid `D` have the hull
`a • hull V + b • hull W`, a Minkowski sum, with `a ≠ 0`. Suppose that at the rotations `R` (inner) and `O` (outer)
the solid `V` has a passage, and that the shadow of `W` fits into its own shadow at the same two rotations,
possibly with contact. The two offsets may differ. Then `D` is Rupert. If there are such rotations, arbitrarily
close to each other, with offsets arbitrarily close to zero, then `D` is locally Rupert.

`W` need not be a solid: It can be a segment or a polygon. For `W = V`, `a = 1` and `b = -1` this is
`DifferenceBodyIsRupert`. -/
def MinkowskiSumIsRupert : Prop :=
  ∀ (V W D : Finset ℝ³) (a b : ℝ), a ≠ 0 →
    convexHull ℝ (D : Set ℝ³) = a • convexHull ℝ (V : Set ℝ³) + b • convexHull ℝ (W : Set ℝ³) →
    let Fits (R O : Matrix (Fin 3) (Fin 3) ℝ) (o o' : EuclideanSpace ℝ (Fin 2)) : Prop :=
      {o + proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (V : Set ℝ³)} ⊆
          interior {proj_xy (O.toEuclideanLin p) | p ∈ convexHull ℝ (V : Set ℝ³)} ∧
        {o' + proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³)} ⊆
          {proj_xy (O.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³)}
    ((∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ o o', Fits R O o o') → IsRupert D) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ o o', (∀ i j, |(R - O) i j| < ε) ∧
        ‖o‖ < ε ∧ ‖o'‖ < ε ∧ Fits R O o o') → IsLocallyRupert D)

end MinkowskiSum

section TriakisTetrahedra

/-- **Which triakis tetrahedra are locally Rupert.** The points `p = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` span a regular tetrahedron, and
`-a p` are the tops of pyramids on its faces. For `1/3 < a < 1` this is a triakis tetrahedron, and `a = 1` would be the cube.

If `a < 1/2`, then the shadow along `(1,1,1)` is a triangle. If `a > 1/√3`, then there is a motion at a view next to `(1,1,0)`, the normal of a mirror,
that makes the shadow narrower and higher. For `1/2 < a ≤ 1/√3` the solid is not locally Rupert: all views are rigid to first order, except the normals of
the mirrors, and there a second argument applies. For `a = 1/2` the views `(5,3,1)` and `(1,1,1)` and their images are not rigid to first order either, and
terms of second order show that no passages converge to them. -/
def TriakisTetrahedronLocallyIff : Prop :=
  ∀ a : ℝ, -1 < a → a < 1 →
    (IsLocallyRupert (Finset.univ.image (![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1],
      !₂[-a, -a, -a], !₂[-a, a, a], !₂[a, -a, a], !₂[a, a, -a]] : Fin 8 → EuclideanSpace ℝ (Fin 3))) ↔ a < 1 / 2 ∨ 1 / √3 < a)

/-- **Noperts that are close to each other and not similar.** The points `p = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` span a regular tetrahedron, and
`-a p` are the tops of pyramids on its faces. If `a` is close enough to `11/20`, then this triakis tetrahedron is not Rupert, and two of them are similar
only if `a` is the same. So these Noperts can be deformed, with their symmetries, and stay Noperts.

`Triakis/Family.lean` proves this with the kernel only. -/
def TriakisTetrahedraAreNoperts : Prop :=
  let solid (a : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-a, -a, -a], !₂[-a, a, a], !₂[a, -a, a], !₂[a, a, -a]]
  ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → IsNopert (Finset.univ.image (solid a))) ∧
    ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b

end TriakisTetrahedra

section ConstantWidth

/-- **Shadows of a convex body of constant width fit only if they are equal.** If a shifted shadow of `K`
lies in a shadow of `K`, where the outlines may touch, then the two sets are equal. So the two shadows are
translates of each other. -/
def ConstantWidthShadowsFitOnlyIfEqual : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ), IsCompact K → Convex ℝ K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) = d) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆ { proj_xy (Ro.toEuclideanLin p) | p ∈ K } →
      { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } = { proj_xy (Ro.toEuclideanLin p) | p ∈ K }

end ConstantWidth

section TetrahedronChain

/-- A solid with a triangular shadow is locally Rupert. This strengthens `TriangleShadowIsRupert`. -/
def TriangularShadowLocally : Prop :=
  ∀ V : Finset ℝ³, HasTriangularShadow V → IsLocallyRupert V

/-- The points `x 0, …, x (n - 1)` are the vertices of a *chain of tetrahedra* `T 0, …, T (n - 4)`,
glued one after another along triangles. A tetrahedron is given by the numbers of its four corners.
The first is `0123`. The next one after `T k` keeps three corners of `T k`, among them the newest
one, `k + 3`, and its fourth corner is the new vertex `k + 4`. The faces of the solid are the
triangles that belong to exactly one tetrahedron of the chain: For each of them some affine function
is zero at its corners and negative at the other vertices. (The terms of `x` and `T` beyond these
ranges play no role.) -/
def IsTetrahedronChain (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ) : Prop :=
  4 ≤ n ∧ T 0 = {0, 1, 2, 3} ∧
    (∀ k, k + 4 < n → ∃ d ∈ T k, d ≠ k + 3 ∧ T (k + 1) = insert (k + 4) ((T k).erase d)) ∧
    ∀ t : Finset ℕ, t.card = 3 → (∃! k, k + 4 ≤ n ∧ t ⊆ T k) →
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i < n, (i ∈ t → φ (x i) = 0) ∧ (i ∉ t → φ (x i) < 0)

/-- **A chain of tetrahedra has a triangular shadow**, for any number of vertices and any position of
them. -/
def TetrahedronChainHasTriangularShadow : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ), IsTetrahedronChain n x T →
    HasTriangularShadow ((range n).image x)

/-- **A chain of tetrahedra is locally Rupert**, and so Rupert (`LocallyRupertIsRupert`). -/
def TetrahedronChainLocally : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ), IsTetrahedronChain n x T →
    IsLocallyRupert ((range n).image x)

/-- Chains with any number `n ≥ 4` of vertices exist. An example has its vertices on the curve
`(s, s², s³)`, and its tetrahedra are `0 1 (k+2) (k+3)`: They all share the edge `01`. -/
def TetrahedronChainsExist : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ x : ℕ → ℝ³, IsTetrahedronChain n x fun k => {0, 1, k + 2, k + 3}

/-- **The polar of a chain of tetrahedra is locally Rupert**, for every center `c` inside the chain, and so
Rupert (`LocallyRupertIsRupert`). `V` is the vertex set of the polar solid `{y | ⟪x i - c, y⟫ ≤ 1}`. No
position of the chain or of the center is excluded. -/
def PolarOfATetrahedronChainLocally : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ), IsTetrahedronChain n x T →
    ∀ c ∈ interior (convexHull ℝ (x '' Set.Iio n)), ∀ V : Finset ℝ³, ConvexIndependent ℝ ((↑) : V → ℝ³) →
      convexHull ℝ (V : Set ℝ³) = {y | ∀ i < n, inner ℝ (x i - c) y ≤ 1} → IsLocallyRupert V

end TetrahedronChain

section CombinatorialCube

/-! ## Solids of the type of the cube -/

/-- Eight points `v i j k` and six affine functions `a i`, `b j`, `c k` form a *combinatorial cube*: Each function
is zero on the four points with its index and negative on the other four. So the solid has the vertices, edges and
faces of a cube, and `a 0`, `a 1` belong to opposite faces, as do `b 0`, `b 1` and `c 0`, `c 1`. -/
def IsCombinatorialCube (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j k s, (i = s → a s (v i j k) = 0) ∧ (i ≠ s → a s (v i j k) < 0) ∧
    (j = s → b s (v i j k) = 0) ∧ (j ≠ s → b s (v i j k) < 0) ∧
    (k = s → c s (v i j k) = 0) ∧ (k ≠ s → c s (v i j k) < 0)

/-- **Every combinatorial cube is locally Rupert.** The solid has the combinatorial type of the cube, and there is no other
condition: Faces may be parallel or perpendicular, and edges may have equal directions.

Why: Either some view shows exactly one face, which then is the whole shadow, or the planes of the faces lie as in
a slightly perturbed cube, up to a mirror image. Then take three edges that form a path and have different
directions. Close to one of these three directions there is a unimodal view. Only the prisms with one end
perpendicular to the side edges (such as the boxes) may have no unimodal view, and these are locally Rupert for
another reason: Look almost along the side edges, and combine a small tilt with a larger turn about the side edges and a shift. -/
def CombinatorialCubeLocally : Prop :=
  ∀ (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³ →ᵃ[ℝ] ℝ), IsCombinatorialCube v a b c →
    IsLocallyRupert (univ.image fun e : Fin 2 × Fin 2 × Fin 2 => v e.1 e.2.1 e.2.2)

end CombinatorialCube

section SolidTypes

/-! ## Solids of a given combinatorial type -/

/-- The points `p v` are the vertices of a solid whose faces have the sets of vertices `I f`: The affine function `a f` is zero on
the vertices of the face `f` and negative on all others. -/
def IsSolid {F V : ℕ} (I : Fin F → Finset (Fin V)) (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ f v, (v ∈ I f → a f (p v) = 0) ∧ (v ∉ I f → a f (p v) < 0)

/-- Any three of the planes meet in one point, and two lines in which two of the planes meet are never perpendicular. -/
def InGeneralPosition {F : ℕ} (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![(a i).linear, (a j).linear, (a k).linear]) ∧
  ∀ i j k l, i ≠ j → k ≠ l → ({i, j} : Finset (Fin F)) ≠ {k, l} → ∀ x y : ℝ³, x ≠ 0 → y ≠ 0 →
    (a i).linear x = 0 → (a j).linear x = 0 → (a k).linear y = 0 → (a l).linear y = 0 → ⟪x, y⟫ ≠ 0

/-- Every solid with these faces, in general position, is locally Rupert. -/
def GenericSolidsLocally {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InGeneralPosition a → IsLocallyRupert (univ.image p)

/-- General position, and the directions of two lines, in each of which two of the planes meet, and the normal of one of the planes are never
parallel to a common plane. -/
def InVeryGeneralPosition {F : ℕ} (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  InGeneralPosition a ∧ ∀ i j k l m, i ≠ j → k ≠ l → ({i, j} : Finset (Fin F)) ≠ {k, l} → ∀ x y : ℝ³, x ≠ 0 → y ≠ 0 →
    (a i).linear x = 0 → (a j).linear x = 0 → (a k).linear y = 0 → (a l).linear y = 0 →
    LinearIndependent ℝ ![(innerₛₗ ℝ x : ℝ³ →ₗ[ℝ] ℝ), innerₛₗ ℝ y, (a m).linear]

/-- Every solid with these faces, in very general position, is locally Rupert. -/
def VeryGenericSolidsLocally {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InVeryGeneralPosition a → IsLocallyRupert (univ.image p)

/-- **Five combinatorial types.** For the first two of these lists of faces every solid in general position is locally Rupert, for the
other three every solid in very general position. The solids have at most eight vertices and eight faces.

Why: The signs of the determinants of three normals `n i` and of the products `⟪n i × n j, n k × n l⟫` determine, for every view close to
some `n i × n j`, which faces are visible and how the heights go up and down along the rim. If no such view has a unimodal rim, then
the signs contradict the relations that they satisfy in every solid. For the last three types also the views close to `n k × (n i × n j)` are
needed, where the faces `i` and `j` have an edge in common, and with them the signs of `det (n i × n j, n k × n l, n m)`. This is a finite
computation for each type, with 133 to 1439 cases of the relations. -/
def FiveTypesLocally : Prop :=
  GenericSolidsLocally (F := 8) (V := 8)
    ![{1, 7, 5, 4}, {7, 1, 6}, {4, 5, 2, 3}, {4, 3, 0}, {3, 2, 6, 0}, {4, 0, 6}, {5, 7, 6, 2}, {6, 1, 4}] ∧
  GenericSolidsLocally (F := 8) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6, 2}, {4, 5, 2}, {7, 4, 3, 0}, {2, 6, 0, 3}, {7, 0, 6}, {4, 2, 3}, {1, 7, 6}] ∧
  VeryGenericSolidsLocally (F := 7) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6}, {4, 5, 2, 3}, {7, 4, 3, 0}, {3, 2, 6, 0}, {1, 7, 0, 6}, {5, 6, 2}] ∧
  VeryGenericSolidsLocally (F := 8) (V := 8)
    ![{1, 5, 4, 7}, {5, 1, 6}, {4, 5, 2, 3}, {7, 4, 3, 0}, {3, 2, 6, 0}, {7, 0, 6}, {5, 6, 2}, {1, 7, 6}] ∧
  VeryGenericSolidsLocally (F := 7) (V := 7)
    ![{3, 4, 0, 2}, {4, 3, 6}, {2, 0, 5, 1}, {0, 4, 5}, {4, 6, 5}, {3, 2, 1, 6}, {1, 5, 6}]

/-- No two vertices are at the same height along a line in which two of the planes meet. -/
def HasNoLevelVertices {F V : ℕ} (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ v w, v ≠ w → ∀ x : ℝ³, x ≠ 0 → (a i).linear x = 0 → (a j).linear x = 0 → ⟪x, p v - p w⟫ ≠ 0

/-- Every solid with these faces, in general position and without vertices at the same height, is locally Rupert. -/
def UnlevelSolidsLocally {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InGeneralPosition a → HasNoLevelVertices p a →
    IsLocallyRupert (univ.image p)

/-- **Two more combinatorial types.** For these two lists of faces every solid in general position is locally Rupert if no two of its
vertices are at the same height along a line in which two of the planes meet. The solids have eight and nine vertices, and seven faces.

Why: As for `FiveTypesLocally`, but a view close to some `n i × n j` is now also good if the level of a corner of the outline meets
the outline only in this corner and in the opposite edge (`LevelLineOfRimLocally`). If the edge between the faces `i` and `j`
is on the outline, it is very short in such a view, and all its directions between those of the two neighboring edges occur. If no view is good, then
the signs contradict each other, with 706 and 782 cases of the relations. Here the signs of the heights of the segments between
any two vertices are needed too. -/
def TwoUnlevelTypesLocally : Prop :=
  UnlevelSolidsLocally (F := 7) (V := 8)
    ![{1, 5, 4}, {5, 1, 6, 7}, {4, 5, 2, 3}, {4, 3, 0}, {7, 6, 0, 3, 2}, {1, 4, 0, 6}, {5, 7, 2}] ∧
  UnlevelSolidsLocally (F := 7) (V := 9)
    ![{1, 5, 7}, {5, 1, 6, 8}, {7, 5, 2, 3, 4}, {4, 3, 0}, {8, 6, 0, 3, 2}, {1, 7, 4, 0, 6}, {5, 8, 2}]

end SolidTypes

section FlatSolids

/-- **Flat solids are Rupert.** For each number of vertices there is a number `c > 0` such that every solid whose width
is less than `c` times its diameter is Rupert. Here `c = 1 / (132 (n³ + 1)² (n² + 1)²)` for `n` vertices: The solid is
between two planes with the distance `w`, orthogonal to the unit vector `u`, and two of its vertices, `x` and `y`,
have a distance greater than `w / c`. Needles are included. The number `c` is far from the best one.

Compare `FlatSolidLocally`: That theorem has a much larger number, and gives a passage close to the trivial
one, but does not allow short steep edges. The number has to depend on `n`, see `NoFlatnessConstant`. -/
def FlatSolidIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (u : ℝ³) (b w : ℝ) (x y : ℝ³), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ‖u‖ = 1 →
    (∀ v ∈ V, b ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ b + w) → x ∈ V → y ∈ V →
    132 * ((V.card : ℝ) ^ 3 + 1) ^ 2 * ((V.card : ℝ) ^ 2 + 1) ^ 2 * w < ‖x - y‖ → IsRupert V

/-- **One vertex close to the others.** For each width `w > 0` there is a distance `c > 0` such that every solid with
seven vertices, diameter at most 1 and width at least `w` is locally Rupert, if one of its vertices is closer than `c`
to the convex hull of the other six.

Why: Solids with six vertices have a small motion that moves the shadow strictly inward, and a point of the hull changes
nothing. Such a motion survives small changes, and by compactness one distance serves all these solids. So a seven-vertex
Nopert needs each of its vertices, by a margin that depends only on its width. No value of `c` is given. -/
def VertexCloseToTheOthersLocally : Prop :=
  ∀ w : ℝ, 0 < w → ∃ c > 0, ∀ v : Fin 7 → ℝ³, (∀ i j, ‖v i - v j‖ ≤ 1) →
    (∀ n : ℝ³, ‖n‖ = 1 → ∃ i j, w ≤ ⟪n, v i - v j⟫) →
    ∀ i, ∀ P ∈ convexHull ℝ (Set.range fun k => v (i.succAbove k)), ‖v i - P‖ < c →
      IsLocallyRupert (Finset.univ.image v)

/-- **Points close to the midpoint of a chord.** Let `O` be six points: `S` and `R` in a plane orthogonal to `e`, and the
ends of two chords orthogonal to the plane, with midpoints `A`, `B` in the plane and half lengths `a`, `b`. The segments
`AB` and `SR` cross. If `O` has diameter at most 1, and width at least `w` in each direction of the plane, then we can add
any number of points closer to `B` than `min a b ^ 4 * w ^ 2 / 600`, and the solid is still locally Rupert.

Why: Look almost along the chords. We can tilt the view such that only one corner of the rim is higher than its neighbors, and
such that `B` is well inside the shadow. For this, tilt along `AB`, but if `S` or `R` is very close to the line `AB`, tilt also
toward the other one of the two. Then a small motion moves the rim inward, and points close to `B` do not change the rim. -/
def PointsCloseToChordMidpointLocally : Prop :=
  ∀ (K : Finset ℝ³) (A B S R e : ℝ³) (a b w : ℝ), ‖e‖ = 1 → 0 < a → 0 < b → 0 < w →
    ⟪e, A - B⟫ = 0 → ⟪e, S - B⟫ = 0 → ⟪e, R - B⟫ = 0 → (openSegment ℝ A B ∩ openSegment ℝ S R).Nonempty →
    let O : Set ℝ³ := {S, R, A + a • e, A - a • e, B + b • e, B - b • e}
    (∀ p ∈ O, ∀ q ∈ O, dist p q ≤ 1) →
    (∀ n : ℝ³, ‖n‖ = 1 → ⟪e, n⟫ = 0 → ∃ p ∈ O, ∃ q ∈ O, w ≤ ⟪n, p - q⟫) →
    O ⊆ K → (∀ p ∈ K, p ∈ O ∨ dist p B < min a b ^ 4 * w ^ 2 / 600) → IsLocallyRupert K

/-- **Two perpendicular chords.** If a solid has two perpendicular chords, of lengths `L` and `H`,
and one of its shadows is in a box `E × W` with `E / L + W / H < 1`, then it is Rupert.
The chords need not cross, and their ends may be any points of the solid. -/
def PerpendicularChordsAreRupert : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
  ∀ p ∈ convexHull ℝ (V : Set ℝ³), ∀ q ∈ convexHull ℝ (V : Set ℝ³),
  ∀ y ∈ convexHull ℝ (V : Set ℝ³), ∀ z ∈ convexHull ℝ (V : Set ℝ³),
  ⟪q - p, z - y⟫ = 0 →
  ∀ e e' : ℝ³, ‖e‖ = 1 → ‖e'‖ = 1 → ⟪e, e'⟫ = 0 →
  ∀ a b E W : ℝ,
  (∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + E ∧ b ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ b + W) →
  E * ‖z - y‖ + W * ‖q - p‖ < ‖q - p‖ * ‖z - y‖ →
  IsRupert V

/-- **A nopert is not thin.** A solid with `n` vertices is not Rupert. Let `N = n (n - 1) (n - 2) / 6`, the number of the triples of vertices. Then the width of the solid in every
direction is at least `1 / (2 N ^ 2)` of its diameter.

Why: Let `e` be the direction of the diameter `d`. If the height of a vertex `c` (along `e`) is between the heights of `a` and `b`, there is a chord perpendicular to `e` from `c` to the
segment `ab`. Let `h` be the length of the longest one of these chords. The distance of each vertex from the diameter is one of the lengths, so all widths perpendicular to `e` are at most `2 h`.
If the solid has the width `w` in some direction, then it has a shadow in a box `2 h × w`. The diameter and the longest chord are perpendicular, so `2 h / d + w / h ≥ 1`
(`PerpendicularChordsAreRupert`). It follows that `w` is not small, unless `h` is very small or almost `d / 2`. First, `h` is not very small: There are only `N` chords, so some direction `g`
perpendicular to `e` has an angle of almost `π / (2 N)` or more to all planes perpendicular to one of the chords. Tilt `g` toward `e` until the width is least. Then this width is the length of the
shadow of one of the chords, so it is at most about `h cos (π / (2 N))`. The inequality for this direction gives `2 h / d ≥ 1 - cos (π / (2 N))`, almost. Second, if `h` is almost `d / 2` or
larger, a thin solid is a plate and not a needle: The widths along the plate are at least `3 d / 10`. Such a plate goes through itself. -/
def NopertIsNotThin : Prop :=
  ∀ V : Finset ℝ³, IsNopert V →
    ∀ x ∈ V, ∀ y ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ∃ p ∈ V, ∃ q ∈ V, ‖x - y‖ / (2 * (V.card.choose 3 : ℝ) ^ 2) ≤ ⟪n, p - q⟫

/-- **A nopert with seven vertices is not thin.** If a solid with at most seven vertices is not Rupert, then its width in every direction is at least `1 / 2000` of its diameter.

Why: This is the proof of `NopertIsNotThin` with better numbers. There are at most 35 triples of vertices. -/
def SevenVertexNopertIsNotThin : Prop :=
  ∀ V : Finset ℝ³, V.card ≤ 7 → IsNopert V →
    ∀ x ∈ V, ∀ y ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ∃ p ∈ V, ∃ q ∈ V, ‖x - y‖ / 2000 ≤ ⟪n, p - q⟫

/-- **A limit of noperts is solid or a point.** Let `v k` be solids with at most `n` vertices that are not Rupert, and
suppose that the vertices converge to the points `w i`. If these are not all the same point, their convex hull has an
interior. So the noperts with `n` vertices and the diameter `1` stay away from the flat solids. -/
def LimitOfNopertsIsSolid : Prop :=
  ∀ (n : ℕ) (v : ℕ → Fin n → ℝ³) (w : Fin n → ℝ³),
    (∀ k, IsNopert (Finset.univ.image (v k))) →
    Filter.Tendsto v Filter.atTop (nhds w) → ∀ i j, w i ≠ w j → (interior (convexHull ℝ (Set.range w))).Nonempty

/-- The round cylinder about the third axis with the radius `1` and the height `2 a`. For a small `a` it is a coin. -/
def roundCylinder (a : ℝ) : Set ℝ³ := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ a}

/-- **A coin is not Rupert.** No round cylinder is Rupert. The height `2 a` may be as small as one likes. So `FlatSolidIsRupert` with a number that does not depend on `n` is false for convex bodies. -/
def CoinIsNotRupert : Prop :=
  ∀ a : ℝ, 0 ≤ a →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ roundCylinder a } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ roundCylinder a })

/-- The noperts spanned by `n` points, up to position and size: The first point is the origin, the diameter is `1`, the
hull of the points has an interior, and it is not Rupert. Points may coincide or lie in the hull of the others, so
noperts with fewer than `n` vertices are included. -/
def nopertsOfDiameterOne (n : ℕ) [NeZero n] : Set (Fin n → ℝ³) :=
  {v | v 0 = 0 ∧ Metric.diam (Set.range v) = 1 ∧ IsNopert (Finset.univ.image v)}

/-- **The noperts with at most `n` vertices form a compact family.** Each sequence of noperts spanned by `n` points,
scaled to the diameter `1`, has a subsequence that converges to a nopert. The limit is a solid, since flat solids are
Rupert (`LimitOfNopertsIsSolid`), and it is not Rupert, since being Rupert is an open condition. For `n ≤ 6` the family
is empty. The limit can have fewer vertices than the members of the sequence, if several points converge to one point
or a point converges to a point in the hull of the others; `RigidNopertVerticesCanBeSplit` gives such sequences, if a
nopert with its hypotheses exists. For `n = 7` this is impossible (`SevenVertexNopertVerticesStayApart`). -/
def NopertsAreCompact : Prop :=
  ∀ (n : ℕ) [NeZero n], IsCompact (nopertsOfDiameterOne n)

/-- **The vertices of a nopert with seven vertices stay apart.** There is a number `d > 0` such that in every nopert
spanned by seven points, each of the points has at least the distance `d` times the diameter from the hull of the
other six. So the seven points are the vertices of the nopert, and a limit of such noperts (of the diameter `1`) again
has seven vertices. -/
def SevenVertexNopertVerticesStayApart : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ v : Fin 7 → ℝ³, IsNopert (Finset.univ.image v) →
    ∀ i, ∀ p ∈ convexHull ℝ (v '' {i}ᶜ), d * Metric.diam (Set.range v) ≤ dist (v i) p

/-- **The faces of a nopert with seven vertices stay apart.** There is a number `d > 0` such that in every nopert
spanned by seven points, at most three of the points are closer to a supporting plane `⟪n, x⟫ = b` than `d` times the
diameter. So the nopert has only triangular faces (`AnySevenVertexNopertIsSimplicial`), and two faces with a common
edge stay away from a common plane: A limit of such noperts (of the diameter `1`) again has only triangular faces. -/
def SevenVertexNopertFacesStayApart : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ v : Fin 7 → ℝ³, IsNopert (Finset.univ.image v) →
    ∀ (n : ℝ³) (b : ℝ), ‖n‖ = 1 → (∀ i, ⟪n, v i⟫ ≤ b) →
      (Finset.univ.filter fun i => b - d * Metric.diam (Set.range v) < ⟪n, v i⟫).card ≤ 3

/-- **Flat noperts exist.** For every `ε > 0` and every large number `n` there is a solid with `n` vertices, two of
them with a distance of at least `1`, that lies between the planes `z = -ε` and `z = ε` and is not Rupert. It stays
so under all small moves of its vertices. The number of vertices has to grow when `ε` goes to `0`, see
`FlatSolidIsRupert`. The proof gives no explicit number `N` and no explicit solid. -/
def FlatNopertsExist : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³,
    (∀ i, |v i 2| ≤ ε) ∧ (∃ i j, 1 ≤ ‖v i - v j‖) ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < δ) → ¬ IsRupert (Finset.univ.image w)

/-- **No flatness is enough for all solids.** For every `c > 0` there is a solid that is not Rupert and lies between
two planes whose distance `w` is less than `c` times the distance of two of its vertices. So the number in
`FlatSolidIsRupert` has to depend on the number of vertices. -/
def NoFlatnessConstant : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (V : Finset ℝ³) (u : ℝ³) (b w : ℝ) (x y : ℝ³),
    IsNopert V ∧ ‖u‖ = 1 ∧
    (∀ v ∈ V, b ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ b + w) ∧ x ∈ V ∧ y ∈ V ∧ w < c * ‖x - y‖

/-- **A body that is widest in all directions of a plane is not Rupert.** Let `K` be a nonempty compact set whose
width is at most `d` in every direction, and equal to `d` in the directions orthogonal to `ν`. Then no shadow of `K`,
turned and shifted in any way, lies in the interior of a shadow of `K`. `K` need not be convex. For `ν = 0` this is
`ConstantWidthIsNotRupert`. An example is a body of constant width from which parts are cut off, such that the
farthest points in the directions orthogonal to `ν` remain. -/
def WidestInPlaneIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (d : ℝ) (ν : ℝ³), K.Nonempty → IsCompact K →
    (∀ u : ℝ³, ‖u‖ = 1 → Metric.diam ((fun p => ⟪u, p⟫) '' K) ≤ d) →
    (∀ u : ℝ³, ‖u‖ = 1 → ⟪u, ν⟫ = 0 → d ≤ Metric.diam ((fun p => ⟪u, p⟫) '' K)) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

/-- **A cut ball with a great circle is not Rupert.** Let `K` be a compact set in the ball with the center `z` and the
radius `r` that contains a great circle of the sphere, the one in the plane orthogonal to `ν`. Then no shadow of `K`,
turned and shifted in any way, lies in the interior of a shadow of `K`. Examples are the ball, a round disc, a flat
double cone, and the part of the ball between two parallel planes on different sides of the center. -/
def GreatCircleIsNotRupert : Prop :=
  ∀ (K : Set ℝ³) (z ν : ℝ³) (r : ℝ), 0 ≤ r → IsCompact K → K ⊆ Metric.closedBall z r →
    (∀ p : ℝ³, ‖p - z‖ = r → ⟪ν, p - z⟫ = 0 → p ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ({ o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆
        interior { proj_xy (Ro.toEuclideanLin p) | p ∈ K })

end FlatSolids

section TwoParallelTriangles

open scoped RealInnerProductSpace

/-- A tip `0`, a triangle `p 0`, `p 1`, `p 2`, and a second triangle that is parallel to the first one, reversed, and smaller by the factor `m`: its vertices are `H - m p i` with `H = h 0 p 0 + h 1 p 1 + h 2 p 2`.
The solids `0`, `p i`, `(z, x, x)`, `(x, z, x)`, `(x, x, z)` of `AffineSeptopertFamilyIsRupertOrSymmetric` are the case `h 0 = h 1 = h 2 = x`, `m = x - z`. -/
noncomputable def twoParallelTriangles (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ) : Finset ℝ³ :=
  {0, p 0, p 1, p 2, (h 0 - m) • p 0 + h 1 • p 1 + h 2 • p 2, h 0 • p 0 + (h 1 - m) • p 1 + h 2 • p 2, h 0 • p 0 + h 1 • p 1 + (h 2 - m) • p 2}

/-- **Two parallel triangles and a tip: a reflection.** Suppose that `p 0 - p 1` is perpendicular to `p 2`, and that `p 1` is not shorter than `p 0`. If the coefficient `h 0` is not much larger than `h 1`, precisely
if `(h 0 - h 1) ‖p 1 - p 0‖² ≤ (h 0 + h 1 - m) (‖p 1‖² - ‖p 0‖²)`, then the solid is Rupert. The only exception is `‖p 0‖ = ‖p 1‖`, `h 0 = h 1`: Then the solid may have a mirror that exchanges `p 0` and `p 1`.

The lengths can be very different, and the angles at the tip can be acute or obtuse.

Why: If `m < 1 / 2`, there is a view between `p 0`, `p 1`, `p 2` with a triangular shadow. Otherwise reflect the solid in the plane through `0` and `p 2` that is perpendicular to `p 1 - p 0`. The images of `p 0` and `p 1` are on
the line through `p 0` and `p 1`. Look nearly along the direction where the image of `p 1` is seen at the tip. Then the copy fits. The contacts are `0`, `p 2`, and in the two cases of equality one more vertex
(`CopyWithContactsInATriangleIsRupert`). -/
def TwoParallelTrianglesReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i) → h 0 < 1 → h 2 < 1 →
    ⟪p 0, p 2⟫ = ⟪p 1, p 2⟫ → ‖p 0‖ ≤ ‖p 1‖ → (‖p 0‖ ≠ ‖p 1‖ ∨ h 0 ≠ h 1) →
    (h 0 - h 1) * ‖p 1 - p 0‖ ^ 2 ≤ (h 0 + h 1 - m) * (‖p 1‖ ^ 2 - ‖p 0‖ ^ 2) → IsRupert (twoParallelTriangles p h m)

/-- **Two parallel triangles and a tip: necessary conditions.** If such a solid is not Rupert, then the second triangle is at least half as large as the first one, and the three products `⟪p i, p j⟫` are equal and not positive.
The lengths of the `p i` can be different.

Why: If one of these conditions fails, then there is a view with a triangular shadow, or a unimodal view: along an edge at the tip, or along the parallel edges of the two triangles. -/
def ParallelTrianglesNopertEqualProducts : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) →
    ¬ IsRupert (twoParallelTriangles p h m) → 1 / 2 ≤ m ∧ ⟪p 0, p 1⟫ ≤ 0 ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- **Two parallel triangles and a tip: the tip is straight above the center.** If such a solid is not Rupert, then the vector `H = h 0 p 0 + h 1 p 1 + h 2 p 2` from the tip toward the center of the similarity of the two triangles is perpendicular to their planes.
By `ParallelTrianglesNopertEqualProducts` it goes through the orthocenter of the first triangle. So the lengths of the `p i` are determined by the coefficients, up to one number.

Why: Look next to the direction from `p i` to `p j`, so that the outline is `0`, `p j`, `H - m p k`, `H - m p i`, `p k`. If `⟪H, p i⟫ < ⟪H, p j⟫`, then `FreePentagonLocally` applies. -/
def ParallelTrianglesNopertTipAboveCenter : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 →
    ¬ IsRupert (twoParallelTriangles p h m) → ∀ i j : Fin 3, ⟪h 0 • p 0 + h 1 • p 1 + h 2 • p 2, p i - p j⟫ = 0

/-- **Two parallel triangles and a tip: three families of inequalities.** Suppose that such a solid is not Rupert. By `ParallelTrianglesNopertEqualProducts` the products `⟪p i, p j⟫` have one value `-t`.
Write `W i = ‖p i‖² + t` and `R = h 0 + h 1 + h 2 - m - 1`. Then the three inequalities hold for all orders `i`, `j`, `k` of the three indices. The coefficients and the lengths are arbitrary.

Why: Each inequality comes from one direction. If the inequality fails, then there is a unimodal view close to this direction.
The first one: along `(h i + m - 1) p i + (h j - m) p j + (h k - m) p k`. The outline has the four vertices `p i`, `p j`, `H - m p i`, `p k`, and the diagonal from `p i` is in front of the other one.
The second one: along `W j p i + W i p j`, where `p i` and `p j` have the same depth. The first inequality gives the outline with five vertices.
The third one: from `p k` to `H - m p j`. These two vertices are at the same place in the picture, and a small tilt hides `p k`. -/
def TwoParallelTrianglesNopertInequalities : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m t : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 → t = -⟪p 0, p 1⟫ →
    ¬ IsRupert (twoParallelTriangles p h m) → ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    (h j - m) * (‖p j‖ ^ 2 + t) ≤ (h i + m - 1) * (‖p i‖ ^ 2 + t) ∧
    t * (h 0 + h 1 + h 2 - m - 1) * ((‖p i‖ ^ 2 + t) + (‖p j‖ ^ 2 + t)) ≤ (h i + h j - m - 1) * ((‖p i‖ ^ 2 + t) * (‖p j‖ ^ 2 + t)) ∧
    h i * (h i - m) * (‖p i‖ ^ 2 + t) ≤ (1 - h j) * (h j - m) * (‖p j‖ ^ 2 + t) + h k * (1 - h k) * (‖p k‖ ^ 2 + t) + t * (h 0 + h 1 + h 2 - m - 1) ^ 2

/-- **Uniqueness of the family of the Septopert among all solids with two parallel triangles and a tip.** There is no bound for the coefficients, the lengths, or the angles. If the solid is not Rupert, then it is in the
family of the Septopert: the three `h i` are equal, and the three vectors have the same length and the same angles.

Why: By `ParallelTrianglesNopertEqualProducts` and `TwoParallelTrianglesNopertInequalities` there are many inequalities between the coefficients and the lengths. By `TwoParallelTrianglesReflectionIsRupert` the longer
of two vectors has the smaller coefficient. Suppose that the `h i` are not all equal. If one of the `h i - m` is small, then two sides of a copy slide along two sides of the solid. Otherwise take the shortest vector `p i`
and the longest vector `p j`. By `ParallelTrianglesNopertTipAboveCenter` the lengths are determined by the coefficients, up to one number, and `ChordAndTwoVerticesIsRupert` applies to the chord from `p i` to `p j`. -/
def TwoParallelTrianglesAreRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (h : Fin 3 → ℝ) (m : ℝ), LinearIndependent ℝ p → 0 < m → (∀ i, m < h i ∧ h i < 1) → 1 + m < h 0 + h 1 + h 2 →
    ¬ IsRupert (twoParallelTriangles p h m) →
    (h 0 = h 1 ∧ h 1 = h 2) ∧ (‖p 0‖ = ‖p 1‖ ∧ ‖p 1‖ = ‖p 2‖) ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- A tip `0`, a triangle `p 0`, `p 1`, `p 2`, and three more points `∑ j, q i j • p j`. -/
noncomputable def tipAndTwoTriangles (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Finset ℝ³ := {0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j

/-- Conditions for the coefficients of the second triangle in `tipAndTwoTriangles`. Write `A i = ∑ j, q i j • p j`. The coefficients are positive, and in each column the diagonal one is the smallest:
Among the three `A l`, the point `A i` is the closest one to the face `0`, `p j`, `p k`. This gives the face `p j`, `p k`, `A i`. The row sums are equal and larger than `1`: The planes of the two triangles are parallel, and the second one is farther from the tip.
By the last inequality, the plane through `p i`, `A j`, `A k` meets the rays from `0` through `p j` and `p k`.

The solids `twoParallelTriangles p h m` with `0 < m < h i < 1` and `1 + m < h 0 + h 1 + h 2` satisfy these conditions. The second triangle can be distorted: No side has to be parallel to a side of the first triangle. -/
def TwoTrianglesInParallelPlanes (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < q i i) ∧ (∀ i j, i ≠ j → q j j < q i j) ∧ 1 < ∑ j, q 0 j ∧ (∀ i j, ∑ l, q i l = ∑ l, q j l) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i)

end TwoParallelTriangles

section OffAxisTip

open scoped RealInnerProductSpace

/-- **A Nopert over six symmetric vertices is symmetric.** The six vertices and `T` are as in `TipOffTheAxisIsRupert`. If the solid is not Rupert, then `T = (t, t, t)`. So every permutation of the coordinates is a symmetry of the solid. Also `x ^ 2 + 2 d x ≤ x + d`, and
`t = 0` or `t (4 x + 2 d - 2) ≤ d + x - 1`. For `d = 2 / 7` and `x = 11 / 14` this is `t ≤ 1 / 24`.

Why: This combines `TipOffTheAxisIsRupert`, `EveryTipBeyondTheEdgeWallLocally` and `TipAwayFromTheApexLocally`. -/
def NopertWithSymmetricBaseIsSymmetric : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 →
    ¬ IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T} →
      T 0 = T 1 ∧ T 1 = T 2 ∧ x ^ 2 + 2 * d * x ≤ x + d ∧ (0 < T 0 → T 0 * (4 * x + 2 * d - 2) ≤ d + x - 1)

end OffAxisTip

section CyclesOfArrows

open scoped RealInnerProductSpace

/-! ## Right-angled solids: cycles of arrows and cyclic coordinates -/

/-- **An equal-length right-angled solid that is not Rupert has nested rows.** The three edges `p l` are perpendicular and have the same length, the faces are as in
`RightSolidEqualLengthsRupertByTwoBumps`, and the tip `∑ l, t l • p l` satisfies `0 ≤ t l` and `∑ l, t l < 1`. Let `c a = q a a / (∑ m, q a m - 1)` be the piercing number of the
row `a`, let `S a` be the sum of its two entries off the diagonal minus `1`, and let `d a` be their difference in absolute value. If the solid is not Rupert, then:
* The piercing numbers have a sum of at most `1`.
* For any two rows, `|S a - S b| ≤ |S a * d b - S b * d a|`. That is, the intervals from `(1 - d a) / S a` to `(1 + d a) / S a` are nested.
* If the entries off the diagonal are smaller than `1`, then the piercing numbers are almost equal when the `d a` are: If `c i` is the smallest and `c r` the largest one, `d a ≤ D < 1` and
`d a - d b ≤ E`, then `(c r - c i) * c i * (1 - D) ^ 2 ≤ (1 - ∑ a, c a) * (1 - c i) * E`.
* In particular, if moreover the sum of the piercing numbers is `1`, then they are all equal.

Why: The first one is `RightSolidWithPiercingSumAboveOneLocally`. For the others use `RightSolidRupertByTwoBumpsOnTriangle`, and only two views of the rectangle of allowed
views: close to the axis (for the second), and close to the corner where the two other coordinates are the largest possible ones (for the third). -/
def EqualLengthSolidIsNotRupertHasNestedRows : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (ℓ : ℝ), 0 < ℓ → (∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → ¬ IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) →
    ∀ c S d : Fin 3 → ℝ, (∀ a, c a = q a a / (∑ m, q a m - 1)) → (∀ a, S a = ∑ m, q a m - q a a - 1) → (∀ a, d a = |q a (a + 1) - q a (a + 2)|) →
      ∑ a, c a ≤ 1 ∧ (∀ a b, |S a - S b| ≤ |S a * d b - S b * d a|) ∧
      ((∀ a b, a ≠ b → q a b < 1) →
        (∀ i r, (∀ a, c i ≤ c a) → (∀ a, c a ≤ c r) → ∀ D E, (∀ a, d a ≤ D) → D < 1 → (∀ a b, d a - d b ≤ E) →
          (c r - c i) * c i * (1 - D) ^ 2 ≤ (1 - ∑ a, c a) * (1 - c i) * E) ∧
        (∑ a, c a = 1 → ∀ a b, c a = c b))

/-- **A right-angled solid with cyclic coordinates that is not Rupert is in the symmetric family.** The solid and the conditions for the faces are as in
`RightSolidWithCyclicCoordinatesRupert`: the entries off the diagonal are cyclic, and the diagonal and the lengths are arbitrary. The tip `∑ l, t l • p l` satisfies `0 ≤ t l` and
`∑ l, t l < 1`. If the solid is not Rupert, then the three lengths are equal, the three diagonal entries are equal, all six entries off the diagonal are equal to `q 0 1`, and the tip is on the axis
(`t 0 = t 1 = t 2`). So the solid has the symmetries of the family of the SeptopertM7: a third turn and three mirrors. Moreover `x ^ 2 + 2 d x ≤ x + d` for `d = q 0 0` and `x = q 0 1`, and `t 0 = 0`
or `t 0 * (4 x + 2 d - 2) ≤ d + x - 1`.

Why: Outside the family use `CyclicRightAngledSolidOffFamilyRupert`. A member of the family is similar to a solid of `NopertWithSymmetricBaseIsSymmetric`, which covers
the tip. -/
def CyclicRightNopertIsSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ), (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    ∀ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0] →
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    q 0 1 = q 1 2 → q 1 2 = q 2 0 → q 1 0 = q 2 1 → q 2 1 = q 0 2 →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
      ¬ IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) →
      (∀ a b, L a = L b) ∧ (∀ a b, q a a = q b b) ∧ (∀ a b, a ≠ b → q a b = q 0 1) ∧ (∀ a b, t a = t b) ∧
        q 0 1 ^ 2 + 2 * q 0 0 * q 0 1 ≤ q 0 1 + q 0 0 ∧ (0 < t 0 → t 0 * (4 * q 0 1 + 2 * q 0 0 - 2) ≤ q 0 0 + q 0 1 - 1)

end CyclesOfArrows

section TripodSolids

open scoped RealInnerProductSpace

/-- The vertices `0`, `p l` and `q l 0 • p 0 + q l 1 • p 1 + q l 2 • p 2`, for `l = 0, 1, 2`. -/
noncomputable def tripodSolid (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Finset ℝ³ :=
  open Classical in
  {0, p 0, p 1, p 2, q 0 0 • p 0 + q 0 1 • p 1 + q 0 2 • p 2, q 1 0 • p 0 + q 1 1 • p 1 + q 1 2 • p 2, q 2 0 • p 0 + q 2 1 • p 1 + q 2 2 • p 2}

/-- **A permuted copy of a solid with three edges at a vertex.** The vertices are `0`, `p l` and `A l = ∑ n, q l n • p n`. An isometry `g` fixes `0` and maps `p (τ n)` to `p n`, where `τ` permutes the three
indices. So the copy `g (A l)` has the coordinate `q l (τ n)` at `p n`. Let `i`, `j`, `k` be the three indices and `a = q i`. For each row `l`, let `e = q l (τ i)`, `u = q l (τ j)`, `v = q l (τ k)`, and let `u`, `v`
be positive. Suppose that
`a k * (u - 1) + (1 - a j) * v` and `a j * (v - 1) + (1 - a k) * u`
are both negative. If one of them is zero, the tie is broken by
`β * (a i * v - e * a k) + γ * (a i * (1 - u) - e * (1 - a j)) < 0`, or
`β * (a i * (1 - v) - e * (1 - a k)) + γ * (a i * u - e * a j) < 0`.
Here `β`, `γ` are any two numbers of the same sign, the same for all rows. If `a i ≠ 0`, `0 < a j`, `0 < a k` and `1 < a j + a k`, then the solid is Rupert.

Why: Look along `p i + c β • p j + c γ • p k` with a small `c > 0`. The solid and the copy have `0`, `p 0`, `p 1`, `p 2` in common. The shadow of the tetrahedron `0`, `p j`, `p k`, `A i` is a quadrilateral, and the two
inequalities say that the shadow of `g (A l)` is strictly inside it. If `β > 0`, the point `0` is strictly inside the shadow of the solid, and the three `p n` are contacts. If `β < 0`, the point `p i` is strictly inside,
and the contacts are `0`, `p j`, `p k` (`CopyWithContactsInATriangleIsRupert`).

`MovedVertexInSeptopertFamilyIsRupert` is a case of this: there `β = γ = -1`. -/
def PermutedTripodCopyInQuadrilateralRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) (i j k : Fin 3) (β γ : ℝ), LinearIndependent ℝ p →
    (∀ l n, ⟪p (τ l), p (τ n)⟫ = ⟪p l, p n⟫) → i ≠ j → i ≠ k → j ≠ k → 0 < β * γ →
    q i i ≠ 0 → 0 < q i j → 0 < q i k → 1 < q i j + q i k →
    (∀ l, 0 < q l (τ j) ∧ 0 < q l (τ k) ∧
      (q i k * (q l (τ j) - 1) + (1 - q i j) * q l (τ k) < 0 ∨
        q i k * (q l (τ j) - 1) + (1 - q i j) * q l (τ k) = 0 ∧
          β * (q i i * q l (τ k) - q l (τ i) * q i k) + γ * (q i i * (1 - q l (τ j)) - q l (τ i) * (1 - q i j)) < 0) ∧
      (q i j * (q l (τ k) - 1) + (1 - q i k) * q l (τ j) < 0 ∨
        q i j * (q l (τ k) - 1) + (1 - q i k) * q l (τ j) = 0 ∧
          β * (q i i * (1 - q l (τ k)) - q l (τ i) * (1 - q i k)) + γ * (q i i * q l (τ j) - q l (τ i) * q i j) < 0)) →
    IsRupert (tripodSolid p q)

/-- **Three more vertices inside the triangle.** The vertices are `0`, `p l` and `∑ n, q l n • p n`, where the `p n` are linearly independent. There is no condition on lengths or angles. Let `i`, `j`, `k` be the three
indices. Suppose that for each row `l` the coordinates `q l j`, `q l k` are positive and `q l j + q l k < 1`, or `q l j + q l k = 1` and `0 < q l i`. Then the solid is Rupert.

Why: Look nearly along `p i`. The shadow is the triangle `p i`, `p j`, `p k`, and all other vertices are strictly inside (`CopyWithContactsInATriangleIsRupert`, the copy is the solid itself). -/
def TripodWithPointsInATriangleIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → i ≠ j → i ≠ k → j ≠ k →
    (∀ l, 0 < q l j ∧ 0 < q l k ∧ (q l j + q l k < 1 ∨ q l j + q l k = 1 ∧ 0 < q l i)) → IsRupert (tripodSolid p q)

/-- **Equal edges, equal angles, and one common coordinate.** The three `p l` have the same length and pairwise the same angle. The vertex `A l` has the coordinate `z l` at `p l` and the coordinate `x` at the other two,
with `x ≤ 1` and `0 < z l ≤ x`. If `x ≤ 1/2`, or if the `z l` are not all equal, then the solid is Rupert. For `x > 1/2` and equal `z l`, nothing is claimed; some of these solids are Noperts.

Why: If `x ≤ 1/2`, use `TripodWithPointsInATriangleIsRupert`. Otherwise let `z i` be a smallest and `z m` a larger coordinate, and use `PermutedTripodCopyInQuadrilateralRupert` with the exchange of `i` and `m`.
The point `g (A m)` then has the same place on the screen as `A i` in the view `p i`, and the tie is broken because `z i < z m`. -/
def TripodWithOneCommonCoordinateIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (x : ℝ) (z : Fin 3 → ℝ), LinearIndependent ℝ p → (∀ l, ‖p l‖ = ‖p 0‖) → ⟪p 0, p 1⟫ = ⟪p 0, p 2⟫ → ⟪p 0, p 2⟫ = ⟪p 1, p 2⟫ →
    x ≤ 1 → (∀ l, 0 < z l ∧ z l ≤ x) → (x ≤ 1 / 2 ∨ ∃ l n, z l ≠ z n) →
    IsRupert (tripodSolid p fun l n => if l = n then z l else x)

end TripodSolids

section SolidsWithASkewSymmetry

/-- **A solid with a skew symmetry is Rupert.** An affine map `T` takes the solid onto itself. It changes the scalar product of two edge vectors `x` and
`y` by `⟪L x, L y⟫ - ⟪x, y⟫`, where `L` is the linear part of `T`. Suppose that no `x ≠ 0` has the change `0` with all `y`. Then the solid is Rupert.
The number of vertices and the order of `T` are arbitrary, and `T` may be a reflection.

The picture: The solid has a combinatorial symmetry that is realized by an affine map, but this map is not a motion. In suitable directions it
stretches, in others it shrinks. If all three of these directions change their length, then `T` or its inverse makes all segments in some plane
longer.

Why: The change of the squared length `‖L x‖² - ‖x‖²` is a quadratic form with three nonzero signs, so two of them are equal. If two are positive,
then `T` makes all segments parallel to a plane longer, and `AffineSelfMapIsRupert` applies. If two are negative, then the inverse of `T` does this on
the image of the plane.

Example: Take a tip at `0`, the three points `(1, 0, 0)`, `(0, 2, 0)`, `(0, 0, 3)` and three more points that are permuted with them, as in
`tipAndTwoTriangles`. The linear map that permutes the three axis points changes their squared lengths by `3`, `5` and `-8`.

The Septopert has a third of a turn, but this is a motion: The change is `0` for all `x` and `y`, so the hypothesis fails. The same holds for each
true symmetry. -/
def SolidWithASkewSymmetryIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (T : ℝ³ →ᵃ[ℝ] ℝ³),
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → T '' convexHull ℝ (V : Set ℝ³) = convexHull ℝ (V : Set ℝ³) →
    (∀ x : ℝ³, x ≠ 0 → ∃ y : ℝ³, ⟪T.linear x, T.linear y⟫ ≠ ⟪x, y⟫) →
    IsRupert V

/-- **A tip and two triangles with a skew third of a turn is Rupert.** The solid `tipAndTwoTriangles p q` has the tip `0`, the corners `p i`, and the
points with the coefficients `q i j`. Suppose that the coefficients are cyclic: `q (i+1) (j+1) = q i j`. Then the linear map with `p i ↦ p (i+1)`
takes the solid onto itself. It changes the scalar products of the `p i` by the matrix `⟪p (i+1), p (j+1)⟫ - ⟪p i, p j⟫`. If its determinant is not
`0`, then the solid is Rupert. No order of the coefficients and no sign is needed.

Why: `SolidWithASkewSymmetryIsRupert`.

Example: `p = (1, 0, 0), (0, 2, 0), (0, 0, 3)`. The matrix is diagonal with the entries `3`, `5`, `-8`.

For the Septopert the three edges at the tip have the same length and the same angles, so the matrix is `0`. -/
def TipAndTwoTrianglesWithASkewTurnIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ p → (∀ i j, q (i + 1) (j + 1) = q i j) →
    (Matrix.of fun i j : Fin 3 => ⟪p (i + 1), p (j + 1)⟫ - ⟪p i, p j⟫).det ≠ 0 →
    IsRupert (tipAndTwoTriangles p q)

end SolidsWithASkewSymmetry

end MinimalityExtra
