module

public import MinimalityExtra.Statements.Basics

/-!
# Passages in general

Facts about the Rupert property with no first-order assumption. Start with `ClearanceStable`,
`NoOppositeViewPassage` and `RupertIffSomeLiftMovesInside`, which describes the property by giving the vertices
fourth coordinates. These are solids in three dimensions; the fourth dimension is only a tool. Solids in `ℝ⁴` are in
`Nopert4D` and `NopertND`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-!
## Stability of the Rupert property

A passage survives small changes of the hull, at a rate given by its clearance.
-/

section Stable

/-- `W` has a passage with *clearance* `δ`: A closed `δ`-ball about each point of the inner shadow
lies in the outer shadow. -/
def HasClearance (W : Finset ℝ³) (δ : ℝ) : Prop :=
  ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ p ∈ convexHull ℝ (W : Set ℝ³),
    Metric.closedBall (inner_offset + proj_xy (inner_rotation.toEuclideanLin p)) δ ⊆
      { proj_xy (outer_rotation.toEuclideanLin q) | q ∈ convexHull ℝ (W : Set ℝ³) }

/-- **Clearance is stable.** A passage of `W` with clearance `δ` gives a passage of any `V` that
differs from `W` by less than `δ`, where the difference is the sum of the two one-sided distances
between the point sets and the hulls. -/
def ClearanceStable : Prop :=
  ∀ (V W : Finset ℝ³) (δ ε₁ ε₂ : ℝ), HasClearance W δ →
    (∀ v ∈ V, ∃ q ∈ convexHull ℝ (W : Set ℝ³), dist v q ≤ ε₁) →
    (∀ w ∈ W, ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist w q ≤ ε₂) →
    ε₁ + ε₂ < δ → IsRupert V

/-- **Rupert near few points.** Every finite set Hausdorff-close to a set of at most six points is
Rupert, whatever its size, unless those points are close to collinear. The distance `ε` depends only
on `r`, a lower bound on twice the area of a triangle of `W`, for `W` in the unit ball. -/
def RupertNearFewPoints : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ V W : Finset ℝ³, W.card ≤ 6 → (∀ w ∈ W, ‖w‖ ≤ 1) →
    (∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, r ≤ ‖cross (b - a) (c - a)‖) →
    (∀ v ∈ V, ∃ q ∈ convexHull ℝ (W : Set ℝ³), dist v q ≤ ε) →
    (∀ w ∈ W, ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist w q ≤ ε) → IsRupert V

/-- **Close vertices make a 7-vertex polytope Rupert.** Merging two nearly equal vertices leaves at
most six points, so `RupertNearFewPoints` applies. Hence a 7-vertex Nopert in the unit ball that
contains a triangle of area at least `r / 2` has all its vertices at least `ε(r)` apart. The bound
comes from compactness and is not explicit. -/
def CloseVerticesRupert : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ V : Finset ℝ³, V.card ≤ 7 → (∀ v ∈ V, ‖v‖ ≤ 1) →
    (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, r ≤ ‖cross (b - a) (c - a)‖) →
    (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ dist x y < ε) → IsRupert V

/-- `L` *passes through* `W`: Some pose puts the shadow of `conv L` inside the interior of a shadow
of `conv W`. `IsRupert` is the case `L = W`. -/
def PassesThrough (L W : Finset ℝ³) : Prop :=
  ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  let inner_shadow :=
    { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (L : Set ℝ³) }
  let outer_shadow :=
    { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³) }
  inner_shadow ⊆ interior outer_shadow

/-- **Sandwich.** If `conv W ⊆ conv K ⊆ conv L` and `L` passes through `W`, then `K` is Rupert. The
same pose works, since `K` has a smaller inner shadow than `L` and a larger outer shadow than `W`.
-/
def RupertSandwich : Prop :=
  ∀ W K L : Finset ℝ³,
    convexHull ℝ (W : Set ℝ³) ⊆ convexHull ℝ (K : Set ℝ³) →
    convexHull ℝ (K : Set ℝ³) ⊆ convexHull ℝ (L : Set ℝ³) →
    PassesThrough L W → IsRupert K

/-- **Cylinder extension.** A passage of `K₀` through itself survives adding any point `y` that, in
the inner pose, still projects into the interior of the outer shadow. The inner shadow grows only by
its hull with that point, and the outer shadow does not shrink. -/
def CylinderExtension : Prop :=
  ∀ (K₀ : Finset ℝ³) (Ri Ro : Matrix (Fin 3) (Fin 3) ℝ),
    Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ o : EuclideanSpace ℝ (Fin 2),
    { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ (K₀ : Set ℝ³) } ⊆
      interior { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K₀ : Set ℝ³) } →
    ∀ y : ℝ³,
      o + proj_xy (Ri.toEuclideanLin y) ∈
        interior { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K₀ : Set ℝ³) } →
      IsRupert (insert y K₀)

end Stable

/-! ## Opposite views -/

section OppositeView

/-- **No isometric copy in its own interior.** A nonempty compact set in the plane cannot be mapped
into its interior by a map that preserves distances on it. No convexity is needed: The diameter
could not be preserved. -/
def NoIsometricCopyInInterior : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin 2)), IsCompact B → B.Nonempty →
    ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ B, ∀ y ∈ B, dist (φ x) (φ y) = dist x y) → ¬ φ '' B ⊆ interior B

/-- **No passage has opposite views.** If the inner and outer copies are viewed along opposite
directions, the inner shadow is a congruent copy of the outer one, and a compact set has no
congruent copy in its interior. The views are opposite when the third coordinate of each inner
rotated point is the negative of the outer one. `vs` must be nonempty, since the empty set lies in
every interior. -/
def NoOppositeViewPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    (∀ p : ℝ³, inner_rotation.toEuclideanLin p 2 = - outer_rotation.toEuclideanLin p 2) →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

end OppositeView

/-! ## Symmetry of passages -/

/-- The passage of `K` through itself with inner rotation `Ri`, offset `o` and outer rotation `Ro`
has *margin* `δ`: The closed `δ`-ball about each point of the inner shadow lies in the outer shadow.
`HasClearance K δ` says that some passage has this property. -/
def PassageMargin (K : Finset ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) : Prop :=
  ∀ p ∈ convexHull ℝ (K : Set ℝ³),
    Metric.closedBall (o + proj_xy (Ri.toEuclideanLin p)) δ ⊆
      { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) }

/-- **The symmetry group acts on passages, on both bodies separately.** Replacing the inner body by
its image under one symmetry of `K`, and the outer body by its image under another, gives a passage
with the same shadows, so the same margin. Symmetries can have determinant `-1`: The factor
`diag(1,1,det)` flips the axis perpendicular to the screen, which does not change the projection and
keeps the rotation proper. -/
def PassageSymmetry : Prop :=
  ∀ (K : Finset ℝ³) (g h : Matrix (Fin 3) (Fin 3) ℝ),
    g ∈ Matrix.orthogonalGroup (Fin 3) ℝ → h ∈ Matrix.orthogonalGroup (Fin 3) ℝ →
    (∀ v ∈ K, g.toEuclideanLin v ∈ K) → (∀ v ∈ K, h.toEuclideanLin v ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Ri' = Matrix.diagonal ![1, 1, h.det] * Ri * h.transpose ∧
        Ro' = Matrix.diagonal ![1, 1, g.det] * Ro * g.transpose ∧
        { o + proj_xy (Ri'.toEuclideanLin p) | p ∈ convexHull ℝ (K : Set ℝ³) } =
          { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ (K : Set ℝ³) } ∧
        { proj_xy (Ro'.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) } =
          { proj_xy (Ro.toEuclideanLin q) | q ∈ convexHull ℝ (K : Set ℝ³) } ∧
        ∀ δ : ℝ, PassageMargin K Ri' o Ro' δ ↔ PassageMargin K Ri o Ro δ

/-- **Mirror case: four passages from one.** If `K` has a symmetry `S` of determinant `-1`, such as
a mirror, a passage of margin `δ` gives three more of margin `δ` with the same offset: the flip
(inner body mirrored), the tip (outer body mirrored), and both. This is `PassageSymmetry` with `g`
and `h` in `{1, S}`. -/
def MirrorFourPassages : Prop :=
  ∀ (K : Finset ℝ³) (S : Matrix (Fin 3) (Fin 3) ℝ),
    S ∈ Matrix.orthogonalGroup (Fin 3) ℝ → S.det = -1 → (∀ v ∈ K, S.toEuclideanLin v ∈ K) →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Ri' = Matrix.diagonal ![1, 1, -1] * Ri * S.transpose ∧
        Ro' = Matrix.diagonal ![1, 1, -1] * Ro * S.transpose ∧
        ∀ δ : ℝ, PassageMargin K Ri o Ro δ →
          PassageMargin K Ri' o Ro δ ∧ PassageMargin K Ri o Ro' δ ∧ PassageMargin K Ri' o Ro' δ

section EqualWidth

/-- **No passage with equal widths.** If the inner and outer shadows of a nonempty convex body have
the same width in some direction of the screen, then the inner shadow, however it is translated,
does not fit in the interior of the outer one. -/
def NoEqualWidthPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ m : EuclideanSpace ℝ (Fin 2), ‖m‖ = 1 →
    Metric.diam { inner ℝ m (proj_xy (inner_rotation.toEuclideanLin p)) | p ∈ convexHull ℝ (vs : Set ℝ³) } =
      Metric.diam { inner ℝ m (proj_xy (outer_rotation.toEuclideanLin p)) | p ∈ convexHull ℝ (vs : Set ℝ³) } →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

/-- **No picture-symmetric passage.** Call a pair of poses picture-symmetric about a unit vector
`n` of space if both rotations send `n` into the screen, to the same direction up to sign, or both
send `n` to the view axis, so that both views are along `n`. For any nonempty convex body, such a
pair is never a passage. The body need not have a mirror with normal `n`. -/
def PictureSymmetricPoseNoPassage : Prop :=
  ∀ vs : Finset ℝ³, vs.Nonempty →
  ∀ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ inner_offset : EuclideanSpace ℝ (Fin 2),
  ∀ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ n : ℝ³, ‖n‖ = 1 →
    ((outer_rotation.toEuclideanLin n 2 = 0 ∧ inner_rotation.toEuclideanLin n 2 = 0 ∧
        (proj_xy (inner_rotation.toEuclideanLin n) = proj_xy (outer_rotation.toEuclideanLin n) ∨
         proj_xy (inner_rotation.toEuclideanLin n) = - proj_xy (outer_rotation.toEuclideanLin n))) ∨
     ((outer_rotation.toEuclideanLin n 2) ^ 2 = 1 ∧ (inner_rotation.toEuclideanLin n 2) ^ 2 = 1)) →
    ¬ ({ inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) } ⊆
        interior { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ convexHull ℝ (vs : Set ℝ³) })

end EqualWidth

section ByWayOfAFourthDimension

/-! ## Rupert in four dimensions, and as a condition on distances

These are solids in three dimensions; the fourth dimension is only a tool. Solids in `ℝ⁴` are in `Nopert4D`
and `NopertND`. -/

/-- **A solid is Rupert if and only if, after giving its vertices heights in a fourth dimension, an isometry of the space of four
dimensions moves all of them over the interior of the solid.** The vertex `x` gets the height `k x`, and `g` is an isometry of `ℝ⁴`.
The first three coordinates of the point `g (x, k x)` (that is, `NopertND.proj` of it) have to be in the interior of the solid.
Nothing is asked about the fourth coordinate.

Why: For a passage, complete each of the two projections to a rotation. The heights are the depths of the inner points in the outer
copy, and `g` exchanges the depth with the height. For the converse, there is a plane of directions on which both the projection
forgetting the fourth coordinate, and the same after `g`, do nothing. These two projections give the screens. There is one exception:
If `g` keeps the fourth direction, then the first three coordinates of `g (x, k x)` give an isometry of space that moves the solid into
its interior, which the longest segment of the solid does not allow. -/
def RupertIffSomeLiftMovesInside : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (IsRupert V ↔ ∃ (k : ℝ³ → ℝ) (g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)), Isometry g ∧
      ∀ x ∈ V, (NopertND.proj (g !₂[x 0, x 1, x 2, k x]) : ℝ³) ∈ interior (convexHull ℝ (V : Set ℝ³)))

/-- **A solid is Rupert if an affine map takes its vertices into the interior, and changes the lengths by two squares of linear
forms.** The map is `T`, and `a` and `w` are vectors. The condition says that `v ↦ (T.linear v, ⟪w, v⟫)` and `v ↦ (v, ⟪a, v⟫)`
give the same length to each `v`. With `a = 0` this says that `T.linear` with the further row `w` is an isometry into `ℝ⁴`.
Compare `AffineSelfMapIsRupert`, which asks only that `T` takes the solid into itself and makes a plane of segments longer.

Why: In `RupertIffInteriorPointsMatchDistances`, take `y = T`, `h x = ⟪w, x⟫` and `k x = ⟪a, x⟫`. -/
def AffineMapWithTwoSquaresIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (T : ℝ³ →ᵃ[ℝ] ℝ³) (a w : ℝ³),
    (∀ x ∈ V, T x ∈ interior (convexHull ℝ (V : Set ℝ³))) →
    (∀ v : ℝ³, ‖T.linear v‖ ^ 2 + ⟪w, v⟫ ^ 2 = ‖v‖ ^ 2 + ⟪a, v⟫ ^ 2) → IsRupert V

end ByWayOfAFourthDimension

section SevenHeights

/-! ## Seven vertices: every list of heights is one fold -/

/-- **On a simplicial solid with seven vertices, every list of heights is, up to sign, the maximum of two affine functions.**
The vertices are `x i`, and `k i` are any seven numbers. The first hypothesis says that each `x i` is a vertex, the second that
no plane with the solid on one side of it contains four vertices. The sign `s` is `1` or `-1`, and `l` and `m` are affine
functions with `s * k i = max (l (x i)) (m (x i))`. Moreover `l` is attained on a set `I` of four vertices and `m` on a set `J`
of four vertices, and the two sets have one vertex in common.

Why: Lift each vertex to the point `(x i, k i)` of `ℝ⁴`. The claim is that two lower faces, or two upper faces, of the lifted
polytope contain all seven points. For generic heights the seven points have a two dimensional space of affine dependencies,
which says which four points are faces. Only the order of the slopes and seven signs matter, and the finitely many cases are
checked by computation. The general case is a limit. With eight vertices this fails: `EightHeightsNeedNotBeOneFold`. -/
def SevenHeightsAreOneFold : Prop :=
  ∀ x : Fin 7 → ℝ³, (∀ i, x i ∉ convexHull ℝ (x '' {i}ᶜ)) →
    (∀ (w : ℝ³) (c : ℝ), w ≠ 0 → (∀ i, ⟪w, x i⟫ ≤ c) → {i | ⟪w, x i⟫ = c}.ncard ≤ 3) →
    ∀ k : Fin 7 → ℝ, ∃ (s : ℝ) (l m : ℝ³ →ᵃ[ℝ] ℝ) (I J : Finset (Fin 7)), (s = 1 ∨ s = -1) ∧
      I.card = 4 ∧ J.card = 4 ∧ I ∪ J = Finset.univ ∧ (I ∩ J).card = 1 ∧
      (∀ i, s * k i = max (l (x i)) (m (x i))) ∧ (∀ i ∈ I, s * k i = l (x i)) ∧ (∀ i ∈ J, s * k i = m (x i))

/-- **With eight vertices there is a simplicial solid and a list of heights that is not the maximum of two affine functions, and
neither is its negative.** The hypotheses on the vertices are those of `SevenHeightsAreOneFold`.

Why: The eight points are `±(1,0,0)`, `±(0,1,0)`, `±(0,0,1)` and `±(1,1,1)/2`, with heights `0` on the first six and `±1` on the
last two. The lifted polytope is a cross polytope of `ℝ⁴`, and its faces that together contain all eight points are opposite, so
one is a lower face and the other an upper face. -/
def EightHeightsNeedNotBeOneFold : Prop :=
  ∃ (x : Fin 8 → ℝ³) (k : Fin 8 → ℝ), (∀ i, x i ∉ convexHull ℝ (x '' {i}ᶜ)) ∧
    (∀ (w : ℝ³) (c : ℝ), w ≠ 0 → (∀ i, ⟪w, x i⟫ ≤ c) → {i | ⟪w, x i⟫ = c}.ncard ≤ 3) ∧
    ∀ (s : ℝ) (l m : ℝ³ →ᵃ[ℝ] ℝ), s = 1 ∨ s = -1 → ¬ ∀ i, s * k i = max (l (x i)) (m (x i))

/-- **A simplicial solid with seven vertices is Rupert if and only if a rigid motion, followed by moving each vertex along one
direction by a folded affine function, takes all vertices into the interior.** `R` is orthogonal, `t` a vector, `v` a unit
vector, and `a` and `b` are affine functions. The fold `b = 0` passes through one vertex, with `b ≤ 0` at three further vertices
and `b ≥ 0` at the other three.

Why: A solid is Rupert exactly if `R x + t + k x • v` is in the interior for some numbers `k x`, one for each vertex: `v` is the
direction of the passage. By `SevenHeightsAreOneFold` the list `k` is one fold. -/
def SevenVertexRupertIffOneFoldMovesInside : Prop :=
  ∀ x : Fin 7 → ℝ³, (∀ i, x i ∉ convexHull ℝ (x '' {i}ᶜ)) →
    (∀ (w : ℝ³) (c : ℝ), w ≠ 0 → (∀ i, ⟪w, x i⟫ ≤ c) → {i | ⟪w, x i⟫ = c}.ncard ≤ 3) →
    (IsRupert (Finset.univ.image x) ↔
      ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (t v : ℝ³) (a b : ℝ³ →ᵃ[ℝ] ℝ) (I J : Finset (Fin 7)), ‖v‖ = 1 ∧
        (∀ i, R (x i) + t + (a (x i) + max 0 (b (x i))) • v ∈ interior (convexHull ℝ (Set.range x))) ∧
        I.card = 4 ∧ J.card = 4 ∧ I ∪ J = Finset.univ ∧ (I ∩ J).card = 1 ∧
        (∀ i ∈ I, b (x i) ≤ 0) ∧ (∀ i ∈ J, 0 ≤ b (x i)))

end SevenHeights

section StretchedShadow

open scoped RealInnerProductSpace

/-- On the screen with the orthonormal axes `r` (horizontal) and `f` (vertical), a longest diagonal `a b` of the shadow of `S`
is vertical, and the shadow of `K` in some direction, stretched sideways beyond its true width, fits into the shadow of `S`.
The stretched shadow consists of the points `(⟪s, p⟫ + c, ⟪g, p⟫ + d)`, where `g` is a unit vector, `s` is perpendicular to
`g` and longer than 1, and the height of `K` along `g` is less than the length of the diagonal. -/
def StretchedShadowFits (S K : Finset ℝ³) : Prop :=
  ∃ r f : ℝ³, Orthonormal ℝ ![r, f] ∧ ∃ a ∈ S, ∃ b ∈ S, ⟪r, a⟫ = ⟪r, b⟫ ∧
    (∀ p ∈ S, ∀ q ∈ S, ⟪r, p - q⟫ ^ 2 + ⟪f, p - q⟫ ^ 2 ≤ ⟪f, b - a⟫ ^ 2) ∧
    ∃ g s : ℝ³, ‖g‖ = 1 ∧ ⟪g, s⟫ = 0 ∧ 1 < ‖s‖ ∧ ∃ c d : ℝ,
      (∀ p ∈ K, ∀ q ∈ K, ⟪g, p - q⟫ < ⟪f, b - a⟫) ∧
      ∀ p ∈ K, !₂[⟪s, p⟫ + c, ⟪g, p⟫ + d] ∈ convexHull ℝ ((fun q => !₂[⟪r, q⟫, ⟪f, q⟫]) '' (S : Set ℝ³))

/-- **A solid is Rupert exactly if a shadow of it, stretched beyond its true width, fits into a shadow whose longest diagonal
is vertical.** Stretched means: scaled horizontally by a factor more than 1. Touching the boundary of the outer shadow is
allowed.

Why: Turn a passage so that a longest diagonal of the outer shadow is vertical. Then the inner shadow is less high than the
diagonal, and since it fits strictly, it can be stretched a little. Conversely, squash the inner shadow sideways to a segment
along the diagonal: It fits. Stretched beyond its true width it fits as well. Somewhere in between it has its true width, and
there it fits strictly. -/
def RupertIffAStretchedShadowFits : Prop :=
  ∀ V : Finset ℝ³, ¬ Coplanar ℝ (V : Set ℝ³) → (IsRupert V ↔ StretchedShadowFits V V)

end StretchedShadow

end MinimalityExtra
