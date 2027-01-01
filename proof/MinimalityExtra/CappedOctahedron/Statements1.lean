module

public import MinimalityExtra

/-!
# Statements about octahedra with one capped face (type 34), part 1 of 7

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* Symmetry of passages
* The view perpendicular to a plane through vertices
* The three planes around a triangle
* A hidden vertex can be replaced
* Very different lengths at a right-angled tip
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-! ## Symmetry of passages -/

/-- **Solids around the SeptopertM18 with right angles at the apex are not locally Rupert.** The solid has the apex `0`,
the vertices `-eᵢ` next to it, and the vertices `-(z eᵢ + x eⱼ + x eₖ)` opposite to them, for the unit vectors `e₀, e₁, e₂`.
Three linear inequalities say that `(x, z)` lies inside a small triangle; for `x - z = 1 / 2`, one of its sides, the
triangle of the last three vertices is half as large as the triangle of the first three. The pair `(64 / 81, 22 / 81)`,
which gives the SeptopertM18, is inside. The solids of `SolidsNearClassicAreNotLocally` have obtuse angles at
the apex; these are their limits. Nothing is said about passages far from the trivial position. -/
def RightSolidsAroundSeptM18AreNotLocally : Prop :=
  let Inside (x z : ℝ) : Prop :=
    206590000 * x + 107540000 * z < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z ∧ 1 / 2 < x - z
  (∀ x z : ℝ, Inside x z → ¬ IsLocallyRupert (Finset.univ.image
    (![0, !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[-z, -x, -x], !₂[-x, -z, -x], !₂[-x, -x, -z]] :
      Fin 7 → EuclideanSpace ℝ (Fin 3)))) ∧
    Inside (64 / 81) (22 / 81)

section LocallyRupert

/-! A solid is locally Rupert (`IsLocallyRupert`, `Rupert/LocallyRupert.lean`) if it has passages arbitrarily
close to the trivial position: For every `ε > 0` the entries of the inner and outer rotations may
be required to differ by less than `ε`, and the offset to be shorter than `ε`. -/

/-- **Solids with at most six vertices are locally Rupert.** Every solid spanned by at most six
points has passages arbitrarily close to the trivial position. This strengthens
`NotExistsNonRupertPolyhedronBelowSizeSeven`, which asks for one passage. -/
def AtMostSixVerticesLocallyRupert : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 6 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    IsLocallyRupert vs

end LocallyRupert

/-! ## The view perpendicular to a plane through vertices -/

/-- **A symmetric nopert with seven vertices is an octahedron with one cap.** If a solid spanned by at most seven points is not
locally Rupert and has a symmetry that moves one of the points, then it has the type of the Septopert. This combines
`SevenVertexLocalNopertTypes` with `SymmetricTricappedTetrahedronLocally` and `SymmetricBipyramidLocally`. -/
def SymmSevenVertexNopertIsCappedOctahedron : Prop :=
  ∀ (vs : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs → (∀ v ∈ vs, g v ∈ vs) → (∃ v ∈ vs, g v ≠ v) → IsCappedOctahedron vs

section NeighborPlanes

/-! ## The three planes around a triangle

Let `x`, `y`, `z` be three vertices of a solid that are joined by edges, and take a supporting plane at each side
of the triangle, for example the plane of a face there. The three planes usually have one common point `w`. The
question is on which side of the triangle it lies. If it is on the side of the solid, then the solid has a
triangular shadow. So for a nopert it is always on the other side, or the planes have no common point. -/

/-- **The caps of a nopert with seven vertices.** In an octahedron with a capped face that is not locally Rupert, the
three faces around the capped triangle open towards the solid, or have a common direction (`CapOpensInward`). In a
tetrahedron with three capped faces that is not locally Rupert this holds at all three caps. The vertices are
numbered as in `IsCappedOctahedron` and `IsTricappedTetrahedron`. -/
def CapsOfSevenVertexNoperts : Prop :=
  ∀ V : Finset ℝ³, ¬ IsLocallyRupert V →
    (IsCappedOctahedron V → ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ univ.image x = V ∧
      CapOpensInward x 6 0 1 2 3 4 5) ∧
    (IsTricappedTetrahedron V → ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ univ.image x = V ∧
      CapOpensInward x 4 0 1 2 3 5 6 ∧ CapOpensInward x 5 0 2 3 1 6 4 ∧ CapOpensInward x 6 0 1 3 2 5 4)

end NeighborPlanes

section TypeWithMirror

open scoped RealInnerProductSpace

/-- **A capped octahedron with a mirror, with the longer chord away from the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in
`IsCappedOctahedron`. (This is the type of the Septopert.) The plane `⟪n, y⟫ = h` is a mirror. It contains the tip `x 6` of the cap and the vertices `x 0` and `x 3`, and it
exchanges `x 1` with `x 2`, and `x 4` with `x 5`. The edge `x 1 x 2` is next to the tip. If the edge `x 4 x 5` is at least as long, then the solid is locally Rupert.

Up to the numbers of the vertices, each mirror of a capped octahedron is of this form. There is no condition on the angles. In the Septopert, the edge next to the tip is twice as long as
the other one.

Why: If the lengths are equal, look along a direction in the plane of the two edges, so that only one end of each of them is on the outline. If `x 4 x 5` is longer, look along the edge
`x 1 x 4`, and tilt the view a little so that `x 1` is inside the shadow. The images of `x 1`, `x 2`, `x 4`, `x 5` are on a line, and `x 6` is inside. So the outline has at most the four
corners `x 4`, `x 3`, `x 5`, `x 0`, and the solid opens unless `x 0` and `x 3` are both higher, or both lower, than the other two. Both higher is impossible, since the section by the mirror
plane is convex. If both are lower, then a view in the mirror plane perpendicular to the line from the middle of `x 1 x 2` to the middle of `x 4 x 5`, with a small tilt, opens the
solid (`ViewInAMirrorPlaneLocally`). -/
def LongerChordAwayFromTheTipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    dist (x 1) (x 2) ≤ dist (x 4) (x 5) → IsLocallyRupert (Finset.univ.image x)

end TypeWithMirror

section AcuteTip

open scoped RealInnerProductSpace

/-- **A capped octahedron with a mirror, and an acute angle at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, and the plane `⟪n, y⟫ = h` is a
mirror, as in `LongerChordAwayFromTheTipLocally`. The mirror contains the tip `x 6` and its neighbor `x 0`, and it exchanges the other two neighbors `x 1` and `x 2`. If the angle at the
tip between `x 0` and `x 1` is less than 90 degrees, then the solid is locally Rupert.

Why: By `LongerChordAwayFromTheTipLocally`, the edge `x 1 x 2` is longer than `x 4 x 5`. If no view in the mirror plane opens the solid, then `x 1`, `x 4`, `x 3` are further and further
away from the line through `x 6` and `x 0`. Now look along the edges `x 6 x 1`, `x 1 x 4`, `x 3 x 1` and `x 3 x 4`, one after the other, and tilt each view a little toward the tip. The outline has at
most five corners. If the solid does not open, then the heights of four of them alternate, and each time this gives one or two inequalities. The inequalities from the first three views say that
there is only one peak in the last view. -/
def AcuteAngleAtTheTipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    0 < ⟪x 0 - x 6, x 1 - x 6⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **A capped octahedron with a mirror that is not locally Rupert.** The solid is as in `AcuteAngleAtTheTipLocally`. If it is not locally Rupert, then all three angles at the tip are at
least 90 degrees, and of the two edges that are perpendicular to the mirror, the one next to the tip is longer. (In the Noperts of the Septopert's family, the three angles are
equal, and they are between 90 and about 92 degrees.)

Why: This is `AcuteAngleAtTheTipLocally`, `ChordsAtAnObtuseCornerLocally` and `LongerChordAwayFromTheTipLocally` together. -/
def ObtuseTipOfMirrorNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 ∧ dist (x 4) (x 5) < dist (x 1) (x 2)

end AcuteTip

section ViewsNextToTheTip

open scoped RealInnerProductSpace

/-- **A view in the plane of a face at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in `IsCappedOctahedron`. (This is the type of the
Septopert.) Take the face `x 0`, `x 1`, `x 6` at the tip, and look along the direction `u` in its plane that is perpendicular to the edge `x 3 x 4`. If the two vertices `x 2` and `x 5` are
strictly inside the shadow, then the solid is locally Rupert. By symmetry, this holds for each of the three faces at the tip. There is no condition on the angles.

Strictly inside means that the line through the vertex parallel to `u` meets the interior of the solid. In inequalities: For each `m ≠ 0` with `⟪m, u⟫ = 0`, some vertex `x i` has
`⟪m, x 2⟫ < ⟪m, x i⟫`. If the edge `x 3 x 4` is perpendicular to the face, then `u = 0`, and the condition is false.

Why: The three vertices of the face are seen on a line. If this view is along a side of the face, then both faces at this side are seen as segments, so `x 2` or `x 5` is on the boundary of
the shadow. So one vertex of the face is seen strictly between the two others, `q` and `q'`. Tilt the view such that it goes inside. The outline then has corners only at `q`, `q'`, `x 3`
and `x 4`. The last two have the same height at `u`, and a second tilt that does not depend on the first one makes either of them the higher one. If there are two peaks for both choices, then
all four have the same height. Then they are in a plane, and the view is unimodal after every tilt. -/
def HiddenPairAtATipFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    u = cross (cross (x 0 - x 6) (x 1 - x 6)) (x 3 - x 4) →
    (∃ t : ℝ, x 2 + t • u ∈ interior (convexHull ℝ (Set.range x))) →
    (∃ t : ℝ, x 5 + t • u ∈ interior (convexHull ℝ (Set.range x))) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A view along an edge next to the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, as in `IsCappedOctahedron`. The vertex `x 1` is next to the tip, and
`x 1`, `x 3`, `x 5` is the face opposite to the tip at this vertex. Suppose that `x 3` is behind `x 1` in the direction from the tip to `x 0` and ahead of it in the direction from the tip to
`x 2`, and that the angle of the face `x 1`, `x 3`, `x 5` at `x 3` is acute. For the vertex `x 4`, suppose the following about the view along the edge `x 3 x 1`, up from `x 3` to `x 1`:
- `x 4` is strictly inside the shadow (the line through `x 4` parallel to the edge meets the interior of the solid), or
- `x 4` and `x 5` are strictly on the same side of the plane through `x 0`, `x 1`, `x 3`, and `x 4` is higher than `x 0` or higher than `x 5`.

Then the solid is locally Rupert. There is no condition on the angles at the tip.

By symmetry the same holds with `x 0` and `x 2` exchanged, and `x 3` and `x 5`. A triangle does not have two angles of at least 90 degrees, so the condition on the angle is true for at least
one of the edges `x 1 x 3` and `x 1 x 5`. It is true for the longer one, and for both if they have the same length.

Why: Look along `x 3 x 1`, and tilt the view such that `x 1` is inside the shadow. The outline is `x 3`, `x 2`, `x 6`, `x 0`, `x 4`, `x 5`, or a part of it. The heights increase from `x 2` to
`x 6` to `x 0`, and `x 4` is not a valley. The acute angle says that `x 5` is higher than `x 3`. So the outline is unimodal. -/
def EdgeNextToTheTipLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ⟪x 3 - x 1, x 0 - x 6⟫ < 0 → 0 < ⟪x 3 - x 1, x 2 - x 6⟫ → 0 < ⟪x 1 - x 3, x 5 - x 3⟫ →
    ((∃ t : ℝ, x 4 + t • (x 1 - x 3) ∈ interior (convexHull ℝ (Set.range x))) ∨
      (∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 0) = 0 ∧ φ (x 1) = 0 ∧ φ (x 3) = 0 ∧ 0 < φ (x 4) ∧ 0 < φ (x 5)) ∧
        min ⟪x 0, x 1 - x 3⟫ ⟪x 5, x 1 - x 3⟫ < ⟪x 4, x 1 - x 3⟫) →
    IsLocallyRupert (Finset.univ.image x)

end ViewsNextToTheTip

section ThreeRightAngledCaps

open scoped RealInnerProductSpace

/-- **A tetrahedron with three right-angled caps is locally Rupert.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`: The ten triangles are its
faces. Suppose that the three edges at each of the caps `4`, `5`, `6` are perpendicular to each other, so that each cap is the corner of a box. Then the solid is locally Rupert.

Up to scale, these solids have five parameters, for example the ratios of the six edges of the tetrahedron. No other condition on them is needed. An example has the hub `0` at the origin, the
base `(9,6,6)`, `(6,9,6)`, `(6,6,9)`, and the caps `(8,8,4)`, `(4,8,8)`, `(8,4,8)`. The proof does not work if only two of the caps are right-angled: Then the solid may have no unimodal view.

Why: Write `B i` for the edges from the hub to the base and `m i j` for the scalar product of `B i` and `B j`. If two of the three products `m i j` are equal, or if the ranking of
`OuterFacesOfTricappedNoperts` fails, then we are done. So let `m i k < m i j < m j k`, and let `C` be the cap on `0jk`. Look along `u = (B k - C) - r (B j - C)`, where `0 < r < 1`. This is
perpendicular to the edge from the hub to `C`, and in the plane of the face `jkC`. Tilt the view so that `C` is a little higher than the hub. The outline is `0 i j C`, with the only peak `C`, if
`i` is lower than the hub, if the cap on `0ik` is higher than its three neighbors, and if the cap on `0ij` is lower than its three neighbors. The first condition says that `r` is larger than some
`r₀ < 1`. At `r₀` the hub, `i` and `C` have the same height, and the second condition holds there: Otherwise Parseval's identity in the box at the cap on `0ik` and the ranking give two
inequalities that contradict each other. The second condition fails at `r = 1`. Take `r` just before it fails. There the third condition holds, because the solid is convex at the edge `0i`. -/
def TetrahedraWithThreeRightCapsLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    (∀ s ∈ ({(4, 0, 1, 2), (5, 0, 2, 3), (6, 0, 1, 3)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)),
      let (p, a, b, c) := s
      ⟪x a - x p, x b - x p⟫ = 0 ∧ ⟪x a - x p, x c - x p⟫ = 0 ∧ ⟪x b - x p, x c - x p⟫ = 0) →
    IsLocallyRupert (Finset.univ.image x)

end ThreeRightAngledCaps

section MirrorViews

open scoped RealInnerProductSpace

/-- **Four views of a capped octahedron with a mirror.** The solid is as in `AcuteAngleAtTheTipLocally`. The mirror contains the tip `x 6`, its neighbor `x 0`, and `x 3`. Let `P` be the
midpoint of the edge `x 1 x 2` next to the tip, and `Q` the midpoint of the edge `x 4 x 5`. If the solid is not locally Rupert, then

* The angle between `Q - P` and `P - x 6` is at most 90 degrees. Look along the line through the tip and `P`. There, both edges are perpendicular to the mirror, and the edge `x 4 x 5` is not inside
  the triangle of `x 0` and the edge `x 1 x 2`.
* The angles between `x 3 - P` and `Q - P`, and between `x 3 - P` and `Q - x 0`, are at most 90 degrees. The edge `x 4 x 5` is not inside this triangle in the view along the line through `P`
  and `x 3`, either.
* If `⟪x 3 - x 2, x 4 - x 0⟫ < 0`, then the ratio of the distances of `x 3 - P` and `P - x 6` across the line through `x 6` and `x 0` is not too large.
* If the plane through `x 2` and `x 4` that is parallel to the edge `x 0 x 5` does not separate `x 3` from this edge, then along the direction from `x 0` to `x 5`, `x 2` is not behind `x 6`, and
  `x 4` is not ahead of `x 2`.

(The solids of the Septopert's family satisfy these conditions, and some of them are almost equalities.)

Why: If a condition fails, there is a view with only one peak. For the first two, this is a view in the mirror plane, tilted a little so that the edge `x 1 x 2` is the lowest side of the outline and
`x 0` is the highest point. The depths increase or decrease from `x 1 x 2` to `x 0` on both sides. For the third, look almost along the line through `P` and `x 3`, so that `x 3` is just inside the
side `x 1 x 2`. Then the tip is inside, too, `x 1` is higher than all other corners, and from there the heights go down to `x 5`, `x 0`, `x 4`. For the last, look along the edge `x 0 x 5`, and tilt
the view so that `x 0` and `x 3` are inside. The corners are `x 5`, `x 1`, `x 6`, `x 2`, `x 4`. The heights of `x 6`, `x 2` and `x 4` decide if there is a second peak. -/
def ViewsOfMirrorSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ ([{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    ‖n‖ = 1 → ⟪n, x 0⟫ = h → ⟪n, x 3⟫ = h → ⟪n, x 6⟫ = h →
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n → x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n →
    ¬ IsLocallyRupert (Finset.univ.image x) → ∀ P Q : ℝ³, P = midpoint ℝ (x 1) (x 2) → Q = midpoint ℝ (x 4) (x 5) →
    (0 ≤ ⟪Q - P, P - x 6⟫ ∧ ∀ v, ⟪v, n⟫ = 0 → ⟪v, P - x 6⟫ = 0 → 0 < ⟪v, x 0 - x 6⟫ →
      dist (x 1) (x 2) * ⟪v, x 0 - Q⟫ ≤ dist (x 4) (x 5) * ⟪v, x 0 - x 6⟫) ∧
    (0 ≤ ⟪x 3 - P, Q - P⟫ ∧ 0 ≤ ⟪x 3 - P, Q - x 0⟫ ∧ ∀ v, ⟪v, n⟫ = 0 → ⟪v, x 3 - P⟫ = 0 → 0 < ⟪v, x 0 - P⟫ →
      dist (x 1) (x 2) * ⟪v, x 0 - Q⟫ ≤ dist (x 4) (x 5) * ⟪v, x 0 - P⟫) ∧
    (⟪x 3 - x 2, x 4 - x 0⟫ < 0 → ∀ v, ⟪v, n⟫ = 0 → ⟪v, x 0 - x 6⟫ = 0 → 0 < ⟪v, P - x 6⟫ →
      dist (x 1) (x 2) * dist (x 4) (x 5) * ⟪v, x 3 - P⟫ ≤ 4 * ⟪x 3 - P, Q - x 0⟫ * ⟪v, P - x 6⟫) ∧
    ((∀ v, ⟪v, x 5 - x 0⟫ = 0 → ⟪v, x 4 - x 2⟫ = 0 → 0 < ⟪v, x 0 - x 2⟫ → 0 ≤ ⟪v, x 3 - x 2⟫) →
      0 ≤ ⟪x 5 - x 0, x 2 - x 6⟫ ∧ ⟪x 5 - x 0, x 4 - x 2⟫ ≤ 0)

end MirrorViews

section TwoParallelTriangles

open scoped RealInnerProductSpace

/-- **A tip and two triangles in parallel planes: three inequalities.** The side from `A j` to `A i` of the second triangle is parallel to `p i - p j` exactly if `q i k = q j k`. Suppose that `q j k ≤ q i k`. Let `N = ∑ m, n m • p m` be the vector
that has the inner product `1` with all three `p l`. It is perpendicular to the planes of the two triangles. If the solid is not locally Rupert, then the three inequalities hold. The lengths and the angles are arbitrary.
The two inequalities `q i i * q k j < q i j * q k i` and `q j j * q k i < q j i * q k j` say that along `p k` the points `A i`, `A k`, `A j` are seen from the tip in this order. If `q i k = q j k`, then `p i - p j` is perpendicular to `p k`.

Why: The first two inequalities come from the views along `p i - p j` and along the side from `A i` to `A j`: If `p k` is lower than the tip there, then a small tilt makes it unimodal (`UnimodalOutlineNextToViewLocally`). So
there is a direction between these two in which `p k` is as high as the tip. Tilt this view a little, so that `p k` is higher than the tip. The outline is `0`, `p j`, `A k`, `A i`, `p k`. If `A k` is higher than `p k`, then `A i` is higher, too,
and `FreePentagonLocally` applies. The third inequality says that `A k` is not higher. -/
def TipAndTwoParallelPlanesInequalities : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q k i < q j i * q k j → q j k ≤ q i k → (∀ l, ⟪∑ m, n m • p m, p l⟫ = 1) → ¬ IsLocallyRupert (tipAndTwoTriangles p q) →
    0 ≤ ⟪p i, p k⟫ - ⟪p j, p k⟫ ∧ (⟪p i, p k⟫ - ⟪p j, p k⟫) * (q j i - q i i) ≤ (q i k - q j k) * (‖p k‖ ^ 2 - ⟪p j, p k⟫) ∧ q k j * n i ≤ q k i * n j

/-- **A tip and two triangles in parallel planes: the second triangle is turned in one sense.** Take the indices in the cyclic order `i`, `j`, `k`, and suppose that the three differences `q i k - q j k`, `q j i - q k i`, `q k j - q i j` are not negative.
They can have any size, and the lengths and the angles are arbitrary. If the solid is not locally Rupert, then the three differences are zero, so the solid is one of the `twoParallelTriangles`.

Why: By the first inequality of `TipAndTwoParallelPlanesInequalities` the products satisfy `⟪p j, p k⟫ ≤ ⟪p i, p k⟫`, `⟪p k, p i⟫ ≤ ⟪p j, p i⟫`, and `⟪p i, p j⟫ ≤ ⟪p k, p j⟫`, so they are equal. Now multiply the third inequality for the three pairs.
The lengths cancel, and `q k j * q i k * q j i ≤ q k i * q i j * q j k` remains. But each factor on the left is at least as large as one on the right. -/
def TipAndTurnedTriangleLocallyOrParallel : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q i k < q j k * q i j → q k k * q j i < q k i * q j k → q j k ≤ q i k → q k i ≤ q j i → q i j ≤ q k j →
    ¬ IsLocallyRupert (tipAndTwoTriangles p q) → q j k = q i k ∧ q k i = q j i ∧ q i j = q k j

/-- **A tip and two triangles in parallel planes: uniqueness of the family of the Septopert, if the second triangle is turned in one sense.** The hypotheses are those of `TipAndTurnedTriangleLocallyOrParallel`. If the solid is not Rupert,
then it is in the family of the Septopert.

Why: By `TipAndTurnedTriangleLocallyOrParallel` the sides of the two triangles are parallel, and `TwoParallelTrianglesAreRupertOrSymmetric` applies. -/
def TipAndTurnedTriangleIsRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → TwoTrianglesInParallelPlanes q →
    q i i * q k j < q i j * q k i → q j j * q i k < q j k * q i j → q k k * q j i < q k i * q j k → q j k ≤ q i k → q k i ≤ q j i → q i j ≤ q k j →
    ¬ IsRupert (tipAndTwoTriangles p q) →
    (∃ x z, ∀ l m, q l m = if l = m then z else x) ∧ (‖p i‖ = ‖p j‖ ∧ ‖p j‖ = ‖p k‖) ∧ ⟪p i, p j⟫ = ⟪p j, p k⟫ ∧ ⟪p j, p k⟫ = ⟪p i, p k⟫

/-- **A tip and two parallel triangles of any shape: a reflection with the contacts `p 0`, `p 1`, `p 2`.** Write `A i = ∑ j, q i j • p j`. The second triangle `A 0`, `A 1`, `A 2` can be distorted, but its plane is parallel to the plane of the `p i`: The row sums of `q`
have one value `1 + R`. In each column the diagonal coefficient is the smallest one. Suppose that `p i` and `p j` have the same distance from `p k`. The lengths of `p i` and `p j` can be different. If the last two
inequalities hold, then the solid is Rupert.

For `0 ≤ X` the two inequalities imply `X < Y`, that is `q i i < q j j + R ν`. So `A j` is farther from the side opposite `p j` than `A i` from the side opposite `p i`, with a correction for the place of the tip. The smaller `X` is, the weaker are the two inequalities.

Why: If `X < 0`, then the diagonal coefficients are large, and there is a view between the three `p i` whose shadow is the triangle `p 0`, `p 1`, `p 2`. Otherwise reflect the solid in the plane through `p k` and the middle of `p i` and `p j`
that is perpendicular to `p j - p i`. This exchanges `p i` and `p j`, and moves the tip by `ν (p j - p i)`. Take the view where the images of `A i` and `A k` are just inside the triangle of the `p i`, next to the side opposite `p j`
and to the side opposite `p k`. Then the tip is hidden, `A i` sticks out over the side from `p j` to `p k` by `Y`, and the image of `A j` sticks out by `X`. The two inequalities say that it is in the triangle `p j`, `p k`, `A i`.
The contacts are the three `p i` (`CopyWithContactsInATriangleIsRupert`). -/
def TipAndTwoTrianglesFaceReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R ν X Y : ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p →
    (∀ l, ∑ m, q l m = 1 + R) → (∀ l, 0 < q l l) → (∀ l m, l ≠ m → q m m < q l m) → q i k < 1 + q k k → q k i < 1 + q i i →
    ‖p i - p k‖ = ‖p j - p k‖ → ν * ‖p j - p i‖ ^ 2 = ‖p j‖ ^ 2 - ‖p i‖ ^ 2 →
    X = R - (q 0 0 + q 1 1 + q 2 2) → Y = X + q j j - q i i + R * ν →
    X * (q i j - q i i + R * ν) < Y * (q j i - q i i) → X * (q i k - q k k) < Y * (q j k - q k k) → IsRupert (tipAndTwoTriangles p q)

/-- **A tip and two triangles: a reflection with the contacts `0`, `p j`, `p k`.** Suppose that `p i` and `p j` have the same length and the same product with `p k`. Write `A l = ∑ m, q l m • p m`. Seen along `p i`, the solid has the corners
`0`, `p j`, `A i`, `p k`. In the coordinates `p j`, `p k` of the screen, `A i` is at `(q i j, q i k)`. Reflect the solid so that `p i` and `p j` are exchanged. The image of `A l` is at `(q l i, q l k)`. If these three points are strictly inside the
quadrilateral, then the solid is Rupert. The two triangles can be in any planes. For `l = i` the condition only says `q i i < q i j` and `q i k < 1`.

Why: Tilt the view a little, so that the image of `p j`, which is hidden behind the tip, moves into the interior. The contacts are `0`, `p j`, `p k` (`CopyWithContactsInATriangleIsRupert`). -/
def TipAndTwoTrianglesEdgeReflectionIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → ‖p i‖ = ‖p j‖ → ⟪p i, p k⟫ = ⟪p j, p k⟫ → 0 < q i j →
    (∀ l, 0 < q l i ∧ 0 < q l k ∧ q l k * (1 - q i j) < q i k * (1 - q l i) ∧ q l i * (1 - q i k) < q i j * (1 - q l k)) → IsRupert (tipAndTwoTriangles p q)

/-- **A symmetric tip and two parallel triangles, with equal column sums.** The three `p i` have the same length and the same angles. The row sums of `q` are equal, so that the two triangles are parallel, and the column sums are equal too.
The other conditions hold for the solids of the family of the Septopert, and for all solids close to them: `0 < q i i < q i j < 1`, and seen along `p j`, the vertex `∑ m, q k m • p m` is strictly inside the quadrilateral `0`, `p i`, `∑ m, q j m • p m`, `p k`.
If such a solid is not Rupert, then it is in the family of the Septopert, or the second triangle is turned in one sense: the three differences `q i (i + 1) - q (i + 1) i` have one sign and the three differences
`q i (i + 2) - q (i + 1) (i + 2)` have the other one. The second case is not excluded here.

Why: Since the row sums and the column sums are equal, the three differences `q i (i + 1) - q (i + 1) i` are equal. If one of the differences `q i (i + 2) - q (i + 1) (i + 2)` has the same sign, or if one of the two numbers is zero and the other one is not, then
`TipAndTwoTrianglesEdgeReflectionIsRupert` applies to `i`, `i + 1` or to `i + 1`, `i`: One of the two quadrilaterals contains the other one. If all differences are zero, then the solid is symmetric. -/
def TwoTriEqualSumsRupertOrSymmetricOrTurned : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ p → (∀ i j, ‖p i‖ = ‖p j‖) → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪p i, p k⟫ = ⟪p j, p k⟫) →
    (∀ i, 0 < q i i) → (∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q k i * (1 - q j k) < q j i * (1 - q k k)) →
    (∀ i j, ∑ l, q i l = ∑ l, q j l) → (∀ i j, ∑ l, q l i = ∑ l, q l j) → ¬ IsRupert (tipAndTwoTriangles p q) →
    (∃ x z, ∀ i j, q i j = if i = j then z else x) ∨ (∀ i, q (i + 1) i < q i (i + 1) ∧ q i (i + 2) < q (i + 1) (i + 2)) ∨
      ∀ i, q i (i + 1) < q (i + 1) i ∧ q (i + 1) (i + 2) < q i (i + 2)

/-- **A symmetric tip and two parallel triangles, with equal column sums: uniqueness.** The hypotheses are those of `TwoTriEqualSumsRupertOrSymmetricOrTurned`, and two more: The row sums are larger than `1`, and
`q i i * q k j < q i j * q k i`, that is, along `p k` the points `∑ m, q i m • p m` and `∑ m, q k m • p m` are seen from the tip in the same order as for the solids of the family. If the solid is not Rupert, then it is in the family of the Septopert.

Why: `TwoTriEqualSumsRupertOrSymmetricOrTurned` leaves the case that the second triangle is turned in one sense. This case is `TipAndTurnedTriangleLocallyOrParallel`. -/
def TwoTrianglesEqualSumsRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ p → (∀ i j, ‖p i‖ = ‖p j‖) → (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪p i, p k⟫ = ⟪p j, p k⟫) →
    (∀ i, 0 < q i i) → (∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1) → 1 < ∑ j, q 0 j →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q k i * (1 - q j k) < q j i * (1 - q k k) ∧ q i i * q k j < q i j * q k i) →
    (∀ i j, ∑ l, q i l = ∑ l, q j l) → (∀ i j, ∑ l, q l i = ∑ l, q l j) → ¬ IsRupert (tipAndTwoTriangles p q) → ∃ x z, ∀ i j, q i j = if i = j then z else x

/-- **A tip and two triangles: a passage with the contacts `p k` and `A k`.** The solid has the vertices `0`, `p l` and `A l = ∑ m, q l m • p m`. The planes of the two triangles can be tilted, and the lengths, the angles and the coefficients are arbitrary.
Let `F` be the vector from the middle of the chord `p i p j` to `p k`, and `H` the vector from `p k` to `A k`. Suppose that `p i - p j` is not perpendicular to both `F` and `H`. Take the direction `u = (1 + r) F + H` whose products with `F` and `H` are
proportional to those of `p i - p j`. This is a linear equation for `r`. If `0 < r`, and if `0`, `A i` and `A j` satisfy the last two inequalities, then the solid is Rupert. For `0` take `X = 0`, for `A i` take `X = q i`, for `A j` take `X = q j`.

Why: Look along `u`. The four vertices `p i`, `p k`, `p j`, `A k` are the corners of a quadrilateral, and its diagonals meet in the middle of the chord. The inequalities say that the other three vertices are strictly inside. Reflect the solid in the
plane through this middle, `p k` and `A k`, and tilt the view a little: This is `ChordAndTwoVerticesIsRupert`, written in the coordinates of the basis `p i`, `p j`, `p k`. -/
def TipAndTwoTrianglesChordIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ) (F H u : ℝ³), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → ∑ m, q k m ≠ 1 →
    F = p k - (1 / 2 : ℝ) • (p i + p j) → H = ∑ m, q k m • p m - p k → u = (1 + r) • F + H → (⟪p i - p j, F⟫ ≠ 0 ∨ ⟪p i - p j, H⟫ ≠ 0) → ⟪u, F⟫ * ⟪p i - p j, H⟫ = ⟪u, H⟫ * ⟪p i - p j, F⟫ → 0 < r →
    (∀ (X : Fin 3 → ℝ) (m : ℝ), X = 0 ∨ X = q i ∨ X = q j → m * (∑ l, q k l - 1) = ∑ l, X l - 1 →
      -r * (1 - |X i - X j - m * (q k i - q k j)|) < X k - m * (q k k + r) ∧ X k - m * (q k k + r) < 1 - |X i - X j - m * (q k i - q k j)|) → IsRupert (tipAndTwoTriangles p q)

/-- **A tip and two triangles with weighted coefficients.** Suppose that the three products `⟪p i, p j⟫` have one value `-t`, and write `W l = ‖p l‖² + t`. Suppose that the two coefficients of `A l = ∑ m, q l m • p m` outside the diagonal are inversely
proportional to the weights `W`. Then each `A l` is in the plane of `p l` and the normal vector of the plane of the `p i`. The second triangle can be distorted and tilted, and the lengths can be different.
Let `σ` and `τ` be any two numbers for which the inequalities hold. For the Septopert one can take `σ = 3 / 7` and `τ = 4 / 5`.

If the solid is not Rupert, then the three `p i` have the same length and the six coefficients outside the diagonal are equal. This alone is not the full symmetry of the Septopert: The three coefficients `q l l` can still be different, and then
the plane of the second triangle is tilted. The theorem does not say whether such a tilted solid is Rupert. If the planes of the two triangles are parallel, then the `q l l` are equal, too, and the solid is in the family of the Septopert.

Why: If `W i ≠ W j`, take the chord from `p i` to `p j` in `TipAndTwoTrianglesChordIsRupert`. This chord is perpendicular to `p k`, and by the weights also to `A k`. So the view is perpendicular to `A k - p k`, and there is a simple formula for `r`. The
inequalities with `σ` and `τ` say that this view is not too high and not too low. If all `W` are equal, then the exchange of `p i` and `p j` is a reflection of the first triangle and the tip. If the coefficients of `A i` are larger than those of `A j` and
not smaller than those of `A k`, then `TipAndTwoTrianglesEdgeReflectionIsRupert` applies. -/
def WeightedTwoTrianglesRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W R : Fin 3 → ℝ) (t σ τ : ℝ), LinearIndependent ℝ p → (∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) → (∀ l, R l = ∑ m, q l m - 1) → (∀ l, 0 < R l) → (∀ l, 0 < q l l) → (∀ l m, l ≠ m → q l l < q l m ∧ q m m < q l m ∧ q l m < 1) →
    τ ≤ 1 → (∀ l m, l ≠ m → τ * R l ≤ q l m) → (∀ l, (1 - σ) * R l ≤ 2 * q l l ∧ q l l ≤ σ * R l) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i ≠ W j → (σ * R k + |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k) < R k * (q k i * W i - t * R k) ∧
      R k * (q k i * W i - t * R k) < (τ * R k - |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k)) → ¬ IsRupert (tipAndTwoTriangles p q) →
    (∀ i j, ‖p i‖ = ‖p j‖) ∧ (∃ x, ∀ i j, i ≠ j → q i j = x) ∧ ((∀ i j, ∑ l, q i l = ∑ l, q j l) → ∃ x z, ∀ i j, q i j = if i = j then z else x)

/-- **A tip and two triangles with weighted coefficients, near the Septopert.** The products and the coefficients are as in `WeightedTwoTrianglesRupertOrSymmetric`. Let the coefficients be close to those of the Septopert, which has `2 / 7` on the
diagonal and `11 / 14` outside. The angles at the tip can be a little acute or obtuse. If the solid is not Rupert, then the three `p i` have the same length and the six coefficients outside the diagonal are equal. If the planes of the two triangles are parallel,
then the solid is in the family of the Septopert. If they are not parallel, then the three coefficients on the diagonal can be different, and the theorem does not say whether the solid is Rupert.

Why: The inequalities of `WeightedTwoTrianglesRupertOrSymmetric` hold with `σ = 3 / 7` and `τ = 4 / 5`. -/
def WeightedTwoTriNearSeptopertRupertOrSymm : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (t : ℝ), LinearIndependent ℝ p → (∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) → (∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100) → (∀ l m, l ≠ m → 77 / 100 ≤ q l m ∧ q l m ≤ 81 / 100) → (∀ l, |t| ≤ W l / 20) →
    ¬ IsRupert (tipAndTwoTriangles p q) →
    (∀ i j, ‖p i‖ = ‖p j‖) ∧ (∃ x, ∀ i j, i ≠ j → q i j = x) ∧ ((∀ i j, ∑ l, q i l = ∑ l, q j l) → ∃ x z, ∀ i j, q i j = if i = j then z else x)

/-- **A tip and two triangles near the Septopert, with different lengths and small errors.** The products `⟪p l, p m⟫` are only nearly equal to `-t`, and the coefficients of one vertex `A k = ∑ m, q k m • p m` are only nearly weighted. The errors are at most
`e / 10000`. The other two vertices have any coefficients in the given bounds, and the planes of the two triangles can be tilted. If the weights `W i` and `W j` differ by at least `e / 125`, then the solid is Rupert.

Why: `TipAndTwoTrianglesChordIsRupert` applies to the chord from `p i` to `p j`. The product of `p i - p j` with `A k - p k` is less than a tenth of the product with the vector from the middle of the chord to `p k`. So the view changes only a little. -/
def TwoTrianglesOfDifferentLengthsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (t e : ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ p → (∀ l, W l = ‖p l‖ ^ 2 + t) →
    (∀ l, 99 / 100 ≤ W l ∧ W l ≤ 101 / 100) → 0 ≤ t → t ≤ 7 / 200 → (∀ l, 53 / 200 ≤ q l l ∧ q l l ≤ 3 / 10) → (∀ l m, l ≠ m → 31 / 40 ≤ q l m ∧ q l m ≤ 4 / 5) →
    0 < e → e ≤ 1 → (∀ l m, l ≠ m → |⟪p l, p m⟫ + t| ≤ e / 10000) → |q k i * W i - q k j * W j| ≤ e / 10000 → e / 125 ≤ |W i - W j| → IsRupert (tipAndTwoTriangles p q)

end TwoParallelTriangles

section PiercingPoints

open scoped RealInnerProductSpace

/-- **Three planes at the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, the type of the Septopert. The vertices `x 3`, `x 4`, `x 5` are opposite to `x 0`, `x 1`, `x 2`. Only the six faces around the tip are needed.
Take the tip as the origin and the three edges at the tip as the basis: `q i j` are the coordinates of the three vertices away from the tip. `R i` is the height of such a vertex over the plane of `x 0`, `x 1`, `x 2`, if the height of the tip is `-1`.
If the sum of the three numbers `q i i / R i` is larger than `1`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

The meaning: Through the tip, take the plane parallel to the face `x 1`, `x 2`, `x 3`. It cuts the triangle `x 0`, `x 1`, `x 2` in a line parallel to the side `x 1`, `x 2`, and the distance of this line from the side is `q 0 0 / R 0` times the height of
the triangle. The sum is larger than `1` exactly if the three strips between these lines and the sides have a common interior point.

Why: Look from the tip through this common point. The shadow is the triangle `x 0`, `x 1`, `x 2` (`TriangularShadowLocally`). -/
def ThreeStripsAtTheTipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → 1 < ∑ i, q i i / R i → IsLocallyRupert (Finset.univ.image x)

/-- **Obtuse angles at the tip, and the altitudes of the three faces there.** The solid is as in `ThreeStripsAtTheTipLocally`. The faces `x 0`, `x 4`, `x 5` and `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` each have one vertex next to the tip. Suppose that
the outer normal of each of them has positive products with all three edges from the tip. That is, the plane of the face meets the three rays from the tip through `x 0`, `x 1`, `x 2`. If the solid is not locally Rupert, then
- the three angles at the tip are at least 90 degrees, and
- in the direction of the altitude from the tip in a face at the tip, the two vertices opposite to the ends of its base are not lower than the base. For the face `x 0`, `x 1`, `x 6` the direction `u` is in the plane of the face and perpendicular to
  `x 0 - x 1`, and `x 3` and `x 4` are not lower than `x 0` and `x 1`.

The lengths, the angles and the distance from the family of the Septopert are arbitrary. The tenth face `x 3`, `x 4`, `x 5` is not needed.

Why: For the first part look along an edge at the tip, and tilt the view a little away from the other two. The outline is the tip, `x 1`, `x 3`, `x 2`. If an angle is acute, the view is unimodal. For the second part, look along `u`: The vertices `x 0` and
`x 1` have the same height. The outline has the corners `x 0`, `x 1`, `x 3`, `x 2`, `x 4`, or `x 3` or `x 4` is hidden. If `x 3` is lower than `x 0`, then a small turn of `u` toward `x 0` makes `x 0` the only peak. If `x 3` or `x 4` is hidden, then
the view at one of the two ends of the range of views with five corners is unimodal (`UnimodalOutlineNextToViewLocally`). -/
def AltitudesAtTipOfNotLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) ∧
    ∀ i j, i ≠ j → ∀ (s t : ℝ) (u : ℝ³), u = s • (![x 0, x 1, x 2] i - x 6) + t • (![x 0, x 1, x 2] j - x 6) → ⟪u, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ = 0 →
      0 < ⟪u, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪u, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i⟫

/-- **The piercing points: inequalities without lengths and angles.** The solid is as in `AltitudesAtTipOfNotLocally`, and `q` and `R` are as in `ThreeStripsAtTheTipLocally`. If the solid is not locally Rupert, then the inequalities hold.
So if one of the six sums `q i i + q i j` is less than `1`, then the solid is locally Rupert for all lengths and angles.

The meaning: From the vertex `x 3` go parallel to the edge from `x 2` to the tip, until you are in the plane of `x 0`, `x 1`, `x 2`. The inequality `1 ≤ q 0 0 + q 0 1`, or `q 0 2 / R 0 ≤ 1`, says that you are not on the side of `x 2` of the line through `x 0`
and `x 1`. The six quotients `q i k / R i` are in short intervals up to `1`: The lengths are at most `q i i / R i`, and the sum of these three numbers is at most `1`. The height `R i` over the plane is bounded, too.

Why: By `AltitudesAtTipOfNotLocally`, `x 3` is not lower than `x 0` and `x 1` in the direction of the altitude, and since the angles are not acute, `x 2` is not higher than the tip. The other inequalities say that the faces around the
tip are faces, that the three normals have positive products, and that there is no triangular shadow. -/
def PiercingPointsOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∑ i, q i i / R i ≤ 1 ∧ (∀ i j, i ≠ j → 1 ≤ q i i + q i j) ∧ (∀ i k, i ≠ k → q k k / R k < q i k / R i ∧ 1 - q i i / R i < q i k / R i ∧ q i k / R i ≤ 1) ∧
      ∀ i, 1 / (1 + q i i / R i) ≤ R i ∧ R i < 1 / (1 - q i i / R i)

/-- **The tilt of the plane away from the tip.** The solid is as in `PiercingPointsOfNotLocally`. Let `m` be the outer normal of the face `x 3`, `x 4`, `x 5`, with the value `1` on this face if the tip is the origin. The numbers `H i` are the products
of `m` with the edges at the tip. The plane of the face is parallel to the plane of `x 0`, `x 1`, `x 2` exactly if they are equal. If the solid is not locally Rupert, then the sum of two of them is between two bounds. They depend only on the third one and on
`c i = q i i / R i`. The lengths, the angles and the distance from the family of the Septopert are arbitrary.

Why: Take the product of `m` with the coordinates of `x 3`. This gives `1 = c 0 (1 - H 0) + (q 0 1 / R 0) (1 - H 1) + (q 0 2 / R 0) (1 - H 2)`, and by `PiercingPointsOfNotLocally` the two quotients are between `1 - c 0` and `1`. -/
def TiltOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c H : Fin 3 → ℝ) (m : ℝ³),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    IsOuterNormal x {3, 4, 5} m → ⟪m, x 3 - x 6⟫ = 1 → (∀ i, H i = ⟪m, ![x 0, x 1, x 2] i - x 6⟫) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 1 - c i * H i / (1 - c i) < H j + H k ∧ H j + H k ≤ 1 + c i * (1 - H i)

/-- **One altitude at the tip, with weaker conditions.** The solid is as in `PiercingPointsOfNotLocally`, but the outer normals need not have positive products with the three edges. Take the face `x 0`, `x 1`, `x 6` at the tip. In its plane, let `v` be the
direction parallel to the face `x 1`, `x 2`, `x 3`, and `w` the direction parallel to the face `x 0`, `x 2`, `x 4`, both from the tip into the triangle. Suppose that the products of the outer normals of `x 0`, `x 4`, `x 5` with `v`, of `x 1`, `x 3`, `x 5` with `w`,
and of `x 2`, `x 3`, `x 4` with both are positive. Suppose also that the angles at the tip are at least 90 degrees and that `q 0 2 ≤ 1`. If the solid is not locally Rupert, then `1 ≤ q 0 0 + q 0 1`.

Why: The views between `v` and `w` are those where the outline has the five corners `x 0`, `x 1`, `x 3`, `x 2`, `x 4`. Only the faces at the edges of this outline and of the two outlines at the ends occur in the proof. -/
def OneAltitudeAtTipOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (v w : ℝ³),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    v = q 0 0 • (x 0 - x 6) + (R 0 - q 0 0) • (x 1 - x 6) → w = (R 1 - q 1 1) • (x 0 - x 6) + q 1 1 • (x 1 - x 6) →
    (∀ m, IsOuterNormal x {0, 4, 5} m → 0 < ⟪m, v⟫) → (∀ m, IsOuterNormal x {1, 3, 5} m → 0 < ⟪m, w⟫) → (∀ m, IsOuterNormal x {2, 3, 4} m → 0 < ⟪m, v⟫ ∧ 0 < ⟪m, w⟫) →
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 → ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 → ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 → q 0 2 ≤ 1 → ¬ IsLocallyRupert (Finset.univ.image x) → 1 ≤ q 0 0 + q 0 1

/-- **The angles at the tip are at most 120 degrees.** The solid is as in `PiercingPointsOfNotLocally`, and `c i = q i i / R i`. If the solid is not locally Rupert, then the products of the edges at the tip are bounded by the lengths and the `c i`, and
the three angles at the tip are at most 120 degrees. By `AltitudesAtTipOfNotLocally` they are at least 90 degrees.

Why: Take the direction of the altitude from the tip in a face at the tip. By `AltitudesAtTipOfNotLocally` the third vertex next to the tip is at most `c m / (1 - c m)` times as far below the tip as the base is above it. This bounds its
products with the two edges of the face. The sum of the `c i` is at most `1`, so for two of them the product of the numbers `c m / (1 - c m)` is at most `1 / 4`. -/
def TipAnglesOfSolidThatIsNotLocallyRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j m, i ≠ j → m ≠ i → -⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ c m / (1 - c m) * ‖![x 0, x 1, x 2] j - x 6‖ ^ 2) ∧
    ∀ i j, i ≠ j → -(1 / 2 * (‖![x 0, x 1, x 2] i - x 6‖ * ‖![x 0, x 1, x 2] j - x 6‖)) ≤ ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫

/-- **A view in which a vertex next to the tip is behind a vertex away from it.** The solid is as in `AltitudesAtTipOfNotLocally`, and `x 3`, `x 4`, `x 5` is a face, too. Take for example the direction `u` from `x 2` to `x 4`. If the solid is not
locally Rupert, `x 0` is higher than the tip, and `x 4` is higher than `x 3`, then `x 3` is not higher than `x 1`. The same holds for all six orders of the indices.

Why: The vertices `x 2` and `x 4` are at the same place in the picture. A small tilt hides `x 2`, and the outline is the tip, `x 1`, `x 3`, `x 4`, `x 0`. If `x 3` is higher than `x 1`, then only the neighbors `x 0` and `x 4` can be peaks, so the outline is unimodal
(`UnimodalOutlineNextToViewLocally`). -/
def ViewFromTipTriangleOfNotLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k → 0 < ⟪![x 0, x 1, x 2] i - x 6, u⟫ → 0 < ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i, u⟫ →
      ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, u⟫ ≤ 0

end PiercingPoints

section RightAngledTip

open scoped RealInnerProductSpace

/-- **Two sides slide next to a right-angled tip.** Seven points: the tip `x 6`, three points `x 0`, `x 1`, `x 2` such that the edges to them from the tip are perpendicular to each other, and three more points `x 3`, `x 4`, `x 5`. The
numbers `q i j` are their coordinates in the basis of the three edges. Look along `(x 0 - x 6) + t (x 1 - x 6)`, in the plane of a face at the tip, and tilt the view a little toward `x 2`. On the screen use the coordinates `v 1 - t v 0` and
`v 2`. Then `x 3` is at `(C, q 0 2)`, `x 4` is at `(-E, q 1 2)`, and the shadow is the pentagon `x 0`, `x 1`, `x 3`, `x 2`, `x 4`. The number `r` is the height of `x 1` divided by the height of `x 0`. The solid is locally Rupert if these
inequalities hold:
- The first group says that the pentagon is convex and that `x 5` is strictly inside. No condition about the faces of the solid is needed.
- The second group says that `x 3` is not lower than `x 0` and `x 1` in the direction of the altitude from the tip, the same for `x 4`, and a similar condition for the face `x 0`, `x 2`, `x 6`. They hold for the solids of
  `SixTestsForRightAnglesAtTheTip` if they are not locally Rupert (`PiercingPointsOfNotLocally`).
- The last two inequalities are the test. The first of them is linear in `r` if `t` is replaced by its value, and the second one is quadratic.

The lengths of the three edges are arbitrary. The SeptopertM7 with right angles (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths) violates the last inequality for all `t`, as it must.

Why: Move the solid such that the sides from `x 0` to `x 1` and from `x 2` to `x 4` slide along their lines on the screen. By the first of the two inequalities `x 1` moves to the inner side, and by the second one `x 3` moves to the inner
side of the line from `x 3` to `x 2`. The other conditions of `FiveSidedShadowWithSlidingSidesIsFree` follow. -/
def TwoSidesSlideNextToARightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t r C E : ℝ), (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ⟪x 0 - x 6, x 1 - x 6⟫ = 0 → ⟪x 0 - x 6, x 2 - x 6⟫ = 0 → ⟪x 1 - x 6, x 2 - x 6⟫ = 0 → x 2 ≠ x 6 →
    0 < r → r < 1 → 0 < t → x 1 ≠ x 6 → t * ‖x 1 - x 6‖ ^ 2 = r * ‖x 0 - x 6‖ ^ 2 → C = q 0 1 - t * q 0 0 → E = t * q 1 0 - q 1 1 →
    (0 < q 0 2 ∧ q 0 2 < 1 ∧ 0 < q 1 2 ∧ q 1 2 < 1 ∧ 1 - q 0 2 < C ∧ t * (1 - q 1 2) < E ∧ 0 < q 2 2 ∧ q 0 2 * (q 2 1 - t * q 2 0 - 1) < (C - 1) * q 2 2 ∧ (1 - q 0 2) * (q 2 1 - t * q 2 0) < C * (1 - q 2 2) ∧
      -(1 - q 1 2) * (q 2 1 - t * q 2 0) < E * (1 - q 2 2) ∧ 0 < (E - t) * q 2 2 + q 1 2 * (q 2 1 - t * q 2 0 + t)) →
    (0 < q 0 0 ∧ 0 < q 1 1 ∧ 1 ≤ q 0 0 + q 0 1 ∧ 1 ≤ q 1 1 + q 1 0 ∧ 1 ≤ q 1 0 + q 1 2) →
    ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < ‖x 1 - x 6‖ ^ 2 * E * q 1 0 →
    ‖x 1 - x 6‖ ^ 2 * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * (C * (1 - q 1 2) + E * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (‖x 1 - x 6‖ ^ 2 * E * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
        ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1))) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Six tests for right angles at the tip.** The solid is as in `PiercingPointsOfNotLocally`: It has the type of the Septopert, and the outer normals of the three faces that have one vertex next to the tip have positive
products with the edges at the tip. Suppose that the three angles at the tip are right angles. For each of the six orders `i`, `j`, `k` of the edges at the tip there is one test. If one of the tests succeeds for one number `r`, then the
solid is locally Rupert. The lengths of the edges are arbitrary.

Why: This is `TwoSidesSlideNextToARightAngledTip`. The faces say that the last vertex is inside the pentagon, and the second group of its conditions follows from `PiercingPointsOfNotLocally`. -/
def SixTestsForRightAnglesAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      IsLocallyRupert (Finset.univ.image x)

end RightAngledTip

section RightAngledTipBounds

open scoped RealInnerProductSpace

/-- **Two sides with a common corner slide next to a right-angled tip.** The solid is as in `SixTestsForRightAnglesAtTheTip`: It has the type of the Septopert, the outer normals of the three faces that have one vertex next to the tip have positive
products with the edges at the tip, and the three angles at the tip are right angles. The lengths of the edges are arbitrary. As before, `R l` is the height of the vertex `x (3 + l)` over the plane of `x 0`, `x 1`, `x 2`, in units of the height of
this plane over the tip, and `q l l / R l` is the piercing number of this vertex. For each of the six orders `i`, `j`, `k` of the edges at the tip there is one test. If it succeeds for one number `u`, then the solid is locally Rupert. The test:
- `u` is larger than `W j * W k / S`, and smaller than `W j / (W i + W j)` and the piercing number for `i`, and `1 - u` is larger than the piercing number for `j`.
- One inequality that is quadratic in `u`. If `q j i + q j j = 1`, then it follows from the others.

For equal lengths `W j * W k / S = 1 / 3`, so the test can only succeed if a piercing number is larger than `1 / 3`. In the SeptopertM7 (right angles, equal lengths, `q l l = 2 / 7`, `q l m = 11 / 14`) all three are equal to `1 / 3`. So there is no such `u`, as it must be.

Why: Look along the point with the coordinates `u` for `i` and `1 - u` for `j`, in the plane of a face at the tip, and tilt the view a little toward the third edge. The shadow is a quadrilateral. Its corners are the ends of the three edges and the vertex
opposite to the end of the edge `j`. The two sides at the end of the edge `j` slide along themselves (`AnySlidingSidesNextToViewLocally`). The end of the edge `i` moves inward because `u` is larger than `W j * W k / S`: At the view with the coordinates
`W j * W k / S`, `W i * W k / S`, `W i * W j / S` the three ends have the same height. The last inequality says that the fourth corner moves inward, too. In `SixTestsForRightAnglesAtTheTip` the shadow is a pentagon, and the sliding sides have no common corner. -/
def TwoSidesCommonCornerSlideNextToRightTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W R : Fin 3 → ℝ) (S u : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ l, R l = ∑ m, q l m - 1) → S = W i * W j + W j * W k + W k * W i →
      W j * W k < S * u → (W i + W j) * u < W j → u * R i < q i i → q j j < (1 - u) * R j →
      W i * W j ^ 2 * (q j i + q j j - 1) * (q j i - u * R j) * (1 - u) < (1 - q j k) * (W j - (W i + W j) * u) * (R j * W j * W k * (1 - u) + (S * u - W j * W k) * q j i) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Six products for right angles and equal lengths at the tip.** The solid is as in `ViewFromTipTriangleOfNotLocally`: It has the type of the Septopert with ten triangular faces, and the outer normals of the three faces that have one
vertex next to the tip have positive products with the edges at the tip. The three angles at the tip are right angles, and the three edges there have the same length. If the solid is not locally Rupert, then for all six orders `i`, `j`, `k` the
vertex opposite to `i` is higher than the one opposite to `j`, in the view from the end of the edge `k` to the vertex opposite to `i`. For the SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`) all six products are `1 / 4`, if the edges have the length 1.

This is a condition of `ViewFromTipTriangleOfNotLocally`. So for right angles and equal lengths, the conclusion there is true without the condition.

Why: The products for `i`, `j`, `k` and for `j`, `i`, `k` have a positive sum, so one of them is positive. Suppose that the product for `i`, `j`, `k` is not positive. Together with the theorem for `j`, `i`, `k`, this says that the coordinate `i` of the vertex opposite to
`j` is very close to `1`. Now take the product for `k`, `j`, `i`. If it is positive, use the theorem for this order, and that the face with the end of the edge `i` has a normal with positive products. If it is not positive, use the theorem for `j`, `k`, `i`, and that
another coordinate of the same vertex is very close to `1`, too. In both cases, this is a contradiction. (Besides this, we need `2 c i + c j ≤ 1`, see `PiercingNumbersOfRightNotLocally`.) -/
def SixProductsOfRightNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫

/-- **For right angles and equal lengths at the tip, the piercing numbers are between .22 and .367.** The solid is as in `SixProductsOfRightNotLocally`, and `q` and `R` are as in `ThreeStripsAtTheTipLocally`. The line from
the tip to the vertex opposite to `i` pierces the plane of `x 0`, `x 1`, `x 2`, and `c i = q i i / R i` says where. If the solid is not locally Rupert, then each of the three numbers is in this interval, and they are not very different from each other. In the
SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`) all three are `1 / 3`. So for right angles and equal lengths, a solid of this type is locally Rupert if one of these inequalities is false.

Why: For `2 c i + c j ≤ 1` look along the point of the plane with the coordinates `c i`, `c j`, `1 - c i - c j`. After a small tilt, the shadow is a quadrilateral. The diagonal from the end of the edge `k` is in front, so its ends must be higher than
those of the other one. The second inequality follows from `ViewFromTipTriangleOfNotLocally`, because its condition is always true (`SixProductsOfRightNotLocally`). Both together give the upper bound. If the smallest
number is at most `.22`, then the test of `SixTestsForRightAnglesAtTheTip` for the numbers in increasing order succeeds with `r = 3 / 5`. -/
def PiercingNumbersOfRightNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i, 11 / 50 < c i ∧ c i ≤ (√3 - 1) / 2) ∧ ∀ i j, i ≠ j → 2 * c i + c j ≤ 1 ∧ c j ≤ c i / (1 - c i)

end RightAngledTipBounds

section RightAnglesAtTheTip

open scoped RealInnerProductSpace

/-- **The products of the edges at the tip are comparable.** The solid is as in `AltitudesAtTipOfNotLocally`: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. Let `m₁` and `m₂` be outer normals of the faces `x 1`, `x 3`, `x 5`
and `x 2`, `x 3`, `x 4`, and suppose that both have a positive product with the edge from the tip to `x 0`. Start with this edge and subtract `r` times the edge from the tip to `x 2`, as long as the products with `m₁` and `m₂` are not negative. If the solid is not
locally Rupert, then in this direction `x 1` is not higher than the tip.

The meaning: If all products of the outer normals of the three faces next to the tip with the edges are positive, then the angles at the tip are not acute (`AltitudesAtTipOfNotLocally`). So the theorem says that the size of the product of the edges to `x 0` and `x 1` is at least `r` times the size of the product of the edges to `x 1` and `x 2`.
The largest `r` is positive. It depends only on the coordinates of `x 3`, `x 4`, `x 5` in the basis of the three edges, not on the lengths and the angles at the tip. One angle at the tip cannot be nearly right if another one is far from it. For another order of the vertices, change their names. The
tenth face `x 3`, `x 4`, `x 5` is not needed.

Why: Suppose that `x 1` is higher than the tip in the direction `u = (x 0 - x 6) - r (x 2 - x 6)`. Make `r` a little smaller and tilt `u` a little away from `x 1`. The outline is the tip, `x 1`, `x 3`, `x 2`. Now `x 1` is higher than the tip and `x 2` is lower. So the
outline has only one peak, and the solid is locally Rupert (`UnimodalOutlineNextToViewLocally`). -/
def ProductsAtTipOfNotLocallyAreComparable : Prop :=
  ∀ (x : Fin 7 → ℝ³) (m₁ m₂ : ℝ³) (r : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    IsOuterNormal x {1, 3, 5} m₁ → IsOuterNormal x {2, 3, 4} m₂ → 0 < ⟪m₁, x 0 - x 6⟫ → 0 < ⟪m₂, x 0 - x 6⟫ → ¬ IsLocallyRupert (Finset.univ.image x) →
    0 ≤ r → r * ⟪m₁, x 2 - x 6⟫ ≤ ⟪m₁, x 0 - x 6⟫ → r * ⟪m₂, x 2 - x 6⟫ ≤ ⟪m₂, x 0 - x 6⟫ → ⟪x 0 - x 6, x 1 - x 6⟫ ≤ r * ⟪x 1 - x 6, x 2 - x 6⟫

/-- **One right angle at the tip forces three.** The solid is as in `AltitudesAtTipOfNotLocally`. Suppose that the angle at the tip between the edges to `x 0` and `x 1` is not obtuse. Four products of outer normals with these two edges have
to be positive: the normal of `x 0`, `x 4`, `x 5` with the edge to `x 1`, the normal of `x 1`, `x 3`, `x 5` with the edge to `x 0`, and the normal of `x 2`, `x 3`, `x 4` with both edges. If the solid is not locally Rupert, then all three angles at the tip are
right angles. So if these products are positive for all three pairs of edges, then a solid with exactly one or exactly two right angles at the tip is locally Rupert.

Why: This is `ProductsAtTipOfNotLocallyAreComparable` with a small positive `r`. If the product of the edges to `x 0` and `x 1` is zero, then the product of the edges to `x 1` and `x 2` is not negative. The same is true if `x 0` and `x 1`
change places. The angles are not acute, so the products are zero. -/
def OneRightAngleAtTheTipForcesThree : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ m, IsOuterNormal x {0, 4, 5} m → 0 < ⟪m, x 1 - x 6⟫) → (∀ m, IsOuterNormal x {1, 3, 5} m → 0 < ⟪m, x 0 - x 6⟫) →
    (∀ m, IsOuterNormal x {2, 3, 4} m → 0 < ⟪m, x 0 - x 6⟫ ∧ 0 < ⟪m, x 1 - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    0 ≤ ⟪x 0 - x 6, x 1 - x 6⟫ → ⟪x 0 - x 6, x 1 - x 6⟫ = 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ = 0

/-- **The angles at the tip are all right or all obtuse.** The solid is as in `AltitudesAtTipOfNotLocally`, with all nine products positive. If it is not locally Rupert, then the three angles at the tip are three right angles or three obtuse
angles. The first case occurs: an example is the SeptopertM18.

Why: The angles are not acute, and `OneRightAngleAtTheTipForcesThree` applies to each of them. -/
def AnglesAtTheTipAreAllRightOrAllObtuse : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) ∨ ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ < 0

end RightAnglesAtTheTip

section OtherTips

/-!
## A hidden vertex can be replaced

A motion that opens a solid is found by looking at the outline of one shadow. A vertex that is not needed for this shadow has no influence. So it can be replaced by other points of the solid.
Two tests for a tip with three right angles use only such views. So they are also tests for solids with a tip that is not right-angled: Compare with the right-angled tip over the same three points.
-/

open scoped RealInnerProductSpace

/-- **A hidden vertex can be replaced.** Let `S` be a finite set of points and `O` one more point. Look at the solid with the vertices `S` and `O` along `u`, and suppose that `O` does not stick out of the shadow of `S`. If a rigid motion moves all
points of `S` and `O` strictly inward at this view, then the same motion also moves all points of `V` strictly inward at the same view, for every finite set `V` that contains `S` and is contained in the hull of `S` and `O`. So all these solids are
locally Rupert. The main case is `V = S ∪ {T}`: The vertex `O` is replaced by a point `T` in the hull of `S` and `O`.

Why: All these solids have the same shadow. The velocity of a rigid motion is an affine function, and the points of this shadow that move strictly inward are a convex set. -/
def HiddenVertexCanBeReplaced : Prop :=
  ∀ (S V : Finset ℝ³) (O u ω τ : ℝ³), u ≠ 0 → (∃ r : ℝ, O + r • u ∈ convexHull ℝ (S : Set ℝ³)) → MovesInward (insert O S) u (fun x => cross ω x + τ) →
    S ⊆ V → (V : Set ℝ³) ⊆ convexHull ℝ (insert O (S : Set ℝ³)) → MovesInward V u (fun x => cross ω x + τ) ∧ IsLocallyRupert V

/-- **Six tests with another tip.** The seven points `x` satisfy the conditions of `SixTestsForRightAnglesAtTheTip`. In particular the three angles at `x 6` are right angles. If one of the six tests succeeds, then not only this solid is locally
Rupert, but every solid whose vertices are `x 0`, ..., `x 5` and any points of the solid `x`. For example, `x 6` can be replaced by any point `T` of the solid, and then the angles at the tip `T` are usually not right angles. Nothing is assumed about the
type of the new solid.

So this is a test for a solid with a tip `T` over the triangle `x 0`, `x 1`, `x 2`, if this triangle is acute: Let `x 6` be the point on the side of `T` from which the three sides of the triangle are seen under right angles (there is exactly one).
If `T` is in the hull of `x 0`, ..., `x 6`, compute the six tests for `x 6`.

The SeptopertM7 is not a counterexample: The three angles at its tip are right angles, so the point `x 6` for this solid is its tip itself. And there (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths) the last inequality is false for all `r`.

Why: In the views of `SixTestsForRightAnglesAtTheTip`, and in the unimodal views that are used for its conditions, the tip is hidden behind the triangle `x 0`, `x 1`, `x 2`. So all these solids have the same outline there. -/
def SixTestsWithAnotherTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W : Fin 3 → ℝ) (t r C E : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → 0 < r → r < 1 → t = r * W i / W j → C = q i j - t * q i i → E = t * q j i - q j j →
      1 - q i k < C → t * (1 - q j k) < E → W k * (1 - q j k) * (q j i + r * (q j j + q j k - 1)) < W j * E * q j i →
      W j * (q i i + q i j - 1) * (q j i + r * q j j) * (C * (1 - q j k) + E * (1 - q i k)) <
        (1 - r) * (1 - q i k) * (W j * E * (q i j * q j i - q i i * q j j) + W k * (1 - q j k) * ((1 - q j k) * (q i i + r * q i j) - (1 - q i k) * (q j i + r * q j j))) →
      ∀ V : Finset ℝ³, (∀ i, i ≠ 6 → x i ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (Set.range x) → IsLocallyRupert V

/-- **Two sides with a common corner slide, with another tip.** The seven points `x` satisfy the conditions of `TwoSidesCommonCornerSlideNextToRightTip`. In particular the three angles at `x 6` are right angles. If the test succeeds for one
number `u`, then every solid whose vertices are `x 0`, ..., `x 5` and any points of the solid `x` is locally Rupert. This is the same extension as `SixTestsWithAnotherTip`, for the seventh test.

Why: The corners of the quadrilateral shadow are `x 0`, `x 1`, `x 2` and one of the opposite vertices (for the first order), and the tip is inside. -/
def TwoSidesCommonCornerSlideAnotherTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (W R : Fin 3 → ℝ) (S u : ℝ), (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → (∀ l, R l = ∑ m, q l m - 1) → S = W i * W j + W j * W k + W k * W i →
      W j * W k < S * u → (W i + W j) * u < W j → u * R i < q i i → q j j < (1 - u) * R j →
      W i * W j ^ 2 * (q j i + q j j - 1) * (q j i - u * R j) * (1 - u) < (1 - q j k) * (W j - (W i + W j) * u) * (R j * W j * W k * (1 - u) + (S * u - W j * W k) * q j i) →
      ∀ V : Finset ℝ³, (∀ i, i ≠ 6 → x i ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (Set.range x) → IsLocallyRupert V

end OtherTips

section EdgeWall

open scoped RealInnerProductSpace

/-- **Two opposite edges at an acute angle.** The solid has the type of the Septopert: ten triangular faces, the tip `x 6` with the neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5`, where `x (k + 3)` is opposite to `x k`. No symmetry is assumed, and the lengths and the
angles are arbitrary. Suppose that the edge from `x 0` to `x 4` and the edge from `x 1` to `x 5` form an acute angle, as vectors. Then the solid is locally Rupert, under four conditions on the direction `e = x 4 - x 0`:

* `x 5` is lower than `x 4`.
* The outer normal `m₁` of the face `x 1`, `x 3`, `x 5` does not point down. In other words, `x 4` is not farther than `x 0` from the plane of this face.
* If the outer normal `m₂` of the face `x 1`, `x 2`, `x 6` does not point down, then the tip is lower than `x 2`.
* If `m₂` points down, then the outer normal `m₃` of the face `x 1`, `x 2`, `x 3` points up.

Here "lower", "up" and "down" refer to the direction `e`. For another order of the vertices, change their names.

For a solid with the symmetry of a triangular pyramid, the acute angle is the case in which the third condition of `SymmetricNopertsSatisfy` fails. For the Septopert the angle is slightly larger than 90 degrees.

Why: Look along the edge from `x 0` to `x 4`, and tilt the view a little, such that `x 0` is hidden behind `x 4`. The outline is `x 4`, `x 5`, `x 1`, `x 6`, `x 2`, or `x 4`, `x 5`, `x 1`, `x 2` if the tip is hidden, too. The heights fall from `x 4` to `x 5` to `x 1`: The second step is
the acute angle. The tip is lower than `x 2`. So only the neighbors `x 2` and `x 4` can be peaks. The outline is unimodal, and the solid is locally Rupert (`UnimodalOutlineNextToViewLocally`). -/
def OppositeEdgesAtAcuteAngleLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (m₁ m₂ m₃ : ℝ³),
    (∀ t ∈ ({{0, 2, 6}, {0, 1, 6}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    IsOuterNormal x {1, 3, 5} m₁ → IsOuterNormal x {1, 2, 6} m₂ → IsOuterNormal x {1, 2, 3} m₃ →
    0 < ⟪x 5 - x 1, x 4 - x 0⟫ → 0 < ⟪x 4 - x 5, x 4 - x 0⟫ → 0 ≤ ⟪m₁, x 4 - x 0⟫ →
    (0 ≤ ⟪m₂, x 4 - x 0⟫ → 0 < ⟪x 2 - x 6, x 4 - x 0⟫) → (⟪m₂, x 4 - x 0⟫ < 0 → 0 < ⟪m₃, x 4 - x 0⟫) → IsLocallyRupert (Finset.univ.image x)

/-- **Beyond the edge wall, every tip gives a locally Rupert solid.** Take the six vertices of a symmetric solid with right angles at the apex `0`: the three unit vectors, and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)` with `0 < d < x`. Replace the apex by any point `T` of the
tetrahedron with the corners `0`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, but not of its last face, where the coordinates have the sum 1. In general the new solid has no symmetry. If `x + d < x ^ 2 + 2 d x`, then it is locally Rupert.

The inequality says that the edge from `(1, 0, 0)` to `(x, d, x)` and the edge from `(0, 1, 0)` to `(x, x, d)` form an acute angle. It is the opposite of the condition `edge` of `SeptopertWalls` for right angles at the apex, where `d` is called `z`. The tip does not occur in it. The
SeptopertM7 has `x = 11 / 14` and `d = 2 / 7`, and there `x + d` is larger than `x ^ 2 + 2 d x` by `1 / 196`.

Why: If `x` is not much larger than 1, all conditions of `OppositeEdgesAtAcuteAngleLocally` hold. The view is next to the edge from `(1, 0, 0)` to `(x, d, x)`, for all `T`. If `x` is so large that this fails, tilt this view the other way. Then the outline is a quadrilateral without the tip, and it also is unimodal. -/
def EveryTipBeyondTheEdgeWallLocally : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → x + d < x ^ 2 + 2 * d * x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 →
    IsLocallyRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

end EdgeWall

section OffAxisTip

open scoped RealInnerProductSpace

/-- **A tip off the axis gives a Rupert solid.** Take the six vertices of `EveryTipBeyondTheEdgeWallLocally`: the three unit vectors, and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)` with `0 < d < x`. The seventh vertex is a point `T` of the
tetrahedron with the corners `0`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, but not of its last face, where the coordinates have the sum 1. If the three coordinates of `T` are not all equal, then the solid is Rupert.

The six vertices have a third turn and three mirrors, and the axis of the turn is the line of the points with three equal coordinates. So a solid of this kind that is not Rupert has the same symmetries. The passage is usually not a small motion: The inner copy is
close to a mirror image of the solid. For example, the SeptopertM7 has `d = 2 / 7`, `x = 11 / 14`, and `T = 0`. It is not Rupert, but if its tip moves into the solid and leaves the axis, then the solid is Rupert, no matter how small the step is.

Why: Let `T 0 < T 1`. Look along `(2 b, -1, -1)` with a suitable `b < 1 / 2`. The shadow of the six vertices is a trapezoid with the corners `(0, 1, 0)`, `(0, 0, 1)`, `(x, x, d)`, `(x, d, x)`, or this trapezoid and the corner `(1, 0, 0)`. After a small tilt there is
a motion that moves all six vertices strictly inside. The inner copy is the mirror image that exchanges the first two coordinates. It has the same six vertices, and its tip is strictly inside the shadow of the solid, since the step from `T` to its mirror image points into
the angle between `(0, 1, 0)` and `(0, 0, 1)` on the screen. So the same small motion opens the mirror image. If `x` or `d` is so large that this view fails, then `EveryTipBeyondTheEdgeWallLocally` applies. -/
def TipOffTheAxisIsRupert : Prop :=
  ∀ (d x : ℝ) (T : ℝ³), 0 < d → d < x → (∀ i, 0 ≤ T i) → T 0 + T 1 + T 2 < 1 → ¬ (T 0 = T 1 ∧ T 1 = T 2) →
    IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

/-- **A tip away from the apex gives a locally Rupert solid.** The six vertices and `T` are as in `TipOffTheAxisIsRupert`, but now `T` can be on the axis, too. If one coordinate `T i` is positive and larger than `(d + x - 1) / (1 + x - d)` times the number
`1 - T 0 - T 1 - T 2`, then the solid is locally Rupert. (This is the bound for `x < 1 + d`. For other `x` the solid is always locally Rupert.)

For `d = 2 / 7` and `x = 11 / 14`, as in the SeptopertM7, the factor is `1 / 21`. So the tip `(t, t, t)` with `t > 1 / 24` gives a locally Rupert solid. The SeptopertM7 has `t = 0`.

Why: Look along `(2 b, -1, -1)` as for `TipOffTheAxisIsRupert`, where `i = 0` and `b` is slightly larger than `(d + x - 1) / (2 x)` (and positive). The tip is strictly inside the triangle of the three unit vectors on the screen. So the motion that opens the other six
vertices is enough. -/
def TipAwayFromTheApexLocally : Prop :=
  ∀ (d x : ℝ) (T : ℝ³) (i : Fin 3), 0 < d → d < x → (∀ j, 0 ≤ T j) → T 0 + T 1 + T 2 < 1 → 0 < T i → (d + x - 1) * (1 - T 0 - T 1 - T 2) < (1 + x - d) * T i →
    IsLocallyRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

/-- **The coordinates of the tip can be negative.** The solid has the six vertices of `TipOffTheAxisIsRupert`: the three unit vectors and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)`. The seventh vertex is the tip `T`, with `F = 1 - T 0 - T 1 - T 2 > 0`, so `T` is on the
near side of the plane of the three unit vectors. The number `b` gives the view `(2 b, -1, -1)`; the five inequalities for `b`, `d`, `x` say that a small motion moves the six vertices into the shadow. If `T 0 < T 1`, and `2 (1 - b) T 0 + F`, `2 (1 - b) T 2 + F` and
`2 (1 - b) (T 0 + T 1) + (1 - 2 b) F` are positive, then the solid is Rupert. These three bounds hold if no coordinate is negative. For example `b = 2 / 5`, `d = 2 / 7`, `x = 11 / 14`, `T = (-1 / 100, 1 / 50, 1 / 50)` satisfies all assumptions.

Why: The inner copy is the mirror image that exchanges the first two coordinates. The three bounds say that the exchanged tip is a combination with positive coefficients of the tip and the three unit vectors on the screen. -/
def TipWithSmallNegativeCoordinatesIsRupert : Prop :=
  ∀ (b d x : ℝ) (T : ℝ³), 0 < b → b < 1 / 2 → d < x → x < 1 + d → 0 < 1 + 2 * b * x - d - x → 0 < d + 2 * b * x - b →
    T 0 + T 1 + T 2 < 1 → 0 < 2 * (1 - b) * T 0 + (1 - T 0 - T 1 - T 2) → 0 < 2 * (1 - b) * T 2 + (1 - T 0 - T 1 - T 2) →
    0 < 2 * (1 - b) * (T 0 + T 1) + (1 - 2 * b) * (1 - T 0 - T 1 - T 2) → T 0 < T 1 →
    IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

/-- **Over six symmetric vertices, a nopert with positive normals has its tip on the axis.** The vertices `y 0`, ..., `y 6` are the three unit vectors, the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)` and the tip `T = y 6`, with `T 0 + T 1 + T 2 < 1`. No sign is assumed for `d`, `x` or
the coordinates of `T`. The first assumption lists nine triangles that are faces (the tenth is `y 3`, `y 4`, `y 5`), the type of the Septopert. The second says that the outer normal of each of the faces `y 0 y 4 y 5`, `y 1 y 3 y 5`, `y 2 y 3 y 4` has a positive product with the three
edges from the tip to `y 0`, `y 1`, `y 2`. If such a solid is not Rupert, then `T = (t, t, t)` with `t ≥ 0`, so it has the third turn and the mirrors of the six vertices. Also `0 < d ≤ x - 1 / 2`, `x < 1`, and the bounds of `NopertWithSymmetricBaseIsSymmetric` hold.

Why: `BoundsForArbitraryTipFromRightAngledTip`, with the right angles at `0`, gives the bounds for `d` and `x`. If one coordinate of `T` is negative, it shows that the other two are larger than its absolute value and smaller than a third of `1 - T 0 - T 1 - T 2`. So
`TipWithSmallNegativeCoordinatesIsRupert` applies with `b = 2 / 5`. Otherwise `NopertWithSymmetricBaseIsSymmetric` applies. -/
def NopertOverSixSymmVerticesHasItsTipOnAxis : Prop :=
  ∀ (d x : ℝ) (T : ℝ³),
    let y : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T]
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal y t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal y t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, y i - y 6⟫) →
    T 0 + T 1 + T 2 < 1 →
    ¬ IsRupert {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T} →
      T 0 = T 1 ∧ T 1 = T 2 ∧ 0 ≤ T 0 ∧ 0 < d ∧ d ≤ x - 1 / 2 ∧ x < 1 ∧ x ^ 2 + 2 * d * x ≤ x + d ∧ (0 < T 0 → T 0 * (4 * x + 2 * d - 2) ≤ d + x - 1)

end OffAxisTip

section EdgeViewWithALevelLine

open scoped RealInnerProductSpace

/-- **A view along an edge at the tip triangle.** The solid has nine faces of the type of the Septopert: The tip `x 6` has the three neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5` are opposite to them. The numbers `q i` are the
coordinates of `x (3 + i)` in the basis of the three edges at the tip. The angles at the tip are arbitrary. Let `B l = x l` and `A l = x (3 + l)`. Look from `B k` to `B j`, for one of the six orders `i`, `j`, `k`. Suppose:
- The first four inequalities say what the shadow is: On the screen, `A j` is closer than `B i` to the line through the tip and `B k`. If the view is tilted a little, such that `B j` moves away from `B k` on the screen, in the direction of the edge from the tip to `B i`, then `B j` is
  behind the solid. The vertex `A k` is on the inner side of the lines through `B i`, `A j` and through `A j`, `A i`. So the outline is the pentagon tip, `B i`, `A j`, `A i`, `B k`.
- The other four compare the heights, where the direction from `B j` to `B k` is up: The tip is not higher than `B i`, and `B k`, `A i`, `A j` are higher than `B i`.

Then the solid is locally Rupert. The test has no free number: One only has to try the six orders.

Why: Tilt the view as described, and turn the solid such that each point moves on the screen parallel to the side between the tip and `B k`, with a speed proportional to its height over `B i`. The tip moves inward along this side, and `B k`, `A i`, `A j` move in
the other direction, also inward. `B i` stands still. So the level of `B i` separates the tip from the other corners, and `LevelLineOfRimLocally` applies at the corner `B i`. -/
def EdgeViewWithALevelLineLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      q j i < 1 → 1 < q i j + q i k → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) →
      (let B := ![x 0, x 1, x 2]
       let A := ![x 3, x 4, x 5]
       ⟪B k - B j, x 6 - B i⟫ ≤ 0 ∧ 0 < ⟪B k - B j, B k - B i⟫ ∧ 0 < ⟪B k - B j, A i - B i⟫ ∧ 0 < ⟪B k - B j, A j - B i⟫) →
      IsLocallyRupert (Finset.univ.image x)

/-- **A view along an edge, for right angles at the tip.** The solid is as in `EdgeViewWithALevelLineLocally`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from the tip to `x l`. Then only two conditions on the
heights are left: `W j * q i j < W k * q i k` and `W j * q j j < W k * q j k`. If they and the four conditions on the shadow hold for one of the six orders, then the solid is locally Rupert.

An example has the tip at the origin, the ends `(47, 0, 0)`, `(0, 46, 0)`, `(0, 0, 47)` of the three edges, and the opposite vertices `(13, 36, 37)`, `(37, 13, 37)`, `(37, 36, 13)`, with the order `2`, `1`, `0`. The six tests of
`SixTestsForRightAnglesAtTheTip` and the test of `TwoSidesCommonCornerSlideNextToRightTip` fail for this solid.

The test does not apply to the SeptopertM7 (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths), as it must be. If a solid has a mirror that exchanges the edges `j` and `k`, then the third and the fourth inequality for the shadow and the first one for the heights
are equalities: `x (3 + j)` and `x (3 + k)` have the same image on the screen, and `x (3 + i)` has the same height as the end of the edge `i`. So the test needs a solid without this mirror, but a small change of the solid can be enough.

Why: At the view from `x k` to `x j` the tip and the end of the edge `i` have the same height. The small tilt makes the end of the edge higher. -/
def EdgeViewOfRightAngledTipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ W : Fin 3 → ℝ, (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
      q j i < 1 → 1 < q i j + q i k → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) →
      W j * q i j < W k * q i k → W j * q j j < W k * q j k →
      IsLocallyRupert (Finset.univ.image x)

end EdgeViewWithALevelLine

section EdgeViewWithAFarCorner

open scoped RealInnerProductSpace

/-- **A view along an edge, when a corner sticks out.** The solid is as in `EdgeViewOfRightAngledTipLocally`: It has nine faces of the type of the Septopert, and the three angles at the tip are right angles. Let `B l = x l` and `A l = x (3 + l)`. The number `W l` is
the squared length of the edge from the tip to `B l`, and `q i` are the coordinates of `A i` in the basis of these edges. Look from `B k` to `B j`, for one of the six orders `i`, `j`, `k`. On the screen, the edge from the tip to `B i` is perpendicular to the edge from the tip to `B k`.
`EdgeViewOfRightAngledTipLocally` needs `q j i < 1`: The corner `A j` is closer than `B i` to the line through the tip and `B k`. Here we have the other case, `1 ≤ q j i`. Suppose:
- `A j` is also farther than `A i` from this line.
- The vertex `A k` is on the inner side of the lines through `B i`, `A j` and through `A j`, `A i`. So the outline is the pentagon tip, `B i`, `A j`, `A i`, `B k`. For the second line, `A k` can also be on the line, if the determinant of `q` is positive. Then a small tilt of the view
  brings `A k` to the inner side.
- `A i` and `A j` are higher than the tip and `B i`, where the direction from `B j` to `B k` is up.
- The last inequality holds. It compares the two sides of the pentagon at `B i`, `A j` and at `A i`, `B k`.

Then the solid is locally Rupert. The test has no free number. If `q j i = 1`, then the last inequality is always true, since its left side is zero.

Why: Let `q j i > 1`. Turn the solid such that a point `v` with the coordinates `v i`, `v j`, `v k` moves with the speed `-W j * v j` parallel to the edge from the tip to `B i`, and with the speed `W i * v i - z * (W k * v k - W j * v j)` parallel to the edge from the tip to `B k`. For all
numbers `z` this is a rigid motion. Add a small shift into the angle at the tip. Then the ends of the five sides move to the inner side if `z` is positive and satisfies one upper bound, from the side `B i`, `A j`, and three lower bounds. Since the pentagon is convex, two of the lower bounds
are smaller than the upper bound or follow from the third one. The third one is from the side `A i`, `B k`, and it is smaller than the upper bound by the last inequality. A small tilt of the view hides `B j` and changes nothing else.

If `q j i = 1`, then the sides from the tip to `B k` and from `B i` to `A j` are parallel. No motion is strictly inward at the view itself. Tilt the view by a small `e`. Now `B i` is higher than the tip, and a motion with speeds of the size `e` across these two sides is strictly
inward. -/
def EdgeViewWithAFarCornerLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ W : Fin 3 → ℝ, (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
      1 ≤ q j i → q i i < q j i → (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) →
      ((q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) ∨
        (q i j + q i k - q j j - q j k) * (q k i - q j i) = (q i i - q j i) * (q k j + q k k - q j j - q j k) ∧ 0 < Matrix.det (Matrix.of q)) →
      W j * q i j < W k * q i k → W j * q j j < W k * q j k →
      (W k * q j k - W j * q j j) * (q j i - 1) * (W i * q i i ^ 2 + W j * q i j * (q i j + q i k - 1)) <
        (W k * q i k - W j * q i j) * q i i * (W i * q j i * (q j i - 1) + W j * q j j * (q j j + q j k)) →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two parallel triangles with perpendicular sides.** The solid has the tip `0` with right angles, and the ends `p 0`, `p 1`, `p 2` of the edges at the tip. The numbers `c i` are positive with the sum 1, and they are proportional to `1 / ‖p i‖ ^ 2`. So `∑ i, c i • p i` is the point of the
plane of `p 0`, `p 1`, `p 2` that is closest to the tip. There are three more vertices `A 0`, `A 1`, `A 2`, and their coordinates in the basis `p` are given by the `c i` and one more number `R`. The plane of the second triangle is parallel to the plane of the first one, and its distance from the
tip is larger by the factor `1 + R`. Each side of the second triangle is parallel to an altitude of the first one, so it is perpendicular to one of its sides.

If `1 ≤ R`, then the solid is locally Rupert. So there is a family with three parameters, not counting the size, and the lengths of the three edges at the tip can be different.

An example has the edges `(30, 0, 0)`, `(0, 30, 0)`, `(0, 0, 30)` and the vertices `(11, 21, 31)`, `(31, 11, 21)`, `(21, 31, 11)`, with `c i = 1 / 3` and `R = 11 / 10`.

Why: The sum of the three numbers `c i * (R + (1 - c i) / (c 0 * c 1 + c 1 * c 2 + c 2 * c 0))` is `R + 2`. So one of them is at least 1. For this `i`, use the view of `EdgeViewWithAFarCornerLocally`, with `j = i + 1` and `k = i + 2`. At this view the second triangle is seen from the side: Its
three vertices are on a line of the screen, and `A i` and `A j` have the same height. The difference of the two sides of the last inequality is a product of positive numbers. -/
def ParTrianglesPerpendicularSidesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (s R : ℝ), (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) → (∀ i, 0 < c i) → c 0 + c 1 + c 2 = 1 → 0 < s → (∀ i, c i * ‖p i‖ ^ 2 = s) → 1 ≤ R →
    let L := 1 / (c 0 * c 1 + c 1 * c 2 + c 2 * c 0)
    IsLocallyRupert (tipAndTwoTriangles p
      ![![R * c 0, c 1 * (R + L * c 0), c 2 * (R + L * (1 - c 2))],
        ![c 0 * (R + L * (1 - c 0)), R * c 1, c 2 * (R + L * c 1)],
        ![c 0 * (R + L * c 2), c 1 * (R + L * (1 - c 1)), R * c 2]])

end EdgeViewWithAFarCorner

section LengthsAtTheTip

/-! ## Very different lengths at a right-angled tip -/

open scoped RealInnerProductSpace

/-- **A solid is Rupert if it contains a triangle that holds a box around one of its shadows.** Let `P`, `Q`, `T` be three points of the solid, such that the angles of the triangle at `P` and at `Q` are not obtuse. The number `S` is twice its area. Look at the solid on a screen with
the axes `e 0` and `e 1`, and suppose that the shadow has at most the width `c` in the direction `e 0` and at most the width `a` in the direction `e 1`. A rectangle with the sides `c` and `a`, with the side `c` on `PQ`, fits into the triangle if `c + a ‖PQ‖² / S ≤ ‖PQ‖`. If the
inequality is strict, then the solid is Rupert. Nothing else is assumed: The solid is any finite set of points whose hull has inner points, and `PQ` need not be an edge.

An example is the triangle with the corners `0`, `(5, 0, 0)`, `(0, 5, 0)` in a solid between the planes `z = 0` and `z = 1`, with the side `PQ` of length `5 √2 = 7.07`. If the solid has at most the width 5 in the direction of the `x` axis, then the condition is `5 + 2 < 7.07`.

Why: Cut the triangle parallel to `PQ`, a little farther from `PQ` than `a`. This gives a trapezoid that contains the rectangle, and `EdgeLongerThanShadowIsRupert` applies. -/
def TriangleHoldsBoxAroundShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 2 → ℝ³) (P Q T : ℝ³) (S a c : ℝ), Orthonormal ℝ e → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    P ∈ convexHull ℝ (V : Set ℝ³) → Q ∈ convexHull ℝ (V : Set ℝ³) → T ∈ convexHull ℝ (V : Set ℝ³) →
    0 ≤ ⟪T - P, Q - P⟫ → 0 ≤ ⟪T - Q, P - Q⟫ → 0 < S → S ^ 2 = ‖Q - P‖ ^ 2 * ‖T - P‖ ^ 2 - ⟪T - P, Q - P⟫ ^ 2 →
    (∀ v ∈ V, ∀ w ∈ V, ⟪e 0, w - v⟫ ≤ c ∧ ⟪e 1, w - v⟫ ≤ a) → c + a * ‖Q - P‖ ^ 2 / S < ‖Q - P‖ → IsRupert V

/-- **A solid in a box is Rupert if it contains a corner of the box and one edge of the box is short.** The box has the edges `L 0`, `L 1`, `L 2` in the directions `e 0`, `e 1`, `e 2`. The solid is any finite set of points in the box, such that its hull contains one corner `o` of the box and
the three corners next to it. If one of the three edges is shorter than `(√2 - 1) / 2 = .2071` times each of the others, then the solid is Rupert.

An example is the box with the edges `1`, `5`, `5`. The points `(0, 0, 0)`, `(1, 0, 0)`, `(0, 5, 0)`, `(0, 0, 5)`, with any other points of the box, are a Rupert solid.

Why: Look along the longest edge. The shadow is in a rectangle with the sides `L i` and `m`, where `m` is the middle one of the three lengths. The solid contains a right-angled triangle with two legs of length `m`. The rectangle fits into this triangle, with the long side on the hypotenuse,
if `m + 2 L i < √2 m` (`TriangleHoldsBoxAroundShadowIsRupert`). -/
def BoxCornerWithAShortEdgeIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) →
    (∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) → o ∈ convexHull ℝ (V : Set ℝ³) → (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) →
    ∀ i, (∀ j, j ≠ i → L i < (√2 - 1) / 2 * L j) → IsRupert V

/-- **A solid in a box is Rupert if it contains a corner of the box and one edge of the box is long.** The solid and the box are as in `BoxCornerWithAShortEdgeIsRupert`. If one of the three edges is at least `2 + √2 = 3.4143` times as long as each of the others, then the solid is Rupert.

An example is the box with the edges `7`, `2`, `2`. The points `(0, 0, 0)`, `(7, 0, 0)`, `(0, 2, 0)`, `(0, 0, 2)`, with any other points of the box, are a Rupert solid.

Why: Look along the long edge. The shadow is in a rectangle with the two short lengths `m ≤ M` as sides. Take the triangle of the three corners next to `o`. Its shortest side `PQ` joins the ends of the two short edges, and its height over `PQ` is larger than the long edge.
The rectangle fits into this triangle, with the side `m` on `PQ`: The length of `PQ` is at least `√2 m`, and at the height `M` the triangle has lost less than `1 / (2 + √2)` of its width (`TriangleHoldsBoxAroundShadowIsRupert`). -/
def BoxCornerWithALongEdgeIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) →
    (∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) → o ∈ convexHull ℝ (V : Set ℝ³) → (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) →
    ∀ i, (∀ j, j ≠ i → (2 + √2) * L j ≤ L i) → IsRupert V

/-- **The lengths at a right-angled tip of a Nopert are not very different.** The solid is as in `SixTestsForRightAnglesAtTheTip`: It has the type of the Septopert, the outer normals of the three faces that have one vertex next to the tip have positive products with the
edges at the tip, and the three angles at the tip are right angles. If the solid is not Rupert, then each edge at the tip is at least `.2071` times as long as the shorter one of the other two, and less than `3.4143` times as long as the longer one.

Why: Such a solid is in a box with a corner at the tip. So `BoxCornerWithAShortEdgeIsRupert` and `BoxCornerWithALongEdgeIsRupert` apply. The passage is not a small motion. -/
def LengthsAtTheRightAngledTipOfANopert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, L l = ‖![x 0, x 1, x 2] l - x 6‖) → ¬ IsRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (√2 - 1) / 2 * min (L j) (L k) ≤ L i ∧ L i < (2 + √2) * max (L j) (L k)

/-- **The view through two piercing points.** The solid is as in `PiercingPointsOfNotLocally`, and `c i = q i i / R i` are the piercing numbers. The lengths and the angles are arbitrary. For two of the three edges at the tip, `i` and `j`, look from the tip along the point `u` of
the plane of `x 0`, `x 1`, `x 2` with the coordinates `c i`, `c j`, and `1 - c i - c j` for the third edge `k`. If the solid is not locally Rupert, then the end of the edge `i` is not higher than the end of the edge `k` in this direction. By symmetry, the same is true for the edge `j`.

Why: After a small tilt, the shadow is a quadrilateral. Its corners are the ends of the edges and the vertex opposite to `k`, and the diagonal from the end of the edge `k` is in front. So its ends must be higher than those of the other one. -/
def ViewThroughTwoPiercingPointsOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u, u = c i • (![x 0, x 1, x 2] i - x 6) + c j • (![x 0, x 1, x 2] j - x 6) + (1 - c i - c j) • (![x 0, x 1, x 2] k - x 6) →
      ⟪![x 0, x 1, x 2] i - x 6, u⟫ ≤ ⟪![x 0, x 1, x 2] k - x 6, u⟫

/-- **Piercing numbers and lengths at a right-angled tip.** The solid is as in `ViewThroughTwoPiercingPointsOfNotLocally`, and the three angles at the tip are right angles. Let `W l` be the squared length of the edge from the tip to `x l`. If the solid is not locally Rupert, then
`W i * c i ≤ W k * (1 - c i - c j)` for all six orders. So `c i` is less than `W j / (W i + W j)`: The altitude from the tip in the face with the edges `i` and `j` divides the side in this ratio. For equal lengths this is `2 c i + c j ≤ 1`, see
`PiercingNumbersOfRightNotLocally`. For the squared lengths `1`, `4`, `4` it says that the piercing number of a long edge is less than `1 / 5`.

Why: This is `ViewThroughTwoPiercingPointsOfNotLocally`, with the products for right angles. -/
def PiercingNumbersAndLengthsAtRightTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * c i ≤ W k * (1 - c i - c j) ∧ c i * (W i + W j) < W j

/-- The conditions of `SixTestsForRightAnglesAtTheTip` for the order `i`, `j`, `k` and the number `r`, multiplied by `W j`, where the last one is replaced: The heights `R i` and `R j` are in the places of `1 - q i k` and `1 - q j k`. -/
def ShortTest (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ) : Prop :=
  let X := 1 - q i k
  let Y := 1 - q j k
  let C := W j * q i j - r * W i * q i i
  let E := r * W i * q j i - W j * q j j
  0 < r ∧ r < 1 ∧ W j * X < C ∧ r * W i * Y < E ∧ W k * Y * (q j i + r * (q j j - Y)) < E * q j i ∧
    (q i i + q i j - 1) * (q j i + r * q j j) * (C * R j + E * R i) <
      (1 - r) * R i * (E * (q i j * q j i - q i i * q j j) + W k * Y * (Y * (q i i + r * q i j) - X * (q j i + r * q j j)))

/-- **Two short tests together.** The solid is as in `SixTestsForRightAnglesAtTheTip`. If the short tests for the two orders `i`, `j`, `k` and `j`, `i`, `k` both succeed, each for its own number, then the solid is locally Rupert. The lengths are arbitrary.

This is useful if `q i k` and `q j k` are both almost `1`. Then both sides of the last condition of `SixTestsForRightAnglesAtTheTip` are almost zero, but those of the short tests are not.

Why: If `(1 - q j k) / R j ≤ (1 - q i k) / R i`, then the short test for `i`, `j`, `k` implies the full one: Multiply by `(1 - q i k) / R i`. In the other case the same is true for `j`, `i`, `k`. -/
def TwoShortTestsForRightAnglesAtTheTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ r s : ℝ, ShortTest q R W i j k r → ShortTest q R W j i k s → IsLocallyRupert (Finset.univ.image x)

end LengthsAtTheTip

section RightAngledComparison

open scoped RealInnerProductSpace

/-- **The base triangle is acute.** The solid has nine faces of the type of the Septopert, with the tip `x 6`, and the outer normals of the three faces that have one vertex next to the tip have positive products with the three edges at the tip. The angles at the tip and the
lengths are arbitrary. If the solid is not locally Rupert, then the triangle `x 0`, `x 1`, `x 2` has three acute angles. The first inequality is stronger: The left side is not negative, since the angles at the tip are at least 90 degrees. The product for the angle at `x i` is the
difference of the two sides, plus the number `-⟪x i - x 6, x k - x 6⟫`, which is not negative.

So there is a point which sees the three sides of this triangle under right angles, see `RightAngledTipForNotLocallyExists`.

The conditions can hold: `RightAngledComparison.exampleLowerTip` is a solid near the SeptopertM18 with a lower tip.

Why: Let `c l` be the piercing numbers. The altitude from the tip in the face with the ends `x i` and `x j` bounds the product of the edges to `x j` and `x k` by the length of the edge to `x j`, with the factor `c j / (1 - c j)`. In the view through the piercing points of the edges `j`
and `k`, the vertex `x j` is not higher than `x i` (`ViewThroughTwoPiercingPointsOfNotLocally`). Put the bound into this inequality. Then the factor `1 - c j - c k` cancels. -/
def BaseOfSolidThatIsNotLocallyRupertIsAcute : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      -⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ ∧
      0 < ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫

/-- **The right-angled tip exists.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`. If it is not locally Rupert, then there is a point `O` on the side of the tip such that the edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular. The numbers `t l` are the coordinates
of the tip `x 6` in the basis of these edges, and `q i l` are those of `x 3`, `x 4`, `x 5`. The inequality `∑ l, t l < 1` says that `O` and the tip are on the same side of the plane of `x 0`, `x 1`, `x 2`.

Why: The triangle is acute. Go from its orthocenter perpendicular to its plane. The height is the square root of `W 0 * W 1 * W 2 / (W 0 * W 1 + W 1 * W 2 + W 2 * W 0)`, where `W l` is the product of the two sides at `x l`. -/
def RightAngledTipForNotLocallyExists : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∃ (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ), (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) ∧ x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) ∧ ∑ l, t l < 1 ∧
      ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)

/-- **An arbitrary tip in the coordinates of the right-angled tip.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O`, `t`, `q` are as in `RightAngledTipForNotLocallyExists`. Let `W l` be the squared length of the edge from `O` to `x l`, and
`R i = ∑ l, q i l - 1`. If the solid is not locally Rupert, then
- all numbers `q i l` and `R i` are positive.
- The numbers `q i i / R i` satisfy the same inequalities as for a right-angled tip, see `PiercingNumbersAndLengthsAtRightTip`. The place of the tip does not occur in them.
- `∑ l, W l * t l ^ 2 ≤ W i * t i + W j * t j`: The angles at the tip are at least 90 degrees. So at most one of the coordinates of the tip is negative or zero, if the tip is not `O`.
- For each `k` there are two upper bounds for `t k` over `1 - ∑ l, t l`. The first one is from the altitudes. The second one says that the coordinates of `x 3`, `x 4`, `x 5` in the basis of the edges from the old tip, with different indices, are less than `1`.

For the solid M7, with `W l = 1`, `q i i = 2 / 7` and `q i j = 11 / 14`, and a tip on the axis, `t l = s`, the first bound is `s ≤ 1 / 24`.

Why: The tip and `O` have different coordinates, but the differences are simple: The number `q i l / R i` is replaced by `(1 - ∑ m, t m) * (q i l / R i) + t l`. Take the inequalities of `PiercingPointsOfNotLocally` and
`ViewThroughTwoPiercingPointsOfNotLocally` for the tip. The coordinates of the tip cancel in some of them. The altitude in the face of `x i`, `x j` and the tip has the coordinates `W j * z`, `W i * z` and `-(W i + W j) * t k` with `z = 1 - ∑ l, t l + t k`. So after a
division, only `t k / (1 - ∑ l, t l)` occurs in its inequality. The hard part is `0 < q i i` if one coordinate of the tip is negative. Then the other two are large enough, by the inequality for the angles, and the altitude for one of them gives the sign. -/
def BoundsForArbitraryTipFromRightAngledTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)) → (∀ i, R i = ∑ l, q i l - 1) → (∀ l, W l = ‖![x 0, x 1, x 2] l - O‖ ^ 2) →
    (∀ i, 0 < R i ∧ ∀ l, 0 < q i l) ∧
    (∑ i, q i i / R i ≤ 1 ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * (q i i / R i) ≤ W k * (1 - q i i / R i - q j j / R j)) ∧
    (∀ i j, i ≠ j → ∑ l, W l * t l ^ 2 ≤ W i * t i + W j * t j ∧ (x 6 ≠ O → 0 < t i ∨ 0 < t j)) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      q i k / R i + (q i k / R i * ((W 0 * W 1 + W 1 * W 2 + W 2 * W 0) / (W i * W j)) - 1) * (t k / (1 - ∑ l, t l)) ≤ 1 ∧
      R i * (t k / (1 - ∑ l, t l)) < 1 - q i k

/-- **The comparison solid with a right-angled tip has the same faces.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O` and `t` are as in `RightAngledTipForNotLocallyExists`. Suppose that the solid is not locally Rupert. Replace the tip by
`O`. Then the ten triangles of the type of the Septopert that are faces before are faces after it, and an outer normal of a face without the tip is still an outer normal. If the coordinates `t l` of the old tip are not negative, then the outer normals of the three faces that have one
vertex next to the tip have positive products with the new edges at the tip, too. So the new solid satisfies the conditions on the faces in the theorems about right-angled tips. It is not claimed that the new solid is not locally Rupert.

Why: By `BoundsForArbitraryTipFromRightAngledTip` the coordinates `q i l` are positive. This gives the three faces at `O`. Take another face, with the outer normal `m`, and a vertex `x 3`, `x 4` or `x 5` of it, with the number `i`. The distance of `O` from its plane, times `R i`, is
the sum of the distances of `x 0`, `x 1`, `x 2`, times `q i l`. So it is positive. -/
def SolidWithRightAngledTipHasSameFaces : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (Function.update x 6 O) s m) ∧
    (∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x s m → IsOuterNormal (Function.update x 6 O) s m) ∧
    ((∀ l, 0 ≤ t l) → ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal (Function.update x 6 O) s m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - O⟫)

end RightAngledComparison

section LengthsForAnyTip

open scoped RealInnerProductSpace

/-- **A solid that contains a triangle on three perpendicular axes, and is narrow in one direction, is Rupert.** The solid is any finite set of points whose hull has inner points. It contains the three points at the distances `L l` from `o` on three perpendicular axes. The point `o` need
not be in the solid. Let `L k ≤ L j` for two of the axes. Suppose that the solid has at most the width `L k` along the axis `k`, and at most the width `a` along the third axis `i`. If `a ≤ (√2 - 1) / 2 * L k`, then the solid is Rupert. The factor is `.2071`. Nothing is assumed about the
width along the axis `j`, and nothing about `L i`.

`BoxCornerWithAShortEdgeIsRupert` is the case where the solid is in the box with the edges `L l`, contains `o`, and `a = L i`.

An example has the points `(1, 0, 0)`, `(0, 5, 0)`, `(0, 0, 5)`, `(1, 1, 1)`, with `a = 1`.

Why: Look along the axis `j`. The shadow is in a rectangle with the sides `L k` and `a`. Take the triangle of the three points, with the side `PQ` between the axes `j` and `k`. Its length `N` is at least `√2 L k`, and at most `√2 L j`. Twice the area of the triangle is larger than
`L j * L k`. So the rectangle fits into the triangle, with the side `L k` on `PQ`, if `a N² ≤ (N - L k) L j L k` (`TriangleHoldsBoxAroundShadowIsRupert`). The two bounds for `N` give this. -/
def TriangleOnThreeAxesInNarrowSolidRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³) (a : ℝ), Orthonormal ℝ e → (∀ l, 0 < L l) → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) → ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L k ≤ L j →
    (∀ v ∈ V, ∀ w ∈ V, ⟪e k, w - v⟫ ≤ L k ∧ ⟪e i, w - v⟫ ≤ a) → a ≤ (√2 - 1) / 2 * L k → IsRupert V

/-- **A solid that contains a long triangle on three perpendicular axes is Rupert.** The solid and the three points are as in `TriangleOnThreeAxesInNarrowSolidRupert`. Suppose that for two of the axes the solid has at most the width `L j` along the axis `j`. If the third length is at
least `2 + √2 = 3.4143` times as large as each of these two, then the solid is Rupert. Nothing is assumed about the width along the third axis.

`BoxCornerWithALongEdgeIsRupert` is the case where the solid is in the box with the edges `L l` and contains `o`.

An example has the points `(7, 0, 0)`, `(0, 2, 0)`, `(0, 0, 2)`, `(1, 1, 1)`.

Why: Look along the long axis. The proof of `BoxCornerWithALongEdgeIsRupert` uses only the triangle of the three points and the shadow. -/
def LongTriangleOnThreeAxesIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (e : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (o : ℝ³), Orthonormal ℝ e → (∀ l, 0 < L l) → (interior (convexHull ℝ (V : Set ℝ³))).Nonempty →
    (∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) → ∀ i, (∀ j, j ≠ i → (∀ v ∈ V, ∀ w ∈ V, ⟪e j, w - v⟫ ≤ L j) ∧ (2 + √2) * L j ≤ L i) → IsRupert V

/-- **The lengths for an arbitrary tip of a Nopert.** The solid is as in `BaseOfSolidThatIsNotLocallyRupertIsAcute`, and `O`, `t`, `q` are as in `RightAngledTipForNotLocallyExists`: From `O` the three sides of the base triangle are seen under right angles, and `t` and `q`
are the coordinates of the tip `x 6` and of `x 3`, `x 4`, `x 5`. Let `L l` be the distance from `O` to `x l`. The three lengths are arbitrary. If the solid is not Rupert, then for each order `i`, `j`, `k` of the axes:
- If `t j` and `t k` are not negative, then `L i` is less than `2 + √2` times the larger one of `L j` and `L k`.
- If `t i` and `t k` are not negative and `L k ≤ L j`, then `L i` is larger than `(√2 - 1) / 2` times `L k`.
- If `t i ≤ 0 ≤ t k` and `L k ≤ L j`, then the same is true for `L i * (M - t i)` in the place of `L i`. Here `M` is any number that is at least `1` and at least each coordinate `q n i`. The solid has at most this width along the axis `i`.

At most one of the numbers `t l` is negative, by `BoundsForArbitraryTipFromRightAngledTip`. For `t = 0` this is `LengthsAtTheRightAngledTipOfANopert`.

Why: The points `x 0`, `x 1`, `x 2` are on the three axes. Along an axis with `0 ≤ t l`, all coordinates are between 0 and 1. For the points `x 3`, `x 4`, `x 5` this holds since `q n l + R n * t l / (1 - ∑ m, t m)` is a coordinate for the old tip, which is less than 1. For the tip it
follows from the angles at the tip. So `LongTriangleOnThreeAxesIsRupert` and `TriangleOnThreeAxesInNarrowSolidRupert` apply. The point `O` is in general not in the solid. The passage is not a small motion. -/
def LengthsForAnArbitraryTipOfANopert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)) → (∀ l, L l = ‖![x 0, x 1, x 2] l - O‖) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ t k →
      (0 ≤ t j → L i < (2 + √2) * max (L j) (L k)) ∧
      (L k ≤ L j → 0 ≤ t i → (√2 - 1) / 2 * L k < L i) ∧
      (L k ≤ L j → t i ≤ 0 → ∀ M, 1 ≤ M → (∀ n, q n i ≤ M) → (√2 - 1) / 2 * L k < L i * (M - t i))

end LengthsForAnyTip

section OppositeEdges

open scoped RealInnerProductSpace

/-- **An inequality for two opposite edges that does not contain the tip.** The solid has the type of the Septopert: ten triangular faces, the tip `x 6` with the neighbors `x 0`, `x 1`, `x 2`, and the vertices `x 3`, `x 4`, `x 5`, where
`x (l + 3)` is opposite to `x l`. The outer normals of the three faces that have one vertex next to the tip have positive products with the three edges at the tip. The angles at the tip and the lengths are arbitrary. For different `i`, `j`, `k` take the edge `e` from the vertex `i` of
the base `x 0`, `x 1`, `x 2` to the vertex opposite to `j`. If the solid is not locally Rupert, then

* the vertex opposite to `k` is not lower than the one opposite to `j`, in the direction `e`, or
* the edge `e` and the edge from the vertex `j` of the base to the vertex opposite to `k` do not form an acute angle, as vectors.

The tip does not occur in the two products. For fixed `i`, the first case holds for at most one of the two orders of `j` and `k`: The two products are for two angles of one triangle, and their sum is the square of a side. So the second case holds for one order at least.

For right angles and equal lengths at the tip, the first case is impossible, see `OppositeEdgesAtRightTipFormNoAcuteAngle`.

Why: If both cases fail, then these are the first two conditions of `OppositeEdgesAtAcuteAngleLocally` for the edge `e`. The other conditions always hold. Let `q` be the coordinates of `PiercingPointsOfNotLocally`. The normal of the face at the vertex `j` does not
point down, since `1 ≤ q j j + q j i`. The normal of the face at the tip without the vertex `i` points up, since `q j i < 1`. The tip is lower than the vertex `k`: The angles at the tip are at least 90 degrees, and the altitudes there (`AltitudesAtTipOfNotLocally`) bound
the product of the edges to the vertices `j` and `k`. -/
def OppositeEdgesOfNotLocally : Prop :=
  ∀ x : Fin 7 → ℝ³,
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] k, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0 ∨ ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0

/-- **For right angles and equal lengths at the tip, opposite edges form no acute angle.** The solid is as in `OppositeEdgesOfNotLocally`. Suppose also that the three angles at the tip are right angles, and that the three edges there have the same length. If the solid is
not locally Rupert, then for all six orders `i`, `j`, `k` the edge from the vertex `i` of the base to the vertex opposite to `j`, and the edge from the vertex `j` of the base to the vertex opposite to `k`, do not form an acute angle, as vectors.

No symmetry is assumed for the vertices `x 3`, `x 4`, `x 5`. For the symmetric solids in `EveryTipBeyondTheEdgeWallLocally` with the tip `0`, the six products are `x ^ 2 + 2 d x - x - d`. So this is the edge wall of these solids.

Why: By `SixProductsOfRightNotLocally`, the first case of `OppositeEdgesOfNotLocally` is impossible. -/
def OppositeEdgesAtRightTipFormNoAcuteAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (L : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫ ≤ 0

end OppositeEdges

end MinimalityExtra
