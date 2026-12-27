# Minimality: Every nopert has at least 7 vertices

Every convex polyhedron with 6 or fewer vertices is Rupert, and the
[Septopert](septopert.md) is a nopert witness with 7 vertices. So we
achieve a tight bound: 7 is the smallest number of vertices for any
Nopert.

We also know something about the shape of a nopert with 7 vertices: It
is simplicial, meaning that it ts faces are all triangles. A simplicial
7-vertex nopert must have ten faces.

These minimality results are proved in Lean, depending on only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
proof that you need at least 7 vertices is relatively small, and we
found it in a day. The proof that you need 10 faces is considerably
more epic: It took me and three frontier models over a month to
complete, and was originally about 1.9 million lines of Lean!

Lean entry point: [`proof/Minimality.lean`](proof/Minimality.lean).

## Vertex minimality

```lean
/-- A nopert: a finite set of points that do not all lie in one plane (so
their convex hull is a genuine solid) and whose convex hull is not Rupert. -/
def IsNopert (V : Finset ℝ³) : Prop := ¬ Coplanar ℝ (V : Set ℝ³) ∧ ¬ IsRupert V

/-- Every nopert has at least 7 points. -/
theorem seven_le_card_of_isNopert (V : Finset ℝ³) (h : IsNopert V) : 7 ≤ V.card
```

`IsRupert` (in `proof/MainTheorem.lean`) is the same definition used for the
Septopert. `V` is a finite set of points; the solid is its convex hull. (In
this formalization, the points do not need to be the vertices. But this
also of course bounds the number of vertices.)

The same file also states sharper facts about point sets, including flat ones
(the Rupert property only looks at shadows, so a flat polygon can pass
through a copy of itself):

- every set of 6 or fewer points whose hull is a solid is Rupert
  (`isRupert_of_card_le_six`);
- every set of points that lies in a plane but not on a line is Rupert, for
  any number of points (`isRupert_of_coplanar_of_not_collinear`);
- a nonempty set of points on a line is never Rupert
  (`not_isRupert_of_collinear`);
- so for 6 or fewer points: Rupert ⟺ empty, or not all on one line
  (`isRupert_iff_of_card_le_six`);
- a nopert with exactly 7 points has no face containing 5 or more of them,
  so its faces are triangles and quadrilaterals
  (`facet_card_le_four_of_isFirstOrderNopert`, from
  `hasInwardMotion_of_card_seven_of_facet`).

## Seven-vertex Noperts are simplicial

The statement, in [`proof/MainTheorem.lean`](proof/MainTheorem.lean):

```lean
def AnySevenVertexNopertIsSimplicial : Prop :=
   ∀ vs : Finset ℝ³,
     vs.card ≤ 7 →
     (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
     ¬ IsRupert vs →
     ∀ face : Set ℝ³,
       IsExtreme ℝ (convexHull ℝ (vs : Set ℝ³)) face ∧ (affineSpan ℝ face).finDim = 2 ∧ Convex ℝ face →
       (face.extremePoints ℝ).ncard = 3
```

It is proved by `anySevenVertexNopertIsSimplicial` in
[`proof/Minimality.lean`](proof/Minimality.lean). This is also a Lean
proof, with the same three axioms.

The proof supposes that there is a face that is not a triangle. A
classification, checked in Lean's kernel, shows that the points can then
be labeled as one of 29 non-simplicial face structures ("types"). Each
type is shown to be Rupert, in every position, special positions
included:

- Types 01, 03, 04, 06, 11 and 15 have a face with 5 or more vertices
  (see above).
- Types 05, 10, 12, 13, 17, 19, 22, 23 and 25–28 have direct passages:
  Some view has a triangle for its shadow, and a slightly tilted view
  gives a passage. This leaves a few special positions. They are
  impossible for the faces of the type, except for a right prism with a
  cap (type 10), which has a passage at another view.
- Types 07 and 14 (two quadrilaterals sharing a vertex) are similar, with
  one remaining rectangle position ruled out using the faces.
- Types 02, 08, 09, 16, 18, 20, 21, 24 and 29 use certificates that a
  computer search found, and that Lean's kernel checks. These work with
  the signs of certain inner products and determinants of the solid: A
  certificate shows that each combination of signs either is impossible,
  or makes one of a list of views give a passage.
  - For types 02, 09, 18, 20 and 21, this covers every solid.
  - For types 08 and 16, it leaves out some special solids (for type 08,
    the right prisms over a quadrilateral). These have separate proofs by
    hand.
  - For types 24 and 29, the hard solids are those with an "obtuse
    corner": a certain vertex with three faces, where none of the face
    angles is acute. For type 29, these have a proof by hand. For type 24,
    a second certificate covers some of them, except for two kinds of
    special positions. Those and all the others have proofs by hand, which
    are the longest part of the whole proof. These two types were the last
    ones that we finished.

We actually prove this via a sharper result: All of these shapes have
*local* passages (a pose where the two shapes have arbitrarily close
rotations). This implies that the shape is Rupert. <!-- TODO link: In
the general case, some convex polyhedra have only local passages, and
some have only global passages. -->

See [`proof/Minimality/README.md`](proof/Minimality/README.md) for the
map from types to Lean files.

## How it is proved

The proof of vertex minimality is a case analysis that every possible
solid with 6 or fewer vertices has a Rupert passage. This is a "local"
passage, which is "near the identity": The inner copy is rotated by a
tiny amount relative to the outer one, viewed from a carefully chosen
direction. (The proof actually finds these view directions and uses a
sufficiency lemma; it doesn't construct exact passages.) The core idea
comes from discussions that David and Jason and I had during my [2025
attempt](https://youtu.be/QH4MviUE0_s) to prove the snub cube Nopert.
Jason noticed that when you view a paper-thin square face-on, there
are Rupert passages arbitrarily close to the identity. Historic
SageMath alert:

![The twice-rotated pink square fitting inside the unrotated blue square](web/jcreed-sagemath.png)

Roughly: When the 2D hull is a convex polygon, all of whose
vertices are in the same 3D plane, then such a Rupert passage exists.
(For example, as part of the proof development I posed the challenge
problem to Opus 5.5 to prove that every bipyramid with its waist
sitting on the XY plane has a local passage arbitrarily close to the Z
axis. The waist always forms such a planar hull.) Moreover this can be
generalized (see below) to hull vertices whose depth doesn't zig-zag
too much.

For tetrahedra, we can always look directly at one of the faces from
the remaining vertex, so that the vertex's projection is in the hull.
Then we just use the lemma above. Case analysis works for 5 vertices,
and some more fancy machinery closes 6.

For the simplicial result, the proof uses a variety of different
techniques. Many construct a view like the vertex minimality proof.
Some cases show that one view from a small finite menu must work (e.g.
"look along the edge between the two quad faces, or look just off the
triangular face's normal") because one's failure forces the other to
work. Some show that a larger collection of views cannot all fail at
once, using a large SAT encoding. Some are truly non-constructive,
showing the existence of a view by contradiction. (If you like, you
can think of it as a proof that a passage-finding algorithm that
enumerates rationals will terminate successfully!)

No classification of polyhedra by face structure is assumed; everything is
derived from the coordinates. (This includes the 29 types above: The
classification is itself proved in Lean.)


A bit more detail:

1. **First order suffices.** If, at some view, a small rotation and
   translation of the inner copy moves every corner of its shadow strictly
   into the outer shadow, then for a small enough rotation the inner shadow
   lies strictly inside. This is a Rupert passage.
2. **Planar silhouettes.** If, at some oblique view, the corners of the
   shadow all come from vertices lying in one plane, such a motion exists,
   unless the view's level direction happens to be a "double normal" of the
   shadow, which only happens on finitely many great circles of views.
3. **Unimodal silhouettes.** More generally, it suffices that the depth of
   the shadow's corners, walking around the outline, rises once and falls
   once. The proof goes through the balancing forces at the corners.
4. **Tilting off degenerate views.** Views where an edge or face is seen
   exactly edge-on can be tilted slightly to produce a unimodal view with a
   chosen outline.
5. **The cases.** Up to 5 vertices: a pyramid, or (by Radon's theorem) a
   segment piercing a triangle, i.e. a bipyramid. With 6 vertices, the
   points' affine dependencies (a "Gale diagram") either show the solid is a
   prism, or give a segment piercing a quadrilateral; in the latter case the
   signs of a few determinants determine the solid's faces, and each of the
   seven combinatorial types of 6-vertex polyhedra (octahedra, bicapped
   tetrahedra, triangular prisms, pentagonal pyramids, and three others) has
   its own argument built from 1–4. Octahedra are the hardest case.
6. **Seven points with a large face.** If 6 of the 7 points lie on a face,
   the solid is a pyramid. If 5 do, look along the face's plane, so that the
   face is seen edge-on, and tilt (4). When the other two points are at
   different heights below the face, a view in the face's plane hides the
   higher one, and the tilted outline (the face's lower boundary, then the
   lower point) is unimodal from one of the two opposite sides. At equal
   heights, look along the segment joining them: tilting hides one behind
   the other, and if the outline is still not unimodal from either end, a
   planar silhouette (2) exists with the face as the plane.
