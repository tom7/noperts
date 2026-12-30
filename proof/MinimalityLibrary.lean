module

public import MinimalityLibrary.ObtuseCorner
public import MinimalityLibrary.OneMoreCorner
public import MinimalityLibrary.TwoOutlines
public import MinimalityLibrary.VertexOfDegreeThree
public import MinimalityLibrary.EdgeViewsOfType24
public import MinimalityLibrary.Farkas
public import MinimalityLibrary.EmptyBoxCertificate

/-!
# Tools for proofs about small solids

This library is for general lemmas that can help in new proofs: about 7-vertex noperts, about the open problems, or as a replacement for parts of
the present proof that are only case analysis or a certificate. No theorem of this project has to use them. Two other places are different:
- `Minimality` has the proof that noperts have at least 7 vertices, and that those with 7 are simplicial. If a lemma is used there, it is there.
  The second list below names the general ones.
- `MinimalityExtra` has results that are interesting for what they say about noperts and other solids, and not as tools.

A lemma belongs here if it is about any solid or about a large class, if its statement is short, and if a reader can see from the comments why it
is true and when to use it. The files import only the parts of `Minimality` that they need. So a proof in `Minimality` can start to use one of them.

## In this library

* `ObtuseCorner`: Which linear combinations of inner products are negative at every corner without an acute angle, for all lengths and angles. The
  test is about the coefficients, and it is exact.
* `VertexOfDegreeThree`: A segment from a vertex with three neighbors, to a vertex that is on none of its faces, passes through the triangle of the
  neighbors. So the heights of the two vertices are related to those of the neighbors at every view.
* `EdgeViewsOfType24`: An example for this, and a start for a better proof about type 24. One of two views along an edge has an outline with one
  peak.
* `TwoOutlines`: A view in the plane of a quadrilateral face that sees the face as a segment between opposite corners. There are two ways to tilt
  it, and each one brings another corner to the outline. The file says exactly when one of the two outlines has one peak. If the outline before the
  tilt is a triangle, this is always so.
* `OneMoreCorner`: The part of this that is only about heights: when an outline with one more corner still has one peak.
* `Farkas`: Farkas' lemma and Gordan's lemma for finitely many linear functionals. There is a motion that satisfies all strict inequalities at the
  contacts, unless there are forces in balance.
* `EmptyBoxCertificate`: Certificates that a system of inequalities has no solution in a box, for any number of letters. The inequalities are given by
  gates (sums, products, quotients, minima). The kernel checks a step in about 10 ms. An example is in `MinimalityExtra.PentagonalBipyramid`. (The module
  `MinimalityExtra.BoxCertificate` is simpler and different: rows that are linear in three weights, with polynomial coefficients.)

## General tools in `Minimality`

The usual way to show that a solid is Rupert is to find a view and a small rotation that moves the whole shadow into the interior of the shadow of
the solid at rest (`HasInwardMotion`). Below, the *outline* is the cycle of the vertices at the corners of the shadow, and the *height* of a vertex
is its coordinate in the direction of the view.

From a view to a passage:
* `Minimality.HasInwardMotion.isRupert`, `Minimality.HasInwardMotion.isLocallyRupert` (`FirstOrder`): An inward motion gives a passage, also one
  with an arbitrarily small rotation.
* `Minimality.hasInwardMotion_of_tiltCert` (`Tilt`): The conditions for an inward motion, for one point at a time.
* `Minimality.hasInwardMotion_of_genericUnimodalView` (`Unimodal`): If the heights along the outline have one peak, there is an inward motion.
* `Minimality.hasInwardMotion_of_tilted_unimodal` (`Tilt`): The same for a view that is tilted a little away from a special view.
* `Minimality.LexCell.hasInwardMotion_of_lexCell` (`LexCell`): The same for a solid that is given by its list of faces. The view is given by three
  directions: the later ones decide only if the earlier ones don't.
* `Minimality.hasInwardMotion_of_chords_depthSeparated` (`DepthSeparated`): Some outlines with two peaks are good, too.

From the shape of the solid:
* `Minimality.hasInwardMotion_of_crossing` (`Crossing`): Some vertices are in one plane, and along some direction all others are seen inside their
  polygon. `Minimality.hasInwardMotion_of_pyramid` is a case of this.
* `Minimality.hasInwardMotion_of_facets_edge_chord` (`EdgeChord`), `Minimality.hasInwardMotion_of_facets_vertex_chord` (`TriFacetsChord`): Two faces
  with a common edge or vertex are seen as lines, and the shadow is a triangle.
* `Minimality.Split.AcuteEdge.ael_euclid` (`AcuteEdge`): An edge with an acute angle between its faces, if all other vertices are seen between its
  ends.
* `Minimality.Split.Corner.corner_euclid` (`CornerSlide`), `Minimality.Split.LevelCorner.level_corner_euclid` (`LevelCorner`): A face with a right
  angle at a corner. The solid slides along this face.

For a proof by contradiction:
* `Minimality.T24.Q45.diagCross_not_high`, `Minimality.T24.Q45.diagCross_not_low` (`DiagCross`): If the outline has four corners, a determinant says
  which diagonal is in front. This excludes one of the two ways to have two peaks.
* `Minimality.ViewSOS.hasInwardMotion_of_flip` (`ViewSOS`): Inequalities from two views that contradict each other for all lengths and angles.

The minimality proof itself is explained in `minimality.md` and in `Minimality/README.md`.
-/
