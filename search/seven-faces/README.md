# search/seven-faces/

Finds the certificates for the theorem in `proof/CompactSevenFaces`: every
solid with seven faces and an isometry of order three is locally Rupert.

    ./rebuild.sh THREADS

writes them into the Lean files. None of this code needs to be trusted.

**The problem.** Up to similarity, such a solid has a triangle or a hexagon on
the axis, and four parameters in [0, 1]. The triangles have two charts; the
second one is for small solids, where the first one becomes singular. For all
parameters there must be a view, and an infinitesimal motion that moves the
shadow of the solid into its own interior. These are nine numbers with about 20
inequalities: linear ones for the front faces and the back faces of the view,
and one for each edge of the contour at each of its ends, which are linear in
the view and in the motion.

**The certificate** is a tree of boxes in the space of the parameters. In a
leaf the nine numbers are linear functions of the parameters. Then the left
sides of the inequalities are polynomials, and all their Bernstein coefficients
on the box are positive. The numbers are small integers, with about 10 binary
digits.

**The search** splits boxes until there is a leaf.

1. At the center of the box, find the regions of solutions for all kinds of
   views, and in each region the analytic center (`center.h`).
2. Continue the center to other points of the box, and fit linear functions.
3. Improve the 45 coefficients: Newton steps for the sum of the logarithms of
   all the Bernstein coefficients (`leaf-search.h`). This makes the boxes much
   larger than with the linear fit alone.
4. Round to as few digits as possible. The test is the one of the Lean file,
   with exact integers (`exact-leaf.h`).
5. If there is no leaf, then split the box. If it was close, then look for an
   axis for which both halves are leaves. Otherwise split the side that is too
   long for the witness that reaches farthest.

The result does not depend on the number of threads.

| File | Contents |
| --- | --- |
| `formulas.h` | the solids and the inequalities, as in the Lean files |
| `chart.h` | the charts, the boxes, the kinds of views |
| `center.h` | views and motions for one solid |
| `leaf-search.h` | the witness of a leaf, and the axis of a split |
| `exact-leaf.h` | the exact test |
| `certificate.h` | the tree, as text and as a number for Lean |
| `linear.h` | small linear systems |
| `search.cc`, `write-lean.cc` | the programs |
