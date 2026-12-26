# Two searches for the family of the Septopert

The Septopert, the Septopert Classic and other solids with seven vertices belong
to one family: solids with the symmetry of a triangular pyramid, with three
parameters up to similarity. The programs here make the certificates for two
Lean theorems about the family. The kernel of Lean checks the certificates, so
the C++ code need not be trusted.

## Near the symmetric noperts

`make-boxes.exe` makes `proof/SeptopertFamilyWithin/Box0.lean` to `Box9.lean`.
All symmetric noperts with the faces of the Septopert are, up to similarity, in
49 cubes in the space of the parameters. The certificates show: If the vertices
of a solid of the cubes are moved by at most 120, in any directions, the new
solid is Rupert or it still has the symmetry. (The coordinates are about 10^8.)
Lean proves this for a neighborhood of all symmetric noperts, too, with a size
relative to an edge (`symmetricNopertsAreUniqueWithin`).
The kernel needs about five minutes of CPU time for the ten files, and up to
5 GB for one of them.

`rebuild.sh [WORK] [THREADS]` makes the ten files again and compares them with
those in the repository. This takes about 20 minutes with 6 threads. The random
numbers have fixed seeds, so the files are always the same.

### What a certificate says

After a rigid motion, it is enough to consider displacements that are odd under
a mirror of the solid. They are given by six numbers. Ten boxes contain the 49
cubes. For each box, a tree of hyperplanes cuts the half space of these
displacements into cones. (The mirror image takes care of the other half space.)
In all, there are 5,088 cones.

Each cone has a *rule*: a view, and a linear map that gives a rigid motion for
each displacement. The map can depend on the parameters, as an affine function.
After the displacement and the motion, every corner of the shadow has moved to
the inside, and by more than all terms of higher order for displacements up to
800. (The number is larger than 120 because the solid is first turned so that
three vertices lie in the mirror plane.) For each side of the shadow this is a
linear inequality in the displacement, so Lean tests it only for the extreme
rays of the cone. The coefficients are polynomials of degree 3 in the
parameters. Lean tests their Bernstein coefficients, which is almost exact, so
one box can be as large as 8 cubes. A rule can serve many cones.

### How the program finds it

- It works with views that have the same outline for all solids of the box.
- For a cone, it first tries the rules that it has. If none of them serves the
  cone, it cuts off a part that one of them serves, or it makes a new rule for a
  part of the cone, and goes on with the rest. It starts with the 32 orthants of
  the half space.
- The motions of a new rule come from a linear program for some displacements.
  The map is then fitted to them, and rounded to as few digits as possible.
- Where this needs too many cones, the box is cut into halves.
- Then it goes over the trees four times and tries to replace small subtrees by
  smaller ones.
- At the end it chooses few rules that serve all cones, and unites rules where
  one can serve the cones of two.
- What decides that a rule serves a cone is the test of the Lean checker, in
  exact integers.

The kernel keeps all numbers of a theorem in memory. So each file has several
theorems with at most about 150 cones each, for some of the 32 orthants or for a
part of one of them.

## Members with small coordinates

`make-rules.exe` makes `proof/SeptopertFamily/Rules.lean`: Rupert passages for the
members of height below 7. The Lean theorem
`not_isNopert_of_familyHeight_lt_seven` says that none of them is a nopert, so
the Septopert has the smallest possible integer coordinates. It has no
hypothesis: the kernel checks the file in about 10 seconds.

    make && ./make-rules.exe ../../proof/SeptopertFamily/Rules.lean

This takes about 40 seconds with 8 threads. The random numbers have fixed seeds,
so the file is always the same.

A translation, a reflection and the exchange of the two triangles leave 22,493
members. In 6,524 of them one vertex is in the hull of the others. The rest
needs passages, but one rule serves many members: two rotations (integer
quaternions), a translation that is linear in the parameters, and an outline of
the outer shadow. The program

- looks for two views with much room for each shape, by small random steps, first
  from random views, and where that fails from the views of other shapes;
- rounds them to small integers;
- takes the pairs of views that serve most of the shapes that are left, finds
  the best linear translation for each by weighted least squares, and keeps the
  best rule, until every shape has one (266 rules).

Which members a rule serves is decided in exact integers, by the same test as in
Lean.

## Files

- `family.h`: the solids, the boxes and the outlines of the views.
- `cone.h`: cones and their extreme rays.
- `motion-lp.h`: the linear program for the best motion.
- `rule.h`: the rules and their exact test.
- `fit.h`: finds the linear map of a rule.
- `decompose.h`: the search for the trees of one box.
- `lean-module.h`: writes the Lean modules.
- `make-boxes.cc`: the main program.
- `passages.h`: the members with small coordinates, the search for views, the
  rules and their exact test, and the Lean file.
- `make-rules.cc`: the program that finds the passages.
