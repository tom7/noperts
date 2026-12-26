# Certificates for the family of the Septopert, with a size

This is the program of `../septopert-family-cubes` with a stronger test: here the
certificates are good for displacements of a given size, not only for small
enough ones. They are twice as large (22,276 views, 6.7 MB), and it takes some
hours of CPU time to make them. The certificates of `../septopert-family-cubes` do not
pass this test, and the kernel library `SeptopertFamilyKernel` uses those.

The Septopert, the Septopert Classic and other solids with seven vertices belong
to one family: solids with the symmetry of a triangular pyramid, with three
parameters up to similarity. This program makes the certificates for 49 cubes in
the space of these parameters. For every solid in the cubes, they show that every
displacement of the vertices that is odd under a mirror of the solid, and not too
large, gives a Rupert solid.

`rebuild.sh [WORK] [THREADS]` makes the 49 files and checks them with the Lean
program `checkSeptopertFamilyWithin`, whose source describes the file format. If
the check succeeds, the hypothesis `CubeTablesValidFor 800` of the Lean theorems
holds, and they say: every solid whose vertices are within 120 of those of a
member of the 49 cubes is Rupert or has the symmetry of the family. (The
coordinates are about 10^8.) The C++ code need not be trusted.

## What a certificate says

After a rigid motion, an odd displacement is given by six numbers. A tree of
hyperplanes cuts the half space of these displacements into cones. (The mirror
image takes care of the other half space.) Each cone has one view. For each
extreme ray of the cone there is a rigid motion which, after the displacement,
moves every corner of the outline of the solid in this view to the inside, at
first order, for all solids of the cube at once. Such motions can be added, so
the rays are enough for the cone.

The motions must also be good enough for displacements of up to 800 units: the
speed of every corner to the inside must exceed bounds for all terms of higher
order. (The number 800 is `MOVE` in `make-cubes.cc`. It is larger than 120
because the solid is first turned so that three vertices lie in the mirror
plane.) Fast motions make these terms large, so the motions are bounded.

## How the program finds it

- It takes about 8,000 views with the same outline for all solids of the cube.
- For a cone, it looks for a view that serves all of it. If there is none, it
  takes a view that serves much of it and cuts off the rest by cutting planes
  (from the dual of the linear program for the best motion), and goes on with
  the parts. It starts with the 32 orthants of the half space.
- Where none of the views helps, it improves the best ones by small random steps
  and halves the cone.
- Then it goes over the tree three times and tries to replace small subtrees by
  smaller ones.
- Motions are rounded to as few digits as possible.
- The inequalities that Lean checks are checked before a motion is written, with
  a safety factor for the rounding of doubles.

The random numbers have fixed seeds, so the files are always the same.

## Files

- `family.h`: the solids, the views and the exact tests.
- `cone.h`: cones and their extreme rays, in the same order as in Lean.
- `motion-lp.h`: the linear program for the best motion.
- `decompose.h`: the search for the tree of one cube, and the file format.
- `make-cubes.cc`: the main program.
