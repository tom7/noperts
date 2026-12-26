# Certificates for the family of the Septopert

The Septopert, the Septopert Classic and other solids with seven vertices belong
to one family: solids with the symmetry of a triangular pyramid, with three
parameters up to similarity. This program makes the certificates for 49 cubes in
the space of these parameters. For every solid in the cubes, they show that every
small enough displacement of the vertices that is odd under a mirror of the solid
gives a Rupert solid.

`rebuild.sh [WORK] [THREADS]` makes the 49 files and checks them with the Lean
program `checkSeptopertFamilyCubes`, whose source describes the file format. If
the check succeeds, the hypothesis `CubeTablesValid` of the Lean theorem holds,
and the theorem says: there is one epsilon such that every solid within epsilon
of a member of the 49 cubes is Rupert or has the symmetry of the family. The C++
code need not be trusted.

## Without trusting a compiled program

`make-tables.sh WORK/cubes WORK ../../proof` writes the same certificates as
Lean modules, `proof/SeptopertFamilyKernel/Cubes/*.lean` (6.9 MB, not in the
repository). Then `lake build SeptopertFamilyKernel` checks them with the kernel
of Lean, and the theorem `symmetricNopertsAreLocallyUnique` there has no
hypothesis. A module needs up to 4 GB of memory, and all of them together about
12 minutes of CPU time.

## What a certificate says

After a rigid motion, an odd displacement is given by six numbers. A tree of
hyperplanes cuts the half space of these displacements into cones. (The mirror
image takes care of the other half space.) Each cone has one view. For each
extreme ray of the cone there is a rigid motion which, after the displacement,
moves every corner of the outline of the solid in this view to the inside, at
first order, for all solids of the cube at once. Such motions can be added, so
the rays are enough for the cone.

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
- Everything that Lean checks is checked in exact integers before it is written.

The random numbers have fixed seeds, so the files are always the same.

## Files

- `family.h`: the solids, the views and the exact tests.
- `cone.h`: cones and their extreme rays, in the same order as in Lean.
- `motion-lp.h`: the linear program for the best motion.
- `decompose.h`: the search for the tree of one cube, and the file format.
- `make-cubes.cc`: the main program.
- `write-kernel-data.cc`: writes a certificate as text for Lean.
- `kernel-modules.h`: the Lean modules, from this text. A large certificate is
  cut into parts.
- `make-modules.cc`: the program that writes the modules.
