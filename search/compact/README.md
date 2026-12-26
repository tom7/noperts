# The search for compact certificates

The Lean side is `proof/Compact`, with a directory for each solid (`../compact-septopert/README.md` for the Septopert and its siblings). Solids can have up to 96
vertices, with or without symmetries, and rational or irrational ones. A certificate is a tree of boxes of poses (five dimensions: the view and the relative rotation) with a small integer witness for each leaf; it shows
that the solid is a nopert, except for poses in regions that are handled elsewhere.

* `solids/*.txt` The solids: vertices, symmetry, unit of the multipliers, handled regions. The format is explained in `solid.h`.
* `search.cc` The main program; `./search.exe` lists the options. `tree-search.h` has the parallel search with its journal.
* `rollout.h` chooses the axes: policy 0 looks one step ahead, policy L + 1 compares the sizes of the trees of policy L.
* `leaf-search.h` finds a witness with few digits for a box; `leaf-lp.h` is the linear program for the witness with the largest margin, and `simplex.h` its solver.
* `exact-test.h` The exact test of a leaf. All the rest of the search is a heuristic.
* `certificate.h` The format.
* `stats-main.cc` counts the leaves of a certificate. `verify.cc` checks a certificate again; it shares no code with the search.
* `vertex-lists.cc` writes the files of the solids with irrational vertices: several lists of integer vertices for one solid. `plane-solid.cc` writes those of the solids with eight and
  nine faces, from the normals of the planes. The other files in `solids/` were written by hand.
* `snub-tables.cc` writes the tables for the statements about the snub dodecahedron and its dual (`./snub-tables.exe ../../proof`).
* `write-lean.cc` writes a certificate as Lean files for `proof/Compact`. `tree-parts.h` cuts large trees into parts, with a theorem for each part.

Build: `../../get-cc-lib.sh`, then `make -j 8`; `make test` runs the unit tests.

```sh
./search.exe -level 2 -threads 10 -o septopert.cert solids/septopert.txt
./verify.exe solids/septopert.txt septopert.cert
```

For the Septopert, level 0 gives about 210,000 bits, level 1 185,000 and level 2 176,000. A longer search can be stopped and continued with `-journal FILE`.
`-sample N` estimates the size of a certificate from N random parts.

The vertices can be integers of any size; a solid with rational vertices is given by the numerators over the common denominator. The linear program sees such vertices
with full double precision, and prefers short vectors: a witness that is much longer than necessary is lost when it is rounded. Several lists of large vertices also work.

At the end the search counts the open boxes for each reason: there is no witness (the solid or the region needs another idea), there is one but not with numbers that fit the
format, or the linear program failed. The last one says nothing about the solid. In tiny boxes at the identity, a wrong "no witness" is still possible, but rare: near there, rounding
errors of the solver count thousands of times for the margin.

With `symmetry tetrahedral` there are 16 inequalities for the cell; see `SetSymmetry` in `solid.cc`.

## Local charts

Next to a few special views the boxes of the main cover would never end, because the first order of the inequality vanishes at the identity. These regions (`region` in
the solid's file; a `row` line lets the rotations of the region depend on the view) are covered with charts, which have other coordinates. `chart-spec.h` explains them and the format of `charts/*.txt`; `chart.h` has the inequality of
a leaf. A leaf excludes also the fits with contact, except for the identity.

A region is a set of poses with linear inequalities, or a `cap` or `tube` around a view for which two pairs of edges are pinned (`golden-region.h`, only for solids with coordinates
in Z[phi]). Its definition is in `solid.h`. For Lean, each box in a cap or tube is a region of its own (`tiles` in `Solid.lean`), and Lean tests again that it is in the cap or tube.

* `chart-main.cc` The main program (`./charts.exe`). `chart-search.h` finds the tree of a chart by rollout, like `rollout.h`.
* `chart-leaf.h` finds a witness for a box, and makes it smaller. `max-margin.h` is its linear program. The solution is made exact over the rationals, since many of the
  coefficients have to be exactly 0.
* `chart-poly.h` Polynomials and their Bernstein coefficients. `chart-certificate.h` The certificates, as text.
* `chart-verify.cc` checks a certificate again, and that the charts cover their region. It shares no code with the search. If a family of charts leaves some faces to
  another one (`skip`), this part of the region is only tested with random poses; the output says so. The proof in Lean covers it exactly.
* `chart-pack.h`, `chart-lean.cc` write a certificate for Lean, in the format of `LocalPack.lean`.
* `charts.sh` has the arguments of these programs for each solid with a proof.

```sh
make charts.exe chart-verify.exe chart-lean.exe
./charts.sh search tetoct   # Finds charts/tetoct.cert, and checks it.
./charts.sh lean tetoct     # Checks it, and writes LocalCert.lean.
```

With 8 threads each search takes a few minutes at most.

A new relative of the Septopert needs only `solids/NAME.txt`, with the names of its regions (M, A, U and P are those of `charts/septopert.txt`; charts for other
regions are ignored), and a line in `charts.sh`. For another special view, add a family to a file in `charts/`: the vectors and the size as in the Lean definition, a
line `loose` for each pair of vertices that are next to each other in the shadow at this view, and a line `lean` for the structure of its tests. The Lean kernel
notices if the vectors are different from those in the proof.

A box that stays open is printed with its coordinates. Often a face is edge-on at some view inside of it (or moves edge-on in some direction of the rotation); then
the contacts that work are different on both sides, and no box with that view inside can be closed. The remedy is to choose the vectors so that this happens at a
coordinate where boxes are split: at 0, 1, -1 or 1/2, for instance as the border of two wedges.

The trees depend a little on the scale of the vectors in `charts/*.txt`, since the solver of the linear programs has absolute tolerances. For vectors with large numbers
there is `view_scale`.

## Charts over a number field

At a tie of two different shadows there can be a whole curve of poses that fit with contact, and there every inequality has to vanish exactly. So the vertices of the snub
cube, which are irrational, have to be exact: elements of a number field. `field-chart.h` has the inequality of a leaf. These leaves only prove that no pose is a passage,
and they allow other fits with contact.

* `field-spec.h` explains the format of `charts/*.field`, which define the charts; `field-certificate.h` explains the format of the certificates.
* `field-main.cc` The main program (`./field-charts.exe`). `field-search.h` finds the tree of a chart, `field-leaf.h` finds a witness for a box. `field-poly.h`
  Polynomials over the field.
* `field-verify.cc` checks a certificate again, without code from the search. It doesn't check that the charts cover a region; only the proof in Lean does.
* `field-pack.h`, `field-lean.cc` write a certificate for Lean, in the format of `FieldTree.lean`.
* `snub-cube.sh` finds everything for the snub cube again, and writes the files for Lean.
  `charts/snub-cube-curve.field` has the solids on a curve through the snub cube. Their coordinates are combinations of seven numbers with rational coefficients, and
  near the snub cube they are between seven rational solids that have the same ties. Each leaf has to be correct for all seven (`numbers` and `values` in
  `field-spec.h`), and then it is correct for every solid between them, so the coefficients are rational here. A search from the start takes too long, because the
  coordinates of these solids are large for the solver; so it begins with the trees of the snub cube (`-start`), and all of their 138 leaves are correct. Only these
  charts are in the proof (`proof/CompactSnubCube`), where the snub cube is one of the solids. `charts/snub-cube.cert`, over the number field, is only the start of
  this search.
* `deltoidal-hexecontahedron-charts.sh` does this for the charts of the deltoidal hexecontahedron, in 1.5 minutes with 8 threads. They use a mirror and its condition for
  the cell, and `exact-program.h` finds the equations that hold because the golden ratio is irrational: if `a + b θ = 0` for rational `a` and `b`, then both are 0.

## Lean files

```sh
./write-lean.exe -name CompactSmall8 solids/small8.txt work/small8.cert
```

This writes `Solid.lean`, `Cert1.lean`, `Cert2.lean`, … and `Cert.lean` to `proof/CompactSmall8`; `./write-lean.exe` lists the options. The theorem `covered` in `Cert.lean` is what
`isNopert_of_covered` or `isNopert_of_covered_td` (`Compact/Main.lean`, with symmetries) or `fitsOnlyWithin_of_covered` (`Compact/Robust.lean`, without) needs. The end of the proof, `Final.lean`, is written by hand.
The inequalities for the symmetries must be those of a `Symmetry` in `Compact/Symmetry.lean`; for any others the program stops, and writes nothing.
With `-import MODULE -solid NAME` the solid and its `regions` come from a module that is written by hand, instead of `Solid.lean`. If a new certificate needs fewer files than the old
one, the program names the rest, and writes nothing. With `-remove`, as in the scripts below, it deletes them: only the files `CertN.lean` with the next numbers that it wrote itself.

### The certificates in git, and a new search

The main covers in git were found with earlier versions of the solver. With the present one, a search finds another certificate, which is just as valid. This is so for the
Septopert, M12, M18, Classic, tetoct, triakis, small8, small9, small14, the solids with eight and nine faces, the snub dodecahedron, the pentagonal hexecontahedron and #231. Only for
the Chipped M18 it is the one in git. `verify.exe` accepts all the new ones, and their size is nearly the same, except for the pentagonal hexecontahedron, where the new one is
smaller. The numbers of leaves and digits below are those of the certificates in git, unless the text says otherwise.

So a script that searches changes the files in `proof/`, or a `cover.cert` in `../compact-septopert`. `git diff` shows this; it isn't an error. The proofs don't depend on the search,
because Lean checks the certificate. (The local charts in `charts/*.cert` were not searched again for this comparison.)

### The solids with the symmetries of the tetrahedron

`./tetrahedral.sh` finds the main covers of the triakis tetrahedron and of tetoct, the solid with ten vertices, again, checks them, and writes them to `proof/CompactTriakis` and
`proof/CompactTetOct`. The solid and its regions are in `Solid.lean` there, which is written by hand. They have 785 and 694 leaves, and the search takes 1.5 minutes with 3 threads.
`./charts.sh` does the same for the local charts.

### The three solids without symmetry

`./small-solids.sh` (after `make -j 8`) finds the certificates of small8, small9 and small14 again, checks them with `verify.exe`, and writes `proof/CompactSmall8`, `CompactSmall9` and
`CompactSmall14`. The result doesn't depend on the number of threads. The proofs are built in `proof/` with

```sh
lake build CompactSmall8 CompactSmall9 CompactSmall14
```

`ProofOfMinimalityExtra` imports them. The files `CompactSmall*/Final.lean` have the theorems.

| | leaves | binary digits | search (8 threads) | Lean files | check (8 jobs) |
|---|---|---|---|---|---|
| small8 | 43,327 | 2.69 million | 4 min | 0.69 MB | 14 s |
| small9 | 45,985 | 2.98 million | 5 min | 0.77 MB | 18 s |
| small14 | 53,699 | 3.74 million | 18 min | 0.97 MB | 20 s |

Without the rollout (`-level 0`) the search takes a few minutes in all, but the certificates are larger.

The data is in the Lean files as hexadecimal numbers. More than 80 % of the time is spent on the check of the leaves in the kernel; Lean reads the numbers in milliseconds. A part has at most
65,536 binary digits, about 1,000 leaves, because the time to read a tree in the kernel grows with the square of its size. A file has at most 196,608, so that it needs about 3 GB
(Lean with Mathlib alone takes 1.9 GB).

### The solids with eight and nine faces

`./faces.sh` does the same for the two solids whose vertices are rational with a large common denominator, and writes their files in `solids/`, `proof/CompactEightFaces` and `proof/CompactNineFaces`. The search takes a
few minutes for each. Limit the number of jobs for the check, since a file needs about 4 GB:

```sh
LEAN_NUM_THREADS=3 lake build CompactEightFaces CompactNineFaces
```

| | leaves | binary digits | Lean files | check (3 jobs) |
|---|---|---|---|---|
| eight faces | 65,658 | 5.18 million | 1.4 MB | 2.5 min |
| nine faces | 49,480 | 3.81 million | 1.0 MB | 1.7 min |

The numbers in the kernel have 417 and 494 binary digits here, instead of 112 (`Solid.top`), and a leaf takes about twice as long. The poses near the identity are in four regions, a cube and three
cuboids, which `regions` lists for each view chart, in its coordinates.

### The snub dodecahedron and the pentagonal hexecontahedron

`./icosahedral.sh` does the same for these two solids, and writes `proof/CompactSnubDodecahedron` and `proof/CompactPentagonalHexecontahedron`. Their vertices are irrational. A solid
file has six lists of integer vertices, close to a multiple of the true ones (`vertex-lists.cc` finds them), such that the true solid is a combination of the lists with positive weights. A leaf must pass
the test for all six; then it holds for the true solid. The rotations of the icosahedron give the lines `cell` and `domain`.

`./deltoidal-hexecontahedron.sh` does this for the deltoidal hexecontahedron, with its charts, and writes `proof/CompactDeltoidalHexecontahedron`.

`Exact.lean` and the `Final.lean` of each solid are written by hand. They have the weights, and prove that the combination is the solid of the usual definition.

| | leaves | binary digits | search (8 threads) | Lean files | check (6 jobs) |
|---|---|---|---|---|---|
| snub dodecahedron | 2,742 | 0.26 million | 1 min | 0.11 MB | 0.5 min |
| pentagonal hexecontahedron | 3,243 | 0.29 million | 1.3 min | 0.15 MB | 1.3 min |

These certificates are from an earlier version of the search program. The present one finds 2,727 and 2,738 leaves (0.26 million digits each), in 2 and 3 minutes with 10 threads.

A leaf takes about 9 and 17 times as long to check as one of small14, because of the six lists and the many vertices, and needs more
memory in the kernel. So the certificates are cut into 24 and 49 small files; a file needs up to 3 and 4 GB.

### #231

`./nopert231.sh` does the same for #231, and writes `proof/CompactNopert231`. This solid has only the rotations around one axis by multiples of 72 degrees, so there are three view charts (`symmetry data-all-charts`).
The 36 lists in its file are around all solids with this symmetry whose seeds are within 10⁻¹³ of the table `seedVertex` in `proof/Nopert231/Definition.lean`; that is what `Between.lean` proves, which is written by hand like `Models.lean`, `Planar.lean`, `NotIsolated.lean` and `Final.lean`.

The committed certificate has 21,653 leaves and 1.98 million binary digits. It was found with five lists, which are around two of these solids only, in 4 minutes with 6 threads, and it holds for all 36 lists.
The script searches with the 36 lists, in 10 minutes with 4 threads. It finds a different certificate, which is just as valid. A leaf takes about three times as long to check in the kernel as with the five lists. There are 288 files; each needs up to 4.8 GB, and all together about 10 minutes with 6 jobs.

`./vertex-lists.exe nopert231` reads the table, writes the lists, and checks with exact arithmetic that all these solids are positive combinations of them.
