# The search for compact certificates

The Lean side is `proof/Compact`, with a directory for each solid (`../compact-septopert/README.md` for the Septopert and its siblings). Solids can have up to 64
vertices, with or without symmetries. A certificate is a tree of boxes of poses (five dimensions: the view and the relative rotation) with a small integer witness for each leaf; it shows
that the solid is a nopert, except for poses in regions that are handled elsewhere.

* `solids/*.txt` The solids: vertices, symmetry, unit of the multipliers, handled regions. The format is explained in `solid.h`.
* `search.cc` The main program; `./search.exe` lists the options. `tree-search.h` has the parallel search with its journal.
* `rollout.h` chooses the axes: policy 0 looks one step ahead, policy L + 1 compares the sizes of the trees of policy L.
* `leaf-search.h` finds a witness with few digits for a box; `leaf-lp.h` is the linear program for the witness with the largest margin, and `simplex.h` its solver.
* `exact-test.h` The exact test of a leaf. All the rest of the search is a heuristic.
* `certificate.h` The format.
* `stats-main.cc` counts the leaves of a certificate. `verify.cc` checks a certificate again; it shares no code with the search.

Build: `../../get-cc-lib.sh`, then `make -j 8`; `make test` runs the unit tests.

```sh
./search.exe -level 2 -threads 10 -o septopert.cert solids/septopert.txt
./verify.exe solids/septopert.txt septopert.cert
```

For the Septopert, level 0 gives about 210,000 bits, level 1 185,000 and level 2 176,000. A longer search can be stopped and continued with `-journal FILE`.
`-sample N` estimates the size of a certificate from N random parts.

The vertices can be integers of any size; a solid with rational vertices is given by the numerators over the common denominator. The linear program sees such vertices
with full double precision, and prefers short vectors: a witness that is much longer than necessary is lost when it is rounded.

With `symmetry tetrahedral` there are 16 inequalities for the cell; see `SetSymmetry` in `solid.cc`.

## Local charts

Next to a few special views the boxes of the main cover would never end, because the first order of the inequality vanishes at the identity. These regions (`region` in
the solid's file) are covered with charts, which have other coordinates. `chart-spec.h` explains them and the format of `charts/*.txt`; `chart.h` has the inequality of
a leaf. A leaf excludes also the fits with contact, except for the identity.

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
