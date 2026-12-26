# The search for compact certificates

The Lean side is `proof/CompactSeptopert`. These programs do the same as `../compact-septopert/far.cc`, but for solids with up to 64 vertices, with or without
symmetries. A certificate is a tree of boxes of poses (five dimensions: the view and the relative rotation) with a small integer witness for each leaf; it shows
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

The vertices can be integers of any size; a solid with rational vertices is given by the numerators over the common denominator. The linear program must see
such vertices with full double precision, and it must not choose vectors that are much longer than necessary: at first it did neither, and then the
solid with eight faces had boxes near a view along an edge that stayed open however small they were, because the witness was lost when it was rounded.

With `symmetry tetrahedral` there are 16 inequalities for the cell; see `SetSymmetry` in `solid.cc`.
