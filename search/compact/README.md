# The search for compact certificates

The Lean side is the library `proof/Compact`. These programs do the same as `../compact-septopert/far.cc`, but for solids with up to 64 vertices, with or without
symmetries. A certificate is a tree of boxes of poses (five dimensions: the view and the relative rotation) with a small integer witness for each leaf; it shows
that the solid is a nopert, except for poses in regions that are handled elsewhere.

* `solids/*.txt` The solids: vertices, symmetry, unit of the multipliers, handled regions. The format is explained in `solid.h`.
* `search.cc` The main program; `./search.exe` lists the options. `tree-search.h` has the parallel search with its journal.
* `rollout.h` chooses the axes: policy 0 looks one step ahead, policy L + 1 compares the sizes of the trees of policy L.
* `leaf-search.h` finds a witness with few digits for a box; `leaf-lp.h` is the linear program for the witness with the largest margin, and `simplex.h` its solver.
* `exact-test.h` The exact test of a leaf. All the rest of the search is a heuristic.
* `certificate.h` The format.
* `stats-main.cc` counts the leaves of a certificate. `verify.cc` checks a certificate again; it shares no code with the search.
* `write-lean.cc` writes a certificate as Lean files for `proof/Compact`. `tree-parts.h` cuts large trees into parts, with a theorem for each part.

Build: `../../get-cc-lib.sh`, then `make -j 8`; `make test` runs the unit tests.

```sh
./search.exe -level 2 -threads 10 -o septopert.cert solids/septopert.txt
./verify.exe solids/septopert.txt septopert.cert
```

For the Septopert, level 0 gives about 212,000 bits, level 1 187,000 and level 2 178,000. A longer search can be stopped and continued with `-journal FILE`.
`-sample N` estimates the size of a certificate from N random parts.

## Lean files

```sh
./write-lean.exe -name CompactSmall8 solids/small8.txt work/small8.cert
```

This writes `Solid.lean`, `Cert1.lean`, `Cert2.lean`, … and `Cert.lean` to `proof/CompactSmall8`; `./write-lean.exe` lists the options. The theorem `covered` in `Cert.lean` is what
`isNopert_of_covered` or `isNopert_of_covered_td` (`Compact/Main.lean`, with symmetries) or `fitsOnlyWithin_of_covered` (`Compact/Robust.lean`, without) needs. The end of the proof, `Final.lean`, is written by hand.
With `-import MODULE -solid NAME` the solid and its `regions` come from a module that is written by hand, instead of `Solid.lean`. If a new certificate needs fewer files than the old
one, the program asks you to delete the rest.

### The three solids without symmetry

`./small-solids.sh` (after `make -j 8`) finds the certificates of small8, small9 and small14 again, checks them with `verify.exe`, and writes `proof/CompactSmall8`, `CompactSmall9` and
`CompactSmall14`. The result is always the same, for any number of threads. The proofs are built in `proof/` with

```sh
lake build CompactSmall8 CompactSmall9 CompactSmall14
```

They aren't default targets. The files `CompactSmall*/Final.lean` have the theorems.

| | leaves | binary digits | search (8 threads) | Lean files | check (8 jobs) |
|---|---|---|---|---|---|
| small8 | 43,327 | 2.69 million | 4 min | 0.69 MB | 14 s |
| small9 | 45,985 | 2.98 million | 5 min | 0.77 MB | 18 s |
| small14 | 53,699 | 3.74 million | 18 min | 0.97 MB | 20 s |

Without the rollout (`-level 0`) the search takes a few minutes in all, but the certificates are larger.

The data is in the Lean files as hexadecimal numbers. More than 80 % of the time is spent on the check of the leaves in the kernel; Lean reads the numbers in milliseconds. A part has at most
65,536 binary digits, about 1,000 leaves, because the time to read a tree in the kernel grows with the square of its size. A file has at most 196,608, so that it needs about 3 GB
(Lean with Mathlib alone takes 1.9 GB).
