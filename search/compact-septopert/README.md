# Search for the compact Septopert certificate

The Lean side is `proof/CompactSeptopert`; the theorem is `isNopert_septopert` in `Final.lean`, and it needs only that directory, the
library `proof/Compact`, the statement files and Mathlib. Two programs find the certificates; both use floating-point linear programs to propose
integer witnesses and then check them exactly.

* `far.cc` (with `lpleaf.h`, `check.h`): the main cover, a tree of boxes over the views and relative rotations. The exact test is `testQ` in `far.cc`, with integers of 128 bits; it is the test of `Check.lean` without
  the packing. `check.h` has the format of the certificate. Output `far.txt` (4 roots, one for each chart of the quaternion);
  `./mkcert.exe far.txt` prints `Cert.lean`. The split axes are chosen by rollout: `-lev 1` tries every axis and compares the trees that the
  policy of level 0 finds, `-lev 2` those of level 1. With `-bits` the size of a tree is its number of binary digits, otherwise its number of leaves.
  With `-all3` the linear program requires in each chart that the square coefficients of all three coordinates of `u` aren't positive, as the leaf does.
  For each closed box the cheapest certificate is taken: the program tries all sets of contacts, with and without multipliers, and all scales.
* `local.cc` (with `chart.h`, `lpleaf.h`): the charts at the special views, where the cover above would never end. `runloc.sh` has
  the parameters. Output `cert/*.txt`. Equalities that hold for every witness are found from the dual solution and solved over the
  rationals; only the free part is rounded. Contacts are dropped as long as the leaf gets shorter. The split axes are chosen by rollout,
  for the smallest number of characters. `./mklocal.exe cert` compares the polynomials of the charts
  with those of the Lean proof, packs the trees into numbers (`chart-pack.h`, the format of `LocalPack.lean`), and prints `LocalCert.lean`.
* `vcert.cc` (with `exact-check.h`) checks `cert/*.txt` again with separate exact code: the leaves, and that the boxes marked as outside
  don't meet the chamber. `cover.cc` tests with random poses that the charts cover the neighbourhoods. They aren't part of the proof.

Build: `../../get-cc-lib.sh`, then `make -j 16`; `make test` runs the unit tests. This needs clang for the programs that use cc-lib, and g++ and
gmpxx for `far` and `local`.

Find the certificates: `./far -d 40 -lev 2 -bits -all3 -o far.txt` (about 10 minutes) and `./runloc.sh` (3 minutes).

Check them, and write them for Lean:

```sh
./vcert.exe cert/*.txt
./cover.exe cert
./mkcert.exe far.txt > ../../proof/CompactSeptopert/Cert.lean
./mklocal.exe cert > ../../proof/CompactSeptopert/LocalCert.lean
```

Another solid of the family can have its own directory next to this one, with its solid's header and a makefile that includes this one (see
the comment in `makefile`). The special views in `local.cc`, `mklocal.cc` and `cover.cc` are still the Septopert's.

The idea of certifying whole boxes of poses with balanced witnesses comes from David Renshaw's NopertsRoundup; the leaf, the charts and the
code here are new.
