# The certificates for the Septopert and its siblings

The proofs are in `proof/CompactSeptopert`, `proof/CompactSeptopertM12`, `proof/CompactSeptopertM18` and
`proof/CompactSeptopertClassic`. Each has the same files:

* `SeptopertX.lean`: the vertices, the solid in the frame of the certificate, and the list of the regions near the identity.
* `Cert.lean`: the certificate of the main cover, generated here.
* `LocalCert.lean`: the certificates of the local charts, generated here.
* `Final.lean`: the theorem.
* `Bridge.lean`: the theorem for the vertex set of the older proof.

They need the library `proof/Compact`, the statement files and Mathlib. The data here are, for each solid, `../compact/solids/SOLID.txt`
(vertices and regions) and the directory `SOLID` (`cover.cert` and a file for each family of charts).

## The programs

* `../compact/search.cc` finds the main cover: a tree of boxes over the views and relative rotations. See the README there.
  `../compact/verify.cc` checks it.
* `local.cc` (with `chart.h`, `lp.h`): the charts at the special views, where the cover above would never end. Floating-point linear programs
  propose integer witnesses, which are then checked exactly. Equalities that hold for every witness are found from the dual solution and
  solved over the rationals; only the free part is rounded. Contacts are dropped as long as the leaf gets shorter. The split axes are chosen
  by rollout, with `-packed` for the smallest number of bits in Lean. `search.sh` has the parameters.
* `vcert.cc` (with `exact-check.h`) checks the charts again with separate exact code: the leaves, and that the boxes marked as outside don't
  meet the chamber.
* `mkcert.cc` prints `Cert.lean`.
* `mklocal.cc` prints `LocalCert.lean`. It compares the polynomials and the root boxes of the charts with those of the Lean proof, and packs the
  trees into numbers (`chart-pack.h`, the format of `LocalPack.lean`).

None of these programs is part of the proof: Lean checks the leaves, and also proves that the boxes and the charts cover everything.

## Use

Build: `../../get-cc-lib.sh`, then `make -j 16`; `make test` runs the unit tests. This needs clang for the programs that use cc-lib, and
g++ and gmpxx for `local`.

* `make septopert`, `make septopert-m12`, `make septopert-m18`, `make septopert-classic`: find the certificates of a solid, and check them.
  `THREADS=16 make ...` for more than 8 threads.
* `make lean`: check the certificates of all four again, and write the files for Lean.

For another solid with these symmetries: a file in `../compact/solids`, its charts in `search.sh`, and its regions in `SOLIDS` (and `FAMILIES`, for
new views) in `mklocal.cc`.

The idea of certifying whole boxes of poses with balanced witnesses comes from David Renshaw's NopertsRoundup; the leaf, the charts and the
code here are new.
