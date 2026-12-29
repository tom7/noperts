# search/

The C++ programs that find the certificates of the proofs in
`../proof`. None of this code needs to be trusted: Lean checks
whatever it writes.

- [`compact/`](compact/): the searches for the proofs that Lean's
  kernel checks, for all solids.
- [`compact-septopert/`](compact-septopert/): the main covers of the
  four Septoperts and of the Chipped M18.
- [`septopert-family/`](septopert-family/): the solids near a
  symmetric nopert with the faces of the Septopert, and the table for
  the integer members of the family.
- [`common/`](common/): build rules that two of these makefiles share.
- [`nopert231/`](nopert231/): the seeds from which #231 was made. Its
  search is `compact/nopert231.sh`.
- [`seven-faces/`](seven-faces/): views and motions for the solids
  with seven faces and a symmetry of order three, which are locally
  Rupert (`seven-faces/rebuild.sh`).
- [`box-certificate/`](box-certificate/): certificates that systems of
  polynomial inequalities have no solution in a box, for type 29 of
  the minimality proof.
- [`sign-cores/`](sign-cores/): the sign cores of the minimality
  proof, certificates that every solid of a type has a view with an
  inward motion.
- [`numerical-checks/`](numerical-checks/): checks of facts about the
  solids that the proofs don't need (`make test`). They need no files
  from the searches.

License: GPLv3 (`COPYING`), except `compact/snub-tables.cc`, which is
ported from scripts derived from the Apache-2.0 Noperthedron project
(license text: `APACHE20.txt`).
