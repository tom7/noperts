# Programs for side results

None of these programs is needed for the main results. The proofs that the known
solids are noperts need no program: Lean's kernel checks all of them.

A program here reads tables that were found by a search. It does not trust them: it
checks them with compiled Lean code. (The Lean kernel proves that the check is
sound, but it does not run the check itself.) At the end it prints what it has
established: often a hypothesis of a theorem in `MinimalityExtra.lean`, such as
`CubeTablesValid`. The conclusion then follows from that theorem.

- Which solids close to a known nopert are noperts, too. This needs a sharper fact
  about the known solid: it fits into itself only in the trivial ways, even if the
  shadows may touch.
  - symmetry in a region of the Septopert's family: `checkSeptopertFamilyCubes`,
    `checkSeptopertFamilyWithin`
- Solids with seven faces and a threefold axis are locally Rupert:
  `checkSevenFacesSymmetry`
