# Programs for side results

None of these programs is needed for the main results. Where the proof that one of
the known solids is a nopert depends on tables, the program for them is
`construct*.lean` in the folder above, one for each solid. None of those programs
imports `MinimalityExtra`.

A program here reads tables that were found by a search. It does not trust them: it
checks them with compiled Lean code. (The Lean kernel proves that the check is
sound, but it does not run the check itself.) At the end it prints what it has
established: often a hypothesis of a theorem in `MinimalityExtra.lean`, such as
`FarTablesValid`. The conclusion then follows from that theorem.

- Which solids close to a known nopert are noperts, too. This needs a sharper fact
  about the known solid: it fits into itself only in the trivial ways, even if the
  shadows may touch.
  - Septopert, SeptopertM12, SeptopertM18, Septopert Classic, Chipped M18: `check*Far`,
    `check*ArcFit`, `check*CapFit`
  - triakis tetrahedra: `checkTriakisTetrahedronFar`, `checkTriakisTetrahedronCapFit`
  - a curve of noperts that ends at the snub cube: `checkSnubCubeCurveCap`
  - symmetry in a region of the Septopert's family: `checkSeptopertFamilyCubes`,
    `checkSeptopertFamilyWithin`
- Noperts with few vertices or faces that stay noperts when they are changed a little:
  `checkSmall8Far`, `checkSmall9Far`, `checkSmall14Far`, `checkEightFaceNopertFar`,
  `checkNineFacesFar`
- Solids with seven faces and a threefold axis are locally Rupert:
  `checkSevenFacesSymmetry`
