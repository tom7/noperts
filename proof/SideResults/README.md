# A program for a side result

No other result needs this program: Lean's kernel checks the proofs of the main
results and that the known solids are noperts.

It reads tables that were found by a search. It does not trust them: it checks them
with compiled Lean code. (The Lean kernel proves that the check is sound, but it does
not run the check itself.) At the end it prints what it has established.

- Solids with seven faces and a threefold axis are locally Rupert:
  `checkSevenFacesSymmetry`
