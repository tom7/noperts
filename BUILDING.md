# Building

The repository has two parts:

- `proof/`: the theorems, one Lean 4 project with Mathlib. The certificates
  are part of the Lean source, so this is all you need to check everything.
- `search/`: C++ programs that find the certificates. You only need them to
  make a certificate again, or to prove something about a new solid. They don't
  have to be trusted, since Lean checks what they write.

[How the Nopert proofs work](nopert-proof.md) explains the ideas, and each
result has its own page (see the [README](README.md)).

## Checking the proofs

You need [elan](https://lean-lang.org/install/), which installs the version of
Lean in `proof/lean-toolchain`.

```sh
cd proof
lake exe cache get      # compiled Mathlib
lake build
```

This checks everything, and takes a while: the minimality proof alone has about
a thousand files. To check only one solid, name its library, for example
`lake build CompactSeptopert`.

Some files need a lot of memory. Most are below 5 GB, but one of the deltoidal
hexecontahedron's needs more than 12 GB. If you run out, build fewer files at
the same time:

```sh
LEAN_NUM_THREADS=3 lake build
```

| library | the final theorems are in |
|---|---|
| `CompactSeptopert`, `CompactSeptopertM12`, `CompactSeptopertM18`, `CompactSeptopertClassic`, `CompactChippedM18` | `Final.lean`; `Bridge.lean` for the usual coordinates; `Family.lean` for the solids nearby |
| `CompactSnubCube`, `CompactSnubDodecahedron`, `CompactPentagonalHexecontahedron`, `CompactDeltoidalHexecontahedron` | `Final.lean` |
| `CompactNopert231` | `Final.lean` |
| `CompactSmall8`, `CompactSmall9`, `CompactSmall14`, `CompactEightFaces`, `CompactNineFaces`, `CompactTetOct`, `CompactTriakis`, `CompactSevenFaces` | `Final.lean` |
| `Minimality` | `proof/Minimality.lean` |
| `ProofOfMainTheorem` | `minimalNopert`: the smallest number of vertices is 7 |
| `ProofOfMinimalityExtra` | the side results |
| `SeptopertFamily`, `SeptopertFamilyWithin` | the family of the Septopert |
| `NopertND` | other dimensions |

What the proofs have in common is in `Compact` (the test of a certificate, and
why it is enough), `Rupert` and `MainTheorem.lean` (the statements).

To see what a theorem depends on, print its axioms:

```lean
import CompactSeptopert.Final
#print axioms CompactSeptopert.isNopert_septopert
```

Every theorem should list only `propext`, `Classical.choice` and `Quot.sound`.
You can also export a proof, and check it again from nothing:

```sh
lake env leanexport CompactSeptopert.Final -- \
  CompactSeptopert.isNopert_septopert > septopert.export
lake env leanchecker --from-export septopert.export
```

## Building the search tools

You need Linux, clang (with C++23), GMP, and svn to get cc-lib, which is not in
this repository. `get-cc-lib.sh` puts the right version next to `search/`.

```sh
./get-cc-lib.sh
make -C search/compact -j 8
make -C search/compact test             # optional
make -C search/compact-septopert -j 8
```

The programs in `search/compact` do most of the work:

| program | |
|---|---|
| `search.exe` | finds the certificate of a solid: a tree of boxes, with contacts for each |
| `verify.exe` | checks it again, without code from the search |
| `write-lean.exe` | writes it as Lean files |
| `stats.exe` | counts the boxes |
| `charts.exe`, `chart-verify.exe`, `chart-lean.exe` | the same three steps for the special views, which need other coordinates |
| `field-charts.exe`, `field-verify.exe`, `field-lean.exe` | the same for ties, over a number field |
| `vertex-lists.exe`, `plane-solid.exe` | write the input for solids whose vertices are irrational or have large denominators |

`search.exe`, `write-lean.exe` and `charts.exe` list their options if you run
them without arguments. [`search/compact/README.md`](search/compact/README.md)
has the details.

## Making the certificates again

Each of these scripts finds certificates, checks them, and writes them to
`proof/`. Run them in the directory in the first column. `N` is the number of
threads.

| in `search/` | command | writes |
|---|---|---|
| `compact-septopert` | `THREADS=N make septopert` (or `septopert-m12`, `septopert-m18`, `septopert-classic`, `chipped-m18`), then `make lean` | the Septoperts and the Chipped M18 |
| `compact` | `./snub-cube.sh N` | `CompactSnubCube` |
| `compact` | `./icosahedral.sh N` | `CompactSnubDodecahedron`, `CompactPentagonalHexecontahedron` |
| `compact` | `./deltoidal-hexecontahedron.sh N` | `CompactDeltoidalHexecontahedron` |
| `compact` | `./nopert231.sh N` | `CompactNopert231` |
| `compact` | `./small-solids.sh N` | `CompactSmall8`, `CompactSmall9`, `CompactSmall14` |
| `compact` | `./faces.sh N` | `CompactEightFaces`, `CompactNineFaces` |
| `compact` | `./tetrahedral.sh N`, then `./charts.sh search NAME` and `./charts.sh lean NAME` for `tetoct` and `triakis` | `CompactTetOct`, `CompactTriakis` |
| `seven-faces` | `./rebuild.sh N` | `CompactSevenFaces` |
| `septopert-family` | `./rebuild.sh WORK N` | writes to the directory `WORK`, and compares with `SeptopertFamilyWithin` |
| `septopert-family` | `make`, then `./make-rules.exe ../../proof/SeptopertFamily/Rules.lean` | `SeptopertFamily` |

Most of them take a few minutes on a desktop computer. The result doesn't
depend on the number of threads, so `git diff` should show nothing afterwards.
With another compiler or processor you may get a different certificate, which is
just as good if Lean accepts it.

## Proving that a new solid is a nopert

As an example, take the Septopert and SeptopertM12 in the coordinates of their
certificates, and add them up, vertex by vertex. This gives a new solid of the
same family. Everything below takes about five minutes.

### 1. Describe the solid

Make a file `search/compact/solids/example.txt`:

```
symmetry S3

vertex -16 16 16
vertex 16 -16 16
vertex 16 16 -16
vertex 7 -9 -9
vertex -9 7 -9
vertex -9 -9 7
vertex 16 16 16
```

`S3` means that all permutations of the coordinates are symmetries. So the axis
has to be the direction (1, 1, 1), and the vertices must be integers.

Then copy the four regions `M`, `A`, `U` and `P` from `solids/septopert.txt` to
the end of the file. These are the poses near the identity at a few special
views, where the boxes would get smaller forever. They are left to step 3.

### 2. Find the certificate

In `search/compact`:

```sh
mkdir -p work
./search.exe -level 2 -depth 60 -threads 8 -o work/example.cert \
  solids/example.txt
./verify.exe solids/example.txt work/example.cert
```

`-level` says how hard the program tries to find a small certificate. Level 0 is
the fastest, and good for a first attempt.

The search must end with 0 open boxes. This certificate has about 3,000 boxes.
If boxes stay open, then the program prints some of them, and the reason:

- If they are all near one pose with a rotation that is not close to the
  identity, then the solid is probably Rupert, or two different shadows of it
  are equal there (a tie).
- If they are near the identity at one view, then this is a special view, and
  it needs a region of its own.

### 3. Cover the special views

```sh
./charts.exe -level 2 -threads 8 -o charts/example.cert \
  solids/example.txt charts/septopert.txt
./chart-verify.exe solids/example.txt charts/septopert.txt charts/example.cert
```

The file `charts/septopert.txt` has the other coordinates for the four regions.
It works for relatives of the Septopert with the same special views. A solid
with other special views needs its own file; `chart-spec.h` explains the format.

### 4. Write the Lean files

Two short files are written by hand. The first is
`proof/CompactExample/Solid.lean`. The number `m` is the largest coordinate.

```lean
module

public import Compact.SpecialCharts
public import Compact.Shadow

@[expose] public section

namespace CompactExample

open Compact Compact.Local

/-- The vertices, in the order of `solids/example.txt`. -/
def example1 : Solid where
  pts := [(-16, 16, 16), (16, -16, 16), (16, 16, -16), (7, -9, -9), (-9, 7, -9), (-9, -9, 7), (16, 16, 16)]
  m := 16
  size := by decide
  hm := by decide
  solid := by decide

/-- The regions of `solids/example.txt`, in the same order. -/
abbrev regions : List Region := [regionM, regionA, regionU, curveP.region]

end CompactExample
```

The second one, `proof/CompactExample/Final.lean`, has the theorem:

```lean
module

public import CompactExample.Cert
public import CompactExample.LocalCert
public import Compact.Main
public import Compact.SpecialViews

@[expose] public section

namespace CompactExample

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK example1.vert R :=
  List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩

theorem isNopert : IsNopert example1.verts :=
  isNopert_of_covered _ (by decide) regionOK covered

end CompactExample

#print axioms CompactExample.isNopert
```

The programs write the rest (`Cert.lean`, `Cert1.lean` and `LocalCert.lean`):

```sh
./write-lean.exe -name CompactExample -import CompactExample.Solid \
  -solid example1 solids/example.txt work/example.cert
./chart-lean.exe CompactExample.Solid example1 solids/example.txt \
  charts/septopert.txt charts/example.cert \
  > ../../proof/CompactExample/LocalCert.lean
```

### 5. Check it

Add the library to `proof/lakefile.toml`:

```toml
[[lean_lib]]
name = "CompactExample"
globs = ["CompactExample.+"]
```

In `proof/`, `lake build CompactExample` then checks the proof in a few seconds,
once `Compact` is built, and prints the three axioms. You have a new nopert!

### Other kinds of solids

The search works for all of these, but the last step in Lean is different. It is
best to start from a solid that is like yours.

| your solid | start from |
|---|---|
| symmetries of the tetrahedron | `CompactTetOct`: `symmetry tetrahedral`, `isNopert_of_covered_td` |
| no symmetry | `CompactSmall8`: `symmetry none`. The certificate leaves out a small cube of rotations around the identity, which needs its own proof in Lean (`MinimalityExtra/Small8Robust.lean`). |
| rational, with large denominators | `CompactEightFaces`, `plane-solid.cc` |
| irrational vertices | `CompactSnubDodecahedron`: several lists of integer vertices, and a proof that the true solid is between them (`Exact.lean`) |
| rotations around one axis | `CompactNopert231` |
| two different shadows that are equal | `CompactSnubCube`, with charts over a number field |

## Licenses and origins

`proof/` is Apache 2.0 (`proof/LICENSE`). It is derived from the
[Noperthedron](https://github.com/jcreedcmu/Noperthedron) formalization, whose
history it keeps. `search/` is GPLv3 (`search/COPYING`), except for
`compact/snub-tables.cc`, which is ported from scripts of the Noperthedron
project and has its license (`search/APACHE20.txt`). cc-lib is GPLv3, with some
files under other compatible licenses.

`proof/git-hooks/pre-commit` is an optional hook that keeps `#exit` and
`import Mathlib` out of commits. It needs `ag`; copy it to `.git/hooks/`.

## Former names

The first proofs had certificates of many gigabytes, and compiled Lean programs
checked them. They were removed when the kernel-checked proofs replaced them,
and are in the git history: the programs were called `construct...` and
`check...`, and the library for their tables was `proof/Pipeline`. Older
branches and data call Septopert Classic `Nopert7` or `nopert_233`, #231
`Nopert76` or `Nopert229`, and the minimality library `SmallRupert`.
