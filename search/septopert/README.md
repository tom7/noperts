# search/septopert: the Septopert's certificate search (draft)

The C++ search that produced the Septopert's certificate data (see
[`../../septopert.md`](../../septopert.md)). The code it shares with the other
solids' searches is in [`../common/`](../common/); this directory has the
Septopert's model, its own tools and its rebuild script.

Main entry: `rebuild.sh`. Its stages are model, tube, idcap, tubepack, cap,
arccert, axiscert, pcapcert, search, pack and verify. The three cap stages
regenerate the extra cap certificates from scratch with `capcert-m12.exe`
(`--solid m7`): `arccert` (cap 1, the cube-corner arc and U cap, 146
charts), `axiscert` (cap 2, the axis cap at (1,1,1), 52 charts) and `pcapcert`
(cap 3, the P cap at P = (2,1,0): wedge WP, 26 charts, and U cap, 52 charts,
turned into Lean trees by `../common/leaf2cert.py`). The last stage runs the
Lean checker in `../../proof` on the **regenerated** certificates in the work
directory (`arc.cert`, `axis-cap.cert`, `pcap-wp.cert`, `pcap-u.cert`); the
copies committed in `../../proof/Septopert/data/` are reference copies (the search is
multithreaded and need not reproduce them byte for byte). The separate
checkers `checkSeptopertM12*` / `checkSeptopert{Arc,Axis,PCap}` take any one
certificate file. Its output goes to
`../../work/` (`--work DIR` moves it).

## Fits with contact

`rebuild-fit.sh [WORK] [THREADS]` makes the three tables which show that the
Septopert fits into itself, even with contact, only trivially or nearly so: the
far packs, the strict arc certificate and the strict mirror certificate. It
then runs `checkSeptopertFar`, `checkSeptopertArcFit` and `checkSeptopertCapFit`
(`../../proof`) on them. The stages are in `../common/rebuild-fit.sh`; the
balls of the far search are in `far-balls.txt`. Its output goes to
`../../work/fit-septopert/`.
The strict certificates use `--strict` of `capcert-m12.exe` and
`capcert-septopert.exe`, and `mirror-cap.exe` (`../common/mirror-cap.cc`); the
SeptopertM18 uses the same three programs.

Build with `make` (after `../../get-cc-lib.sh`; see `../../BUILDING.md`):
`make` builds the unit tests, `make test` runs them, `make all` builds every
tool and test.

- `septopert-model.txt`: the exact model (rational vertices).
- `model-vertices.{h,json,lean}`: the model's vertices (the model stage
  regenerates them with `codebdd`, together with the Lean view cover
  `../../proof/Septopert/ViewCoverData.lean`);
  `symmetry-neighbors.h`: the C3 rotations (the C3 cell prune);
  `mirror-q.h`: the mirror-tie rotations (the mirror prune).
- `solid.h`: the Septopert's settings for the shared code (its tables, the
  four undivided charts, exact model, bridge contacts, ...).
- `codebdd.exe`: codes and code triangles (`codebdd.json`), model vertices.
- `tubecode.exe`, `tuberefine.exe`: identity-tube trees per code.
- `export-codetrees-pack.exe`: tube trees to Lean packs.
- `capcert-septopert.exe` (`capcert-septopert.cc`, the Septopert's own):
  cap certificate at the mirror normal.
- `capcert-m12.exe` (`capcert-m12.cc`, multi-solid: `--solid m7|m12`): the arc,
  axis and P cap certificates (stages arccert, axiscert, pcapcert).
- `capcert-neo.exe` (`capcert-neo.cc`): the earlier arc cap tool (M18 constants).
- `arc-cap.txt`: the views near (2, 2, -1)/3 and the arc towards the mirror normal: the views and rotations the arc cap claims (`tubecode` and
  `search5d --piece_caps`; Lean: `Septopert.arcLeafOk`).
- `search5d.exe`: parallel journaled 5D search.
- `pack5d.exe`: 5D journals to per-code Lean packs.
- `scoreboard5d.exe`, `dfwhere.exe`, `capleaf-check.exe`:
  status and diagnostic tools for the 5D journals. dfwhere also prints the
  first-order margin at each deferred leaf's view: leaves with m(u) ≈ 0 are
  cap candidates (e.g. without `--caps`, t18 chart 0 defers 530 leaves at the
  mirror normal with m(u) = 3.8e-8).
- `*_test.cc` (in `../common/`): unit tests; some need `codebdd.json` in the
  current directory or a tube trees directory.
