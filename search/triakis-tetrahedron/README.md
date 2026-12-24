# search/triakis-tetrahedron: a triakis tetrahedron that is a Nopert

The C++ search for the certificates of the solid `P_a`, `a = 11/20`: the hull of `p = (1,1,1), (1,-1,-1),
(-1,1,-1), (-1,-1,1)` and of the points `-a p` (scaled by 1/2). It fits into itself, contact allowed, only
by its 24 symmetries. In Lean, `proof/MinimalityExtra/TriakisTetrahedronFamily.lean` concludes from this
that all `P_a` with `a` close to `11/20` are Noperts. The code it shares with the other solids' searches is
in [`../common/`](../common/).

Main entry: `rebuild.sh` (model, cap, search, pack, verify; the last stage runs the Lean checkers in
`../../proof`). Its output goes to `../../work/` (`--work DIR` moves it).

The proof has three regions of poses. `w` is the Cayley vector of the relative rotation.

- Views near the normal of a mirror, `|w| <= 1/91`: `cap.cert`, 52 charts with about 44,000 witness boxes, made by
  `capcert-triakis-tetrahedron.exe` and checked by `checkTriakisTetrahedronCapFit`.
- All other views, `|w| <= 1/200`: certificates in the Lean files `proof/MinimalityExtra/TriakisNear*.lean`.
  They are not made here.
- Everything else: `search5d.exe` and `pack5d.exe`, 28 packs with about 160,000 rows, checked by
  `checkTriakisTetrahedronFar`.

Files:

- `triakis-tetrahedron-model.txt`: the exact model (rational vertices).
- `model-vertices.{h,json,lean}`: the model's vertices (the model stage regenerates them with `codebdd`).
- `symmetry-neighbors.h`: the 11 rotations of the tetrahedron; `mirror-q.h`: the 12 improper symmetries,
  as rotations `Q = -g`. With `u -> -u` they reduce the views to 1/48 of the sphere.
- `solid.h`: the settings for the shared code, with strict leaves only.
- `capcert-triakis-tetrahedron.cc`: the search for the certificate at the normal of the mirror, from
  `../septopert-m12/capcert-m12.cc`.
