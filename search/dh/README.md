# search/dh/

The C++ certificate search for the deltoidal hexecontahedron
([../../deltoidal-hexecontahedron.md](../../deltoidal-hexecontahedron.md)).
It came from nopert229's `deltoidalhexecontahedron` branch at c0d289a
(without its private working notes), and its Lean data generators from
Noperthedron's `scripts/` (b45e0b34); the Lean formalization is now in this
repository's `../../proof/DeltoidalHexecontahedron/` (executable
`constructDeltoidalHexecontahedron`; former names: `../../BUILDING.md`). The
work directory is `../../work-dh`. License: GPLv3 (`../COPYING`).

The C++ code that the solids' searches share is in [`../common/`](../common/)
(including the shared Lean data generators `update-vertices.py`,
`emit-wedge-cover.py` and `snub-ico-group.py`); the makefile builds it here, with this solid's
model headers (`model-vertices.h`, `symmetry-neighbors.h`, `ico-group.h`,
`tie-normals.h`) and `solid.h` (its settings for the shared code). This
directory keeps the model files, the DH's own tools (`capcert.cc`,
`tietube.cc`, `halfturn-check.cc`), its own Lean data generators,
`rebuild.sh` and the makefile.

Build with `make` (unit tests; `make test` runs them) or `make all`;
`./rebuild.sh` builds what it needs.

## The deltoidal hexecontahedron is a Nopert

**Status (2026-10-06): verified.** `constructDeltoidalHexecontahedron` checked every certificate (3 caps,
250 tie nodes, the view cover, 39 tube tables, 36.2 M chart-0 rows) in 3 h 05 min on 64 cores (peak 30 GB) and
printed `instantiated: no deltoidal hexecontahedron is Rupert`. A from-scratch reproduction
(`./rebuild.sh --from model`) reran the whole pipeline unattended in 8 h 10 min on 64 cores and ended the same way.

A polyhedron is *Rupert* if a hole can be cut through it through which a congruent copy can pass, and a *Nopert*
if it is not Rupert (Lean: `¬ IsRupert`). This search, together with the Lean formalization in `../../proof/`, proves that
**every deltoidal hexecontahedron is a Nopert**:

```lean
-- proof/DeltoidalHexecontahedron/Ties.lean
theorem deltoidalHexecontahedron_not_rupert_of_checks
    (htables : ∀ P : IModel, IModel.CentrallySymmetric P →
      AtlasProjectiveSolutionTree.ExactClaims P.toC5.polyhedron.hull → ¬ IsRupert P.toC5.verts)
    (caps : Array CapCert) (hcaps : capsCheck caps = true)
    (ties : TieCerts) (hties : tiesCheck ties = true) :
    ∀ V : Finset ℝ³, IsDeltoidalHexecontahedron V → ¬ IsRupert V
```

- `IsDeltoidalHexecontahedron V` (`Statement.lean`): V is the image, under a similarity (an orthogonal map,
  possibly a reflection, a positive scale and a translation), of David McCooey's 62 vertices: the cyclic
  permutations with all sign changes of (0, 0, √5), (0, C₁, C₇), (C₃, 0, C₆), (C₀, C₂, C₅), (C₄, C₄, C₄), with
  C₀ = (5 − √5)/4, C₁ = (15 + √5)/22, C₂ = √5/2, C₃ = (5 + √5)/6, C₄ = (5 + 4√5)/11, C₅ = (5 + √5)/4,
  C₆ = (5 + 3√5)/6, C₇ = (25 + 9√5)/22.
- The three hypotheses are what the executable `constructDeltoidalHexecontahedron` checks natively: the solution
  tables (`htables`), the three cap certificates (`hcaps`) and the tie-tube certificates (`hties`); the executable
  then instantiates the theorem. The trust model is that of `native_decide`: Lean's kernel plus the compiled
  evaluation of the checkers. The statement's own facts (the frame, the 70 vertex slots over
  K = ℚ(√5, sin 72°), the orbits and the closeness to the rational model) are decided by the kernel.

## Why the deltoidal hexecontahedron needs more than the earlier solids

The DH lies exactly on the boundary of Rupert-ness. Folding its kites slightly (moving the twelve 5-fold vertices
out by any η > 0) gives a Rupert polyhedron (`../numerical-checks/dh-boundary.cc` checks passages of clearance about 0.0695·η in
90-digit arithmetic, for η from 10⁻³ down to 10⁻¹⁸); the exact DH has
clearance exactly 0 at those poses. So the earlier pipeline's statement, "every model within 6·10⁻¹⁶ of the
rational model is a Nopert", is false here, and the proof uses the exact solid wherever such ties occur:

- **Mirror ties and the half-turn reduction.** For a mirror σ of K and any view v, σ_v σ maps K's shadow onto
  itself. Since −1 ∈ Ih, the relative rotation can be reduced modulo R ↦ H_v R g (H_v the half-turn about the view,
  g ∈ I): the *half-turn cell* (Lean `HalfTurnReduce`, `HalfTurnPose`; rows `Row.halfTurnPrune`, pack tag 14).
- **Pinning ties.** For x = ux = (cos 18°, sin 18°, 2)/√5 and its images, the plane x⊥ holds antipodal pairs of
  5-fold and 2-fold vertices; for views u in a wedge from x, R = H_u H_x is an exact tie. *Tie tubes*
  (`tietube.cc`; Lean `TieCheck`, `AtlasTiePrune`, `TieRow`; rows `Row.tieLeaf`, tag 15) certify, with the exact
  solid, that no rotation within ρ of a tie is a passage.
- **Caps** at the 2-fold view u0 and at ux, where the identity and the ties meet: weighted blow-up charts in
  (view offset, Cayley vector) with exact Bernstein bounds over K (`capcert.cc`; Lean `CapChart` … `CapCert`,
  `CapRow`; rows `Row.capLeaf`, tag 16). At ux the tie locus needs a second blow-up (the *tie scheme*,
  `--tie_charts`; Lean `tie_decomp`, `realize_tie`).

## The icosahedral group

### Symmetry reductions

A pose is a view direction (the outer rotation's third row) and a relative rotation R between the two copies. If R is a symmetry, the two shadows coincide and nothing can be certified there. So both are reduced modulo the solid's symmetry before any search.

1. **The view**, modulo Ih = I × {±1}, into one Schwarz (2,3,5) chamber, 1/120 of the sphere (`IcoView.lean`).
   - Choose the sign and g ∈ I maximizing ⟨±G_gᵀv, c⟩ for a rational point c inside the chamber.
   - The chamber's walls are mirrors −H_i of half-turns H_i ∈ I, so the reduced view w satisfies ⟨w, c + H_i c⟩ ≥ 0.
   - Exact Farkas multipliers (in K, decided by the kernel) turn this into membership in the rational triangle T ⊇ chamber, with corners (0,0,1), (500,160,683)/1343 and (250,345,686)/1281.
2. **The relative rotation**, modulo I, into the max-trace (Dirichlet) cell around the identity (`AtlasIcoPrune.lean`, `IcoReduction.lean`).
   - This cell lies in Cayley chart 0 (rotation angle ≤ 44.3°).
   - The search rejects boxes outside it with the *icosahedral prune*: for one of the 12 neighbors G_n (±72° about the six 5-fold axes), the trace advantage trace(R G_n) − trace R, times the Cayley denominator, is a quadratic in the Cayley coordinates, and is bounded below by Bernstein or tight-ball bounds.
   - The rounding of G_n to 10⁻¹² is covered by an allowance of 36·10⁻¹².

### Frame and exact algebra

The frame: z is a 5-fold axis, and x is a 2-fold axis. Every rotation of I in this frame has entries in K = ℚ(√5, s), with s = sin 72° and s² = (5 + √5)/8.
- In this frame, every entry is an integer combination of 1, √5, s and s√5, divided by 20.
- `IcoField.lean` represents K by four integers, with computable arithmetic.
- `IcoGroup.lean` decides the group facts by kernel computation in seconds: closure (from the 180 generator products, by induction over breadth-first parents), SO(3) membership, and Σg = 0.
- Rational enclosures of √5 and s give signs and bounds.

## Data and reproduction

The certificate data lives outside the repository (about 20 GB): cap certificates (`capcert --export`),
tie certificates (`tietube --export_dir`, `dh-tie-lean.py`), tube packs (`export-codetrees-pack`) and 5D packs
(`pack5d --per_code --tie_nodes`). Then

```
constructDeltoidalHexecontahedron tubepacks/manifest.txt packs certs tie_lean
```

checks caps, ties and tables and prints `instantiated: IsNopert V for every deltoidal hexecontahedron V (none is Rupert)`.
`./rebuild.sh --from model --work DIR` runs the whole pipeline (stages model, tube, tubepack, caps, ties, search,
pack, verify; `--dry_run` prints the commands). Measured on 64 cores (2026-10-06): model through ties ~6 min
(every committed data file regenerated byte-identically; the cap and tie certificates identical to the verified
run's), search 4 h 36 min (22.06 M nodes, 0 deferred), pack 35 min, verify 2 h 52 min (chart 0: 32.9 M rows;
peak ~30 GB).

With search5d's later default `--blend5d 4` ("escalate": a blended inner point only where the plain choice fails),
a from-scratch run on 64 cores (2026-10-15) took 3 h 39 min: model through ties ~5 min, search 2 h 22 min (4.91 M
nodes, 0 deferred), pack 19 min (chart 0: 6.90 M rows; 431 MB of packs), verify 53 min (about 5 GB resident), and
verified. Other work shared the machine during the search and verify.

**Code texture (for rendering).** `./codebdd.exe --model_file=snub-model.txt --texture=BASE` also writes `BASE.png`, an equirectangular image (8192×4096; `--texture_width`) of all view directions colored by face-visibility code up to the solid's symmetries and the antipode; `BASE.txt`, the legend (each class's color, area and `codebdd.json` codes); and `BASE.stl`, the solid in the image's frame.

## Code map (DH-specific)

- Model and exact solid: `dh-model.py` (`dh-model.txt`), `dh-exact.py` (`dh-exact.txt`, over K), `kfield.py`.
- Half-turn prune: `exact5d::HalfTurnPruneValid`, `ico-group.py`, `halfturn-check.cc`.
- Caps: `capcert.cc`, `dh-caps.py`, `dh-cap-lean.py` (Lean `CapData`), `capleaf-check.cc`.
- Ties: `dh-tie-data.py` (`dh-tie-data.txt`, `tie-normals.h`), `tietube.cc`, `tieatlas5d`, `dh-tie-lean.py`
  (Lean `TieData`).
- 5D search: as for the pentagonal hexecontahedron, plus cap and tie leaves.
- Lean (`../../proof/DeltoidalHexecontahedron/`): `Statement`, `Caps`, `Ties`, `Checks`, `Decode`, the cap and
  tie modules above, and `constructDeltoidalHexecontahedron`.
