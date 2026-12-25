#!/bin/bash
# Makes the far tables of the Nopert with eight faces (WORK/packs, not in the repository) and checks them with Lean.
#   cut     the views of chart 0, cut along the eight planes through the origin parallel to the faces (planes.txt). When a face is
#           seen edge-on, the outline of the shadow changes, and a triangle of views with such a view inside costs many leaves.
#           The other charts are cheap without them.
#   search  5D search, charts 0..3, strict certificates, without the ball |w| <= 1/768 (near.txt)
#   pack    c<C>/t<T>.pack, one file for each octant T; the cuts are rows of the table
#   verify  proof/.lake/build/bin/checkEightFaceNopertFar
# The search can be stopped and started again (journals in WORK/jobs).
# --rim_scale needs the rule of search/common/solve5d.cc that compares the size of a cell with the distance to the face planes. It changes the
# order of the cuts only, not the test of a certificate.
# Usage: ./rebuild.sh [WORK] [THREADS]
set -euo pipefail
cd "$(dirname "$0")"
WORK=${1:-../../work/eight-face-nopert}; THREADS=${2:-$(nproc)}
mkdir -p "$WORK/jobs" "$WORK/packs"
make search5d.exe pack5d.exe cutviews.exe
./cutviews.exe planes.txt codebdd.json "$WORK/codebdd-cut.json"
SEARCH=(--all --threads "$THREADS" --subtree_budget 20000 --max_depth 400 --trees_dir none --view_scale 4 --rim_scale .25 --max_full_retry 1024
  --max_mix 4 --exact_check --piece_caps near.txt --out_dir "$WORK/jobs" --requeue_deferred --retry_deferred)
./search5d.exe "${SEARCH[@]}" --charts 0 --bdd "$WORK/codebdd-cut.json" --commit_depth 0
./search5d.exe "${SEARCH[@]}" --charts 1,2,3 --bdd codebdd.json --commit_depth 10
for c in 0 1 2 3; do
  BDD=codebdd.json; if [ $c = 0 ]; then BDD="$WORK/codebdd-cut.json"; fi
  ./pack5d.exe --chart $c --per_octant "$WORK/packs" --journals "$WORK/jobs" --bdd "$BDD" --trees_dir none --threads "$THREADS" \
    --exact_check
done
(cd ../../proof && lake build checkEightFaceNopertFar)
LEAN_NUM_THREADS=$THREADS ../../proof/.lake/build/bin/checkEightFaceNopertFar "$WORK/packs"
