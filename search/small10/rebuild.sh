#!/bin/bash
# Makes the far tables of small10 (WORK/packs, about 65 MB, not in the repository) and checks them with Lean.
#   search  5D search, 4 octants of views x 4 charts, strict certificates, without the ball |w| <= 1/96 (near.txt)
#   pack    c<C>/t<T>.pack
#   verify  proof/.lake/build/bin/checkSmall10Far
# The search can be stopped and started again (journals in WORK/jobs).
# Usage: ./rebuild.sh [WORK] [THREADS]
set -euo pipefail
cd "$(dirname "$0")"
WORK=${1:-../../work/small10}; THREADS=${2:-$(nproc)}
mkdir -p "$WORK/jobs" "$WORK/packs"
make search5d.exe pack5d.exe
./search5d.exe --all --charts 0,1,2,3 --threads "$THREADS" --commit_depth 10 --subtree_budget 20000 --max_depth 200 \
  --trees_dir none --view_scale 4 --max_full_retry 1024 --max_mix 4 --exact_check --piece_caps near.txt --out_dir "$WORK/jobs" \
  --requeue_deferred --retry_deferred
for c in 0 1 2 3; do
  ./pack5d.exe --chart $c --per_code "$WORK/packs" --journals "$WORK/jobs" --trees_dir none --threads "$THREADS" --exact_check
done
(cd ../../proof && lake build checkSmall10Far)
LEAN_NUM_THREADS=$THREADS ../../proof/.lake/build/bin/checkSmall10Far "$WORK/packs"
