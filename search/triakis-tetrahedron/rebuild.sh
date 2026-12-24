#!/bin/bash
# Rebuilds the certificates for the triakis tetrahedron a = 11/20 (it fits into itself, even with
# contact, only by its symmetries), end to end:
#
#   model    codebdd on the committed exact model triakis-tetrahedron-model.txt: model-vertices.*
#            and the 7 triangles of views (codebdd.json)
#   cap      the certificate for the views near the normal (1,0,1) of a mirror, |w| <= 1/91
#            (capcert-triakis-tetrahedron): cap.cert, about 25 minutes of one thread
#   search   5D search, 7 triangles x charts 0-3, with strict leaves, outside of the cap (|w| <= 1/91
#            for its views) and of the ball |w| <= 1/200 for all views; rounds until nothing is deferred
#   pack     packs c<C>/t<T>.pack (pack5d --per_code), with an exact check
#   verify   Lean: checkTriakisTetrahedronFar <packs>, checkTriakisTetrahedronCapFit <cap.cert>
#
# There is no stage for |w| <= 1/200 and the views outside of the cap: these certificates are part of the
# Lean files (proof/MinimalityExtra/TriakisNear*.lean).
#
# The search is restartable (it journals its work). With more than one thread the search and the cap
# certificate can differ from run to run (work order); the checkers accept each of them.
#
# Usage: ./rebuild.sh [--from STAGE] [--only STAGE] [--dry_run]
#        [--threads N] [--mem_gb G] [--work DIR]
#        (default: from model, one thread per core, 8 GB, ../../work)
# (Helpers: ../common/rebuild-lib.sh.)
set -euo pipefail

STAGES=(model cap search pack verify)
FROM=model
ONLY=""
DRY=0
THREADS=$(nproc)
MEM_GB=8
WORK=""
NOPERT=$(cd "$(dirname "$0")" && pwd)
LEAN=$NOPERT/../../proof
while [ $# -gt 0 ]; do
  case $1 in
    --from) FROM=$2; shift 2 ;;
    --only) ONLY=$2; shift 2 ;;
    --dry_run) DRY=1; shift ;;
    --threads) THREADS=$2; shift 2 ;;
    --mem_gb) MEM_GB=$2; shift 2 ;;
    --work) WORK=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 1 ;;
  esac
done
for s in "$FROM" ${ONLY:+"$ONLY"}; do
  case " ${STAGES[*]} " in *" $s "*) ;; *) echo "unknown stage $s (stages: ${STAGES[*]})" >&2; exit 1 ;; esac
done
[ -n "$WORK" ] || WORK=$NOPERT/../../work
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
JOBS=$WORK/jobs
PACKS=$WORK/packs
CAP_CERT=$WORK/cap.cert
CAPS_FILE=$WORK/caps.txt
BALL_FILE=$WORK/ball.txt

source "$NOPERT/../common/rebuild-lib.sh"
run() {
  echo "+ $*" >&2
  if [ $DRY -eq 0 ]; then "$@"; fi
}
# A command in a memory-capped scope (no swap). Without systemd-run, just the command.
capped() {
  echo "+ [scope ${MEM_GB}G] $*" >&2
  if [ $DRY -eq 1 ]; then return; fi
  if [ $HAVE_SCOPE -eq 0 ]; then "$@"; return; fi
  systemd-run --user --scope -q -p MemoryMax="${MEM_GB}G" -p MemorySwapMax=0 "$@"
}

echo "== $THREADS threads, memory cap ${MEM_GB} GB, work $WORK"
echo "== build"
run make -C "$NOPERT" -j "$THREADS" codebdd.exe
if want model; then
  stage_begin model
  (cd "$NOPERT" && run ./codebdd.exe --model_file=triakis-tetrahedron-model.txt codebdd.json)
  stage_end model
fi
# codebdd.json is written by the model stage (it is not committed).
require_codebdd search pack
run make -C "$NOPERT" -j "$THREADS" all

if want cap; then
  stage_begin cap
  (cd "$NOPERT" && capped ./capcert-triakis-tetrahedron.exe --exact --strict --max_depth 40 --max_fail 5 --R 2 --S 4 --Rc 0.5 --Sc 1 \
    --threads "$THREADS" --export "$CAP_CERT")
  stage_end cap
fi

if want search || want pack; then
  if [ $DRY -eq 0 ]; then
    # The two regions without leaves. The cap: x e1 e2 mu0 wmax (doubles), the exact frame (four rationals per
    # coordinate; the last three are 0), mu0 and wmax^2.
    echo "1 0 1 1 0 -1 0 2 0 0.0625 0.01098901098901099 1 0 0 0 0 0 0 0 1 0 0 0 1 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1/16 1/8281" > "$CAPS_FILE"
    # The ball |w|^2 <= 1/40000 for all views.
    printf 'cap 1/40000\npiece 1 0 0\n' > "$BALL_FILE"
  fi
fi

if want search; then
  stage_begin search
  for round in 1 2 3 4; do
    log=$WORK/search_round$round.log
    rc=0
    (cd "$NOPERT" && capped ./search5d.exe --all --charts 0,1,2,3 --threads "$THREADS" --commit_depth 12 --subtree_budget 200000 \
      --max_depth 200 --trees_dir none --view_scale 4 --max_full_retry 1024 --half_turn_prune --caps "$CAPS_FILE" \
      --piece_caps "$BALL_FILE" --out_dir "$JOBS" --requeue_deferred --retry_deferred) > "$log" 2>&1 || rc=$?
    [ $DRY -eq 1 ] && break
    echo "search round $round: exit status $rc"
    grep "^Finished" "$log" || true
    grep -q "^Finished: .* 0 deferred leaves" "$log" && break
  done
  stage_end search
fi

if want pack; then
  stage_begin pack
  for chart in 0 1 2 3; do
    (cd "$NOPERT" && capped ./pack5d.exe --chart "$chart" --per_code "$PACKS" --journals "$JOBS" --trees_dir none --exact_check \
      --threads "$THREADS")
  done
  stage_end pack
fi

if want verify; then
  stage_begin verify
  (cd "$LEAN" && run lake build checkTriakisTetrahedronFar checkTriakisTetrahedronCapFit)
  capped "$LEAN/.lake/build/bin/checkTriakisTetrahedronFar" "$PACKS"
  capped "$LEAN/.lake/build/bin/checkTriakisTetrahedronCapFit" "$CAP_CERT"
  stage_end verify
fi
