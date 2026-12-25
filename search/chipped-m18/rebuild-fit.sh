#!/bin/bash
# The tables about the fits of the Chipped M18 into itself (with contact): far
# packs, strict arc certificate, strict mirror certificate; then the Lean check
# programs. The stages and files are those of ../common/rebuild-fit.sh; the
# cap programs differ, because the solid has 19 vertices.
# Usage: ./rebuild-fit.sh [WORK] [THREADS] [STAGE...]
#   STAGE: model far pack arc mirror verify (default: all)
# The far stage is restartable.
set -euo pipefail
NOPERT=$(cd "$(dirname "$0")" && pwd)
LEAN=$NOPERT/../../proof
WORK=${1:-$NOPERT/../../work/fit-chipped-m18}
THREADS=${2:-$(nproc)}
shift $(($# < 2 ? $# : 2))
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
DRY=0
STAGES=(model far pack arc mirror verify)
FROM=model
ONLY=""
source "$NOPERT/../common/rebuild-lib.sh"
SELECTED=" ${*:-${STAGES[*]}} "
for s in "$@"; do
  [[ " ${STAGES[*]} " == *" $s "* ]] || { echo "unknown stage $s (stages: ${STAGES[*]})" >&2; exit 1; }
done
selected() { [[ "$SELECTED" == *" $1 "* ]]; }
MODEL=chipped-m18-model.txt

cd "$NOPERT"
make -j "$THREADS" codebdd.exe search5d.exe pack5d.exe capcert-arc.exe capcert-septopert-m18.exe
make -C ../septopert mirror-cap.exe

if selected model; then
  stage_begin model
  ./codebdd.exe --model_file="$MODEL" --export_prefix="$WORK/model-vertices" "$WORK/codebdd.json"
  stage_end model
fi

if selected far; then
  stage_begin far
  # Rounds until nothing is deferred.
  for round in 1 2 3 4 5 6; do
    log=$WORK/far_round$round.log
    ./search5d.exe --all --charts 0,1,2,3 --threads "$THREADS" --commit_depth 12 --subtree_budget 200000 \
      --max_depth 200 --trees_dir none --bdd "$WORK/codebdd.json" --view_scale 4 --max_full_retry 1024 \
      --half_turn_prune --piece_caps far-balls.txt --out_dir "$WORK/jobs" --requeue_deferred --retry_deferred \
      > "$log" 2>&1 || echo "far: round $round: exit status $?"
    grep "^Finished" "$log" || true
    grep -q "^Finished: .* 0 deferred leaves" "$log" && break
    [ $round -lt 6 ] || { echo "far: deferred leaves remain (see $log)" >&2; exit 1; }
  done
  stage_end far
fi

if selected pack; then
  stage_begin pack
  for chart in 0 1 2 3; do
    ./pack5d.exe --chart $chart --per_code "$WORK/packs" --journals "$WORK/jobs" --trees_dir none \
      --bdd "$WORK/codebdd.json" --exact_check --threads "$THREADS" > "$WORK/pack$chart.log" 2>&1
  done
  stage_end pack
fi

# One thread: with more, the trees are larger and vary. The piece W1 needs 6 GB.
if selected arc; then
  stage_begin arc
  VU=0,1,2,3,5,6,8,10,11,12,13,15
  VA=0,2,4,5,6,7,8,10,11,12,13
  ARC=(--R1 3 --R2 32 --R3 128 --max_depth 44 --max_fail 100 --try 16 --threads 1 --exact --strict
       --model "$MODEL" --vscale 1)
  ARC_W=(--family W --nu0 1/8 --Z 16 --Zc 16 --R2c 32 --R3c 128 --blend 4,6,5/19 "${ARC[@]}")
  arc_piece() {
    local name=$1; shift
    ./capcert-arc.exe "$@" --export "$WORK/arc.$name" > "$WORK/arc.$name.log" 2>&1
  }
  arc_piece U --family U --mu0 1/8 --nu0 1/8 --wedge_prune --blend 4,6,5/19 --chord_verts $VU "${ARC[@]}"
  arc_piece W0 "${ARC_W[@]}" --chord_verts $VU --regime 0 --piece 0 --tlo 0 --thi 17/86 --zh 2
  arc_piece Wm "${ARC_W[@]}" --chord_verts $VU --regime 0 --piece 1 --tlo 17/86 --thi 17/86 --tmid 6
  arc_piece W1 "${ARC_W[@]}" --chord_verts $VA --max_depth 50 --try 40 --regime 1 --piece 2 --tlo 17/86 --zl 2 --thi 11/32
  arc_piece W2 "${ARC_W[@]}" --chord_verts $VA --regime 1 --piece 3 --tlo 11/32 --thi 13/32
  cat "$WORK"/arc.{U,W0,Wm,W1,W2} > "$WORK/arc-strict.cert"
  echo "arc: $(grep -c '^chart' "$WORK/arc-strict.cert") charts (146 expected)"
  stage_end arc
fi

if selected mirror; then
  stage_begin mirror
  for side in 0 2; do
    ./capcert-septopert-m18.exe --strict --model "$MODEL" --mu0 1/16 --max_depth 38 --ratio_z 16 --try 200 \
      --threads "$THREADS" --only "cone:$side,face:$side,Fe:$side" --export "$WORK/side$side.cert" \
      > "$WORK/side$side.log" 2> "$WORK/side$side.err"
  done
  ../septopert/mirror-cap.exe "$WORK/mirror-strict.cert" "$WORK/side0.cert" "$WORK/side2.cert"
  stage_end mirror
fi

if selected verify; then
  stage_begin verify
  (cd "$LEAN" && lake build checkChippedM18Far checkChippedM18ArcFit checkChippedM18CapFit)
  export LEAN_NUM_THREADS=$THREADS
  BIN=$LEAN/.lake/build/bin
  "$BIN/checkChippedM18Far" "$WORK/packs" 2>&1 | tee "$WORK/verify-far.log"
  "$BIN/checkChippedM18ArcFit" "$WORK/arc-strict.cert" 2>&1 | tee "$WORK/verify-arc.log"
  "$BIN/checkChippedM18CapFit" "$WORK/mirror-strict.cert" 2>&1 | tee "$WORK/verify-mirror.log"
  stage_end verify
fi
