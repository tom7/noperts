# Makes and checks the three tables that say where a 7-vertex solid with a
# three-fold axis and three mirrors (the Septopert, the SeptopertM18) fits into
# itself. "Fits" means that a closed shadow lies in a closed shadow: contact is
# allowed. Together the tables say that it fits only trivially or nearly so.
#
#   model    codebdd on the solid's exact model: the view triangles
#            (WORK/codebdd.json)
#   far      5D search (search5d): every fit has a rotation in one of the balls
#            of far-balls.txt around a trivial pose
#   pack     journals -> per-code packs WORK/packs/c<C>/t<T>.pack (pack5d), with
#            an exact check of every row
#   arc      strict arc cap certificate (WORK/arc-strict.cert): views near
#            (2, 2, -1)/3 and the arc from there to the mirror normal
#   mirror   strict cap certificate at the mirror normal (1, 0, -1)
#            (WORK/mirror-strict.cert): sides 0 and 2 by search, sides 1 and 3 by
#            reflection (mirror-cap)
#   verify   Lean builds and runs check<Solid>Far, check<Solid>ArcFit and
#            check<Solid>CapFit on these files. They print "instantiated: ...".
#            Only this stage has to be trusted.
#
# "Strict" means that the certificate's polynomials are positive (not only >= 0)
# wherever the rotation is not trivial, so it excludes contact too.
#
# This file is sourced by search/<solid>/rebuild-fit.sh, which sets
#   NOPERT (its directory), SOLID (Lean name), MODEL (model file),
#   CAPCERT_SOLID (capcert-m12 --solid), ARC_TS and ARC_TE (where the pieces of
#   the arc meet).
#
# Usage: ./rebuild-fit.sh [WORK] [THREADS] [STAGE...]
# With stage names, only those stages run. far is restartable (it journals its
# work) and is not deterministic; the other stages are.

SEPT=$NOPERT/../septopert
LEAN=$NOPERT/../../proof
WORK=${1:-$NOPERT/../../work/fit-$(basename "$NOPERT")}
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

make -C "$NOPERT" -j "$THREADS" codebdd.exe search5d.exe pack5d.exe
make -C "$SEPT" -j "$THREADS" capcert-m12.exe capcert-septopert.exe mirror-cap.exe

if selected model; then
  stage_begin model
  (cd "$NOPERT" && ./codebdd.exe --model_file="$MODEL" --export_prefix="$WORK/model-vertices" "$WORK/codebdd.json")
  stage_end model
fi

if selected far; then
  stage_begin far
  [ -f "$WORK/codebdd.json" ] || { echo "no $WORK/codebdd.json: run the model stage" >&2; exit 1; }
  # Rounds until nothing is deferred.
  for round in 1 2 3 4 5 6; do
    log=$WORK/far_round$round.log
    (cd "$NOPERT" && ./search5d.exe --all --charts 0,1,2,3 --threads "$THREADS" --commit_depth 12 \
      --subtree_budget 200000 --max_depth 200 --trees_dir none --bdd "$WORK/codebdd.json" --view_scale 4 \
      --max_full_retry 1024 --half_turn_prune --piece_caps far-balls.txt --out_dir "$WORK/jobs" \
      --requeue_deferred --retry_deferred) > "$log" 2>&1 || echo "far: round $round: exit status $?"
    grep "^Finished" "$log" || true
    grep -q "^Finished: .* 0 deferred leaves" "$log" && break
    [ $round -lt 6 ] || { echo "far: deferred leaves remain (see $log)" >&2; exit 1; }
  done
  stage_end far
fi

if selected pack; then
  stage_begin pack
  for chart in 0 1 2 3; do
    (cd "$NOPERT" && ./pack5d.exe --chart $chart --per_code "$WORK/packs" --journals "$WORK/jobs" \
      --trees_dir none --bdd "$WORK/codebdd.json" --exact_check --threads "$THREADS") > "$WORK/pack$chart.log" 2>&1
  done
  stage_end pack
fi

# One capcert-m12 run per piece of the cover (the U cap; wedge pieces W0, Wm, W1,
# W2), with the parameters of the Lean cover. The exports, concatenated in this
# order, are the certificate. (The U cap needs positive Bernstein coefficients:
# --strict_coeffs.) One thread: with more, the trees are larger and vary.
if selected arc; then
  stage_begin arc
  ARC_COMMON=(--solid "$CAPCERT_SOLID" --R1 3 --R2 32 --R3 128 --max_depth 44 --max_fail 2000 --try 16
              --threads 1 --exact)
  ARC_W=(--family W --nu0 1/8 --Z 16 --Zc 16 --R2c 32 --R3c 128 --strict "${ARC_COMMON[@]}")
  arc_piece() {
    local name=$1; shift
    (cd "$SEPT" && ./capcert-m12.exe "$@" --export "$WORK/arc.$name") > "$WORK/arc.$name.log" 2>&1
  }
  arc_piece U --family U --mu0 1/8 --nu0 1/8 --wedge_prune --strict_coeffs "${ARC_COMMON[@]}"
  arc_piece W0 "${ARC_W[@]}" --regime 0 --piece 0 --tlo 0 --thi $ARC_TS --zh 2
  arc_piece Wm "${ARC_W[@]}" --regime 0 --piece 1 --tlo $ARC_TS --thi $ARC_TS --tmid 6
  arc_piece W1 "${ARC_W[@]}" --regime 1 --piece 2 --tlo $ARC_TS --zl 2 --thi $ARC_TE
  arc_piece W2 "${ARC_W[@]}" --regime 1 --piece 3 --tlo $ARC_TE --thi 13/32
  cat "$WORK"/arc.{U,W0,Wm,W1,W2} > "$WORK/arc-strict.cert"
  echo "arc: $(grep -c '^chart' "$WORK/arc-strict.cert") charts (146 expected)"
  stage_end arc
fi

if selected mirror; then
  stage_begin mirror
  for side in 0 2; do
    (cd "$SEPT" && ./capcert-septopert.exe --strict --model "$NOPERT/$MODEL" --mu0 1/16 --max_depth 38 \
      --threads "$THREADS" --only "cone:$side,face:$side,Fe:$side" --export "$WORK/side$side.cert") \
      > "$WORK/side$side.log" 2>&1
  done
  "$SEPT/mirror-cap.exe" "$WORK/mirror-strict.cert" "$WORK/side0.cert" "$WORK/side2.cert"
  stage_end mirror
fi

if selected verify; then
  stage_begin verify
  (cd "$LEAN" && lake build check${SOLID}Far check${SOLID}ArcFit check${SOLID}CapFit)
  export LEAN_NUM_THREADS=$THREADS
  BIN=$LEAN/.lake/build/bin
  "$BIN/check${SOLID}Far" "$WORK/packs" 2>&1 | tee "$WORK/verify-far.log"
  "$BIN/check${SOLID}ArcFit" "$WORK/arc-strict.cert" 2>&1 | tee "$WORK/verify-arc.log"
  "$BIN/check${SOLID}CapFit" "$WORK/mirror-strict.cert" 2>&1 | tee "$WORK/verify-mirror.log"
  stage_end verify
fi
