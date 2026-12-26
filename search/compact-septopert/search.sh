#!/bin/bash
# Finds the certificates of a solid, and checks them:
#   ./search.sh septopert-m12 [charts]
# writes septopert-m12/cover.cert, and a file for each family of charts there;
# with "charts", only the latter. The makefile has a target for each solid, which
# first builds the programs.
set -e
solid=../compact/solids/$1.txt
out=$1
threads=${THREADS:-8}
mkdir -p "$out"

# A family of charts, with its name and the options of local.cc: the largest s
# (-sg), the largest depth of a tree (-d), the range of a curve and
# its denominator in Lean (-t0, -t1, -td).
chart() {
  local name=$1
  shift
  ./local "$solid" "$@" -pre 0 -ns 200 -lev 2 -packed -t "$threads" \
    -o "$out/$name.txt" > "$out/$name.log"
  echo "$name: $(grep '^sg' "$out/$name.log")"
}

mirror() {
  chart M -at M -sg .25 -la 4 -d 16
}

axis() {
  chart A1 -at A1 -sg .0625 -ka 1 -la 1 -wk 000 -d 14
  chart A2 -at A2 -sg .0625 -ka 1 -la 1 -wk 000 -d 14
}

# U can't treat one of its charts; R0 does.
arc() {
  chart U -at U -sg .125 -la 8 -d 12 -skip 233
  chart R -at R -t0 .125 -t1 .375 -td 8 -sg .125 -d 14
  chart R0 -at R -t0 0 -t1 .125 -td 8 -sg .125 -d 14 -only 5
}

strip() {
  chart P -at P -t0 -.03125 -t1 .125 -td 256 -sg .0625 -ka 1 -d 18
}

# The special views of Septopert Classic, where edges look like points or faces
# like edges. These are the vertices that are next to each other there.
classic() {
  local edge26=841858,841858,-426431 edge04=988426,376317,-279863
  local u=1048576
  chart E -at E -e $edge26 -b1 $u,0,-$u -b2 0,-$u,$u -near 26 \
    -sg .0625 -d 24
  chart G -at G -e $edge04 -b1 0,0,$u -b2 0,$u,0 -near 0245 -sg .125 -d 24
  chart W0 -at W0 -curve -e $edge26 -b1 0,0,-$u -b2 $u,0,-$u -near 026 \
    -t0 .0625 -t1 .75 -td 16 -sg .0625 -d 24
  chart W1 -at W1 -curve -e $edge26 -b1 0,0,-$u -b2 0,-$u,$u -near 126 \
    -t0 .4375 -t1 .625 -td 16 -sg .125 -d 24
}

case $1 in
  septopert | septopert-m12) mirror; axis; arc; strip ;;
  septopert-m18) mirror; arc ;;
  septopert-classic) mirror; classic ;;
  *) echo "Unknown solid $1"; exit 1 ;;
esac
./vcert.exe "$solid" "$out"/*.txt

if [ "$2" = charts ]; then exit; fi

../compact/search.exe -level 2 -depth 60 -threads "$threads" \
  -o "$out/cover.cert" "$solid"
../compact/verify.exe "$solid" "$out/cover.cert"
