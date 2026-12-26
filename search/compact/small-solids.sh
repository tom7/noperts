#!/bin/bash
# Finds the certificates of the three solids without symmetry again, checks
# them, and writes proof/CompactSmall8, CompactSmall9 and CompactSmall14.
# Usage: ./small-solids.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
for n in 8 9 14; do
  solid=solids/small$n.txt
  cert=work/small$n.cert
  ./search.exe -level 1 -depth 60 -threads "${1:-8}" -o $cert $solid
  ./verify.exe $solid $cert "${1:-8}"
  ./write-lean.exe -remove -name CompactSmall$n $solid $cert
done
