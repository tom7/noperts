#!/bin/bash
# Finds a certificate of #231, checks it, and writes proof/CompactNopert231.
# It isn't the committed certificate, but it is just as valid. The committed one
# was found with five lists, and holds for all 36.
# Usage: ./nopert231.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
solid=solids/nopert231.txt
./vertex-lists.exe nopert231 > $solid
cert=work/nopert231.cert
./search.exe -level 0 -depth 75 -tasks 11 -budget 100000 \
  -threads "${1:-8}" -o $cert $solid
./verify.exe $solid $cert "${1:-8}"
# The kernel needs about 0.3 GB for 1,000 binary digits here, so the Lean files
# must be small.
./write-lean.exe -remove -name CompactNopert231 -part 4096 -file 8192 \
  $solid $cert
