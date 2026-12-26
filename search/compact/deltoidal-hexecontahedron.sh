#!/bin/bash
# Finds the certificate of the deltoidal hexecontahedron again, checks it, and
# writes it to proof/CompactDeltoidalHexecontahedron.
# Usage: ./deltoidal-hexecontahedron.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
solid=solids/deltoidal-hexecontahedron.txt
cert=work/deltoidal-hexecontahedron.cert
./search.exe -level 0 -depth 46 -budget 100000 -open 100000 \
  -threads "${1:-8}" -o $cert $solid
./verify.exe $solid $cert "${1:-8}"
./write-lean.exe -name CompactDeltoidalHexecontahedron \
  -part 16384 -file 16384 $solid $cert
