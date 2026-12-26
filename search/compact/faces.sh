#!/bin/bash
# Finds the certificates of the solids with eight and nine faces again, checks
# them, and writes proof/CompactEightFaces and proof/CompactNineFaces.
# Usage: ./faces.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
for n in eight nine; do
  solid=solids/$n-faces.txt
  cert=work/$n-faces.cert
  ./plane-solid.exe $n-faces > $solid
  ./search.exe -level 0 -depth 75 -tasks 8 -threads "${1:-8}" -o $cert $solid
  ./verify.exe $solid $cert "${1:-8}"
  ./write-lean.exe -remove -name Compact${n^}Faces -part 40000 -file 120000 \
    $solid $cert
done
