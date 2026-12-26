#!/bin/bash
# Finds the certificates of the snub cube again, checks them, and writes
# proof/CompactSnubCube: the cover of all poses except for a region near its
# ties, and the charts for this region. The charts are found for the exact snub
# cube, over the number field; then their trees are tested for the seven rational
# solids that have the solids on its curve between them.
# Usage: ./snub-cube.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
threads=${1:-8}
solid=solids/snub-cube.txt
cert=work/snub-cube.cert
./search.exe -level 0 -depth 75 -tasks 9 -threads "$threads" -o $cert $solid
./verify.exe $solid $cert "$threads"
# The kernel needs up to 0.18 GB for 1,000 binary digits here, so the Lean files
# must be small.
./write-lean.exe -remove -name CompactSnubCube -part 16384 -file 16384 \
  $solid $cert

./field-charts.exe -threads "$threads" -o charts/snub-cube.cert \
  charts/snub-cube.field
./field-verify.exe charts/snub-cube.cert "$threads"
./field-lean.exe CompactSnubCube.Tie chart charts/snub-cube.cert \
  > ../../proof/CompactSnubCube/Charts.lean

curve=charts/snub-cube-curve
./field-charts.exe -threads "$threads" -start charts/snub-cube.cert \
  -o $curve.cert $curve.field
./field-verify.exe $curve.cert "$threads"
./field-lean.exe CompactSnubCube.Curve.Tie chart $curve.cert \
  > ../../proof/CompactSnubCube/Curve/Charts.lean
