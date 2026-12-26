#!/bin/bash
# Finds both certificates of the snub cube again, checks them, and writes
# proof/CompactSnubCube: the cover of all poses except for a region near its
# ties, and the charts over the number field for this region.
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

charts=charts/snub-cube
./field-charts.exe -threads "$threads" -o $charts.cert $charts.field
./field-verify.exe $charts.cert "$threads"
./field-lean.exe CompactSnubCube.Tie chart $charts.cert \
  > ../../proof/CompactSnubCube/Charts.lean
