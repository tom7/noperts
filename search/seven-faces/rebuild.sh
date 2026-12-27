#!/bin/bash
# Makes the certificates in proof/SevenFaces again. See README.md.

set -e
cd "$(dirname "$0")"

THREADS=${1:-8}
WORK=../../work/seven-faces

make
mkdir -p "$WORK"
for chart in triangle small-triangle hexagon; do
  ./search.exe "$chart" "$WORK/$chart.txt" "$THREADS"
  ./write-lean.exe "$WORK/$chart.txt" ../../proof/SevenFaces
done
