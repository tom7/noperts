#!/bin/bash
# Finds the certificates of the charts of the deltoidal hexecontahedron again,
# checks them, and writes them to proof/CompactDeltoidalHexecontahedron.
# Usage: ./deltoidal-hexecontahedron-charts.sh [THREADS]
set -e
cd "$(dirname "$0")"
threads=${1:-8}
module=CompactDeltoidalHexecontahedron

for part in Tube Cap M; do
  charts=charts/deltoidal-hexecontahedron-${part,,}
  ./field-charts.exe -threads "$threads" -o "$charts.cert" "$charts.field"
  ./field-verify.exe "$charts.cert" "$threads"
  ./field-lean.exe $module.Frame $part.chart "$charts.cert" \
    > ../../proof/$module/${part}Charts.lean
done
