#!/bin/bash
# Finds the certificates of the main covers of the triakis tetrahedron and of
# the solid with ten vertices (a tetrahedron and an octahedron) again, checks
# them, and writes them to proof/CompactTriakis and proof/CompactTetOct.
# (./charts.sh does this for the local charts.)
# Usage: ./tetrahedral.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work

# The file in solids/, the level of the search, the directory in Lean, and the
# name of the solid there.
main_cover() {
  local solid=solids/$1.txt cert=work/$1.cert
  ./search.exe -level "$2" -depth 60 -threads "$threads" -o "$cert" "$solid"
  ./verify.exe "$solid" "$cert" "$threads"
  ./write-lean.exe -remove -name "$3" -import "$3.Solid" -solid "$4" \
    "$solid" "$cert"
}

threads=${1:-8}
main_cover tetoct 2 CompactTetOct tetOct
main_cover triakis 0 CompactTriakis triakis
