#!/bin/bash
# Makes the certificates of the 49 cubes of solids near the Septopert Classic (WORK/cubes, 49 files, 6.7 MB, not in
# the repository) and checks them with Lean. See README.md.
#   make-cubes  <x>_<y>_<z>.cube
#   verify      proof/.lake/build/bin/checkSeptopertFamilyWithin
# The program can be stopped and started again: it keeps the files that exist. To start from nothing, delete WORK.
# Usage: ./rebuild.sh [WORK] [THREADS]
set -euo pipefail
cd "$(dirname "$0")"
WORK=${1:-../../work/septopert-family-within}; THREADS=${2:-$(nproc)}
mkdir -p "$WORK/cubes"
make make-cubes.exe
./make-cubes.exe "$WORK/cubes" "$THREADS"
(cd ../../proof && lake build checkSeptopertFamilyWithin)
LEAN_NUM_THREADS=$THREADS ../../proof/.lake/build/bin/checkSeptopertFamilyWithin "$WORK/cubes"
