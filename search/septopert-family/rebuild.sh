#!/bin/bash
# Makes the modules proof/SeptopertFamilyWithin/Box*.lean again, in WORK, and
# compares them with those in the repository. See README.md. The program can be
# stopped and started again: it keeps the files that exist. To start from
# nothing, delete WORK.
# Usage: ./rebuild.sh [WORK] [THREADS]
set -euo pipefail
cd "$(dirname "$0")"
WORK=${1:-../../work/septopert-family}; THREADS=${2:-6}
mkdir -p "$WORK"
make make-boxes.exe
./make-boxes.exe "$WORK" "$THREADS"
for i in 0 1 2 3 4 5 6 7 8 9; do
  cmp "$WORK/Box$i.lean" "../../proof/SeptopertFamilyWithin/Box$i.lean"
done
echo "The certificates are the same."
