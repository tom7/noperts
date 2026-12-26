#!/bin/bash
# Finds the certificates of the snub dodecahedron and its dual again, checks
# them, and writes proof/CompactSnubDodecahedron and
# proof/CompactPentagonalHexecontahedron.
# Usage: ./icosahedral.sh [THREADS]
set -e
cd "$(dirname "$0")"
mkdir -p work
for name in SnubDodecahedron PentagonalHexecontahedron; do
  file=$(sed 's/\(.\)\([A-Z]\)/\1-\2/g' <<< "$name" | tr '[:upper:]' '[:lower:]')
  solid=solids/$file.txt
  cert=work/$file.cert
  ./search.exe -level 0 -depth 75 -threads "${1:-8}" -o $cert $solid
  ./verify.exe $solid $cert "${1:-8}"
  ./write-lean.exe -name Compact$name -part 32768 -file 65536 $solid $cert
done
