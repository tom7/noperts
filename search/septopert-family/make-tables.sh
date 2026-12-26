#!/bin/bash
# Makes the modules SeptopertFamilyKernel/Cubes/*.lean and SeptopertFamilyKernel/Theorem.lean from the 49 files of make-cubes.
# write-kernel-data.cc writes the data of each cube as Lean text, and make-modules.cc makes the modules.
# Usage: ./make-tables.sh CUBES WORK PROOF     (CUBES: the directory with the 49 files *.cube; PROOF: the directory proof)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); src=${SRC:-$here}
cclib=${CC_LIB:-$here/../../cc-lib}
cubes=$1; work=$2; proof=$3
mkdir -p "$work/text"
${CXX:-clang++} -std=c++20 -O2 -w -I"$src" -I"$cclib" "$here/write-kernel-data.cc" "$src/cone.cc" "$src/family.cc" -o "$work/write-kernel-data.exe"
for f in "$cubes"/*.cube; do
  b=$(basename "$f" .cube); IFS=_ read -r x y z <<< "$b"
  "$work/write-kernel-data.exe" "$x" "$y" "$z" "$f" "$work/text/$b.txt"
done
make -C "$here" make-modules.exe
"$here/make-modules.exe" "$work/text" "${OUT:-$proof/SeptopertFamilyKernel}" 185000 "$proof/MinimalityExtra/FamilyCubeCheck.lean"
