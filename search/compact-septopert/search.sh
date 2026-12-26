#!/bin/bash
# Finds the certificate of the main cover of a solid, and checks it:
#   ./search.sh septopert-m12
# writes septopert-m12/cover.cert. (../compact/charts.sh does this for the
# charts.)
set -e
solid=../compact/solids/$1.txt
mkdir -p "$1"
../compact/search.exe -level 2 -depth 60 -threads "${THREADS:-8}" \
  -o "$1/cover.cert" "$solid"
../compact/verify.exe "$solid" "$1/cover.cert"
