#!/bin/bash
# Checks the certificates of all solids again, and writes Cert.lean and
# LocalCert.lean for the proofs. (Lean checks everything itself.)
set -e
proof=../../proof

solid() {
  ../compact/verify.exe "../compact/solids/$1.txt" "$1/cover.cert"
  ./vcert.exe "../compact/solids/$1.txt" "$1"/*.txt
  ./mkcert.exe "$2" "$1/cover.cert" > "$proof/Compact$2/Cert.lean"
  ./mklocal.exe "$2" "../compact/solids/$1.txt" "$1" \
    > "$proof/Compact$2/LocalCert.lean"
}

solid septopert Septopert
solid septopert-m12 SeptopertM12
solid septopert-m18 SeptopertM18
solid septopert-classic SeptopertClassic
