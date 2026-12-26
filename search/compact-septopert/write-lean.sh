#!/bin/bash
# Checks the certificates of the main covers again, and writes Cert.lean for the
# proofs. (Lean checks everything itself.)
set -e
proof=../../proof

solid() {
  ../compact/verify.exe "../compact/solids/$1.txt" "$1/cover.cert"
  ./mkcert.exe "$2" "$1/cover.cert" > "$proof/Compact$2/Cert.lean"
}

solid septopert Septopert
solid septopert-m12 SeptopertM12
solid septopert-m18 SeptopertM18
solid septopert-classic SeptopertClassic
solid chipped-m18 ChippedM18
