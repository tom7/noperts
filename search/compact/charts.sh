#!/bin/bash
# The local charts of the solids that have a proof with charts:
#   ./charts.sh search [NAME]   finds charts/NAME.cert, and checks it
#   ./charts.sh lean [NAME]     checks it, and writes LocalCert.lean
# Without a name this is for all of them. The first one needs charts.exe and
# chart-verify.exe, and the second one chart-verify.exe and chart-lean.exe.
set -e
action=$1
only=$2

# The file in solids/, the one in charts/, the level of the search, the module
# that defines the solid in Lean, and its name there.
solid() {
  if [ -n "$only" ] && [ "$only" != "$1" ]; then return; fi
  echo "$1"
  local solid=solids/$1.txt charts=charts/$2.txt cert=charts/$1.cert
  case $action in
    search)
      ./charts.exe -level "$3" -threads "${THREADS:-8}" -o "$cert" \
        "$solid" "$charts"
      ./chart-verify.exe "$solid" "$charts" "$cert" ;;
    lean)
      ./chart-verify.exe "$solid" "$charts" "$cert"
      ./chart-lean.exe "$4" "$5" "$solid" "$charts" "$cert" \
        > "../../proof/${4%%.*}/LocalCert.lean" ;;
    *) echo "Usage: ./charts.sh search|lean [NAME]"; exit 1 ;;
  esac
}

solid septopert septopert 2 CompactSeptopert.Septopert septopert
solid septopert-m12 septopert 2 CompactSeptopertM12.SeptopertM12 septopertM12
solid septopert-m18 septopert 2 CompactSeptopertM18.SeptopertM18 septopertM18
solid septopert-classic septopert-classic 2 \
  CompactSeptopertClassic.SeptopertClassic septopertClassic
solid chipped-m18 chipped-m18 1 CompactChippedM18.ChippedM18 chippedM18
solid tetoct tetoct 2 CompactTetOct.Solid tetOct
solid triakis triakis 1 CompactTriakis.RegionM triakis
