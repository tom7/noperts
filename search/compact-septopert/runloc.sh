#!/bin/bash
# all local charts: exact certificates in cert/
run(){ o=$1; shift; timeout 1000 ./local "$@" -pre 0 -ns 200 -lev 2 -o cert/$o.txt > x.txt 2>&1; echo "== $o: $*"; grep "^sg\|^exact" x.txt; }
mkdir -p cert
run A1 -at A1 -sg .0625 -ka 1 -la 1 -wk 000 -d 14
run A2 -at A2 -sg .0625 -ka 1 -la 1 -wk 000 -d 14
run P -at P -t0 -.03125 -t1 .125 -sg .0625 -ka 1 -d 18
run R -at R -t0 .125 -t1 .375 -sg .125 -d 14
run G -at G -sg .0625 -d 12
run M -at M -sg .25 -la 4 -d 16
run U -at U -sg .125 -la 8 -d 12 -skip 233
run R0 -at R -t0 0 -t1 .125 -sg .125 -d 14 -only 5
