#!/bin/bash
# The tables about the fits of the SeptopertM18 into itself (with contact): makes the
# far packs, the strict arc certificate and the strict mirror certificate, and
# runs the Lean check programs. Stages and files: ../common/rebuild-fit.sh.
# Usage: ./rebuild-fit.sh [WORK] [THREADS] [STAGE...]
set -euo pipefail
NOPERT=$(cd "$(dirname "$0")" && pwd)
SOLID=SeptopertM18
MODEL=septopert-m18-model.txt
CAPCERT_SOLID=m18
ARC_TS=17/86
ARC_TE=11/32
source "$NOPERT/../common/rebuild-fit.sh"
