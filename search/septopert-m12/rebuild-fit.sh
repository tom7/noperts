#!/bin/bash
# The tables about the fits of the SeptopertM12 into itself (with contact): makes the
# far packs, the strict arc certificate and the strict mirror certificate, and
# runs the Lean check programs. Stages and files: ../common/rebuild-fit.sh.
# Usage: ./rebuild-fit.sh [WORK] [THREADS] [STAGE...]
set -euo pipefail
NOPERT=$(cd "$(dirname "$0")" && pwd)
SOLID=SeptopertM12
MODEL=septopert-m12-model.txt
CAPCERT_SOLID=m12
ARC_TS=4/19
ARC_TE=5/14
source "$NOPERT/../common/rebuild-fit.sh"
