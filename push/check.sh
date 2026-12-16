#!/bin/bash
# Additions to the preceding N21 reduction. Run on a scratch copy on Worldstream.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++"; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export WORKERS=${WORKERS:-4}
cmp ../local/reference.txt entry/reference.txt
cmp ../bridge/saddle.txt entry/saddle.txt
echo 'd3b7e8db873a8d6fa8f7b83c9c7654fe2bf476e9246e902c65851e64f8e1db42  ../hinges/after.g6'|sha256sum -c
mode=${1:-core}
if [[ "$mode" == core || "$mode" == geometry ]]; then
    bash structure/check.sh
    bash hard/replay.sh
    python3 core/index.py
    python3 core/outer.py
    python3 core/join.py
    python3 core/group.py
    python3 core/free.py
fi
if [[ "$mode" == core || "$mode" == local ]]; then
    python3 -u stationary/check.py candidate
    python3 -u stationary/check.py second
    python3 -u stationary/targets.py
    python3 -u stationary/checkballs.py 6 8 10 11 13 18 28 29 30 32
    python3 -u projector/linear.py
    python3 -u entry/verify.py
fi
if [[ "$mode" == six ]]; then bash six/replay.sh; fi
if [[ "$mode" == core || "$mode" == geometry || "$mode" == local || "$mode" == six ]]; then
    echo "PASS: $mode checks. Global optimality remains open."
else
    echo 'Modes are core, geometry, local, six' >&2
    exit 2
fi
