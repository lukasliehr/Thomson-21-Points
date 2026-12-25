#!/usr/bin/env bash
# Run after the joint checkpoint in the same Worldstream scratch directory.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
python3 -B -u necessary/switches.py
python3 -B -u necessary/score.py
python3 -B -u necessary/bands.py
date -u
echo 'PASS necessary restrictions on the 63 families of labelled domains'
