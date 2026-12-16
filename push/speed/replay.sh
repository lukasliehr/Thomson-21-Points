#!/bin/bash
# Run after bash push/runner.sh prepare in a scratch directory.
set -euo pipefail
cd "$(dirname "$0")"/../fast
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -u day.py --output test-four --workers "${WORKERS:-20}" --chunk 48 --start 89 --stop 834 --stride 248 "$@"
for j in 89 337 585 833; do
    python3 audit_day.py --output test-four --chunk 48 --start "$j" --stop "$((j+1))"
    a=$(printf "%04d" "$j")
    for t in 1 2 3; do cmp "test-four/$a/$t.g6" "../speed/trial/$a/$t.g6";done
done
