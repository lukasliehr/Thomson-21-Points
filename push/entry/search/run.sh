#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONPATH="$PWD/ref/reduction/day/solver"
exec nice -n 10 python3 -B -u "$@"
