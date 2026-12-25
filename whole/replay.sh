#!/usr/bin/env bash
# Worldstream, after the strict reduction and with its two directed tables.
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-10}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
mode=${1:-all}
case "$mode" in
    all|base|ring) ;;
    *) echo "Use whole/replay.sh [all|base|ring]" >&2; exit 2 ;;
esac
date -u
if [[ $mode != ring ]]; then
    bash whole/build.sh
    python3 -Bu whole/verify.py
fi
if [[ $mode != base ]]; then
    python3 -Bu whole/rail.py
fi
date -u
