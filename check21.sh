#!/usr/bin/env bash
# Run in a scratch copy on Worldstream. "all" includes the earlier plantri reduction.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-8}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
case "${1:-new}" in
    new|all|cached) mode=${1:-new} ;;
    *) echo 'Usage: bash check21.sh [new|all|cached]' >&2; exit 2 ;;
esac
sha256sum --quiet -c CONTINUOUS.sha256
bash handoff/smoke.sh
if [[ $mode == all ]]; then
    time bash advance/replay.sh
else
    echo 'Using the earlier 25-family reduction as an input.'
fi
time bash replay.sh local
time python3 -B push/stationary/check.py candidate
time python3 -B push/stationary/check.py second
python3 -B push/stationary/targets.py
time bash extend21/replay.sh
if [[ $mode == cached ]]; then
    time bash continuum/replay.sh cached
else
    time bash continuum/replay.sh
fi
python3 -B continuum/regression.py
python3 -B continuum/regions.py
time python3 -B continuum/lower.py
echo 'PASS reduction and energy bounds. Global optimality remains open.'
