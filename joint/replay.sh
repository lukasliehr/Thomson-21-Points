#!/usr/bin/env bash
# Run on Worldstream with assertions enabled.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-10}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
sha256sum --quiet -c CONTINUOUS.sha256
sha256sum --quiet -c COUPLED.sha256
sha256sum --quiet -c JOINT.sha256
case "${1:-new}" in
    new|cached|previous|all) bash coupled/replay.sh "${1:-new}" ;;
    extension) echo 'Using the verified 88-representative checkpoint, local tests and its compiled kernels.' ;;
    *) echo 'Usage: bash joint/replay.sh [new|cached|previous|all|extension]' >&2; exit 2 ;;
esac
time python3 -u -B joint/finish.py
date -u
echo 'PASS joint reduction. The exterior exclusions are still open.'
