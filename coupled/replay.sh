#!/usr/bin/env bash
# Incremental proof from the verified three-family checkpoint. Run in a Worldstream copy.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-8}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
case "${1:-new}" in
    new) mode=tables ;;
    cached) mode= ;;
    previous|all) mode= ;;
    *) echo 'Usage: bash coupled/replay.sh [new|cached|previous|all]' >&2; exit 2 ;;
esac
date -u
sha256sum --quiet -c CONTINUOUS.sha256
sha256sum --quiet -c COUPLED.sha256
(cd prune && sha256sum --quiet -c SHA256SUMS)
(cd stability && sha256sum --quiet -c checksums.sha256)
if [[ ${1:-new} == previous ]]; then
    bash check21.sh new
elif [[ ${1:-new} == all ]]; then
    bash check21.sh all
else
    echo 'Using the earlier three-family reduction and local theorems as inputs.'
    bash handoff/smoke.sh
    time bash continuum/build.sh "$mode"
    time bash continuum/fine.sh "$mode"
fi
time bash coupled/check.sh
python3 -B coupled/controls.py
time bash stability/replay.sh
time python3 -u -B coupled/finish.py
python3 -B coupled/residual.py
python3 -B coupled/skeleton.py
python3 -B coupled/entry.py
date -u
echo 'PASS new exclusions, signed lower bound, common contact graphs and local tests.'
echo 'Global optimality remains open.'
