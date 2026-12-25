#!/usr/bin/env bash
# Verify the new comparisons from the 63-row checkpoint in a Worldstream copy.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-10}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
mode=${1:-extension}
case "$mode" in
    new|cached|previous|all) bash joint/replay.sh "$mode" ;;
    extension|short|after-gate) echo 'Using the 63-row reduction and prior local theorems as inputs.' ;;
    *) echo 'Usage: bash core/replay.sh [short|extension|after-gate|new|cached|previous|all]' >&2; exit 2 ;;
esac
sha256sum --quiet -c CONTINUOUS.sha256
sha256sum --quiet -c COUPLED.sha256
sha256sum --quiet -c JOINT.sha256
sha256sum --quiet -c CORE.sha256
time python3 -B -u core/forces.py
time python3 -B -u core/turns.py
time python3 -B -u core/winding.py
if [[ $mode == short ]]; then
    time python3 -B -u core/entry.py --short
    date -u
    echo 'PASS two representative spoke tests at .629 and .658. Exterior still open.'
    exit 0
fi
sha256sum --quiet -c gate/checksums.sha256
if [[ $mode == after-gate ]]; then
    echo 'Using the already checked local extension in gate/.'
else
    time bash gate/replay.sh
fi
time bash necessary/replay.sh
time python3 -B -u core/verify.py
time python3 -B -u core/corners.py
time python3 -B -u core/chords.py
time python3 -B -u core/entry.py
time python3 -B -u core/exterior.py
time python3 -B -u core/controls.py
time python3 -B -u core/lower.py
date -u
echo 'PASS stronger reduction, including optional quantitative bound. Exterior still open.'
