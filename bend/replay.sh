#!/usr/bin/env bash
# Independent checks. Search programs have no role here.
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-12}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
mode=${1:-extension}
case "$mode" in
    new|cached|previous|all) bash strict/replay.sh "$mode" ;;
    rebuild)
        echo "Rebuilding the tables and kernels from the verified strict checkpoint."
        time bash continuum/build.sh tables
        time bash continuum/fine.sh tables
        time bash coupled/check.sh
        time bash flux/build.sh
        time bash strict/build.sh
        time bash strict/radial.sh ;;
    extension|essential) echo "Using the verified strict checkpoint and kernels." ;;
    pricing) echo "Using the verified strict and whole results and earlier kernels." ;;
    energy) echo "Using the verified assignment exclusions and earlier kernels." ;;
    *) echo "Use bend/replay.sh [extension|essential|pricing|energy|rebuild|new|cached|previous|all]" >&2; exit 2 ;;
esac
for f in CONTINUOUS.sha256 COUPLED.sha256 JOINT.sha256 CORE.sha256 FORCES.sha256 gate/checksums.sha256 radii/checksums.sha256 FLUX.sha256 venture/checksums.sha256 STRICT.sha256 whole/checksums.sha256 BEND.sha256; do
    sha256sum --quiet -c "$f"
done
if [[ $mode == pricing ]]; then
    time bash whole/build.sh
elif [[ $mode != energy ]]; then
    time bash whole/replay.sh
fi
if [[ $mode != energy ]]; then
    time bash bend/build.sh
    time python3 -Bu bend/controls.py
    time python3 -Bu bend/traverse.py
    time python3 -Bu bend/crown.py
    time python3 -Bu bend/single.py
    time python3 -Bu bend/diagonals.py
    time python3 -Bu bend/pole.py
    time python3 -Bu bend/frontier.py
    time python3 -Bu bend/labels.py
    echo "PASS exclusions, crossing bounds and hull placements."
fi
if [[ $mode != pricing && $mode != essential ]]; then
    sha256sum --quiet -c BEND-ENERGY.sha256
    time python3 -Bu bend/lower.py
    echo "PASS quantitative lower bound."
fi
date -u
echo "Global optimality remains open."
