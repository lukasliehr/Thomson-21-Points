#!/usr/bin/env bash
# Run in a Worldstream project copy. No numerical fitting is used.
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
    new|cached|previous|all) bash flux/replay.sh "$mode" ;;
    rebuild)
        echo "Using the verified balance checkpoint and rebuilding tables."
        time bash continuum/build.sh tables
        time bash continuum/fine.sh tables
        time bash coupled/check.sh
        time bash flux/build.sh ;;
    extension|reduction) echo "Using the verified balance checkpoint and its tables." ;;
    *) echo "Usage: bash strict/replay.sh [extension|reduction|rebuild|new|cached|previous|all]" >&2; exit 2 ;;
esac
for f in CONTINUOUS.sha256 COUPLED.sha256 JOINT.sha256 CORE.sha256 FORCES.sha256 gate/checksums.sha256 radii/checksums.sha256 FLUX.sha256 venture/checksums.sha256 STRICT.sha256; do
    sha256sum --quiet -c "$f"
done
time bash strict/build.sh
time bash strict/radial.sh
time python3 -Bu strict/controls.py
time python3 -Bu strict/check.py
time python3 -Bu strict/maps.py
time bash crown59/replay.sh
time bash venture/replay.sh
time python3 -Bu strict/four.py
time python3 -Bu strict/inverse.py
time python3 -Bu strict/width.py
time python3 -Bu strict/band.py
time python3 -Bu strict/front.py
time python3 -Bu strict/boundaries.py
time python3 -Bu strict/orbits.py
if [[ $mode == reduction ]]; then
    echo "PASS exterior reductions and recovery. Skipped quantitative energy and distance certificates."
    exit 0
fi
time python3 -Bu strict/radial.py
time python3 -Bu strict/lower.py
date -u
echo "PASS strict reductions. Global optimality remains open."
