#!/usr/bin/env bash
# Run from a Worldstream scratch copy. No numerical optimizer is involved.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-8}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
mode=${1:-extension}
case "$mode" in
    new|cached|previous|all) bash core/replay.sh "$mode" ;;
    rebuild)
        echo "Using the verified wheels checkpoint. Rebuilding the directed tables."
        time bash continuum/build.sh tables
        time bash continuum/fine.sh tables
        time bash coupled/check.sh ;;
    extension|recovery) echo "Using the verified wheels checkpoint and its tables." ;;
    *) echo "Usage: bash flux/replay.sh [extension|recovery|rebuild|new|cached|previous|all]" >&2; exit 2 ;;
esac
for manifest in CONTINUOUS.sha256 COUPLED.sha256 JOINT.sha256 CORE.sha256 FORCES.sha256 gate/checksums.sha256 radii/checksums.sha256 FLUX.sha256; do
    sha256sum --quiet -c "$manifest"
done
time bash flux/build.sh
time python3 -B -u flux/sums.py
time python3 -B -u flux/inverse.py
time python3 -B -u flux/taylor.py
if [[ $mode == recovery ]]; then
    echo "PASS 33-product recovery and width test."
    exit 0
fi
time bash radii/replay.sh
time bash frame/replay.sh
time python3 -B -u flux/wheels.py
time python3 -B -u flux/front.py
time python3 -B -u flux/controls.py
date -u
echo "PASS balanced recovery and exclusions. Global optimality remains open."
