#!/usr/bin/env bash
# Run after the joint checkpoint. No numerical optimizer is involved.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
case ${1:-all} in
    all) checks=(annulus affine aggregate spokes events bounds screen) ;;
    analytic) checks=(annulus affine aggregate) ;;
    spokes) checks=(spokes events bounds screen) ;;
    *) echo "Use all, analytic, or spokes" >&2; exit 1 ;;
esac
for name in "${checks[@]}"; do
    echo "Checking $name.py"
    time python3 -B -u "$name.py"
done
