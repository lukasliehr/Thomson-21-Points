#!/usr/bin/env bash
# Verify these implications after the checked two-event theorem.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for source in turn.py score.py ends.py certify.py thin.py screen.py; do
    echo "Checking $source"
    python3 -B -u "$source"
done
