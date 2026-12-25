#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B -c 'import flint,sys; print(sys.version.split()[0], "python-flint",flint.__version__)'
for script in verify.py aggregate.py rigidity.py events.py controls.py; do
    printf '\nChecking %s\n' "$script"
    time python3 -B "$script"
done
