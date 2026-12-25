#!/usr/bin/env bash
# Run after the flux checkpoint in the same Worldstream scratch directory.
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-6}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
python3 -B -u crown59/check.py
python3 -B -u crown59/polar.py
python3 -B -u crown59/symmetry.py
python3 -B -u crown59/six.py
python3 -B -u crown59/domains.py
date -u
echo 'PASS conditional hull and product bounds for the 59-contact cases'
