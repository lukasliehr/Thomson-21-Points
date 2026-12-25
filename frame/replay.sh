#!/usr/bin/env bash
# Run after the core checkpoint, on Worldstream with both sets of tables.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then
    export PATH="$HOME/N16/env/py/bin:$PATH"
fi
export WORKERS=${WORKERS:-6}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date -u
bash frame/build.sh
python3 -B -u frame/audit.py
python3 -B -u frame/sector.py
python3 -B -u frame/atlas.py
date -u
echo 'PASS at most one absent spoke among the four six-cycles'
