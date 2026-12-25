#!/usr/bin/env bash
# Run after the 58-row theorem.
set -euo pipefail
cd "$(dirname "$0")"/..
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B venture/complete.py
python3 -B venture/deficit.py
python3 -B venture/cover.py
python3 -B venture/read.py
