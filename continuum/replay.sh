#!/usr/bin/env bash
# The 25-family reduction and the original local theorems are separate inputs.
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export WORKERS=${WORKERS:-4}
cd "$(dirname "$0")/.."
case "${1:-}" in
  '') time bash continuum/build.sh tables
      time bash continuum/fine.sh tables ;;
  cached) time bash continuum/build.sh
          time bash continuum/fine.sh ;;
  *) echo 'Usage: bash continuum/replay.sh [cached]' >&2; exit 2 ;;
esac
python3 handoff/check_inputs.py
python3 advance/final/frontier.py
python3 advance/final/chart.py
time python3 -u continuum/verify.py
time python3 -u dual21/verify.py
time python3 -u continuum/branches.py
time python3 -u continuum/conflicts.py
python3 continuum/patterns.py
python3 continuum/audit.py
time python3 -u continuum/contacts.py
python3 continuum/profile.py
python3 continuum/curve.py
python3 continuum/screen.py
echo 'PASS 25 to 3 with local controls. Cases 3, 7 and 8 remain open.'
