#!/usr/bin/env bash
# The previous structure and completion reductions are mathematical inputs.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "$PWD"/.replay.XXXXXXXX)
cleanup() {
  for f in bern unmarked marked slack.txt; do
    if test -f "$work/$f"; then unlink "$work/$f"; fi
  done
  rmdir "$work"
}
trap cleanup EXIT
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
CXX=${CXX:-g++}
"$CXX" -std=c++20 -O3 counts/ref/bern.cpp -o "$work/bern"
"$CXX" -std=c++20 -O3 anchor/verify.cpp -o "$work/unmarked"
"$CXX" -std=c++20 -O3 anchor/marked.cpp -o "$work/marked"
python3 powercheck.py power/p12h0.json "$work/bern" 16 0
python3 powercheck.py power/p12h1.json "$work/bern" 16 1
python3 marks.py
python3 common.py
python3 geom_power.py
python3 angle_bound.py
python3 span.py
(cd anchor && python3 replay.py "$work")
