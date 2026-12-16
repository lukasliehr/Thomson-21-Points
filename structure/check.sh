#!/usr/bin/env bash
# Exact replay only. Run from any directory.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "$PWD"/.replay.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
CXX=${CXX:-g++}
"$CXX" -std=c++20 -O3 counts/ref/bern.cpp -o "$work/bern"
(cd separation && python3 replay.py)
python3 angles/check.py two440
python3 geometry.py 4400 7915 10000 7860 7790
python3 valence/replay.py "$work/bern"
python3 counts/replay.py "$work/bern" "$@"
