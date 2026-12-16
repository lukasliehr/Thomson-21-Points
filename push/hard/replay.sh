#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "$PWD"/.verify.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp graph.hpp strict.cpp cert.xz left.g6 certify.py replay.py tables.py errors.py "$work/"
cp ../../hinges/after.g6 "$work/cases.g6"
cd "$work"
export PYTHONPATH="$PWD/../../../hinges:${PYTHONPATH:-}" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++20 -O3 -march=native -shared -fPIC strict.cpp -o strict.so
python3 tables.py
python3 errors.py
python3 replay.py
