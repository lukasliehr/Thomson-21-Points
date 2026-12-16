#!/bin/bash
set -euo pipefail
if [[ $# == 2 ]]; then set -- "$(realpath "$1")" "$(realpath "$2")"; fi
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d "$PWD"/.replay.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp ../../push/tail/{graph.hpp,tables.py,boundary.py,extra.py} "$work/"
cd "$work"
python3 -B ../patch.py
g++ -std=c++20 -O3 -DSCALAR -fPIC -shared verify.cpp -o replay.so
python3 -B -u tables.py 96 640
python3 -B -u boundary.py 96
python3 -B -u extra.py 96
python3 -B -u ../check.py "$@"
