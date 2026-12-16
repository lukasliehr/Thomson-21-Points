#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d "$PWD"/.verify.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp ../tail/{graph.hpp,verify.cpp,build.sh,tables.py,boundary.py,extra.py} "$work/"
cp verify.cpp "$work/forced.cpp"
cd "$work"
bash build.sh
g++ -std=c++20 -O3 -DSCALAR -fPIC -shared forced.cpp -o forced.so
python3 -u ../../tail/check.py
python3 -u ../check.py
