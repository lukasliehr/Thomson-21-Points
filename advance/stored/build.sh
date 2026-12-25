#!/bin/bash
# Tables and the integer checker for check.py. The optimizer of advance/middle is not compiled.
# The 96-node tables come from advance/degrees/replay.sh if they exist, otherwise they are made here.
set -euo pipefail
cd "$(dirname "$0")/../middle"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
if test -n "${SCALAR:-}";then FLAGS=-DSCALAR;else FLAGS=-march=native;fi
cp ../../push/tail/{graph.hpp,tables.py,boundary.py,extra.py} .
g++ -std=c++20 -O3 $FLAGS -shared -fPIC verify.cpp -o check.so
if test -f ../degrees/tab96-640.bin;then cp ../degrees/{bd96.bin,tab96-640.bin,extra96.bin} .;fi
for x in '24 192' '36 288' '60 480' '96 640'; do
    set -- $x
    if test "$1" = 96 && test -f tab96-640.bin;then continue;fi
    python3 tables.py "$1" "$2";python3 boundary.py "$1";python3 extra.py "$1"
done
