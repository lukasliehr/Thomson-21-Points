#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cp ../../push/tail/{graph.hpp,tables.py,boundary.py,extra.py} .
bash build.sh
cp ../degrees/{bd96.bin,tab96-640.bin,extra96.bin} .
for x in '24 192' '36 288' '60 480'; do
    set -- $x
    python3 tables.py "$1" "$2";python3 boundary.py "$1";python3 extra.py "$1"
done
