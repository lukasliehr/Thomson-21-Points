#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"/build
test -f strict.cpp
g++ -O3 -march=native -std=c++20 -DSCALAR -DFACE_GRID=156 -fPIC -shared strict.cpp -o freshfine.so
mv freshfine.so fine.so
if [[ ${1:-} == tables ]]; then
    mkdir -p fine
    cd fine
    sed 's/8<=n<=128/8<=n<=192/' ../../../push/tail/tables.py > tables.py
    python3 tables.py 156 768
    python3 ../../boundary.py 156
    python3 ../../../push/tail/extra.py 156
fi
