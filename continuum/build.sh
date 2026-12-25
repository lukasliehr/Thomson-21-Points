#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
mkdir -p build
cd build
if [[ ${1:-} == search ]]; then
    python3 ../../advance/difficult/model.py
    python3 ../search/proposal.py
    python3 ../search/faster.py
    g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC speed.cpp -o freshspeed.so
    mv freshspeed.so speed.so
    g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC fit.cpp -o tmpfit.so
    mv tmpfit.so fit.so
    exit
fi
cp ../../push/tail/graph.hpp strict.hpp
python3 ../../advance/difficult/patch.py
python3 ../patch.py
g++ -O3 -march=native -std=c++20 -DSCALAR -DFACE_GRID=96 -fPIC -shared strict.cpp -o fresh.so
mv fresh.so strict.so
if [[ ${1:-} == tables ]]; then
    python3 ../../push/tail/tables.py 96 640
    python3 ../boundary.py 96
    python3 ../../push/tail/extra.py 96
fi
