#!/usr/bin/env bash
# Run in a Worldstream scratch copy.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
cd build
cp ../../push/tail/graph.hpp strict.hpp
python3 -B ../../advance/difficult/patch.py
python3 -B ../../continuum/patch.py
python3 -B ../patch.py
for grid in 96 156; do
    g++ -O3 -march=native -std=c++20 -DSCALAR -DFACE_GRID="$grid" -fPIC -shared strict.cpp -o "new$grid.so"
    mv "new$grid.so" "check$grid.so"
done
