#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
mkdir -p build
python3 -B search/budget.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -I../continuum/build build/psearch.cpp -o build/penalty-tmp.so
mv build/penalty-tmp.so build/penalty.so
