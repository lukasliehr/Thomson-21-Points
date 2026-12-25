#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
mkdir -p build
python3 -B search/prsearch.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -I../continuum/build build/psearch.cpp -o build/pressure-tmp.so
mv build/pressure-tmp.so build/pressure.so
