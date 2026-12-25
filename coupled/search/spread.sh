#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -B search/spread.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -I../continuum/build build/spread.cpp -o build/spread-tmp.so
mv build/spread-tmp.so build/spread.so
