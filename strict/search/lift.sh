#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -B search/lift.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC build/lifted.cpp -L"$HOME/N16/env/py/lib" -Wl,-rpath,"$HOME/N16/env/py/lib" -lopenblas -o build/lifted-tmp.so
mv build/lifted-tmp.so build/lifted.so
