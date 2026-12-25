#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -B search/buildfit.py
python3 -B search/engine.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -I../strict/build build/speed.cpp -L"$HOME/N16/env/py/lib" -Wl,-rpath,"$HOME/N16/env/py/lib" -lopenblas -o build/speed-new.so
mv build/speed-new.so build/speed.so
