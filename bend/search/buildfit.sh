#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -B search/buildfit.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -I../strict/build build/tangent.cpp -L"$HOME/N16/env/py/lib" -Wl,-rpath,"$HOME/N16/env/py/lib" -lopenblas -o build/tangent-new.so
mv build/tangent-new.so build/tangent.so
