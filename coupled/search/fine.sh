#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
cd "$(dirname "$0")"/../build
python3 -B ../search/finefit.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC refined.cpp -L"$HOME/N16/env/py/lib" -Wl,-rpath,"$HOME/N16/env/py/lib" -lopenblas -o r.so
mv r.so refined.so
