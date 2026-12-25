#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
mkdir -p crown59/build
python3 -B crown59/search/adaptive.py
g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC -Icoupled/build crown59/build/model.cpp -L"$HOME/N16/env/py/lib" -Wl,-rpath,"$HOME/N16/env/py/lib" -lopenblas -o crown59/build/next.so
mv crown59/build/next.so crown59/build/model.so
