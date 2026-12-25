#!/bin/bash
# Optional Worldstream build. Run after bash continuum/build.sh search.
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
cd "$(dirname "$0")"
python3 -B search/makefit.py
for model in plain as_is fixed; do
    g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops \
        -std=c++20 -shared -fPIC -I../continuum/build "$model.cpp" -o "$model.new.so"
    mv "$model.new.so" "$model.so"
done
