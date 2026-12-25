#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -B priced.py
for param in "96 strict" "156 fine"; do
    set -- $param
    g++ -O3 -march=native -std=c++20 -DSCALAR -DFACE_GRID="$1" -fPIC -shared -I ../continuum/build build/price.cpp -o "build/$2-tmp.so"
    mv "build/$2-tmp.so" "build/$2.so"
done

