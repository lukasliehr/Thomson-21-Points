#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -B adapt.py
g++ -O3 -march=native -ffp-contract=off -fno-fast-math -std=c++20 -shared -fPIC \
    -I../coupled -I../push/tail build/price.cpp -o build/fresh.so
mv build/fresh.so build/strict.so
